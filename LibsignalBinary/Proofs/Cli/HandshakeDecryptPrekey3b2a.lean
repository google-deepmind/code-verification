/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 2a: `save_identity` (`Cli.HandshakeDecryptPrekey3b2a`)

ProofLib V5 proof of `mdp_save_id_b563` (`b563 → b4 → b39..b43 → b44`, `+0x3508 → +0x02fc`)
migrated to `v0.92.0 FsTree` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (FsTree word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own SignalMessageOwn RustBoxSliceOwn PublicKeyAt IdentityKeyAt
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressRef CliAddressOwn PreKeySignalMessageOwn OptPreKeyIdAt OptKyberPayloadOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  saveIdentityFutVtAtom saveIdentityPollAtom DynFutureVtableLoaded
  dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity PollReadyBoolResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec saveIdentityPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (boxedFut32Ptr3_to_raw vt_slot_save_id)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps
  mdpRegsOfGprs mdpRegsOfSret ab0_bound mdp_envs_rhs mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_wpBlock_elimBupd_of_pures_load mdp_reclaim_ptsTo_post sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  split_vec24_4_16_4 MdpFutDropSite mdp_fut_drop_v5
)

/-! ## 1. `save_identity` (`b563 → b4 → b39..b43 → b44`) -/

private def HeldCtx (P : SepProp) : SepProp := P

local instance instMdpElimBupdBlk39 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 39 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 720#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk44 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 44 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 664#64, []), (.bin .add .w64, [5, 0])] .w32 0 _ (by rfl) (by rfl)

set_option maxHeartbeats 600000 in
/-- Steps `b563 → b4 → b39..b43 → b44` (`+0x3508 → +0x02fc`): materializes `RustVecU8Own` at
`a.futPtr + 0x280`, executes `save_identity` + synchronous `poll` + future drop, and reclaims the
temporary `0x2c0` (36B) and `0x3f0` (48B) scratch slots entering `b44`. -/
theorem mdp_save_id_b563 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {tree : FsTree} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {pt vecBs24 : List (BitVec 8)}
    (_ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hrn_len : rName.length ≤ 8180) (hch_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead tree identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity tree.entries chIdPeers rName = some peerOpt)
    (hpa : mallocPhysCost 32 + sops.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.pollSlots ≤ sa)
    (hvec24 : vecBs24.length = 24) :
    (ctx ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     ptsToUninit (a.futPtr + 0x280#64) 24 ∗
     ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
     ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
     ptsToU128 (ab 0 + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
     ptsToU32 (ab 0 + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
     ptsToUninit (ab 0 + 0x2c0#64) 36 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
     (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
       RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
     DirOwn m.Block (a.identityStorePtr + 40#64)
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗
     (∀ₛ (pa2 sa2 : Nat),
       (⌜pa - mallocPhysCost 32 - sops.pollPhys ≤ pa2 ∧
         sa - mallocSlotsCost 32 - sops.pollSlots ≤ sa2⌝ ∗
        ctx ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
        ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU128 (ab 0 + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (ab 0 + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (ab 0 + 0x2c0#64) 36 ∗
        ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 44
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
          .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
          .int .w64 a.cxPtr])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 563
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 a.cxPtr,
       .int .w64 ((word32OfBytesLE vecBs24 0).zeroExtend 64)] := by
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by decide)
  have hheld_save_vt :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ (vt_slot_save_id E.hctx))
  change HeldCtx ctx ⊢ HeldCtx ctx ∗ _ at hheld_save_vt
  have hheld_poll_vt : HeldCtx ctx ⊢
      HeldCtx ctx ∗ ptsToU64 (pl.atomAddr saveIdentityFutVtAtom.id + 24#64) .discarded
        (pl.atomAddr saveIdentityPollAtom.id) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans E.hs.vt_save_identity
        (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
  have hu280_split : ptsToUninit (a.futPtr + 0x280#64) 24 =
      (ptsToUninit (a.futPtr + 0x280#64) 4 ∗
       ptsToUninit (a.futPtr + 0x284#64) 16 ∗
       ptsToUninit (a.futPtr + 0x294#64) 4) := by
    rw [← uninit_merge_off a.futPtr 0x280 4 20 0x284 24,
        ← uninit_merge_off a.futPtr 0x284 16 4 0x294 20]
  have hu2c8_split : ptsToUninit (a.futPtr + 0x2c8#64) 16 =
      (ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗ ptsToUninit (a.futPtr + 0x2d0#64) 8) :=
    (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16).symm
  have htrunc24 : ((word32OfBytesLE vecBs24 0).zeroExtend 64).truncate 32 = word32OfBytesLE vecBs24 0 := by
    bv_solve
  ipm enter as [hctx, hargs, hu280, hu2c8, h60, hb0, h260, h270, hu2c0, hu3f0, hpt_wand, hpm, hrem, hdir, hopen, hfs, hheap, hk]
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  ipm have [hheld, hvt_save] consuming [hheld] by hheld_save_vt
  ipm have [hu280_4, hu284_16, hu294_4] consuming [hu280] by Entails.of_eq hu280_split
  ipm have [hu2c8_8, hu2d0_8] consuming [hu2c8] by Entails.of_eq hu2c8_split
  -- Unfold MdpArgsBlock to expose a.futPtr + 0x98 and + 0xa0
  ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] consuming [hargs] by
    (by dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
      MdpArgsBlock pl (a.futPtr + 0x70#64) a ⊢ _)
  -- Step b563 up to callInd save_identity
  v5_ipm_do (prog_enter; prog_steps)
  -- Repack RustVecU8Own at a.futPtr + 0x280
  rw [htrunc24] at *
  have hv24_pack :
      (ptsToU32 (a.futPtr + 0x280#64) .full (word32OfBytesLE vecBs24 0) ∗
       ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
       ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0)) =
      ptsTo (a.futPtr + 0x280#64) .full vecBs24 := by
    have h := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  ipm have hvec_raw consuming [H11, H, H1] by Entails.of_eq hv24_pack
  ipm have hpt_own consuming [hvec_raw, hpt_wand] by sepImp_mp_swap _ _
  -- Indirect call: save_identity (cc=8, nA=3, nR=2)
  mdp_ind 8, 3, 2, (E.hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa),
    saveIdentitySpec, [hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, rfl, by omega, by omega⟩
    · ipm frame
  ipm intro pure futPtr; ipm intro pure vtPtr; ipm intro hsave_post
  ipm have [pure hvt_eq, hfut32, hheap1] from hyp hsave_post
  subst hvt_eq
  -- Finish b563 stores (0x2c8, 0x2d0) and branch to b4
  mdp_step_ops
  -- Repack MdpArgsBlock
  ipm have hargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by
    (by dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
      _ ⊢ MdpArgsBlock pl (a.futPtr + 0x70#64) a)
  -- Project poll fn ptr from HeldCtx before b4
  ipm have [hheld, hvt_poll] consuming [hheld] by hheld_poll_vt
  -- Unpack CliAddressOwn and PreKeySignalMessageOwn for saveIdentityPollSpec
  ipm have ⟨pure pad7R, pure hrem_p, hr_vec, hr_dev, hr_pad⟩ consuming [hrem] by
    (by dsimp only [CliAddressOwn]; exact Entails.rfl :
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ⊢ _)
  rcases hrem_p with ⟨hrem32, hl7R⟩
  ipm have haddr_ref consuming [hr_vec, hr_dev] by
    (by unfold CliAddressRef; exact pure_sepConj_intro_left hrem32 Entails.rfl :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗ ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev)
  ipm have ⟨pure pad7Pm, pure hpm_p, hpm_msg, hpm_pk, hpm_ser, hpm_kp, hpm_bk, hpm_ik, hpm_reg, hpm_spk, hpm_ver, hpm_pad⟩ consuming [hpm] by
    (by dsimp only [PreKeySignalMessageOwn]; exact Entails.rfl :
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ⊢ _)
  rcases hpm_p with ⟨hct248, hpad7Pm⟩
  -- Step b4 up to callInd poll_save_identity
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind_sret 1, 2,
    (E.hs.poll_save_identity_ok (ab 0 + 0x3f0#64) futPtr a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) dqR dqCt dqFs tree chIdPeers rName rDev pm.identityKey
      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
    saveIdentityPollSpec, [hu3f0, hfut32, hdir, haddr_ref, hpm_ik, hopen, hfs, hheap1] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, h3f0_al, h3f0_48, hid_80, hrn_len, hch_cap, hv_peers, by omega, by omega⟩
    · ipm frame
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]
  ipm intro hpoll_post
  ipm have ⟨pure pa2, pure sa2, pure hp2_p, hpoll_res, hfut32_1, haddr_ref1, hpm_ik1, hopen1, hfs1, hheap2⟩ from hyp hpoll_post
  rcases hp2_p with ⟨hpa2, hsa2⟩
  ipm have [hpoll_bool, hdir1] consuming [hpoll_res] by
    (Entails.rfl : (PollReadyBoolResultOwn m.Block (ab 0 + 0x3f0#64) (some _) ∗ _) ⊢ _)
  ipm have ⟨pure tail39, pure hbool_p, h3f0_w0, h3f8_b, h3f9_t39⟩ consuming [hpoll_bool] by
    (by dsimp only [PollReadyBoolResultOwn]; exact Entails.rfl :
      PollReadyBoolResultOwn m.Block (ab 0 + 0x3f0#64) (some _) ⊢ _)
  rcases hbool_p with ⟨_, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40 : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40 : bs40.length = 40 := by simp [bs40, hl39]
  have hjoin40 :
      (ptsToU8 ((ab 0 + 0x3f0#64) + 8#64) .full (if replaced then 1#8 else 0#8) ∗
       ptsTo ((ab 0 + 0x3f0#64) + 9#64) .full tail39) =
      ptsTo (ab 0 + 0x3f8#64) .full bs40 := by
    dsimp only [ptsToU8, bs40]
    have h := ptsTo_append (addr := ab 0 + 0x3f8#64) (dq := .full)
      (bs1 := [if replaced then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append,
        show BitVec.ofNat 64 ([if replaced then 1#8 else 0#8] : List (BitVec 8)).length = 1#64 from rfl] at h
    rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_solve,
        show (ab 0 + 0x3f0#64) + 9#64 = (ab 0 + 0x3f8#64) + 1#64 by bv_solve]
    exact h.symm
  ipm have h3f8_40 consuming [h3f8_b, h3f9_t39] by Entails.of_eq hjoin40
  -- Finish b4: loads w0 = resultOkNeg2Word (-2#64) -> jumps to b39!
  have hneg2_eq : ptsToU64 (ab 0 + 0x3f0#64) .full resultOkNeg2Word ⊢ ptsToU64 (ab 0 + 0x3f0#64) .full (-2#64) :=
    Entails.rfl
  ipm have h3f0_w0' consuming [h3f0_w0] by hneg2_eq
  mdp_step_ops
  simp only [show (!(-2#64 + 3#64 == 0#64)) = true by decide, ↓reduceIte]
  -- Now at b39 (ElimBupd): convert BoxedFuture32Ptr3Own to BoxedFutRawOwn and repack addr + pm
  ipm update hfut_raw consuming [hfut32_1] by
    boxedFut32Ptr3_to_raw m.Block futPtr a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8
  ipm have [pure _href_p, hr_vec1, hr_dev1] consuming [haddr_ref1] by
    (by unfold CliAddressRef; exact Entails.rfl :
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev ⊢ _)
  have hrem_pack :
      (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
       ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
       ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
    dsimp only [CliAddressOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7R)
    exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
  ipm have hrem1 consuming [hr_vec1, hr_dev1, hr_pad] by hrem_pack
  have hpm_pack :
      (SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
       OptPreKeyIdAt (a.ctPtr + 120#64) dqCt pm.preKeyId ∗
       RustBoxSliceOwn m.Block (a.ctPtr + 128#64) dqCt pm.serialized ∗
       OptKyberPayloadOwn m.Block (a.ctPtr + 144#64) dqCt pm.kyberPayload ∗
       PublicKeyAt (a.ctPtr + 168#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 200#64) dqCt pm.identityKey ∗
       ptsToU32 (a.ctPtr + 232#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 236#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 240#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 241#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    dsimp only [PreKeySignalMessageOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    exact pure_sepConj_intro_left ⟨hct248, hpad7Pm⟩ Entails.rfl
  ipm have hpm1 consuming [hpm_msg, hpm_pk, hpm_ser, hpm_kp, hpm_bk, hpm_ik1, hpm_reg, hpm_spk, hpm_ver, hpm_pad] by hpm_pack
  have hheld_out : HeldCtx ctx ⊢ ctx := Entails.rfl
  ipm have hctx consuming [hheld] by hheld_out
  -- Call 3b1.mdp_fut_drop_v5 .saveId (b39..b43)
  ipm goal apply by mdp_fut_drop_v5 .saveId E ab retPost tailPost a (pa := pa2) (sa := sa2)
    (futPtr := futPtr) (w23 := -2#64) (tail40 := bs40) hbs40
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [H1]; · ipm goal exact H1
  ipm goal split left [H]; · ipm goal exact H
  ipm goal split left [hfut_raw]; · ipm goal exact hfut_raw
  ipm goal split left [hu2c0]; · ipm goal exact hu2c0
  ipm goal split left [h3f0_w0']; · ipm goal exact h3f0_w0'
  ipm goal split left [h3f8_40]; · ipm goal exact h3f8_40
  ipm goal split left [hheap2]; · ipm goal exact hheap2
  ipm intro hdrop_post
  ipm have [hctx2, hu2c8_2, h2c0_36, hu3f0_2, hheap3] from hyp hdrop_post
  -- Step b43 -> b44 (since -2 + 2 == 0)
  v5_ipm_do (prog_enter; prog_steps)
  simp only [show (!(-2#64 + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  -- At b44 (ElimBupd): reclaim ab 0 + 0x2c0 (36B)
  have h2c0_len : (bs40.drop 4).length = 36 := by simp [hbs40]
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x2c0#64) h2c0_len
  ipm goal split left [h2c0_36]; · ipm goal exact h2c0_36
  ipm intro hu2c0_2
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ pa2
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
  ipm goal apply hyp hk2
  ipm goal split left []
  · ipm goal pure; exact ⟨by omega, by omega⟩
  · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a
