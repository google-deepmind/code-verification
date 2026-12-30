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
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Part 1: Full `SessionStructure::clone` (`Cli.HandshakeDecryptPrekey2`)

ProofLib V5 proofs of Stage 2 assembly (`b294 -> b295 -> b296 / b302`) and full slab-amortized
`mdp_clone_session_from_b243` (`b243 -> b296 / b302`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pers_elim bupd_intro bupd_mono bupd_frame_r bupd_sepConj)
open AtomSep.IPM (ptsTo_to_uninit)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  RustVecVecU8Own SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ClonedVecParts pack_clonedVecParts)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpArgs MdpHab ab0_bound
  mdpWpBlock mdp_wpBlock_elimBupd_of_pures_load instMdpElimUninitWpOpsLoad sepImp_mp_swap u_split_ab u_reclaim8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool
  MdpArgsBlock MdpPostCloneStackOwn ptsToU32_pair_eq regIdWord ptsToU32_regIds_eq
  uninit_merge Words96At ptsTo_eq_words96 ClonedOptPpkParts pack_clonedOptPpkParts
  ClonedOptPkpParts pack_clonedOptPkpParts)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdp_setup_b243_some u_reclaim4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (stage1Phys stage1Slots
  mdp_materialize_post mdp_clone_stage1)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d (stage2OptsPhys stage2OptsSlots
  stage2VecsPhys stage2VecsSlots mdp_clone_stage2_opts mdp_clone_stage2_vecs)

private def Stage2DstRaw (block : BitVec 64 → Nat → SepProp)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32)
    (scTail96 padPpkDst padPkpDst : List (BitVec 8)) (sd : ProtoSessionData) : SepProp :=
  ptsToU64 (spF + 0xaa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xaa8#64) .full o1 ∗ ptsToU64 (spF + 0xab0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xab8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xac0#64) .full o2 ∗ ptsToU64 (spF + 0xac8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xad0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xad8#64) .full o3 ∗ ptsToU64 (spF + 0xae0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xaf0#64) .full rcOut ∗ ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xb00#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xb08#64) .full oAlice ∗ ptsToU64 (spF + 0xb10#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xb18#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xb20#64) .full oPq ∗ ptsToU64 (spF + 0xb28#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96 ∗
  ptsToU64 (spF + 0xb98#64) .full ppkWCap ∗ ptsToU64 (spF + 0xba0#64) .full ppkWBuf ∗
  ptsToU64 (spF + 0xba8#64) .full ppkWCap ∗ ptsToU32 (spF + 0xbb0#64) .full ppkWOpt0 ∗
  ptsToU32 (spF + 0xbb4#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 0xbb8#64) .full ppkWTs ∗
  ptsToU32 (spF + 0xbc0#64) .full ppkWSpk ∗ ptsTo (spF + 0xbc4#64) .full padPpkDst ∗
  ptsToU64 (spF + 0xbc8#64) .full pkpWCap ∗ ptsToU64 (spF + 0xbd0#64) .full pkpWBuf ∗
  ptsToU64 (spF + 0xbd8#64) .full pkpWCap ∗ ptsToU32 (spF + 0xbe0#64) .full pkpWId ∗
  ptsTo (spF + 0xbe4#64) .full padPkpDst ∗ ptsToU32 (spF + 0xbe8#64) .full sd.sessionVersion ∗
  ptsToU32 (spF + 0xbec#64) .full sd.previousCounter ∗ ptsToU64 (spF + 0xbf0#64) .full (regIdWord sd) ∗
  ClonedVecParts block o1 sd.localIdentityPublic ∗ ClonedVecParts block o2 sd.remoteIdentityPublic ∗
  ClonedVecParts block o3 sd.rootKey ∗ ClonedVecParts block oAlice sd.aliceBaseKey ∗
  ClonedVecParts block oPq sd.pqRatchetState ∗
  ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
    OptProtoChainOwn block (spF + 0xb30#64) .full sd.senderChain) ∗
  ((ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
    ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
    VecProtoChainOwn block (spF + 0xae8#64) .full sd.receiverChains) ∗
  ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
  ClonedOptPkpParts block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ClonedVecParts ClonedOptPpkParts ClonedOptPkpParts

private theorem pack_stage2_ss {block : BitVec 64 → Nat → SepProp}
    {spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32}
    {scTail96 padPpkDst padPkpDst : List (BitVec 8)} {sd : ProtoSessionData}
    (haa0_bnd : (spF + 0xaa0#64).toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4) :
    Stage2DstRaw block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf
      ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId scTail96 padPpkDst padPkpDst sd ⊢
    SessionStructureOwn block (spF + 0xaa0#64) .full sd := by
  dsimp only [Stage2DstRaw, SessionStructureOwn]; rw [pure_eq_emp haa0_bnd, emp_sepConj]
  rw [← ptsToU32_regIds_eq (spF + 0xbf0#64) sd]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xaa0#64) (outBuf := o1) (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xab8#64) (outBuf := o2) (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xad0#64) (outBuf := o3) (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xb00#64) (outBuf := oAlice) (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xb18#64) (outBuf := oPq) (bs := sd.pqRatchetState) (by bv_omega)
  have hppk := pack_clonedOptPpkParts (block := block) (p := spF + 0xb98#64) (wCap := ppkWCap) (wBuf := ppkWBuf) (wTs := ppkWTs)
    (wOpt0 := ppkWOpt0) (wOpt1 := ppkWOpt1) (wSpk := ppkWSpk) (opt := sd.pendingPreKey) (by bv_omega) hpPpkDst
  have hpkp := pack_clonedOptPkpParts (block := block) (p := spF + 0xbc8#64) (wCap := pkpWCap) (wBuf := pkpWBuf)
    (wId := pkpWId) (opt := sd.pendingKyberPreKey) (by bv_omega) hpPkpDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hppk hpkp
  sep_rw [hv1, hv2, hv3, hv4, hv5,
    sepImp_mp_swap (ptsToU64 (spF + 2864#64) .full scW0 ∗ Words96At (spF + 2872#64) scTail96)
      (OptProtoChainOwn block (spF + 2864#64) .full sd.senderChain),
    sepImp_mp_swap (ptsToU64 (spF + 2792#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (spF + 2800#64) .full rcOut ∗ ptsToU64 (spF + 2808#64) .full (BitVec.ofNat 64 sd.receiverChains.length))
      (VecProtoChainOwn block (spF + 2792#64) .full sd.receiverChains),
    hppk, hpkp]
  sep_perm

private theorem reclaim_stage2_scratch (spF pkpWBuf ppkWTs ppkWBuf lenRcs scW0 o3 lenRk o1 lenLoc o2 lenRem : BitVec 64)
    (pkpWId ppkWSpk ppkWOpt0 ppkWOpt1 prevCnt sessVer : BitVec 32) (scTail96 : List (BitVec 8))
    (hsc96 : scTail96.length = 96) :
    (ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppkWTs ∗
     ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗ ptsToU32 (spF + 0x18#64) .full pkpWId ∗
     ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗ ptsToU32 (spF + 0x20#64) .full ppkWOpt0 ∗
     ptsToU32 (spF + 0x24#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 0x28#64) .full lenRcs ∗
     ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
     ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU32 (spF + 0x44#64) .full prevCnt ∗
     ptsToU64 (spF + 0x48#64) .full lenRk ∗ ptsToU64 (spF + 0x50#64) .full o1 ∗
     ptsToU64 (spF + 0x70#64) .full lenLoc ∗ ptsToU64 (spF + 0x90#64) .full o2 ∗
     ptsToU64 (spF + 0xc8#64) .full lenRem ∗ ptsToU32 (spF + 0xd0#64) .full sessVer ∗
     Words96At (spF + 0x940#64) scTail96) ⊢
    |==> (ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x90#64) 8 ∗
     ptsToUninit (spF + 0xc8#64) 12 ∗ ptsToUninit (spF + 0x940#64) 96) := by
  have h96 : Words96At (spF + 0x940#64) scTail96 ⊢ |==> ptsToUninit (spF + 0x940#64) 96 := by
    rw [← ptsTo_eq_words96 (spF + 0x940#64) hsc96]
    have h := ptsTo_to_uninit (spF + 0x940#64) scTail96
    rw [hsc96] at h; exact h
  ipm enter as [h00, h08, h10, h18, h1c, h20a, h20b, h28, h30, h38, h40, h44, h48, h50, h70, h90, hc8, hd0, h940]
  ipm update u00 consuming [h00] by u_reclaim8 spF pkpWBuf
  ipm update u08 consuming [h08] by u_reclaim8 (spF + 0x08#64) ppkWTs
  ipm update u10 consuming [h10] by u_reclaim8 (spF + 0x10#64) ppkWBuf
  ipm update u18 consuming [h18] by u_reclaim4 (spF + 0x18#64) pkpWId
  ipm update u1c consuming [h1c] by u_reclaim4 (spF + 0x1c#64) ppkWSpk
  ipm update u20a consuming [h20a] by u_reclaim4 (spF + 0x20#64) ppkWOpt0
  ipm update u20b consuming [h20b] by u_reclaim4 (spF + 0x24#64) ppkWOpt1
  ipm update u28 consuming [h28] by u_reclaim8 (spF + 0x28#64) lenRcs
  ipm update u30 consuming [h30] by u_reclaim8 (spF + 0x30#64) scW0
  ipm update u38 consuming [h38] by u_reclaim8 (spF + 0x38#64) o3
  ipm update u44 consuming [h44] by u_reclaim4 (spF + 0x44#64) prevCnt
  ipm update u48 consuming [h48] by u_reclaim8 (spF + 0x48#64) lenRk
  ipm update u50 consuming [h50] by u_reclaim8 (spF + 0x50#64) o1
  ipm update u70 consuming [h70] by u_reclaim8 (spF + 0x70#64) lenLoc
  ipm update u90 consuming [h90] by u_reclaim8 (spF + 0x90#64) o2
  ipm update uc8 consuming [hc8] by u_reclaim8 (spF + 0xc8#64) lenRem
  ipm update ud0 consuming [hd0] by u_reclaim4 (spF + 0xd0#64) sessVer
  ipm update u940 consuming [h940] by h96
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  sep_rw [uninit_merge spF 8 8 16, uninit_merge spF 16 8 24, uninit_merge spF 24 4 28,
    uninit_merge spF 28 4 32, uninit_merge spF 32 4 36, uninit_merge spF 36 4 40,
    uninit_merge spF 40 8 48, uninit_merge spF 48 8 56, uninit_merge spF 56 8 64,
    uninit_merge spF 64 4 68, uninit_merge spF 68 4 72, uninit_merge spF 72 8 80,
    uninit_merge spF 80 8 0x58, uninit_merge (spF + 0xc8#64) 8 4 12]
  sep_perm

private theorem split_uninit_344 (spF : BitVec 64) :
    ptsToUninit (spF + 0xaa0#64) 344 ⊢
    ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 8 ∗ ptsToUninit (spF + 0xab0#64) 8 ∗
    ptsToUninit (spF + 0xab8#64) 8 ∗ ptsToUninit (spF + 0xac0#64) 8 ∗ ptsToUninit (spF + 0xac8#64) 8 ∗
    ptsToUninit (spF + 0xad0#64) 8 ∗ ptsToUninit (spF + 0xad8#64) 8 ∗ ptsToUninit (spF + 0xae0#64) 8 ∗
    ptsToUninit (spF + 0xae8#64) 8 ∗ ptsToUninit (spF + 0xaf0#64) 8 ∗ ptsToUninit (spF + 0xaf8#64) 8 ∗
    ptsToUninit (spF + 0xb00#64) 8 ∗ ptsToUninit (spF + 0xb08#64) 8 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗
    ptsToUninit (spF + 0xb18#64) 8 ∗ ptsToUninit (spF + 0xb20#64) 8 ∗ ptsToUninit (spF + 0xb28#64) 8 ∗
    ptsToUninit (spF + 0xb30#64) 8 ∗
    ptsToUninit (spF + 0xb38#64) 16 ∗ ptsToUninit (spF + 0xb48#64) 16 ∗ ptsToUninit (spF + 0xb58#64) 16 ∗
    ptsToUninit (spF + 0xb68#64) 16 ∗ ptsToUninit (spF + 0xb78#64) 16 ∗ ptsToUninit (spF + 0xb88#64) 16 ∗
    ptsToUninit (spF + 0xb98#64) 8 ∗ ptsToUninit (spF + 0xba0#64) 8 ∗ ptsToUninit (spF + 0xba8#64) 8 ∗
    ptsToUninit (spF + 0xbb0#64) 4 ∗ ptsToUninit (spF + 0xbb4#64) 4 ∗ ptsToUninit (spF + 0xbb8#64) 8 ∗
    ptsToUninit (spF + 0xbc0#64) 4 ∗ ptsToUninit (spF + 0xbc4#64) 4 ∗
    ptsToUninit (spF + 0xbc8#64) 8 ∗ ptsToUninit (spF + 0xbd0#64) 8 ∗ ptsToUninit (spF + 0xbd8#64) 8 ∗
    ptsToUninit (spF + 0xbe0#64) 4 ∗ ptsToUninit (spF + 0xbe4#64) 4 ∗
    ptsToUninit (spF + 0xbe8#64) 4 ∗ ptsToUninit (spF + 0xbec#64) 4 ∗ ptsToUninit (spF + 0xbf0#64) 8 := by
  sep_rw [← uninit_merge (spF + 0xaa0#64) 152 192 344, ← uninit_merge (spF + 0xb38#64) 96 96 192,
    ← uninit_merge (spF + 0xaa0#64) 8 144 152, ← uninit_merge (spF + 0xaa8#64) 8 136 144,
    ← uninit_merge (spF + 0xab0#64) 8 128 136, ← uninit_merge (spF + 0xab8#64) 8 120 128,
    ← uninit_merge (spF + 0xac0#64) 8 112 120, ← uninit_merge (spF + 0xac8#64) 8 104 112,
    ← uninit_merge (spF + 0xad0#64) 8 96 104, ← uninit_merge (spF + 0xad8#64) 8 88 96,
    ← uninit_merge (spF + 0xae0#64) 8 80 88, ← uninit_merge (spF + 0xae8#64) 8 72 80,
    ← uninit_merge (spF + 0xaf0#64) 8 64 72, ← uninit_merge (spF + 0xaf8#64) 8 56 64,
    ← uninit_merge (spF + 0xb00#64) 8 48 56, ← uninit_merge (spF + 0xb08#64) 8 40 48,
    ← uninit_merge (spF + 0xb10#64) 8 32 40, ← uninit_merge (spF + 0xb18#64) 8 24 32,
    ← uninit_merge (spF + 0xb20#64) 8 16 24, ← uninit_merge (spF + 0xb28#64) 8 8 16,
    ← uninit_merge (spF + 0xb38#64) 16 80 96, ← uninit_merge (spF + 0xb48#64) 16 64 80,
    ← uninit_merge (spF + 0xb58#64) 16 48 64, ← uninit_merge (spF + 0xb68#64) 16 32 48,
    ← uninit_merge (spF + 0xb78#64) 16 16 32,
    ← uninit_merge (spF + 0xb98#64) 8 88 96, ← uninit_merge (spF + 0xba0#64) 8 80 88,
    ← uninit_merge (spF + 0xba8#64) 8 72 80, ← uninit_merge (spF + 0xbb0#64) 4 68 72,
    ← uninit_merge (spF + 0xbb4#64) 4 64 68, ← uninit_merge (spF + 0xbb8#64) 8 56 64,
    ← uninit_merge (spF + 0xbc0#64) 4 52 56, ← uninit_merge (spF + 0xbc4#64) 4 48 52,
    ← uninit_merge (spF + 0xbc8#64) 8 40 48, ← uninit_merge (spF + 0xbd0#64) 8 32 40,
    ← uninit_merge (spF + 0xbd8#64) 8 24 32, ← uninit_merge (spF + 0xbe0#64) 4 20 24,
    ← uninit_merge (spF + 0xbe4#64) 4 16 20, ← uninit_merge (spF + 0xbe8#64) 4 12 16,
    ← uninit_merge (spF + 0xbec#64) 4 8 12]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

set_option maxHeartbeats 800000 in
theorem mdp_clone_stage2_assemble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId msgVer32 : BitVec 32)
    (v8 : BitVec 128) (scTail96 : List (BitVec 8)) (sd : ProtoSessionData)
    (hsc96 : scTail96.length = 96) (hd8 : v8.truncate 64 = regIdWord sd) :
    (ptsToU64 (ab 0) .full pkpWBuf ∗ ptsToU64 (ab 0 + 0x08#64) .full ppkWTs ∗
     ptsToU64 (ab 0 + 0x10#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 0x18#64) .full pkpWId ∗
     ptsToU32 (ab 0 + 0x1c#64) .full ppkWSpk ∗
     ptsTo (ab 0 + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
     ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
     ptsToU64 (ab 0 + 0x30#64) .full scW0 ∗ ptsToU64 (ab 0 + 0x38#64) .full o3 ∗
     ptsToUninit (ab 0 + 0x40#64) 4 ∗ ptsToU32 (ab 0 + 0x44#64) .full sd.previousCounter ∗
     ptsToU64 (ab 0 + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
     ptsToU64 (ab 0 + 0x50#64) .full o1 ∗
     ptsToU64 (ab 0 + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
     ptsToU64 (ab 0 + 0x90#64) .full o2 ∗ ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
     ptsToU64 (ab 0 + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
     ptsToU32 (ab 0 + 0xd0#64) .full sd.sessionVersion ∗
     Words96At (ab 0 + 0x940#64) scTail96 ∗ ptsToUninit (ab 0 + 0xaa0#64) 344 ∗
     ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
     ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
     ClonedVecParts m.Block oPq sd.pqRatchetState ∗
     ((ptsToU64 (ab 0 + 0xb30#64) .full scW0 ∗ Words96At (ab 0 + 0xb38#64) scTail96) -∗
       OptProtoChainOwn m.Block (ab 0 + 0xb30#64) .full sd.senderChain) ∗
     ((ptsToU64 (ab 0 + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
       ptsToU64 (ab 0 + 0xaf0#64) .full rcOut ∗
       ptsToU64 (ab 0 + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
       VecProtoChainOwn m.Block (ab 0 + 0xae8#64) .full sd.receiverChains) ∗
     ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
     ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ∗
     (let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      (ptsToUninit (ab 0) 0x58 ∗ ptsToUninit (ab 0 + 0x70#64) 8 ∗ ptsToUninit (ab 0 + 0x90#64) 8 ∗
       ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗ ptsToUninit (ab 0 + 0xc8#64) 12 ∗
       ptsToUninit (ab 0 + 0x940#64) 96 ∗ SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd) -∗
      if sessVer == msgVer32 then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 296
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
           .int .w64 (ab 0 + 3216#64), .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length),
           .int .w64 oPq, .int .w64 pkpWCap, .int .w64 oAlice]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 302
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 pkpWCap, .int .w64 (msgVer32.zeroExtend 64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 294
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length),
       .int .w64 (ab 0 + 0x220#64), .int .w64 ppkWCap, .int .w64 (ab 0 + 3216#64),
       .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .int .w64 oPq, .int .w64 pkpWCap,
       .int .w64 oAlice, .int .w64 rcOut, .v128 v8] := by
  have haa0_bnd : (ab 0 + 0xaa0#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab (off := 0xaa0) (len := 344) (by omega)
  ipm enter as [h00, h08, h10, h18, h1c, h20, h28, h30, h38, h40, h44, h48, h50,
    h70, h90, hb8, hc8, hd0, h940, huaa0, hcl1, hcl2, hcl3, hclA, hclPq,
    hscW, hrcW, hppkCl, hpkpCl, hk]
  have hp20 := (ptsToU32_pair_eq (ab 0 + 0x20#64) ppkWOpt0 ppkWOpt1).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp20
  ipm have [h20a, h20b] consuming [h20] by Entails.of_eq hp20
  ipm have [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18,
    uq0, uq1, uq2, uq3, uq4, uq5, u25, u26, u27, u28, u29, u30, u31, upPpk,
    u33, u34, u35, u36, upPkp, u38, u39, u40] consuming [huaa0] by split_uninit_344 (ab 0)
  ipm have [hw0, hw1, hw2, hw3, hw4, hw5] consuming [h940] by
    (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
      Words96At (ab 0 + 0x940#64) scTail96 ⊢
      ptsToU128 (ab 0 + 2368#64) .full (word128OfBytesLE scTail96 0) ∗
      ptsToU128 (ab 0 + 2384#64) .full (word128OfBytesLE (scTail96.drop 16) 0) ∗
      ptsToU128 (ab 0 + 2400#64) .full (word128OfBytesLE (scTail96.drop 32) 0) ∗
      ptsToU128 (ab 0 + 2416#64) .full (word128OfBytesLE (scTail96.drop 48) 0) ∗
      ptsToU128 (ab 0 + 2432#64) .full (word128OfBytesLE (scTail96.drop 64) 0) ∗
      ptsToU128 (ab 0 + 2448#64) .full (word128OfBytesLE (scTail96.drop 80) 0))
  -- Step first 6 ops of b294 (3 pures + 1 store + 2 pures) so goal starts directly with .load .w128 (instMdpElimUninitWpOpsLoad!)
  v5_ipm_do (prog_enter; prog_pure; prog_pure; prog_pure; prog_store; prog_pure; prog_pure)
  ipm goal apply by mdp_materialize_post (ab 0 + 0xbc4#64) 4
  ipm goal split left [upPpk]; · ipm goal exact upPpk
  ipm intro pure padPpkDst; ipm intro pure hpPpkDst; ipm intro hpadPpk
  ipm goal apply by mdp_materialize_post (ab 0 + 0xbe4#64) 4
  ipm goal split left [upPkp]; · ipm goal exact upPkp
  ipm intro pure padPkpDst; ipm intro pure hpPkpDst; ipm intro hpadPkp
  v5_ipm_do prog_steps
  let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  have hrecl := reclaim_stage2_scratch (ab 0) pkpWBuf ppkWTs ppkWBuf
    (BitVec.ofNat 64 sd.receiverChains.length) scW0 o3 (BitVec.ofNat 64 sd.rootKey.length) o1
    (BitVec.ofNat 64 sd.localIdentityPublic.length) o2 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    pkpWId ppkWSpk ppkWOpt0 ppkWOpt1 sd.previousCounter sd.sessionVersion scTail96 hsc96
  have hpack := pack_stage2_ss (block := m.Block) (spF := ab 0) (o1 := o1) (o2 := o2) (o3 := o3)
    (oAlice := oAlice) (oPq := oPq) (scW0 := scW0) (rcOut := rcOut) (ppkWCap := ppkWCap)
    (ppkWBuf := ppkWBuf) (ppkWTs := ppkWTs) (pkpWCap := pkpWCap) (pkpWBuf := pkpWBuf)
    (ppkWOpt0 := ppkWOpt0) (ppkWOpt1 := ppkWOpt1) (ppkWSpk := ppkWSpk) (pkpWId := pkpWId)
    (scTail96 := scTail96) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
    haa0_bnd hpPpkDst hpPkpDst
  have hBupd296 : ∀ args, AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 296 args) := fun _ =>
    mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 944, [])] .w64 0 _ (by rfl) (by rfl)
  have hBupd302 : ∀ args, AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 302 args) := fun _ =>
    ⟨wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  have hsubEq : ∀ x y : BitVec 32, (x - y == 0#32) = (x == y) := fun _ _ => by bv_solve
  let postIn :=
    ptsToUninit (ab 0) 0x58 ∗ ptsToUninit (ab 0 + 0x70#64) 8 ∗ ptsToUninit (ab 0 + 0x90#64) 8 ∗
    ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗ ptsToUninit (ab 0 + 0xc8#64) 12 ∗
    ptsToUninit (ab 0 + 0x940#64) 96 ∗ SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd
  let postScr := ptsToUninit (ab 0) 0x58 ∗ ptsToUninit (ab 0 + 0x70#64) 8 ∗ ptsToUninit (ab 0 + 0x90#64) 8 ∗
    ptsToUninit (ab 0 + 0xc8#64) 12 ∗ ptsToUninit (ab 0 + 0x940#64) 96
  let postMid := ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗ SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd
  by_cases hveq : (sessVer == msgVer32) = true
  · ipm exit
    dsimp only [sessVer] at hveq ⊢
    simp only [hsubEq, hveq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mdpWpBlock]
    refine Entails.trans ?_ (hBupd296 _).elim_bupd
    refine Entails.trans ?_ (bupd_mono (sepImp_mp_swap postIn _))
    refine Entails.trans ?_ (bupd_frame_r postIn _)
    refine Entails.trans ?_ (sepConj_mono_left _ (Entails.trans (bupd_sepConj postScr postMid) (bupd_mono (by dsimp only [postIn, postScr, postMid]; sep_perm))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono hrecl (bupd_intro postMid)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hpack)))
    dsimp only [Stage2DstRaw, Words96At, Val.encodeLE, Val.asInt, Val.as128,
      ptsToU32, ptsToU64, ptsToU128]
    simp only [hd8, ↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel
  · have hvne : (sessVer == msgVer32) = false := Bool.eq_false_iff.mpr hveq
    ipm exit
    dsimp only [sessVer] at hvne ⊢
    simp only [hsubEq, hvne, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mdpWpBlock]
    refine Entails.trans ?_ (hBupd302 _).elim_bupd
    refine Entails.trans ?_ (bupd_mono (sepImp_mp_swap postIn _))
    refine Entails.trans ?_ (bupd_frame_r postIn _)
    refine Entails.trans ?_ (sepConj_mono_left _ (Entails.trans (bupd_sepConj postScr postMid) (bupd_mono (by dsimp only [postIn, postScr, postMid]; sep_perm))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono hrecl (bupd_intro postMid)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hpack)))
    dsimp only [Stage2DstRaw, Words96At, Val.encodeLE, Val.asInt, Val.as128,
      ptsToU32, ptsToU64, ptsToU128]
    simp only [hd8, ↓reduceDIte, BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel

set_option maxHeartbeats 600000 in
theorem mdp_clone_session_from_b243 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {pko20 : List (BitVec 8)}
    {v21 v22 : BitVec 64}
    (hpko : pko20.length = 20) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa) :
    (MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
     ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0) 0xb0 ∗ ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
     ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗ m.Heap pa sa ∗
     (let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      let msgVer32 := pm.message.messageVersion.zeroExtend 32
      (MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
       ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       MdpPostCloneStackOwn m (ab 0) a pm sd ∗
       m.Heap (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
         (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd)) -∗
      if sessVer == msgVer32 then
        ∀ₛ (v24' v21' v22' v23' : BitVec 64),
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 296
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
             .int .w64 (ab 0 + 3216#64), .int .w64 v24', .int .w64 v21', .int .w64 v22', .int .w64 v23']
      else
        ∀ₛ (v22' : BitVec 64),
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 302
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 3216#64),
             .int .w64 v22', .int .w64 (msgVer32.zeroExtend 64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
      [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22,
       .int .w64 a.pollSretPtr] := by
  rcases hpool with ⟨PoolHeap, hpImpl⟩
  let pa0 := pa - SMALL_POOL_ENTRY_PHYS; let sa0 := sa - SMALL_POOL_ENTRY_SLOTS
  have hp_tot : stage1Phys sd + stage2OptsPhys sd + stage2VecsPhys sd = amortizedSessionClonePhysCost sd := by
    dsimp only [stage1Phys, stage2OptsPhys, stage2VecsPhys, amortizedSessionClonePhysCost]; omega
  have hs_tot : stage1Slots sd + stage2OptsSlots sd + stage2VecsSlots sd = amortizedSessionCloneSlotsCost sd := by
    dsimp only [stage1Slots, stage2OptsSlots, stage2VecsSlots, amortizedSessionCloneSlotsCost]; omega
  have henter : m.Heap pa sa ⊢ PoolHeap pa0 sa0 := by
    rw [show pa = pa0 + SMALL_POOL_ENTRY_PHYS by omega, show sa = sa0 + SMALL_POOL_ENTRY_SLOTS by omega]
    exact hpImpl.enter pa0 sa0
  ipm enter as [hargs, hrec, hpko_s, hpko_d, hpm, hu00_b0, hb0, hub8_bc8, hheap, hk]
  -- Split initial stack uninit into setup + stage1/2/assemble scratch + MdpPostCloneStackOwn holes
  ipm have [hu00_58, hu58_58] consuming [hu00_b0] by
    Entails.of_eq (uninit_merge (ab 0) 0x58 0x58 0xb0).symm
  ipm have [hu58_18, hu70_40] consuming [hu58_58] by u_split_ab (ab 0) 0x58 24 0x40 0x70
  ipm have [hu70_18, hu88_28] consuming [hu70_40] by u_split_ab (ab 0) 0x70 0x18 0x28 0x88
  ipm have [hu88_08, hu90_20] consuming [hu88_28] by u_split_ab (ab 0) 0x88 8 0x20 0x90
  ipm have [hu90_18, hua8_08] consuming [hu90_20] by u_split_ab (ab 0) 0x90 0x18 8 0xa8
  ipm have [hub8_04, hubc_bc4] consuming [hub8_bc8] by u_split_ab (ab 0) 0xb8 4 0xbc4 0xbc
  ipm have [hubc_04, huc0_bc0] consuming [hubc_bc4] by u_split_ab (ab 0) 0xbc 4 0xbc0 0xc0
  ipm have [huc0_08, huc8_bb8] consuming [huc0_bc0] by u_split_ab (ab 0) 0xc0 8 0xbb8 0xc8
  ipm have [huc8_2e8, hu3b0_8d0] consuming [huc8_bb8] by u_split_ab (ab 0) 0xc8 0x2e8 0x8d0 0x3b0
  ipm have [hu3b0_08, hu3b8_8c8] consuming [hu3b0_8d0] by u_split_ab (ab 0) 0x3b0 8 0x8c8 0x3b8
  ipm have [hu3b8_04, hu3bc_8c4] consuming [hu3b8_8c8] by u_split_ab (ab 0) 0x3b8 4 0x8c4 0x3bc
  ipm have [hu3bc_01, hu3bd_8c3] consuming [hu3bc_8c4] by u_split_ab (ab 0) 0x3bc 1 0x8c3 0x3bd
  ipm have [hu3bd_03, hu3c0_8c0] consuming [hu3bd_8c3] by u_split_ab (ab 0) 0x3bd 3 0x8c0 0x3c0
  ipm have [hu3c0_30, hu3f0_890] consuming [hu3c0_8c0] by u_split_ab (ab 0) 0x3c0 48 0x890 0x3f0
  -- Step 1: b243 -> b244
  ipm goal apply by mdp_setup_b243_some ab retPost tailPost a (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (prev := prev) (sd := sd) (v21 := v21) (v22 := v22) hpko
  ipm goal split left [hargs]; · ipm goal exact hargs
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hpko_s]; · ipm goal exact hpko_s
  ipm goal split left [hpko_d]; · ipm goal exact hpko_d
  ipm goal split left [hpm]; · ipm goal exact hpm
  ipm goal split left [hu58_18]; · ipm goal exact hu58_18
  ipm goal split left [hu88_08]; · ipm goal exact hu88_08
  ipm goal split left [hua8_08]; · ipm goal exact hua8_08
  ipm goal split left [hub8_04]; · ipm goal exact hub8_04
  ipm goal split left [huc0_08]; · ipm goal exact huc0_08
  ipm goal split left [hu3b0_08]; · ipm goal exact hu3b0_08
  ipm goal split left [hu3bc_01]; · ipm goal exact hu3bc_01
  ipm goal split left [hu3c0_30]; · ipm goal exact hu3c0_30
  ipm intro h244_in
  ipm have [hargs, hrec, hpko_s, hpko_d, hpm, h58, h60, h68, h88, ha8, hb8, hc0, h3b0, h3bc, h3c0, h3c8, h3d0, h3d8, h3e0, h3e8] from hyp h244_in
  -- Enter small pool + unpack SessionRecordRawOwn
  ipm have hpoolH consuming [hheap] by henter
  ipm have hunp consuming [hrec] by
    (show SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ⊢
        ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 ∧ (a.futPtr + 0xf8#64).toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
      refine pure_sepConj_elim_left fun h1 => ?_
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(a.futPtr + 0xf8#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun h2 => ?_)
      rw [pure_eq_emp ⟨h1, h2⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  ipm have [pure hrec_p, hprev, hloc, hrem, hrk, hrcs, hal, hpq, hsc, hppk, hpkp, hsv, hpc, hrr, hlr] from hyp hunp
  rcases hrec_p with ⟨hrec368, hf8_344⟩
  -- Split remaining scratch uninit for Stage 1 / Stage 2 / Assemble
  ipm have [hu00_08, hu08_50] consuming [hu00_58] by
    Entails.of_eq (uninit_merge (ab 0) 8 0x50 0x58).symm
  ipm have [hu08_08, hu10_48] consuming [hu08_50] by u_split_ab (ab 0) 8 8 0x48 0x10
  ipm have [hu10_08, hu18_40] consuming [hu10_48] by u_split_ab (ab 0) 0x10 8 0x40 0x18
  ipm have [hu18_04, hu1c_3c] consuming [hu18_40] by u_split_ab (ab 0) 0x18 4 0x3c 0x1c
  ipm have [hu1c_04, hu20_38] consuming [hu1c_3c] by u_split_ab (ab 0) 0x1c 4 0x38 0x20
  ipm have [hu20_08, hu28_30] consuming [hu20_38] by u_split_ab (ab 0) 0x20 8 0x30 0x28
  ipm have [hu28_08, hu30_28] consuming [hu28_30] by u_split_ab (ab 0) 0x28 8 0x28 0x30
  ipm have [hu30_08, hu38_20] consuming [hu30_28] by u_split_ab (ab 0) 0x30 8 0x20 0x38
  ipm have [hu38_08, hu40_18] consuming [hu38_20] by u_split_ab (ab 0) 0x38 8 0x18 0x40
  ipm have [hu40_04, hu44_14] consuming [hu40_18] by u_split_ab (ab 0) 0x40 4 0x14 0x44
  ipm have [hu44_04, hu48_10] consuming [hu44_14] by u_split_ab (ab 0) 0x44 4 0x10 0x48
  ipm have [hu70_08, hu78_10] consuming [hu70_18] by u_split_ab (ab 0) 0x70 8 0x10 0x78
  ipm have [hu90_08, hu98_10] consuming [hu90_18] by u_split_ab (ab 0) 0x90 8 0x10 0x98
  ipm have [huc8_08, hud0_2e0] consuming [huc8_2e8] by u_split_ab (ab 0) 0xc8 8 0x2e0 0xd0
  ipm have [hud0_04, hud4_2dc] consuming [hud0_2e0] by u_split_ab (ab 0) 0xd0 4 0x2dc 0xd4
  ipm have [hu3f0_68, hu458_828] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 104 0x828 0x458
  ipm have [hu458_4e8, hu940_340] consuming [hu458_828] by u_split_ab (ab 0) 0x458 0x4e8 0x340 0x940
  ipm have [hu940_60, hu9a0_2e0] consuming [hu940_340] by u_split_ab (ab 0) 0x940 96 0x2e0 0x9a0
  ipm have [hu9a0_100, huaa0_1e0] consuming [hu9a0_2e0] by u_split_ab (ab 0) 0x9a0 0x100 0x1e0 0xaa0
  ipm have [huaa0_158, hubf8_88] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 344 0x88 0xbf8
  -- Step 2: Stage 1 (b244 -> b273)
  ipm goal apply by mdp_clone_stage1 E hpImpl ab hab retPost tailPost a sd v21 pa0 sa0 hcl_bnd (by omega) (by omega)
  ipm goal split left [hloc]; · ipm goal exact hloc
  ipm goal split left [hrem]; · ipm goal exact hrem
  ipm goal split left [hrk]; · ipm goal exact hrk
  ipm goal split left [hrcs]; · ipm goal exact hrcs
  ipm goal split left [hsc]; · ipm goal exact hsc
  ipm goal split left [hsv]; · ipm goal exact hsv
  ipm goal split left [hpc]; · ipm goal exact hpc
  ipm goal split left [hu30_08]; · ipm goal exact hu30_08
  ipm goal split left [hu38_08]; · ipm goal exact hu38_08
  ipm goal split left [hu44_04]; · ipm goal exact hu44_04
  ipm goal split left [hu48_10]; · ipm goal exact hu48_10
  ipm goal split left [hu70_08]; · ipm goal exact hu70_08
  ipm goal split left [hu90_08]; · ipm goal exact hu90_08
  ipm goal split left [huc8_08]; · ipm goal exact huc8_08
  ipm goal split left [hud0_04]; · ipm goal exact hud0_04
  ipm goal split left [hu3f0_68]; · ipm goal exact hu3f0_68
  ipm goal split left [hu940_60]; · ipm goal exact hu940_60
  ipm goal split left [hpoolH]; · ipm goal exact hpoolH
  ipm intro pure o1; ipm intro pure o2; ipm intro pure o3; ipm intro pure scW0; ipm intro pure rcOut
  ipm intro pure v21_1; ipm intro pure v22_1; ipm intro pure scTail96; ipm intro hs1_in
  ipm have [pure hsc96, hloc, hrem, hrk, hrcs, hsc, hsv, hpc,
    h30, h38, h44, h48, h50, h70, h90, hc8, hd0, hu3f0_68, h940,
    hcl1, hcl2, hcl3, hscW, hrcW, hpoolH] from hyp hs1_in
  -- Step 3: Stage 2 opts (b273 -> b286)
  ipm goal apply by mdp_clone_stage2_opts E hpImpl ab retPost tailPost a sd rcOut v21_1 v22_1
    (pa0 - stage1Phys sd) (sa0 - stage1Slots sd) hcl_bnd (by omega) (by omega)
  ipm goal split left [hppk]; · ipm goal exact hppk
  ipm goal split left [hpkp]; · ipm goal exact hpkp
  ipm goal split left [hu00_08]; · ipm goal exact hu00_08
  ipm goal split left [hu08_08]; · ipm goal exact hu08_08
  ipm goal split left [hu10_08]; · ipm goal exact hu10_08
  ipm goal split left [hu18_04]; · ipm goal exact hu18_04
  ipm goal split left [hu1c_04]; · ipm goal exact hu1c_04
  ipm goal split left [hu20_08]; · ipm goal exact hu20_08
  ipm goal split left [hpoolH]; · ipm goal exact hpoolH
  ipm intro pure ppkWCap; ipm intro pure ppkWBuf; ipm intro pure ppkWTs
  ipm intro pure pkpWCap; ipm intro pure pkpWBuf; ipm intro pure v21_2
  ipm intro pure ppkWOpt0; ipm intro pure ppkWOpt1; ipm intro pure ppkWSpk; ipm intro pure pkpWId
  ipm intro hs2o_in
  ipm have [hppk, hpkp, h00, h08, h10, h18, h1c, h20, hppkCl, hpkpCl, hpoolH] from hyp hs2o_in
  -- Step 4: Stage 2 vecs (b286 -> b294)
  ipm goal apply by mdp_clone_stage2_vecs E hpImpl ab retPost tailPost a sd rcOut ppkWCap pkpWCap v21_2
    (pa0 - stage1Phys sd - stage2OptsPhys sd) (sa0 - stage1Slots sd - stage2OptsSlots sd) hcl_bnd (by omega) (by omega)
  ipm goal split left [hal]; · ipm goal exact hal
  ipm goal split left [hpq]; · ipm goal exact hpq
  ipm goal split left [hrr]; · ipm goal exact hrr
  ipm goal split left [hlr]; · ipm goal exact hlr
  ipm goal split left [hu28_08]; · ipm goal exact hu28_08
  ipm goal split left [hpoolH]; · ipm goal exact hpoolH
  ipm intro pure oAlice; ipm intro pure oPq; ipm intro pure v8; ipm intro hs2v_in
  ipm have [pure hd8, hal, hpq, hrr, hlr, h28, hclA, hclPq, hpoolH] from hyp hs2v_in
  -- Step 5: Stage 2 assemble (b294 -> b296 / b302)
  ipm goal apply by mdp_clone_stage2_assemble hab retPost tailPost a o1 o2 o3 oAlice oPq scW0 rcOut
    ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId
    (pm.message.messageVersion.zeroExtend 32) v8 scTail96 sd hsc96 hd8
  ipm goal split left [h00]; · ipm goal exact h00
  ipm goal split left [h08]; · ipm goal exact h08
  ipm goal split left [h10]; · ipm goal exact h10
  ipm goal split left [h18]; · ipm goal exact h18
  ipm goal split left [h1c]; · ipm goal exact h1c
  ipm goal split left [h20]; · ipm goal exact h20
  ipm goal split left [h28]; · ipm goal exact h28
  ipm goal split left [h30]; · ipm goal exact h30
  ipm goal split left [h38]; · ipm goal exact h38
  ipm goal split left [hu40_04]; · ipm goal exact hu40_04
  ipm goal split left [h44]; · ipm goal exact h44
  ipm goal split left [h48]; · ipm goal exact h48
  ipm goal split left [h50]; · ipm goal exact h50
  ipm goal split left [h70]; · ipm goal exact h70
  ipm goal split left [h90]; · ipm goal exact h90
  ipm goal split left [hb8]; · ipm goal exact hb8
  ipm goal split left [hc8]; · ipm goal exact hc8
  ipm goal split left [hd0]; · ipm goal exact hd0
  ipm goal split left [h940]; · ipm goal exact h940
  ipm goal split left [huaa0_158]; · ipm goal exact huaa0_158
  ipm goal split left [hcl1]; · ipm goal exact hcl1
  ipm goal split left [hcl2]; · ipm goal exact hcl2
  ipm goal split left [hcl3]; · ipm goal exact hcl3
  ipm goal split left [hclA]; · ipm goal exact hclA
  ipm goal split left [hclPq]; · ipm goal exact hclPq
  ipm goal split left [hscW]; · ipm goal exact hscW
  ipm goal split left [hrcW]; · ipm goal exact hrcW
  ipm goal split left [hppkCl]; · ipm goal exact hppkCl
  ipm goal split left [hpkpCl]; · ipm goal exact hpkpCl
  ipm intro hasm_in
  ipm have [hu00_58, hu70_08, hu90_08, hb8, huc8_0c, hu940_60, hss_dst] from hyp hasm_in
  -- Exit small pool + repack SessionRecordRawOwn + MdpPostCloneStackOwn
  have hp_fin : pa0 - stage1Phys sd - stage2OptsPhys sd - stage2VecsPhys sd =
      pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd := by omega
  have hs_fin : sa0 - stage1Slots sd - stage2OptsSlots sd - stage2VecsSlots sd =
      sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd := by omega
  ipm have hheap_out consuming [hpoolH] by
    Entails.trans
      (Entails.of_eq (show PoolHeap (pa0 - stage1Phys sd - stage2OptsPhys sd - stage2VecsPhys sd)
          (sa0 - stage1Slots sd - stage2OptsSlots sd - stage2VecsSlots sd) =
          PoolHeap (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
            (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd) by rw [hp_fin, hs_fin]))
      (hpImpl.exit (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
        (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd))
  ipm have hrec_back consuming [hprev, hloc, hrem, hrk, hrcs, hal, hpq, hsc, hppk, hpkp, hsv, hpc, hrr, hlr] by
    (show (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) ⊢
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
      rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
          pure_eq_emp hrec368, emp_sepConj, pure_eq_emp hf8_344, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  have hm70 := uninit_merge (ab 0 + 0x70#64) 8 0x10 0x18
  have hm90 := uninit_merge (ab 0 + 0x90#64) 8 0x10 0x18
  have hmc8 := uninit_merge (ab 0 + 0xc8#64) 12 0x2dc 0x2e8
  have hm3f0a := uninit_merge (ab 0 + 0x3f0#64) 104 0x4e8 0x550
  have hm3f0b := uninit_merge (ab 0 + 0x3f0#64) 0x550 96 0x5b0
  have hm3f0c := uninit_merge (ab 0 + 0x3f0#64) 0x5b0 0x100 0x6b0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm70 hm90 hmc8 hm3f0a hm3f0b hm3f0c
  ipm have hu70_18 consuming [hu70_08, hu78_10] by Entails.of_eq hm70
  ipm have hu90_18 consuming [hu90_08, hu98_10] by Entails.of_eq hm90
  ipm have huc8_2e8 consuming [huc8_0c, hud4_2dc] by Entails.of_eq hmc8
  ipm have hu3f0_550 consuming [hu3f0_68, hu458_4e8] by Entails.of_eq hm3f0a
  ipm have hu3f0_5b0 consuming [hu3f0_550, hu940_60] by Entails.of_eq hm3f0b
  ipm have hu3f0_6b0 consuming [hu3f0_5b0, hu9a0_100] by Entails.of_eq hm3f0c
  ipm have hstk consuming [hu00_58, h58, h60, h68, hu70_18, h88, hu90_18, ha8, hb0, hb8, hubc_04, hc0, huc8_2e8, h3b0, hu3b8_04, h3bc, hu3bd_03, h3c0, h3c8, h3d0, h3d8, h3e0, h3e8, hu3f0_6b0, hss_dst, hubf8_88] by
    (show (ptsToUninit (ab 0) 0x58 ∗ ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (ab 0 + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (ab 0 + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (ab 0 + 0x70#64) 0x18 ∗ ptsToU64 (ab 0 + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (ab 0 + 0x90#64) 0x18 ∗ ptsToU64 (ab 0 + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU32 (ab 0 + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (ab 0 + 0xbc#64) 4 ∗ ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (ab 0 + 0xc8#64) 0x2e8 ∗ ptsToU64 (ab 0 + 0x3b0#64) .full a.remoteAddrPtr ∗
        ptsToUninit (ab 0 + 0x3b8#64) 4 ∗ ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
        ptsToUninit (ab 0 + 0x3bd#64) 3 ∗ ptsToU64 (ab 0 + 0x3c0#64) .full (ab 0 + 0x3bc#64) ∗
        ptsToU64 (ab 0 + 0x3c8#64) .full a.ctPtr ∗ ptsToU64 (ab 0 + 0x3d0#64) .full (ab 0 + 0x3b0#64) ∗
        ptsToU64 (ab 0 + 0x3d8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x3e0#64) .full 8#64 ∗
        ptsToU64 (ab 0 + 0x3e8#64) .full 0#64 ∗ ptsToUninit (ab 0 + 0x3f0#64) 0x6b0 ∗
        SessionStructureOwn m.Block (ab 0 + 0xaa0#64) .full sd ∗ ptsToUninit (ab 0 + 0xbf8#64) 0x88) ⊢
        MdpPostCloneStackOwn m (ab 0) a pm sd by
      dsimp only [MdpPostCloneStackOwn]; sep_perm)
  dsimp only at *
  let kPre :=
    MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
    SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
    ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
    PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
    MdpPostCloneStackOwn m (ab 0) a pm sd ∗
    m.Heap (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd)
  by_cases hveq : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == pm.message.messageVersion.zeroExtend 32) = true
  · ipm exit
    simp only [hveq, ↓reduceIte]
    refine Entails.trans (Entails.trans (by dsimp only [kPre]; sep_frame; exact Entails.trans (sepConj_mono_left _ (pers_elim _)) (by rw [emp_sepConj]; exact Entails.rfl)) (sepImp_mp_swap kPre _)) ?_
    exact Entails.trans (AtomSep.sepForall_elim _ (BitVec.ofNat 64 sd.aliceBaseKey.length))
      (Entails.trans (AtomSep.sepForall_elim _ oPq)
        (Entails.trans (AtomSep.sepForall_elim _ pkpWCap) (AtomSep.sepForall_elim _ oAlice)))
  · have hvne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == pm.message.messageVersion.zeroExtend 32) = false :=
      Bool.eq_false_iff.mpr hveq
    ipm exit
    simp only [hvne, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (Entails.trans (by dsimp only [kPre]; sep_frame; exact Entails.trans (sepConj_mono_left _ (pers_elim _)) (by rw [emp_sepConj]; exact Entails.rfl)) (sepImp_mp_swap kPre _)) ?_
    exact AtomSep.sepForall_elim _ pkpWCap

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2
