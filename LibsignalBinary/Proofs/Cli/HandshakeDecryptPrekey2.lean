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
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d

/-!
# `message_decrypt_prekey` Stage B Part 1: Full `SessionStructure::clone` (`Cli.HandshakeDecryptPrekey2`)

Re-exports `mdp_err_from_1774` / `mdp_setup_16b4_to_1738` (`HandshakeDecryptPrekey2b`) and proves
Stage 2 assembly (`+0x1b64..+0x1c68 / +0x1db4`) and the full slab-amortized `mdp_clone_session_from_16b4`
(`+0x16b4..+0x1c68 / +0x1db4`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs
  Reaches StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn
  RustVecVecU8Own SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.RatchetDefs (amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_mat_uninit ptsToU64_pair_eq
  ClonedVecParts pack_clonedVecParts)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  sepImp_mp_swap reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool
  mdpWin189cAtom mdpWin189cAtom_ok MdpArgsBlock MdpPostCloneStackOwn
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  regIdWord ptsToU32_regIds_eq uninit_merge reaches_forget_at reaches_exit_sub
  Words96At ptsTo_eq_words96 ClonedOptPpkParts pack_clonedOptPpkParts
  ClonedOptPkpParts pack_clonedOptPkpParts)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdp_setup_16b4_to_1738)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (stage1Phys stage1Slots mdp_clone_stage1)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d (stage2OptsPhys stage2OptsSlots
  stage2VecsPhys stage2VecsSlots mdp_clone_stage2_opts mdp_clone_stage2_vecs)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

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

set_option maxHeartbeats 400000 in
private theorem mdp_clone_stage2_fin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rbOut : MachineRegs)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf tgt fpVal : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId msgVer32 : BitVec 32)
    (scTail96 padPpkDst padPkpDst : List (BitVec 8)) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64) (hsc96 : scTail96.length = 96)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4)
    (htgt : tgt = if (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == msgVer32 then 0x1c68#64 else 0x1db4#64)
    (hspO : rbOut.sp = spF) (hx9O : rbOut.x9 = msgVer32.zeroExtend 64)
    (hx19O : rbOut.x19 = a.futPtr) (hx20O : rbOut.x20 = a.pollSretPtr)
    (hx27O : rbOut.x27 = spF + 0x220#64) (hx29O : rbOut.x29 = fpVal) (hsO : SimdV10To15Eq rb0 rbOut)
    (hk : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → rbOut.x19 = a.futPtr →
      rbOut.x20 = a.pollSretPtr → rbOut.x27 = spF + 0x220#64 → rbOut.x29 = fpVal → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + if sessVer == msgVer32 then 0x1c68#64 else 0x1db4#64)
        (ctx ∗ regsOwn rbOut ∗ ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
          ptsToUninit (spF + 0x90#64) 8 ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xc8#64) 12 ∗ ptsToUninit (spF + 0x940#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗ Frame) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + tgt)
      (ctx ∗ regsOwn rbOut ∗ ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppkWTs ∗
        ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗ ptsToU32 (spF + 0x18#64) .full pkpWId ∗
        ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
        ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0x90#64) .full o2 ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        Words96At (spF + 0x940#64) scTail96 ∗
        Stage2DstRaw m.Block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf
          ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId scTail96 padPpkDst padPkpDst sd ∗ Frame) post := by
  subst htgt; have _ := hsp_bnd
  refine reaches_apply_sub (pack_stage2_ss (spF := spF) (by bv_omega) hpPpkDst hpPkpDst) (by sep_frame; exact Entails.rfl) ?_
  rw [← ptsTo_eq_words96 (spF + 0x940#64) hsc96]
  refine reaches_forget_at spF 8 ?_; refine reaches_forget_at (spF + 0x08#64) 8 ?_
  refine reaches_forget_at (spF + 0x10#64) 8 ?_; refine reaches_forget_at (spF + 0x18#64) 4 ?_
  refine reaches_forget_at (spF + 0x1c#64) 4 ?_; refine reaches_forget_at (spF + 0x20#64) 8 ?_
  refine reaches_forget_at (spF + 0x28#64) 8 ?_; refine reaches_forget_at (spF + 0x30#64) 8 ?_
  refine reaches_forget_at (spF + 0x38#64) 8 ?_; refine reaches_forget_at (spF + 0x44#64) 4 ?_
  refine reaches_forget_at (spF + 0x48#64) 8 ?_; refine reaches_forget_at (spF + 0x50#64) 8 ?_
  refine reaches_forget_at (spF + 0x70#64) 8 ?_; refine reaches_forget_at (spF + 0x90#64) 8 ?_
  refine reaches_forget_at (spF + 0xc8#64) 8 ?_; refine reaches_forget_at (spF + 0xd0#64) 4 ?_
  refine reaches_forget_at (spF + 0x940#64) 96 ?_ (hlen := hsc96)
  sep_rw [uninit_merge spF 8 8 16, uninit_merge spF 16 8 24, uninit_merge spF 24 4 28,
    uninit_merge spF 28 4 32, uninit_merge spF 32 8 40, uninit_merge spF 40 8 48,
    uninit_merge spF 48 8 56, uninit_merge spF 56 8 64, uninit_merge spF 64 4 68,
    uninit_merge spF 68 4 72, uninit_merge spF 72 8 80, uninit_merge spF 80 8 0x58,
    uninit_merge (spF + 0xc8#64) 8 4 12]
  exact Reaches.mono_pre (by sep_cancel) (hk rbOut hspO hx9O hx19O hx20O hx27O hx29O hsO)

set_option maxHeartbeats 400000 in
theorem mdp_clone_stage2_assemble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (rb0 r : MachineRegs)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId msgVer32 : BitVec 32) (scTail96 : List (BitVec 8))
    (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64) (hsc96 : scTail96.length = 96)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx20 : r.x20 = a.pollSretPtr) (hx21 : r.x21 = oPq)
    (hx22 : r.x22 = pkpWCap) (hx23 : r.x23 = oAlice) (hx24 : r.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length)
    (hx25 : r.x25 = rcOut) (hx26 : r.x26 = BitVec.ofNat 64 sd.pqRatchetState.length)
    (hx27 : r.x27 = spF + 0x220#64) (hx28 : r.x28 = ppkWCap)
    (hd8 : r.simd.v8.truncate 64 = regIdWord sd) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → rbOut.x19 = a.futPtr →
      rbOut.x20 = a.pollSretPtr → rbOut.x27 = spF + 0x220#64 → rbOut.x29 = r.x29 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + if sessVer == msgVer32 then 0x1c68#64 else 0x1db4#64)
        (ctx ∗ regsOwn rbOut ∗ ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
          ptsToUninit (spF + 0x90#64) 8 ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xc8#64) 12 ∗ ptsToUninit (spF + 0x940#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗ Frame) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b64#64)
      (ctx ∗ regsOwn r ∗ ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppkWTs ∗
        ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗ ptsToU32 (spF + 0x18#64) .full pkpWId ∗
        ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
        ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0x90#64) .full o2 ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        Words96At (spF + 0x940#64) scTail96 ∗ ptsToUninit (spF + 0xaa0#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
          ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (spF + 0xae8#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ∗ Frame) post := by
  have _ := hsp_al; have _ := hsp_bnd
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
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst =>
    reaches_mat_uninit (spF + 0xbe4#64) 4 (by sep_frame; exact Entails.rfl) fun padPkpDst hpPkpDst => ?_
  have hp28 := ptsToU64_pair_eq (spF + 0x28#64) (BitVec.ofNat 64 sd.receiverChains.length) scW0
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp28; sep_rw [hp28]
  let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x2c8 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : r = { r with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := oPq, x22 := pkpWCap,
      x23 := oAlice, x24 := BitVec.ofNat 64 sd.aliceBaseKey.length, x25 := rcOut,
      x26 := BitVec.ofNat 64 sd.pqRatchetState.length, x27 := spF + 0x220#64, x28 := ppkWCap } := by
    cases r; dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hr]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x3b8; sym_bind_regs rc1
  have hrc1_x8 : rc1.x8 = sessVer.zeroExtend 64 := by
    dsimp only [rc1, sessVer]
    by_cases h0 : sd.sessionVersion = 0#32
    · rw [h0]; rfl
    · simp [h0]
  have hs_rc1 : SimdV10To15Eq rb0 rc1 := simdV10To15Eq_upd hsimd
  have p1 : rc1.sp = spF := rfl; have p2 : rc1.x19 = a.futPtr := rfl
  have p3 : rc1.x20 = a.pollSretPtr := rfl; have p4 : rc1.x27 = spF + 0x220#64 := rfl
  have p5 : rc1.x29 = r.x29 := rfl
  clear_value rc1
  have hrc1_rw : rc1 = { rc1 with sp := spF, x8 := sessVer.zeroExtend 64, x19 := a.futPtr, x20 := a.pollSretPtr, x27 := spF + 0x220#64, x29 := r.x29 } := by
    cases rc1; dsimp only at p1 hrc1_x8 p2 p3 p4 p5 ⊢; rw [p1, hrc1_x8, p2, p3, p4, p5]
  rw [hrc1_rw]; sym_steps
  rw [hd8]; sym_branch hbr_ver
  · refine reaches_exit_sub pl ctx 0x1db4#64 ?_; sym_bind_regs rbOut; sep_rw [← hp28]
    have hne : (sessVer == msgVer32) = false := by
      apply beq_eq_false_iff_ne.mpr; simpa [AtomSep.conditionHolds_NE_subPState] using hbr_ver
    exact Reaches.mono_pre
      (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (mdp_clone_stage2_fin m a rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf 0x1db4#64 r.x29
        ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId msgVer32 scTail96 padPpkDst padPkpDst sd Frame post
        hsp_bnd hsc96 hpPpkDst hpPkpDst
        (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hne]; rfl)
        rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs_rc1) hk)
  · refine reaches_exit_sub pl ctx 0x1c68#64 ?_; sym_bind_regs rbOut; sep_rw [← hp28]
    have heq : (sessVer == msgVer32) = true := by
      apply beq_iff_eq.mpr; simpa [AtomSep.conditionHolds_NE_subPState] using hbr_ver
    exact Reaches.mono_pre
      (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (mdp_clone_stage2_fin m a rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf 0x1c68#64 r.x29
        ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId msgVer32 scTail96 padPpkDst padPkpDst sd Frame post
        hsp_bnd hsc96 hpPpkDst hpPkpDst
        (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, heq]; rfl)
        rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs_rc1) hk)

set_option maxHeartbeats 400000 in
theorem mdp_clone_session_from_16b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPool onExit pl ctx m) {rb0 rb : MachineRegs} {spF : BitVec 64}
    {rem pa sa : Nat} {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {prev : List (List (BitVec 8))} {sd : ProtoSessionData} {pko20 : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hpko : pko20.length = 20)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = spF + 0x380#64) (hx27 : rb.x27 = a.remoteAddrPtr) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x9 = (pm.message.messageVersion.zeroExtend 32).zeroExtend 64 →
      rbOut.x19 = a.futPtr → rbOut.x20 = a.pollSretPtr → rbOut.x27 = spF + 0x220#64 →
      rbOut.x29 = rb.x29 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
          if sessVer == pm.message.messageVersion.zeroExtend 32 then 0x1c68#64 else 0x1db4#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow spF rem ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
          ptsToUninit (a.futPtr + 0x258#64) 20 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          MdpPostCloneStackOwn m spF a pm sd ∗
          m.Heap (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
            (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
        ptsTo (a.futPtr + 0x258#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x298#64) 20 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ m.Heap pa sa ∗ Frame) post := by
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_setup_16b4_to_1738 m a hpl hctx ha hsp_al hsp_bnd hpko hsp hx19 hx25 hx26 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨r0, r0_sp, r0_19, r0_20, r0_26, r0_29, hs0⟩
  rcases hpool with ⟨PoolHeap, hpImpl⟩
  let pa0 := pa - SMALL_POOL_ENTRY_PHYS; let sa0 := sa - SMALL_POOL_ENTRY_SLOTS
  have henter : m.Heap pa sa ⊢ PoolHeap pa0 sa0 := by
    rw [show pa = pa0 + SMALL_POOL_ENTRY_PHYS by omega, show sa = sa0 + SMALL_POOL_ENTRY_SLOTS by omega]
    exact hpImpl.enter pa0 sa0
  sep_rw [henter]
  have hp_tot : stage1Phys sd + stage2OptsPhys sd + stage2VecsPhys sd = amortizedSessionClonePhysCost sd := by
    dsimp only [stage1Phys, stage2OptsPhys, stage2VecsPhys, amortizedSessionClonePhysCost]; omega
  have hs_tot : stage1Slots sd + stage2OptsSlots sd + stage2VecsSlots sd = amortizedSessionCloneSlotsCost sd := by
    dsimp only [stage1Slots, stage2OptsSlots, stage2VecsSlots, amortizedSessionCloneSlotsCost]; omega
  have hunpack_rec : SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ⊢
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
      ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
    refine pure_sepConj_elim_left fun h1 => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(a.futPtr + 0xf8#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun h2 => ?_)
    rw [pure_eq_emp ⟨h1, h2⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hunpack_rec (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hrec368, hf8_344⟩
  sep_rw [← uninit_merge spF 8 0x50 0x58, ← uninit_merge (spF + 0x08#64) 8 0x48 0x50,
    ← uninit_merge (spF + 0x10#64) 8 0x40 0x48, ← uninit_merge (spF + 0x18#64) 4 0x3c 0x40,
    ← uninit_merge (spF + 0x1c#64) 4 0x38 0x3c, ← uninit_merge (spF + 0x20#64) 8 0x30 0x38,
    ← uninit_merge (spF + 0x28#64) 8 0x28 0x30, ← uninit_merge (spF + 0x30#64) 8 0x20 0x28,
    ← uninit_merge (spF + 0x38#64) 8 0x18 0x20, ← uninit_merge (spF + 0x40#64) 4 0x14 0x18,
    ← uninit_merge (spF + 0x44#64) 4 0x10 0x14,
    ← uninit_merge (spF + 0x70#64) 8 0x10 0x18, ← uninit_merge (spF + 0x90#64) 8 0x10 0x18,
    ← uninit_merge (spF + 0xc8#64) 8 0x2e0 0x2e8, ← uninit_merge (spF + 0xd0#64) 4 0x2dc 0x2e0,
    ← uninit_merge (spF + 0x3f0#64) 104 0x828 0x890, ← uninit_merge (spF + 0x458#64) 0x4e8 0x340 0x828,
    ← uninit_merge (spF + 0x940#64) 96 0x2e0 0x340, ← uninit_merge (spF + 0x9a0#64) 0x100 0x1e0 0x2e0,
    ← uninit_merge (spF + 0xaa0#64) 344 0x88 0x1e0]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage1 m a hpImpl hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd (by omega) (by omega)
      r0_sp r0_19 r0_20 r0_26 hs0) ?_
  sym_open_inv as ⟨r1, o1, o2, o3, scW0, rcOut, scTail96, hsc96, q_sp, q_19, q_20, q_25, q_27, q_28, q_29, hs1⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage2_opts m a hpImpl hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd (by omega) (by omega)
      q_sp q_19 q_20 q_25 q_27 q_28 hs1) ?_
  sym_open_inv as ⟨r2, ppkWCap, ppkWBuf, ppkWTs, pkpWCap, pkpWBuf, ppkWOpt0, ppkWOpt1, ppkWSpk, pkpWId,
    u_sp, u_19, u_20, u_22, u_25, u_26, u_27, u_28, u_29, hs2⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage2_vecs m a hpImpl hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd (by omega) (by omega)
      u_sp u_19 u_20 u_22 u_25 u_26 u_27 u_28 hs2) ?_
  sym_open_inv as ⟨r3, oAlice, oPq, v_sp, v_19, v_20, v_21, v_22, v_23, v_24, v_25, v_26, v_27, v_28, vd8, v_29, hs3⟩
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage2_assemble m a hpl hctx rb0 r3 spF o1 o2 o3 oAlice oPq scW0 rcOut
      ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId
      (pm.message.messageVersion.zeroExtend 32) scTail96 sd _ post hsp_al hsp_bnd hsc96
      v_sp v_19 v_20 v_21 v_22 v_23 v_24 v_25 v_26 v_27 v_28 vd8 hs3
      fun rbOut o_sp o_x9 o_19 o_20 o_27 o_29 hsO => ?_)
  dsimp only
  have hp_fin : pa0 - stage1Phys sd - stage2OptsPhys sd - stage2VecsPhys sd =
      pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd := by omega
  have hs_fin : sa0 - stage1Slots sd - stage2OptsSlots sd - stage2VecsSlots sd =
      sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd := by omega
  rw [hp_fin, hs_fin]
  refine reaches_apply_sub
    (hpImpl.exit (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd))
    (by sep_frame; exact Entails.rfl) ?_
  have hpack_rec : (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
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
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) := by
    dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
    rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
        pure_eq_emp hrec368, emp_sepConj, pure_eq_emp hf8_344, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hpack_rec (by sep_frame; exact Entails.rfl) ?_
  sep_rw [uninit_merge (spF + 0x70#64) 8 0x10 0x18, uninit_merge (spF + 0x90#64) 8 0x10 0x18,
    uninit_merge (spF + 0xc8#64) 12 0x2dc 0x2e8,
    uninit_merge (spF + 0x3f0#64) 104 0x4e8 0x550, uninit_merge (spF + 0x3f0#64) 0x550 96 0x5b0,
    uninit_merge (spF + 0x3f0#64) 0x5b0 0x100 0x6b0]
  exact Reaches.mono_pre
    (by dsimp only [MdpPostCloneStackOwn]; sep_cancel)
    (hk rbOut o_sp o_x9 o_19 o_20 o_27 (o_29.trans (v_29.trans (u_29.trans (q_29.trans r0_29)))) hsO)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2
