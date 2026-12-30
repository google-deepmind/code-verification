/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `HandshakeDecryptPrekey2d`: `SessionStructure::clone` Stage 2 (`b273 → b286 → b294`)

ProofLib V5 proofs of:
1. `mdp_clone_stage2_opts`: `b273 → b280 → b286` (`pendingPreKey` and `pendingKyberPreKey`).
2. `mdp_clone_stage2_vecs`: `b286 → b290 → b294` (`aliceBaseKey`, `pqRatchetState`, and registration IDs).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_elim sepImp_intro)
open AtomSep.IPM (ElimUninit)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (vecU8ClonePhysCost vecU8CloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat
  ofNat64_add_one_ne_zero ClonedVecParts max_malloc_req_lt_pow63
  clonedVecParts_empty clonedVecParts_nonempty pack_rustVecU8Src)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpArgs
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs mdpAllocSpec
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_envs_rhs
  ofNat64_ne_zero u_split_ab sepImp_mp_swap split_ptsTo_word32)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  ptsToU32_pair_eq regIdWord ptsToU32_regIds_eq
  peek_rustVecU8_len peek_rustVecU8_cap_len repack_vec_empty unpack_rustVecU8_nonempty repack_vec_nonempty
  ppkIdBytes ppkIdField_eq_u32_pair ClonedOptPpkParts ClonedOptPkpParts)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_pool_alloc_ok
  mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load)

public section

/-! ## 1. Stage 2 Costs & Helper Lemmas -/

@[expose] def stage2OptsPhys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey

@[expose] def stage2OptsSlots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey

@[expose] def stage2VecsPhys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState

@[expose] def stage2VecsSlots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

private theorem unpack_rustVecU8_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜cap < 2 ^ 63 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv => lhs; unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ptsToU64 p .full _ ∗ ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full _ ∗ ptsTo buf .full bs ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs)
    ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

private theorem word_self_bytes64 {p : BitVec 64} (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  rw [split_ptsTo_word64 p (n := 0) h, show bs.drop 8 = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

private theorem word_self_bytes32 {p : BitVec 64} (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
  rw [split_ptsTo_word32 p (n := 0) h, show bs.drop 4 = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

local instance instMdpElimUninitBlk280 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 280 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 544#64, []), (.bin .add .w64, [8, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk286 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 286 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 360#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)

/-! ## 2. Stage 2 Options (`b273 → b280 → b286`) -/

private theorem unpack_optPpk_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block p .full (some ppk) ⊢
    ∃ₛ padOpt : List (BitVec 8),
      ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True)⌝ ∗
      RustVecU8Own block p .full ppk.baseKey ∗
      ptsToU32 (p + 24#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
      ptsToU32 (p + 28#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
      ptsToU64 (p + 32#64) .full ppk.timestamp ∗
      ptsToU32 (p + 40#64) .full ppk.signedPreKeyId ∗
      ((RustVecU8Own block p .full ppk.baseKey ∗
        ptsToU32 (p + 24#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
        ptsToU32 (p + 28#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
        ptsToU64 (p + 32#64) .full ppk.timestamp ∗
        ptsToU32 (p + 40#64) .full ppk.signedPreKeyId) -∗
       OptPendingPreKeyOwn block p .full (some ppk)) := by
  conv_lhs => dsimp only [OptPendingPreKeyOwn]
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hp48, hpadEnd⟩ => ?_
  cases hpk : ppk.preKeyId with
  | none =>
    dsimp only
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun padId => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜padId.length = 4⌝ ∗ _)
      (pure_sepConj_elim_left fun hpadId => ?_)
    have hpair := ppkIdField_eq_u32_pair (p + 24#64) none padId (by bv_omega) hpadId
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
    refine Entails.trans ?_ (sepExists_intro _ padId)
    rw [pure_eq_emp hpadId, emp_sepConj]
    have hwand : ptsTo (p + 44#64) .full padEnd ⊢
        ((RustVecU8Own block p .full ppk.baseKey ∗
          ptsToU32 (p + 24#64) .full (word32OfBytesLE (ppkIdBytes none padId) 0) ∗
          ptsToU32 (p + 28#64) .full (word32OfBytesLE ((ppkIdBytes none padId).drop 4) 0) ∗
          ptsToU64 (p + 32#64) .full ppk.timestamp ∗
          ptsToU32 (p + 40#64) .full ppk.signedPreKeyId) -∗
         OptPendingPreKeyOwn block p .full (some ppk)) := by
      refine sepImp_intro ?_
      dsimp only [OptPendingPreKeyOwn]; simp only [hpk]
      refine Entails.trans ?_ (sepExists_intro _ padEnd)
      rw [pure_eq_emp ⟨hp48, hpadEnd⟩, emp_sepConj]
      have hex : (ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) ⊢
          ∃ₛ padId' : List (BitVec 8), ⌜padId'.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId' := by
        refine Entails.trans ?_ (sepExists_intro _ padId); rw [pure_eq_emp hpadId, emp_sepConj]; exact Entails.rfl
      sep_rw [← hpair, hex]; sep_perm
    sep_rw [hpair, hwand]; sep_perm
  | some id =>
    dsimp only
    have hpair := ppkIdField_eq_u32_pair (p + 24#64) (some id) [] (by bv_omega) trivial
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
    refine Entails.trans ?_ (sepExists_intro _ [])
    rw [pure_eq_emp trivial, emp_sepConj]
    have hwand : ptsTo (p + 44#64) .full padEnd ⊢
        ((RustVecU8Own block p .full ppk.baseKey ∗
          ptsToU32 (p + 24#64) .full (word32OfBytesLE (ppkIdBytes (some id) []) 0) ∗
          ptsToU32 (p + 28#64) .full (word32OfBytesLE ((ppkIdBytes (some id) []).drop 4) 0) ∗
          ptsToU64 (p + 32#64) .full ppk.timestamp ∗
          ptsToU32 (p + 40#64) .full ppk.signedPreKeyId) -∗
         OptPendingPreKeyOwn block p .full (some ppk)) := by
      refine sepImp_intro ?_
      dsimp only [OptPendingPreKeyOwn]; simp only [hpk]
      refine Entails.trans ?_ (sepExists_intro _ padEnd)
      rw [pure_eq_emp ⟨hp48, hpadEnd⟩, emp_sepConj]
      sep_rw [← hpair]; sep_perm
    sep_rw [hpair, hwand]; sep_perm

private theorem mdp_clone_ppk {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (ppk : Option ProtoPendingPreKeyData) (lenRcs v21 v22 rcOut : BitVec 64) (pa sa : Nat)
    (hppk_bnd : match ppk with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpa : optPendingPreKeyClonePhysCost ppk ≤ pa) (hsa : optPendingPreKeyCloneSlotsCost ppk ≤ sa) :
    (OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full ppk ∗
     ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
     ptsToUninit (ab 0 + 0x1c#64) 4 ∗ ptsToUninit (ab 0 + 0x20#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (ppkWCap ppkWBuf ppkWTs v21' : BitVec 64) (ppkWOpt0 ppkWOpt1 ppkWSpk : BitVec 32),
       (OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full ppk ∗
        ptsToU64 (ab 0 + 0x08#64) .full ppkWTs ∗ ptsToU64 (ab 0 + 0x10#64) .full ppkWBuf ∗
        ptsToU32 (ab 0 + 0x1c#64) .full ppkWSpk ∗
        ptsTo (ab 0 + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk ppk ∗
        PoolHeap (pa - optPendingPreKeyClonePhysCost ppk) (sa - optPendingPreKeyCloneSlotsCost ppk)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 280
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
           .int .w64 (ab 0 + 0x220#64), .int .w64 lenRcs, .int .w64 (ab 0 + 3216#64),
           .int .w64 v21', .int .w64 rcOut])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 273
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
       .int .w64 lenRcs, .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 v22, .int .w64 rcOut] := by
  ipm enter as [hppk, hu08, hu10, hu1c, hu20, hhp, hk]
  ipm have [hu20a, hu20b] consuming [hu20] by u_split_ab (ab 0) 0x20 4 4 0x24
  cases ppk with
  | none =>
    ipm have hppk_u consuming [hppk] by
      (by dsimp only [OptPendingPreKeyOwn]; exact Entails.rfl :
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ⊢
        ∃ₛ tail : List (BitVec 8), ⌜(a.futPtr + 0x1f0#64).toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
          ptsToU64 (a.futPtr + 0x1f0#64) .full vecNoneNicheWord ∗ ptsTo ((a.futPtr + 0x1f0#64) + 8#64) .full tail)
    ipm have ⟨pure tSrc, pure hppk_p, hcap_pts, ht40⟩ from hyp hppk_u
    rcases hppk_p with ⟨h1f0_48, ht40_len⟩
    v5_ipm_do prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    v5_ipm_do prog_steps_block
    -- Materialize unused stack slots at b280 (which has ElimUninit)
    ipm goal apply by mdp_materialize_post (ab 0 + 0x08#64) 8
    ipm goal split left [hu08]; · ipm goal exact hu08
    ipm intro pure bs08; ipm intro pure hbs08; ipm intro h08
    ipm goal apply by mdp_materialize_post (ab 0 + 0x10#64) 8
    ipm goal split left [hu10]; · ipm goal exact hu10
    ipm intro pure bs10; ipm intro pure hbs10; ipm intro h10
    ipm goal apply by mdp_materialize_post (ab 0 + 0x1c#64) 4
    ipm goal split left [hu1c]; · ipm goal exact hu1c
    ipm intro pure bs1c; ipm intro pure hbs1c; ipm intro h1c
    ipm goal apply by mdp_materialize_post (ab 0 + 0x20#64) 4
    ipm goal split left [hu20a]; · ipm goal exact hu20a
    ipm intro pure bs20a; ipm intro pure hbs20a; ipm intro h20a
    ipm goal apply by mdp_materialize_post (ab 0 + 0x24#64) 4
    ipm goal split left [hu20b]; · ipm goal exact hu20b
    ipm intro pure bs20b; ipm intro pure hbs20b; ipm intro h20b
    ipm have hppk_back consuming [hcap_pts, ht40] by
      (show (ptsToU64 (a.futPtr + 0x1f0#64) .full vecNoneNicheWord ∗
          ptsTo ((a.futPtr + 0x1f0#64) + 8#64) .full tSrc) ⊢
          OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none by
        dsimp only [OptPendingPreKeyOwn]
        refine Entails.trans ?_ (sepExists_intro _ tSrc)
        exact pure_sepConj_intro_left ⟨h1f0_48, ht40_len⟩ Entails.rfl)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ vecNoneNicheWord
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ (word64OfBytesLE bs10 0)
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ (word64OfBytesLE bs08 0)
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ v21
    ipm have hk5 consuming [hk4] by AtomSep.sepForall_elim _ (word32OfBytesLE bs20a 0)
    ipm have hk6 consuming [hk5] by AtomSep.sepForall_elim _ (word32OfBytesLE bs20b 0)
    ipm have hk7 consuming [hk6] by AtomSep.sepForall_elim _ (word32OfBytesLE bs1c 0)
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk7
    ipm exit
    rw [word_self_bytes64 bs08 hbs08, word_self_bytes64 bs10 hbs10, word_self_bytes32 bs1c hbs1c,
        word_self_bytes32 bs20a hbs20a, word_self_bytes32 bs20b hbs20b]
    have hm20 := ptsToU32_pair_eq (ab 0 + 0x20#64) (word32OfBytesLE bs20a 0) (word32OfBytesLE bs20b 0)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm20
    dsimp only [ClonedOptPpkParts, optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost]
    rw [pure_eq_emp (rfl : vecNoneNicheWord = vecNoneNicheWord), emp_sepConj, Nat.sub_zero, Nat.sub_zero, ← hm20]
    sep_cancel
  | some p =>
    dsimp only [optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost] at *
    ipm have hppk_u consuming [hppk] by unpack_optPpk_some m.Block (a.futPtr + 0x1f0#64) p
    ipm have ⟨pure padOpt, pure hpadOpt_len, hvec, ho0_raw, ho1_raw, hts, hspk, hppk_wand⟩ from hyp hppk_u
    let wOpt0 := word32OfBytesLE (ppkIdBytes p.preKeyId padOpt) 0
    let wOpt1 := word32OfBytesLE ((ppkIdBytes p.preKeyId padOpt).drop 4) 0
    ipm have ho0 consuming [ho0_raw] by
      Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 24#64 = a.futPtr + 520#64 by bv_omega] :
        ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 = ptsToU32 (a.futPtr + 520#64) .full wOpt0)
    ipm have ho1 consuming [ho1_raw] by
      Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 28#64 = a.futPtr + 524#64 by bv_omega] :
        ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 = ptsToU32 (a.futPtr + 524#64) .full wOpt1)
    ipm have hts' consuming [hts] by
      Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 32#64 = a.futPtr + 528#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp = ptsToU64 (a.futPtr + 528#64) .full p.timestamp)
    ipm have hspk' consuming [hspk] by
      Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 40#64 = a.futPtr + 536#64 by bv_omega] :
        ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId = ptsToU32 (a.futPtr + 536#64) .full p.signedPreKeyId)
    by_cases h0 : p.baseKey.length = 0
    · ipm have hpk consuming [hvec] by peek_rustVecU8_cap_len m.Block (a.futPtr + 0x1f0#64) p.baseKey
      ipm have ⟨pure cap, pure hcap63, hcap_pts, hlen_pts, hvwand⟩ from hyp hpk
      ipm have hlen' consuming [hlen_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 16#64 = a.futPtr + 512#64 by bv_omega, h0] :
          ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) = ptsToU64 (a.futPtr + 512#64) .full 0#64)
      v5_ipm_do prog_steps_block
      rw [ofNat64_add_one_ne_zero hcap63]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      ipm have hlen_back consuming [hlen'] by
        Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 16#64 = a.futPtr + 512#64 by bv_omega, h0] :
          ptsToU64 (a.futPtr + 512#64) .full 0#64 = ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length))
      ipm have hvec_back consuming [hcap_pts, hlen_back, hvwand] by
        Entails.trans (by sep_perm :
          (ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗
           ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length)) -∗
             RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey)) ⊢
          ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length)) ∗
           ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length)) -∗
             RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey)))
          (sepImp_mp_swap _ _)
      ipm have hppk_back consuming [hvec_back, ho0, ho1, hts', hspk', hppk_wand] by
        Entails.trans (by
          rw [show (a.futPtr + 0x1f0#64) + 24#64 = a.futPtr + 520#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 28#64 = a.futPtr + 524#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 32#64 = a.futPtr + 528#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 40#64 = a.futPtr + 536#64 by bv_omega]
          sep_perm :
            (RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
             ptsToU32 (a.futPtr + 520#64) .full wOpt0 ∗ ptsToU32 (a.futPtr + 524#64) .full wOpt1 ∗
             ptsToU64 (a.futPtr + 528#64) .full p.timestamp ∗ ptsToU32 (a.futPtr + 536#64) .full p.signedPreKeyId ∗
             ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
               ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) -∗
              OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some p))) ⊢
            ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
              ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
              ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) ∗
             ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
               ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) -∗
              OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some p))))
          (sepImp_mp_swap _ _)
      have hnil : p.baseKey = [] := List.eq_nil_of_length_eq_zero h0
      have hcl_ppk : emp ⊢ ClonedOptPpkParts m.Block 0#64 1#64 p.timestamp wOpt0 wOpt1 p.signedPreKeyId (some p) := by
        dsimp only [ClonedOptPpkParts]
        refine Entails.trans ?_ (sepExists_intro _ padOpt)
        exact Entails.trans (hnil ▸ clonedVecParts_empty m.Block)
          (pure_sepConj_intro_left ⟨hpadOpt_len, by rw [h0], rfl, rfl, rfl, rfl⟩ Entails.rfl)
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 0#64
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ 1#64
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ p.timestamp
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ v21
      ipm have hk5 consuming [hk4] by AtomSep.sepForall_elim _ wOpt0
      ipm have hk6 consuming [hk5] by AtomSep.sepForall_elim _ wOpt1
      ipm have hk7 consuming [hk6] by AtomSep.sepForall_elim _ p.signedPreKeyId
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk7
      ipm exit
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hcl_ppk) ?_)
      have hm20 := ptsToU32_pair_eq (ab 0 + 0x20#64) wOpt0 wOpt1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm20
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64, ptsToU32]
      simp only [h0, Nat.sub_zero, ↓reduceIte, ↓reduceDIte]
      rw [← hm20]; dsimp only [ptsToU32]
      sep_cancel
    · have hlt63 : p.baseKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hppk_bnd max_malloc_req_lt_pow63
      have hnz : (BitVec.ofNat 64 p.baseKey.length == 0#64) = false :=
        beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
      ipm have hunp consuming [hvec] by unpack_rustVecU8_full m.Block (a.futPtr + 0x1f0#64) p.baseKey h0
      ipm have ⟨pure cap, pure srcBuf, pure hvp, hcap_pts, hbuf_pts, hlen_pts, hdata, hvwand⟩ from hyp hunp
      rcases hvp with ⟨hcap63, hbufBnd⟩
      ipm have hbuf' consuming [hbuf_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 8#64 = a.futPtr + 504#64 by bv_omega] :
          ptsToU64 ((a.futPtr + 0x1f0#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 504#64) .full srcBuf)
      ipm have hlen' consuming [hlen_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x1f0#64) + 16#64 = a.futPtr + 512#64 by bv_omega] :
          ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) =
          ptsToU64 (a.futPtr + 512#64) .full (BitVec.ofNat 64 p.baseKey.length))
      v5_ipm_do prog_steps_block
      rw [ofNat64_add_one_ne_zero hcap63]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
        ipm frame
      ipm intro hshim_post
      v5_ipm_do prog_steps
      have hpa1 : mallocPhysCost p.baseKey.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
      have hsa1 : mallocSlotsCost p.baseKey.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
      mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool p.baseKey.length 1 pa sa, mdpAllocSpec, [hhp] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, rfl, by omega, hppk_bnd, by omega, by omega, hpa1, hsa1⟩
        · ipm frame
      ipm intro pure oPpk; ipm intro halloc_post
      ipm have ⟨pure ho_p, ho_u, ho_blk, hhp'⟩ from hyp halloc_post
      rcases ho_p with ⟨ho_nz, _, ho_bnd⟩
      v5_ipm_do prog_steps
      rw [beq_eq_false_iff_ne.mpr ho_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      have hlen64 : (BitVec.ofNat 64 p.baseKey.length).toNat = p.baseKey.length := ofNat64_toNat (by omega)
      mdp_exec 0, 3, 3, 1, E.memcpyOk .full p.baseKey, memcpyUninitSpec, [ho_u, hdata] by
        ipm goal split left []
        · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
        · ipm frame
      ipm intro pure rmem; ipm intro hmem_post
      ipm have [ho_data, hdata_back, pure _] from hyp hmem_post
      mdp_step_ops
      v5_ipm_do prog_steps_block
      ipm have hvec_back consuming [hcap_pts, hbuf', hlen', hdata_back, hvwand] by
        Entails.trans (by
          rw [show (a.futPtr + 0x1f0#64) + 8#64 = a.futPtr + 504#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 16#64 = a.futPtr + 512#64 by bv_omega]
          sep_perm :
            (ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 (a.futPtr + 504#64) .full srcBuf ∗
             ptsToU64 (a.futPtr + 512#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗
             ptsTo srcBuf .full p.baseKey ∗
             ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 8#64) .full srcBuf ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗
               ptsTo srcBuf .full p.baseKey) -∗ RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey)) ⊢
            ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 ((a.futPtr + 0x1f0#64) + 8#64) .full srcBuf ∗
              ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗
              ptsTo srcBuf .full p.baseKey) ∗
             ((ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 8#64) .full srcBuf ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 16#64) .full (BitVec.ofNat 64 p.baseKey.length) ∗
               ptsTo srcBuf .full p.baseKey) -∗ RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey)))
          (sepImp_mp_swap _ _)
      ipm have hppk_back consuming [hvec_back, ho0, ho1, hts', hspk', hppk_wand] by
        Entails.trans (by
          rw [show (a.futPtr + 0x1f0#64) + 24#64 = a.futPtr + 520#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 28#64 = a.futPtr + 524#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 32#64 = a.futPtr + 528#64 by bv_omega,
              show (a.futPtr + 0x1f0#64) + 40#64 = a.futPtr + 536#64 by bv_omega]
          sep_perm :
            (RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
             ptsToU32 (a.futPtr + 520#64) .full wOpt0 ∗ ptsToU32 (a.futPtr + 524#64) .full wOpt1 ∗
             ptsToU64 (a.futPtr + 528#64) .full p.timestamp ∗ ptsToU32 (a.futPtr + 536#64) .full p.signedPreKeyId ∗
             ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
               ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) -∗
              OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some p))) ⊢
            ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
              ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
              ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) ∗
             ((RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full p.baseKey ∗
               ptsToU32 ((a.futPtr + 0x1f0#64) + 24#64) .full wOpt0 ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 28#64) .full wOpt1 ∗
               ptsToU64 ((a.futPtr + 0x1f0#64) + 32#64) .full p.timestamp ∗ ptsToU32 ((a.futPtr + 0x1f0#64) + 40#64) .full p.signedPreKeyId) -∗
              OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some p))))
          (sepImp_mp_swap _ _)
      ipm have hcl_ppk consuming [ho_data, ho_blk] by
        (show (ptsTo oPpk .full p.baseKey ∗ m.Block oPpk p.baseKey.length) ⊢
            ClonedOptPpkParts m.Block (BitVec.ofNat 64 p.baseKey.length) oPpk p.timestamp wOpt0 wOpt1 p.signedPreKeyId (some p) by
          dsimp only [ClonedOptPpkParts]
          refine Entails.trans ?_ (sepExists_intro _ padOpt)
          exact Entails.trans (clonedVecParts_nonempty h0 hlt63 ho_nz ho_bnd)
            (pure_sepConj_intro_left ⟨hpadOpt_len, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl))
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 p.baseKey.length)
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ oPpk
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ p.timestamp
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ srcBuf
      ipm have hk5 consuming [hk4] by AtomSep.sepForall_elim _ wOpt0
      ipm have hk6 consuming [hk5] by AtomSep.sepForall_elim _ wOpt1
      ipm have hk7 consuming [hk6] by AtomSep.sepForall_elim _ p.signedPreKeyId
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk7
      ipm exit
      have hm20 := ptsToU32_pair_eq (ab 0 + 0x20#64) wOpt0 wOpt1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm20
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64, ptsToU32]
      simp only [h0, ↓reduceIte, ↓reduceDIte]
      rw [← hm20]; dsimp only [ptsToU32]
      sep_cancel

private theorem mdp_clone_pkp {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (pkp : Option ProtoPendingKyberData) (ppkWCap lenRcs v21 rcOut : BitVec 64) (pa sa : Nat)
    (hpkp_bnd : match pkp with | none => True | some k => k.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hpa : optPendingKyberClonePhysCost pkp ≤ pa) (hsa : optPendingKyberCloneSlotsCost pkp ≤ sa) :
    (OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full pkp ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 4 ∗
     PoolHeap pa sa ∗
     (∀ₛ (pkpWCap pkpWBuf v21' : BitVec 64) (pkpWId : BitVec 32),
       (OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full pkp ∗
        ptsToU64 (ab 0) .full pkpWBuf ∗ ptsToU32 (ab 0 + 0x18#64) .full pkpWId ∗
        ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId pkp ∗
        PoolHeap (pa - optPendingKyberClonePhysCost pkp) (sa - optPendingKyberCloneSlotsCost pkp)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 286
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
           .int .w64 (ab 0 + 0x220#64), .int .w64 lenRcs, .int .w64 (ab 0 + 3216#64),
           .int .w64 v21', .int .w64 pkpWCap, .int .w64 rcOut])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 280
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
       .int .w64 (ab 0 + 0x220#64), .int .w64 lenRcs, .int .w64 (ab 0 + 3216#64),
       .int .w64 v21, .int .w64 rcOut] := by
  ipm enter as [hpkp, hu00, hu18, hhp, hk]
  cases pkp with
  | none =>
    ipm have hpkp_u consuming [hpkp] by
      (by dsimp only [OptPendingKyberOwn]; exact Entails.rfl :
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ⊢
        ∃ₛ tail : List (BitVec 8), ⌜(a.futPtr + 0x220#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
          ptsToU64 (a.futPtr + 0x220#64) .full vecNoneNicheWord ∗ ptsTo ((a.futPtr + 0x220#64) + 8#64) .full tail)
    ipm have ⟨pure tKyb, pure hpkp_p, hcap_pts, ht24⟩ from hyp hpkp_u
    rcases hpkp_p with ⟨h220_32, ht24_len⟩
    v5_ipm_do prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm goal apply by mdp_materialize_post (ab 0) 8
    ipm goal split left [hu00]; · ipm goal exact hu00
    ipm intro pure bs00; ipm intro pure hbs00; ipm intro h00
    ipm goal apply by mdp_materialize_post (ab 0 + 0x18#64) 4
    ipm goal split left [hu18]; · ipm goal exact hu18
    ipm intro pure bs18; ipm intro pure hbs18; ipm intro h18
    ipm have hpkp_back consuming [hcap_pts, ht24] by
      (show (ptsToU64 (a.futPtr + 0x220#64) .full vecNoneNicheWord ∗
          ptsTo ((a.futPtr + 0x220#64) + 8#64) .full tKyb) ⊢
          OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none by
        dsimp only [OptPendingKyberOwn]
        refine Entails.trans ?_ (sepExists_intro _ tKyb)
        exact pure_sepConj_intro_left ⟨h220_32, ht24_len⟩ Entails.rfl)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ vecNoneNicheWord
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ (word64OfBytesLE bs00 0)
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ v21
    ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ (word32OfBytesLE bs18 0)
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk4
    ipm exit
    rw [word_self_bytes64 bs00 hbs00, word_self_bytes32 bs18 hbs18]
    dsimp only [ClonedOptPkpParts, optPendingKyberClonePhysCost, optPendingKyberCloneSlotsCost]
    rw [pure_eq_emp (rfl : vecNoneNicheWord = vecNoneNicheWord), emp_sepConj, Nat.sub_zero, Nat.sub_zero]
    sep_cancel
  | some k =>
    dsimp only [optPendingKyberClonePhysCost, optPendingKyberCloneSlotsCost] at *
    ipm have hpkp_u consuming [hpkp] by
      (by dsimp only [OptPendingKyberOwn]; exact Entails.rfl :
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some k) ⊢
        ∃ₛ pad : List (BitVec 8), ⌜(a.futPtr + 0x220#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext ∗
          ptsToU32 ((a.futPtr + 0x220#64) + 24#64) .full k.preKeyId ∗
          ptsTo ((a.futPtr + 0x220#64) + 28#64) .full pad)
    ipm have ⟨pure padKyb, pure hpkp_p, hvec, hkid, hpad⟩ from hyp hpkp_u
    rcases hpkp_p with ⟨h220_32, hpad_len⟩
    ipm have hkid' consuming [hkid] by
      Entails.of_eq (by rw [show (a.futPtr + 0x220#64) + 24#64 = a.futPtr + 568#64 by bv_omega] :
        ptsToU32 ((a.futPtr + 0x220#64) + 24#64) .full k.preKeyId = ptsToU32 (a.futPtr + 568#64) .full k.preKeyId)
    by_cases h0 : k.ciphertext.length = 0
    · ipm have hpk consuming [hvec] by peek_rustVecU8_cap_len m.Block (a.futPtr + 0x220#64) k.ciphertext
      ipm have ⟨pure cap, pure hcap63, hcap_pts, hlen_pts, hvwand⟩ from hyp hpk
      ipm have hlen' consuming [hlen_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x220#64) + 16#64 = a.futPtr + 560#64 by bv_omega, h0] :
          ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) = ptsToU64 (a.futPtr + 560#64) .full 0#64)
      v5_ipm_do prog_steps_block
      rw [ofNat64_add_one_ne_zero hcap63]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      ipm have hlen_back consuming [hlen'] by
        Entails.of_eq (by rw [show (a.futPtr + 0x220#64) + 16#64 = a.futPtr + 560#64 by bv_omega, h0] :
          ptsToU64 (a.futPtr + 560#64) .full 0#64 = ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length))
      ipm have hvec_back consuming [hcap_pts, hlen_back, hvwand] by
        Entails.trans (by sep_perm :
          (ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) ∗
           ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length)) -∗
             RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext)) ⊢
          ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length)) ∗
           ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length)) -∗
             RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext)))
          (sepImp_mp_swap _ _)
      ipm have hpkp_back consuming [hvec_back, hkid', hpad] by
        (show (RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext ∗
            ptsToU32 (a.futPtr + 568#64) .full k.preKeyId ∗
            ptsTo ((a.futPtr + 0x220#64) + 28#64) .full padKyb) ⊢
            OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some k) by
          dsimp only [OptPendingKyberOwn]
          rw [show (a.futPtr + 0x220#64) + 24#64 = a.futPtr + 568#64 by bv_omega]
          refine Entails.trans ?_ (sepExists_intro _ padKyb)
          exact pure_sepConj_intro_left ⟨h220_32, hpad_len⟩ Entails.rfl)
      have hnil : k.ciphertext = [] := List.eq_nil_of_length_eq_zero h0
      have hcl_pkp : emp ⊢ ClonedOptPkpParts m.Block 0#64 1#64 k.preKeyId (some k) := by
        dsimp only [ClonedOptPkpParts]
        exact pure_sepConj_intro_left ⟨by rw [h0], rfl⟩ (hnil ▸ clonedVecParts_empty m.Block)
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 0#64
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ 1#64
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ v21
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ k.preKeyId
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk4
      ipm exit
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hcl_pkp) ?_)
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64, ptsToU32]
      simp only [h0, Nat.sub_zero, ↓reduceIte, ↓reduceDIte]
      sep_cancel
    · have hlt63 : k.ciphertext.length < 2 ^ 63 := Nat.lt_of_le_of_lt hpkp_bnd max_malloc_req_lt_pow63
      have hnz : (BitVec.ofNat 64 k.ciphertext.length == 0#64) = false :=
        beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
      ipm have hunp consuming [hvec] by unpack_rustVecU8_full m.Block (a.futPtr + 0x220#64) k.ciphertext h0
      ipm have ⟨pure cap, pure srcBuf, pure hvp, hcap_pts, hbuf_pts, hlen_pts, hdata, hvwand⟩ from hyp hunp
      rcases hvp with ⟨hcap63, hbufBnd⟩
      ipm have hbuf' consuming [hbuf_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x220#64) + 8#64 = a.futPtr + 552#64 by bv_omega] :
          ptsToU64 ((a.futPtr + 0x220#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 552#64) .full srcBuf)
      ipm have hlen' consuming [hlen_pts] by
        Entails.of_eq (by rw [show (a.futPtr + 0x220#64) + 16#64 = a.futPtr + 560#64 by bv_omega] :
          ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) =
          ptsToU64 (a.futPtr + 560#64) .full (BitVec.ofNat 64 k.ciphertext.length))
      v5_ipm_do prog_steps_block
      rw [ofNat64_add_one_ne_zero hcap63]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
        ipm frame
      ipm intro hshim_post
      v5_ipm_do prog_steps
      have hpa1 : mallocPhysCost k.ciphertext.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
      have hsa1 : mallocSlotsCost k.ciphertext.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
      mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool k.ciphertext.length 1 pa sa, mdpAllocSpec, [hhp] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, rfl, by omega, hpkp_bnd, by omega, by omega, hpa1, hsa1⟩
        · ipm frame
      ipm intro pure oPkp; ipm intro halloc_post
      ipm have ⟨pure ho_p, ho_u, ho_blk, hhp'⟩ from hyp halloc_post
      rcases ho_p with ⟨ho_nz, _, ho_bnd⟩
      v5_ipm_do prog_steps
      rw [beq_eq_false_iff_ne.mpr ho_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps)
      have hlen64 : (BitVec.ofNat 64 k.ciphertext.length).toNat = k.ciphertext.length := ofNat64_toNat (by omega)
      mdp_exec 0, 3, 3, 1, E.memcpyOk .full k.ciphertext, memcpyUninitSpec, [ho_u, hdata] by
        ipm goal split left []
        · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
        · ipm frame
      ipm intro pure rmem; ipm intro hmem_post
      ipm have [ho_data, hdata_back, pure _] from hyp hmem_post
      mdp_step_ops
      ipm have hvec_back consuming [hcap_pts, hbuf', hlen', hdata_back, hvwand] by
        Entails.trans (by
          rw [show (a.futPtr + 0x220#64) + 8#64 = a.futPtr + 552#64 by bv_omega,
              show (a.futPtr + 0x220#64) + 16#64 = a.futPtr + 560#64 by bv_omega]
          sep_perm :
            (ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
             ptsToU64 (a.futPtr + 552#64) .full srcBuf ∗
             ptsToU64 (a.futPtr + 560#64) .full (BitVec.ofNat 64 k.ciphertext.length) ∗
             ptsTo srcBuf .full k.ciphertext ∗
             ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 ((a.futPtr + 0x220#64) + 8#64) .full srcBuf ∗
               ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) ∗
               ptsTo srcBuf .full k.ciphertext) -∗ RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext)) ⊢
            ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 ((a.futPtr + 0x220#64) + 8#64) .full srcBuf ∗
              ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) ∗
              ptsTo srcBuf .full k.ciphertext) ∗
             ((ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 cap) ∗
               ptsToU64 ((a.futPtr + 0x220#64) + 8#64) .full srcBuf ∗
               ptsToU64 ((a.futPtr + 0x220#64) + 16#64) .full (BitVec.ofNat 64 k.ciphertext.length) ∗
               ptsTo srcBuf .full k.ciphertext) -∗ RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext)))
          (sepImp_mp_swap _ _)
      ipm have hpkp_back consuming [hvec_back, hkid', hpad] by
        (show (RustVecU8Own m.Block (a.futPtr + 0x220#64) .full k.ciphertext ∗
            ptsToU32 (a.futPtr + 568#64) .full k.preKeyId ∗
            ptsTo ((a.futPtr + 0x220#64) + 28#64) .full padKyb) ⊢
            OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some k) by
          dsimp only [OptPendingKyberOwn]
          rw [show (a.futPtr + 0x220#64) + 24#64 = a.futPtr + 568#64 by bv_omega]
          refine Entails.trans ?_ (sepExists_intro _ padKyb)
          exact pure_sepConj_intro_left ⟨h220_32, hpad_len⟩ Entails.rfl)
      ipm have hcl_pkp consuming [ho_data, ho_blk] by
        (show (ptsTo oPkp .full k.ciphertext ∗ m.Block oPkp k.ciphertext.length) ⊢
            ClonedOptPkpParts m.Block (BitVec.ofNat 64 k.ciphertext.length) oPkp k.preKeyId (some k) by
          dsimp only [ClonedOptPkpParts]
          exact Entails.trans (clonedVecParts_nonempty h0 hlt63 ho_nz ho_bnd)
            (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 k.ciphertext.length)
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ oPkp
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ srcBuf
      ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ k.preKeyId
      dsimp only [mdpWpBlock] at *
      ipm goal apply hyp hk4
      ipm exit
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64, ptsToU32]
      simp only [h0, ↓reduceIte, ↓reduceDIte]
      sep_cancel

theorem mdp_clone_stage2_opts {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (sd : ProtoSessionData) (rcOut v21 v22 : BitVec 64) (pa sa : Nat)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage2OptsPhys sd ≤ pa) (hsa : stage2OptsSlots sd ≤ sa) :
    (OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
     OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
     ptsToUninit (ab 0 + 0x18#64) 4 ∗ ptsToUninit (ab 0 + 0x1c#64) 4 ∗ ptsToUninit (ab 0 + 0x20#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf v21' : BitVec 64)
         (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32),
       (OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 (ab 0) .full pkpWBuf ∗ ptsToU64 (ab 0 + 0x08#64) .full ppkWTs ∗
        ptsToU64 (ab 0 + 0x10#64) .full ppkWBuf ∗ ptsToU32 (ab 0 + 0x18#64) .full pkpWId ∗
        ptsToU32 (ab 0 + 0x1c#64) .full ppkWSpk ∗
        ptsTo (ab 0 + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ∗
        PoolHeap (pa - stage2OptsPhys sd) (sa - stage2OptsSlots sd)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 286
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
           .int .w64 (ab 0 + 0x220#64), .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (ab 0 + 3216#64), .int .w64 v21', .int .w64 pkpWCap, .int .w64 rcOut])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 273
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
       .int .w64 (BitVec.ofNat 64 sd.receiverChains.length), .int .w64 (ab 0 + 3216#64),
       .int .w64 v21, .int .w64 v22, .int .w64 rcOut] := by
  have hppk_bnd := hcl_bnd.2.2.2.2.2.2.1
  have hpkp_bnd := hcl_bnd.2.2.2.2.2.2.2.1
  dsimp only [stage2OptsPhys, stage2OptsSlots] at hpa hsa
  ipm enter as [hppk, hpkp, hu00, hu08, hu10, hu18, hu1c, hu20, hhp, hk]
  ipm goal apply by
    mdp_clone_ppk E hpool ab retPost tailPost a sd.pendingPreKey
      (BitVec.ofNat 64 sd.receiverChains.length) v21 v22 rcOut pa sa hppk_bnd (by omega) (by omega)
  ipm goal split left [hppk]; · ipm goal exact hppk
  ipm goal split left [hu08]; · ipm goal exact hu08
  ipm goal split left [hu10]; · ipm goal exact hu10
  ipm goal split left [hu1c]; · ipm goal exact hu1c
  ipm goal split left [hu20]; · ipm goal exact hu20
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure ppkWCap; ipm intro pure ppkWBuf; ipm intro pure ppkWTs; ipm intro pure v21_1
  ipm intro pure ppkWOpt0; ipm intro pure ppkWOpt1; ipm intro pure ppkWSpk; ipm intro h1
  ipm have [hppk, h08, h10, h1c, h20, hcl_ppk, hhp] from hyp h1
  ipm goal apply by
    mdp_clone_pkp E hpool ab retPost tailPost a sd.pendingKyberPreKey
      ppkWCap (BitVec.ofNat 64 sd.receiverChains.length) v21_1 rcOut
      (pa - optPendingPreKeyClonePhysCost sd.pendingPreKey)
      (sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey) hpkp_bnd (by omega) (by omega)
  ipm goal split left [hpkp]; · ipm goal exact hpkp
  ipm goal split left [hu00]; · ipm goal exact hu00
  ipm goal split left [hu18]; · ipm goal exact hu18
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure pkpWCap; ipm intro pure pkpWBuf; ipm intro pure v21'; ipm intro pure pkpWId; ipm intro h2
  ipm have [hpkp, h00, h18, hcl_pkp, hhp] from hyp h2
  ipm have hhp_final consuming [hhp] by
    Entails.of_eq (by
      dsimp only [stage2OptsPhys, stage2OptsSlots]; rw [Nat.sub_sub, Nat.sub_sub] :
      PoolHeap (pa - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey)
               (sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) =
      PoolHeap (pa - stage2OptsPhys sd) (sa - stage2OptsSlots sd))
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ ppkWCap
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ ppkWBuf
  ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ ppkWTs
  ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ pkpWCap
  ipm have hk5 consuming [hk4] by AtomSep.sepForall_elim _ pkpWBuf
  ipm have hk6 consuming [hk5] by AtomSep.sepForall_elim _ v21'
  ipm have hk7 consuming [hk6] by AtomSep.sepForall_elim _ ppkWOpt0
  ipm have hk8 consuming [hk7] by AtomSep.sepForall_elim _ ppkWOpt1
  ipm have hk9 consuming [hk8] by AtomSep.sepForall_elim _ ppkWSpk
  ipm have hk10 consuming [hk9] by AtomSep.sepForall_elim _ pkpWId
  ipm goal apply hyp hk10
  ipm frame

/-! ## 3. Stage 2 Vectors (`b286 → b290 → b294`) -/

private theorem mdp_clone_alice {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (sd : ProtoSessionData) (ppkWCap lenRcs v21 pkpWCap rcOut : BitVec 64) (pa sa : Nat)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost sd.aliceBaseKey ≤ pa) (hsa : vecU8CloneSlotsCost sd.aliceBaseKey ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
     ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) ∗
     ptsToUninit (ab 0 + 0x28#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (oAlice v21' : BitVec 64) (v8 : BitVec 128),
       (⌜v8.truncate 64 = regIdWord sd⌝ ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) ∗
        ptsToU64 (ab 0 + 0x28#64) .full lenRcs ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        PoolHeap (pa - vecU8ClonePhysCost sd.aliceBaseKey) (sa - vecU8CloneSlotsCost sd.aliceBaseKey)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 290
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
           .int .w64 ppkWCap, .int .w64 (ab 0 + 3216#64),
           .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .int .w64 v21',
           .int .w64 pkpWCap, .int .w64 oAlice, .int .w64 rcOut, .v128 v8])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 286
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
       .int .w64 (ab 0 + 0x220#64), .int .w64 lenRcs, .int .w64 (ab 0 + 3216#64),
       .int .w64 v21, .int .w64 pkpWCap, .int .w64 rcOut] := by
  ipm enter as [hvec, hreg, hu28, hhp, hk]
  by_cases h0 : sd.aliceBaseKey.length = 0
  · ipm have hpk consuming [hvec] by peek_rustVecU8_len m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x158#64) + 16#64 = a.futPtr + 360#64 by bv_omega, h0] :
        ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) =
        ptsToU64 (a.futPtr + 360#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0x158#64) + 16#64 = a.futPtr + 360#64 by bv_omega, h0] :
        ptsToU64 (a.futPtr + 360#64) .full 0#64 =
        ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length))
    ipm have [hvec_back, hcl] consuming [hlen_back, hvwand] by
      repack_vec_empty m.Block (a.futPtr + 0x158#64) h0
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 1#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v21
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ (BitVec.zeroExtend 128 (regIdWord sd))
    dsimp only [mdpWpBlock] at *
    rw [h0]; ipm goal apply hyp hk3
    ipm goal split left []
    · ipm goal pure; bv_solve
    · ipm exit
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
      simp only [h0, Nat.sub_zero, ↓reduceIte]
      sep_cancel
  · have hlt63 : sd.aliceBaseKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt ha_max max_malloc_req_lt_pow63
    have hnz : (BitVec.ofNat 64 sd.aliceBaseKey.length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hvec] by unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey h0
    ipm have ⟨pure srcBuf, pure hbufBnd, hbuf, hlen, hdata, hvwand⟩ from hyp hunp
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0x158#64) + 8#64 = a.futPtr + 352#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x158#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 352#64) .full srcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x158#64) + 16#64 = a.futPtr + 360#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) =
        ptsToU64 (a.futPtr + 360#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    rename_i v8_1 hv8_1
    have hpa1 : mallocPhysCost sd.aliceBaseKey.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
    have hsa1 : mallocSlotsCost sd.aliceBaseKey.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool sd.aliceBaseKey.length 1 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, ha_max, by omega, by omega, hpa1, hsa1⟩
      · ipm frame
    ipm intro pure oAlice; ipm intro halloc_post
    ipm have ⟨pure ho_p, ho_u, ho_blk, hhp'⟩ from hyp halloc_post
    rcases ho_p with ⟨ho_nz, _, ho_bnd⟩
    v5_ipm_do prog_steps
    rename_i v8_2 hv8_2
    rw [beq_eq_false_iff_ne.mpr ho_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen64 : (BitVec.ofNat 64 sd.aliceBaseKey.length).toNat = sd.aliceBaseKey.length := ofNat64_toNat (by omega)
    mdp_exec 0, 3, 3, 1, E.memcpyOk .full sd.aliceBaseKey, memcpyUninitSpec, [ho_u, hdata] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
      · ipm frame
    ipm intro pure rmem; ipm intro hmem_post
    ipm have [ho_data, hdata_back, pure _] from hyp hmem_post
    mdp_step_ops
    rename_i v8_3 hv8_3
    ipm have [hvec_back, hcl] consuming [hbuf', hlen', hdata_back, hvwand, ho_data, ho_blk] by
      Entails.trans (by
        rw [show (a.futPtr + 0x158#64) + 8#64 = a.futPtr + 352#64 by bv_omega,
            show (a.futPtr + 0x158#64) + 16#64 = a.futPtr + 360#64 by bv_omega]
        sep_perm :
          (ptsToU64 (a.futPtr + 352#64) .full srcBuf ∗
           ptsToU64 (a.futPtr + 360#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
           ptsTo srcBuf .full sd.aliceBaseKey ∗
           ((ptsToU64 ((a.futPtr + 0x158#64) + 8#64) .full srcBuf ∗
             ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
             ptsTo srcBuf .full sd.aliceBaseKey) -∗
             RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey) ∗
           ptsTo oAlice .full sd.aliceBaseKey ∗ m.Block oAlice sd.aliceBaseKey.length) ⊢
          (ptsToU64 ((a.futPtr + 0x158#64) + 8#64) .full srcBuf ∗
           ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
           ptsTo srcBuf .full sd.aliceBaseKey) ∗
          ((ptsToU64 ((a.futPtr + 0x158#64) + 8#64) .full srcBuf ∗
            ptsToU64 ((a.futPtr + 0x158#64) + 16#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
            ptsTo srcBuf .full sd.aliceBaseKey) -∗
            RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey) ∗
          ptsTo oAlice .full sd.aliceBaseKey ∗ m.Block oAlice sd.aliceBaseKey.length)
        (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) srcBuf oAlice h0 hlt63 ho_nz ho_bnd)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ oAlice
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ srcBuf
    ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ v8_3
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk3
    ipm goal split left []
    · ipm goal pure; rw [hv8_3, hv8_2, hv8_1]; bv_solve
    · ipm exit
      dsimp only [Val.encodeLE, Val.asInt, vecU8ClonePhysCost, vecU8CloneSlotsCost, ptsToU64]
      simp only [h0, ↓reduceIte]
      sep_cancel

private theorem mdp_clone_pq {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (bs : List (BitVec 8))
    (ppkWCap lenAlice v21 pkpWCap oAlice rcOut : BitVec 64) (v8 : BitVec 128) (pa sa : Nat)
    (hpq_max : bs.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost bs ≤ pa) (hsa : vecU8CloneSlotsCost bs ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bs ∗
     PoolHeap pa sa ∗
     (∀ₛ (oPq : BitVec 64) (v8' : BitVec 128),
       (⌜v8'.truncate 64 = v8.truncate 64⌝ ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bs ∗
        ClonedVecParts m.Block oPq bs ∗
        PoolHeap (pa - vecU8ClonePhysCost bs) (sa - vecU8CloneSlotsCost bs)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 294
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (ab 0 + 0x220#64), .int .w64 ppkWCap, .int .w64 (ab 0 + 3216#64),
           .int .w64 lenAlice, .int .w64 oPq, .int .w64 pkpWCap, .int .w64 oAlice,
           .int .w64 rcOut, .v128 v8'])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 290
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x220#64),
       .int .w64 ppkWCap, .int .w64 (ab 0 + 3216#64), .int .w64 lenAlice, .int .w64 v21,
       .int .w64 pkpWCap, .int .w64 oAlice, .int .w64 rcOut, .v128 v8] := by
  ipm enter as [hvec, hhp, hk]
  by_cases h0 : bs.length = 0
  · ipm have hpk consuming [hvec] by peek_rustVecU8_len m.Block (a.futPtr + 0x170#64) bs
    ipm have [hlen, hvwand] from hyp hpk
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x170#64) + 16#64 = a.futPtr + 384#64 by bv_omega, h0] :
        ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length) = ptsToU64 (a.futPtr + 384#64) .full 0#64)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    ipm have hlen_back consuming [hlen'] by
      Entails.of_eq (by rw [show (a.futPtr + 0x170#64) + 16#64 = a.futPtr + 384#64 by bv_omega, h0] :
        ptsToU64 (a.futPtr + 384#64) .full 0#64 = ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length))
    ipm have [hvec_back, hcl] consuming [hlen_back, hvwand] by
      repack_vec_empty m.Block (a.futPtr + 0x170#64) h0
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ 1#64
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v8
    dsimp only [mdpWpBlock] at *
    rw [h0]; ipm goal apply hyp hk2
    ipm goal split left []
    · ipm goal pure; rfl
    · ipm exit
      dsimp only [vecU8ClonePhysCost, vecU8CloneSlotsCost]
      simp only [h0, Nat.sub_zero, ↓reduceIte]
      sep_cancel
  · have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hpq_max max_malloc_req_lt_pow63
    have hnz : (BitVec.ofNat 64 bs.length == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by omega) (by omega))
    ipm have hunp consuming [hvec] by unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) bs h0
    ipm have ⟨pure srcBuf, pure hbufBnd, hbuf, hlen, hdata, hvwand⟩ from hyp hunp
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by rw [show (a.futPtr + 0x170#64) + 8#64 = a.futPtr + 376#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x170#64) + 8#64) .full srcBuf = ptsToU64 (a.futPtr + 376#64) .full srcBuf)
    ipm have hlen' consuming [hlen] by
      Entails.of_eq (by rw [show (a.futPtr + 0x170#64) + 16#64 = a.futPtr + 384#64 by bv_omega] :
        ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length) =
        ptsToU64 (a.futPtr + 384#64) .full (BitVec.ofNat 64 bs.length))
    v5_ipm_do prog_steps_block
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro hshim_post
    v5_ipm_do prog_steps
    rename_i v8_1 hv8_1
    have hpa1 : mallocPhysCost bs.length ≤ pa := by dsimp only [vecU8ClonePhysCost] at hpa; simp [h0] at hpa; exact hpa
    have hsa1 : mallocSlotsCost bs.length ≤ sa := by dsimp only [vecU8CloneSlotsCost] at hsa; simp [h0] at hsa; exact hsa
    mdp_exec 15, 14, 2, 1, mdp_pool_alloc_ok hpool bs.length 1 pa sa, mdpAllocSpec, [hhp] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by omega, hpq_max, by omega, by omega, hpa1, hsa1⟩
      · ipm frame
    ipm intro pure oPq; ipm intro halloc_post
    ipm have ⟨pure ho_p, ho_u, ho_blk, hhp'⟩ from hyp halloc_post
    rcases ho_p with ⟨ho_nz, _, ho_bnd⟩
    v5_ipm_do prog_steps
    rename_i v8_2 hv8_2
    rw [beq_eq_false_iff_ne.mpr ho_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    have hlen64 : (BitVec.ofNat 64 bs.length).toNat = bs.length := ofNat64_toNat (by omega)
    mdp_exec 0, 3, 3, 1, E.memcpyOk .full bs, memcpyUninitSpec, [ho_u, hdata] by
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen64.symm, by omega, by omega⟩
      · ipm frame
    ipm intro pure rmem; ipm intro hmem_post
    ipm have [ho_data, hdata_back, pure _] from hyp hmem_post
    mdp_step_ops
    rename_i v8_3 hv8_3
    ipm have [hvec_back, hcl] consuming [hbuf', hlen', hdata_back, hvwand, ho_data, ho_blk] by
      Entails.trans (by
        rw [show (a.futPtr + 0x170#64) + 8#64 = a.futPtr + 376#64 by bv_omega,
            show (a.futPtr + 0x170#64) + 16#64 = a.futPtr + 384#64 by bv_omega]
        sep_perm :
          (ptsToU64 (a.futPtr + 376#64) .full srcBuf ∗
           ptsToU64 (a.futPtr + 384#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo srcBuf .full bs ∗
           ((ptsToU64 ((a.futPtr + 0x170#64) + 8#64) .full srcBuf ∗
             ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
             RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bs) ∗
           ptsTo oPq .full bs ∗ m.Block oPq bs.length) ⊢
          (ptsToU64 ((a.futPtr + 0x170#64) + 8#64) .full srcBuf ∗
           ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) ∗
          ((ptsToU64 ((a.futPtr + 0x170#64) + 8#64) .full srcBuf ∗
            ptsToU64 ((a.futPtr + 0x170#64) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcBuf .full bs) -∗
            RustVecU8Own m.Block (a.futPtr + 0x170#64) .full bs) ∗
          ptsTo oPq .full bs ∗ m.Block oPq bs.length)
        (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) srcBuf oPq h0 hlt63 ho_nz ho_bnd)
    ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ oPq
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v8_3
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk2
    ipm goal split left []
    · ipm goal pure; rw [hv8_3, hv8_2, hv8_1]
    · ipm exit
      dsimp only [vecU8ClonePhysCost, vecU8CloneSlotsCost]
      simp only [h0, ↓reduceIte]
      sep_cancel

theorem mdp_clone_stage2_vecs {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (sd : ProtoSessionData) (rcOut ppkWCap pkpWCap v21 : BitVec 64) (pa sa : Nat)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage2VecsPhys sd ≤ pa) (hsa : stage2VecsSlots sd ≤ sa) :
    (RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
     RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
     ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
     ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
     ptsToUninit (ab 0 + 0x28#64) 8 ∗
     PoolHeap pa sa ∗
     (∀ₛ (oAlice oPq : BitVec 64) (v8 : BitVec 128),
       (⌜v8.truncate 64 = regIdWord sd⌝ ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        PoolHeap (pa - stage2VecsPhys sd) (sa - stage2VecsSlots sd)) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 294
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (BitVec.ofNat 64 sd.pqRatchetState.length),
           .int .w64 (ab 0 + 0x220#64), .int .w64 ppkWCap, .int .w64 (ab 0 + 3216#64),
           .int .w64 (BitVec.ofNat 64 sd.aliceBaseKey.length), .int .w64 oPq,
           .int .w64 pkpWCap, .int .w64 oAlice, .int .w64 rcOut, .v128 v8])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 286
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 ppkWCap,
       .int .w64 (ab 0 + 0x220#64), .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
       .int .w64 (ab 0 + 3216#64), .int .w64 v21, .int .w64 pkpWCap, .int .w64 rcOut] := by
  rcases hcl_bnd with ⟨_, _, _, _, _, _, _, _, ha_max, hpq_max⟩
  dsimp only [stage2VecsPhys, stage2VecsSlots] at hpa hsa
  have hreg_eq : (ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) =
      ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  ipm enter as [hal, hpq, hremId, hlocId, hu28, hhp, hk]
  ipm have hreg consuming [hremId, hlocId] by Entails.of_eq hreg_eq
  ipm goal apply by
    mdp_clone_alice E hpool ab retPost tailPost a sd ppkWCap (BitVec.ofNat 64 sd.receiverChains.length)
      v21 pkpWCap rcOut pa sa ha_max (by omega) (by omega)
  ipm goal split left [hal]; · ipm goal exact hal
  ipm goal split left [hreg]; · ipm goal exact hreg
  ipm goal split left [hu28]; · ipm goal exact hu28
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure oAlice; ipm intro pure v21_1; ipm intro pure v8_1; ipm intro h1
  ipm have ⟨pure hv8_1, hal, hreg, h28, hcl_al, hhp⟩ from hyp h1
  ipm goal apply by
    mdp_clone_pq E hpool ab retPost tailPost a sd.pqRatchetState ppkWCap
      (BitVec.ofNat 64 sd.aliceBaseKey.length) v21_1 pkpWCap oAlice rcOut v8_1
      (pa - vecU8ClonePhysCost sd.aliceBaseKey) (sa - vecU8CloneSlotsCost sd.aliceBaseKey)
      hpq_max (by omega) (by omega)
  ipm goal split left [hpq]; · ipm goal exact hpq
  ipm goal split left [hhp]; · ipm goal exact hhp
  ipm intro pure oPq; ipm intro pure v8; ipm intro h2
  ipm have ⟨pure hv8_2, hpq, hcl_pq, hhp⟩ from hyp h2
  ipm have [hremId, hlocId] consuming [hreg] by Entails.of_eq hreg_eq.symm
  ipm have hhp_final consuming [hhp] by
    Entails.of_eq (by
      dsimp only [stage2VecsPhys, stage2VecsSlots]; rw [Nat.sub_sub, Nat.sub_sub] :
      PoolHeap (pa - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState)
               (sa - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState) =
      PoolHeap (pa - stage2VecsPhys sd) (sa - stage2VecsSlots sd))
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ oAlice
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ oPq
  ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ v8
  ipm goal apply hyp hk3
  ipm goal split left []
  · ipm goal pure; exact hv8_2.trans hv8_1
  · ipm frame

end

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d
