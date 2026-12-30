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
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 2 (`Cli.HandshakeDecryptPrekey3b2`)

ProofLib V5 proof of `mdp_kpk_opk_b44` (`b44 → ... → b54` on `Ok`, or `→ b78 → b79 → b565` when
`mark_kyber_pre_key_used` returns `Err`), migrated to `v0.92.0 FsTree`, in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2

open Arm64 (FsTree leBytes32 leBytes128 word32OfBytesLE word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  sepConj_emp sepConj_assoc sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro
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
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ProtoSessionData SessionRecordRawOwn
  SignalMessageOwn RustBoxSliceOwn PublicKeyAt IdentityKeyAt
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes PreKeySignalMessageOwn OptPreKeyIdAt OptKyberPayloadOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  removePreKeyFutVtAtom markKyberPreKeyUsedFutVtAtom
  removePreKeyPollAtom markKyberPreKeyUsedPollAtom DynFutureVtableLoaded
  dirUpsert DirValidRead dirGetOpt baseKeysSuffixBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes evalMarkKyberUsed
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  removePreKeySpec markKyberPreKeyUsedSpec boxed16SelfTraitSpec boxed16IdTraitSpec boxed24AddrTraitSpec
  boxed32Ptr3TraitSpec removePreKeyPollSpec markKyberPreKeyUsedPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  leBytes128_word128_exact split_ptsTo_word128 relocHead_speAny
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  boxedFut16Id_to_raw boxedFut32MarkKyber_to_raw vt_slot_remove_opk vt_slot_mark_kpk
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpArgsValid MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps
  mdpRegsOfGprs mdpRegsOfSret ab0_bound mdp_envs_rhs mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_wpBlock_elimBupd_of_pures_load split_ptsTo_word32 forget_ptsTo_len u_merge sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (MdpPkoValid)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  neg3_add3_ne_zero neg2_add2_ne_zero MdpFutDropSite mdp_fut_drop_v5 mdp_store_err_free_pt_b79
)

private def HeldCtx (P : SepProp) : SepProp := P

private theorem u128_pko_eq_4_u32 (p : BitVec 64) {pko20 : List (BitVec 8)} (h : pko20.length = 20) :
    ptsToU128 p .full (word128OfBytesLE pko20 0) =
      (ptsToU32 p .full (word32OfBytesLE pko20 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (pko20.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (pko20.drop 12) 0)) := by
  have h1 : ptsTo p .full (pko20.take 16) = ptsToU128 p .full (word128OfBytesLE pko20 0) := by
    have ht16 : (pko20.take 16).length = 16 := by simp [h]
    dsimp only [ptsToU128]
    have hw128 : word128OfBytesLE (pko20.take 16) 0 = word128OfBytesLE pko20 0 := by
      have e1 := leBytes128_word128_exact ht16
      have e2 : leBytes128 (word128OfBytesLE pko20 0) = pko20.take 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using
        congrArg (fun l => word128OfBytesLE l 0) (e1.trans e2.symm)
    rw [← hw128, leBytes128_word128_exact ht16]
  have h2 : ptsTo p .full (pko20.take 16) =
      (ptsToU32 p .full (word32OfBytesLE pko20 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (pko20.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (pko20.drop 12) 0)) := by
    have hw (k : Nat) (hk : k + 4 ≤ 16) :
        word32OfBytesLE ((pko20.take 16).drop k) 0 = word32OfBytesLE (pko20.drop k) 0 := by
      have heq_take : ((pko20.take 16).drop k).take 4 = (pko20.drop k).take 4 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have e1 : leBytes32 (word32OfBytesLE ((pko20.take 16).drop k) 0) =
          ((pko20.take 16).drop k).take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
      have e2 : leBytes32 (word32OfBytesLE (pko20.drop k) 0) = (pko20.drop k).take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
      simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
        congrArg (fun l => word32OfBytesLE l 0) (e1.trans (heq_take.trans e2.symm))
    rw [split_ptsTo_word32 p (n := 12) (by simp [h]),
        split_ptsTo_word32 (p + 4#64) (n := 8) (by simp [h]),
        split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 4) (by simp [h]),
        split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h])]
    have hnil : List.drop 4 (List.drop 4 (List.drop 4 (List.drop 4 (pko20.take 16)))) = [] := by simp
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show word32OfBytesLE (pko20.take 16) 0 = word32OfBytesLE ((pko20.take 16).drop 0) 0 from rfl,
        hw 0 (by decide), hw 4 (by decide), hw 8 (by decide), hw 12 (by decide), List.drop_zero]
  exact h1.symm.trans h2

local instance instMdpElimBupdBlk33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 33 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 720#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk47 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 47 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 720#64, []), (.bin .add .w64, [6, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk52 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 52 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 684#64, []), (.bin .add .w64, [5, 0])] .w32 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk54 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 54 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 136#64, []), (.bin .add .w64, [5, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk79 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 79 args) :=
  mdp_wpBlock_elimBupd_of_pures_load [] .w128 6 _ (by rfl) (by rfl)

/-! ## 1. `mark_kyber_pre_key_used` & `remove_pre_key` (`b44 → b54` / `b79 → b565`) -/

set_option maxHeartbeats 1000000 in
/-- Steps `b44 → b54` (`+0x02fc → +0x03c0`) when `kyberUsedOpt = none` or `evalMarkKyberUsed`
returns `ok = true` (running `remove_pre_key` when `opkUsedOpt = some opkId`), and exits via
`b78 → b79 → b565` when `evalMarkKyberUsed` returns `ok = false`. -/
theorem mdp_kpk_opk_b44 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {dqCt dqFs : Dfrac}
    {tree : FsTree} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {chKpkOt chKpkLr chOpk : DirChanges}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    {prev : List (List (BitVec 8))} {sd'' : ProtoSessionData}
    {pt pko20 : List (BitVec 8)}
    (ha : MdpArgsValid a) (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hpko : MdpPkoValid kyberUsedOpt opkUsedOpt pko20)
    (hkpk_dom : ∀ kpkId spkId, kyberUsedOpt = some (kpkId, spkId) →
      chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
      DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
      DirValidRead tree lastResortKyberDirBytes chKpkLr
        (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes))
    (hopk_dom : ∀ kpkId spkId opkId,
      kyberUsedOpt = some (kpkId, spkId) → opkUsedOpt = some opkId →
      chOpk.length ≤ 64 ∧
      DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) ∧
      (∃ b rest, dirGetOpt tree.entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) =
        some (b :: rest)))
    (hpa : mallocPhysCost 32 + mallocPhysCost 16 + sops.keyPollPhys + sops.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + mallocSlotsCost 16 + sops.keyPollSlots + sops.pollSlots ≤ sa) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
     RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
     ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
     ptsToUninit (ab 0 + 0x2f0#64) 36 ∗
     ptsToUninit (ab 0 + 0x320#64) 36 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     DirOwn m.Block a.kyberPreKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
     DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
     DirOwn m.Block a.preKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗
     (match kyberUsedOpt with
      | some (kpkId, spkId) =>
        match evalMarkKyberUsed tree.entries chKpkOt chKpkLr kpkId spkId pm.baseKey with
        | (false, chOt', chLr') =>
          ∀ₛ (pa' sa' : Nat) (tail40 : List (BitVec 8)),
            (⌜pa - mallocPhysCost 32 - sops.keyPollPhys ≤ pa' ∧
              sa - mallocSlotsCost 32 - sops.keyPollSlots ≤ sa' ∧
              tail40.length = 40⌝ ∗
             ctx ∗
             MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
             PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
             ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
             ptsToUninit (a.futPtr + 0x280#64) 24 ∗
             ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
             ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
             ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
             ptsToUninit (ab 0 + 0x2f0#64) 36 ∗
             ptsToUninit (ab 0 + 0x320#64) 36 ∗
             ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
             ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
             PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
             DirOwn m.Block a.kyberPreKeyStorePtr
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
             DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
             DirOwn m.Block a.preKeyStorePtr
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost []
        | (true, chOt', chLr') =>
          let chOpk' := match opkUsedOpt with
            | none => chOpk
            | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []
          ∀ₛ (pa' sa' : Nat),
            (⌜pa - mallocPhysCost 32 - mallocPhysCost 16 - sops.keyPollPhys - sops.pollPhys ≤ pa' ∧
              sa - mallocSlotsCost 32 - mallocSlotsCost 16 - sops.keyPollSlots - sops.pollSlots ≤ sa'⌝ ∗
             ctx ∗
             ptsToUninit a.pollSretPtr 48 ∗
             MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
             SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
             RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
             ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
             ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
             ptsToUninit (ab 0 + 0x2f0#64) 36 ∗
             ptsToUninit (ab 0 + 0x320#64) 36 ∗
             ptsToUninit (ab 0 + 0x380#64) 36 ∗
             ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
             PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
             DirOwn m.Block a.kyberPreKeyStorePtr
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
             DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
             DirOwn m.Block a.preKeyStorePtr
               (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk' ∗
             openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
            mdpWpBlock pl ctx m pops sops ab retPost tailPost 54
              [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
               .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
               .int .w64 a.cxPtr]
      | none =>
        ∀ₛ (pa' sa' : Nat),
          (⌜pa - mallocPhysCost 32 - mallocPhysCost 16 - sops.keyPollPhys - sops.pollPhys ≤ pa' ∧
            sa - mallocSlotsCost 32 - mallocSlotsCost 16 - sops.keyPollSlots - sops.pollSlots ≤ sa'⌝ ∗
           ctx ∗
           ptsToUninit a.pollSretPtr 48 ∗
           MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
           SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
           RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
           ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
           ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
           ptsToUninit (ab 0 + 0x2f0#64) 36 ∗
           ptsToUninit (ab 0 + 0x320#64) 36 ∗
           ptsToUninit (ab 0 + 0x380#64) 36 ∗
           ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
           PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
           DirOwn m.Block a.kyberPreKeyStorePtr
             (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
           DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
             (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
           DirOwn m.Block a.preKeyStorePtr
             (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
           openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 54
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
             .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
             .int .w64 a.cxPtr])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 44
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 a.cxPtr] := by
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h1, h2, _⟩; bv_omega
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by decide)
  have hheld_in : ctx ⊢ HeldCtx ctx := Entails.rfl
  have hheld_out : HeldCtx ctx ⊢ ctx := Entails.rfl
  ipm enter as [hctx, hsret, hargs, hrec, hpt, hpko_pts, hu2ac, hst, hu2c8, hu2f0, hu320, hu380, hu3f0, hpm, hot, hlr, hopk, hopen, hfs, hheap, hcont]
  cases kyberUsedOpt with
  | none =>
    rcases hpko with ⟨hpko_len, hw0_eq2⟩
    have hpko_split : ptsTo (a.futPtr + 0x298#64) .full pko20 =
        (ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗ ptsTo (a.futPtr + 0x29c#64) .full (pko20.drop 4)) := by
      rw [split_ptsTo_word32 (a.futPtr + 0x298#64) (n := 16) hpko_len, hw0_eq2,
          show (a.futPtr + 0x298#64) + 4#64 = a.futPtr + 0x29c#64 by bv_solve]
    ipm have [hpko0, hpko_rest] consuming [hpko_pts] by Entails.of_eq hpko_split
    v5_ipm_do prog_steps_block
    -- At b54 (ElimBupd): reclaim a.futPtr + 0x298..0x2ac (20B) and merge with 0x2ac (20B) -> 0x28
    ipm update hu298_4 consuming [hpko0] by u_reclaim4 _ _
    ipm update hu29c_16 consuming [hpko_rest] by forget_ptsTo_len (a.futPtr + 0x29c#64) (pko20.drop 4) 16 (by simp [hpko_len])
    ipm have hu298_40 consuming [hu298_4, hu29c_16, hu2ac] by
      Entails.of_eq (by
        rw [← sepConj_assoc, uninit_merge_off a.futPtr 0x298 4 16 0x29c 20,
            uninit_merge_off a.futPtr 0x298 20 20 0x2ac 0x28] :
        (ptsToUninit (a.futPtr + 0x298#64) 4 ∗ ptsToUninit (a.futPtr + 0x29c#64) 16 ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 20) = ptsToUninit (a.futPtr + 0x298#64) 0x28)
    ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp hk2
    ipm goal split left []
    · ipm goal pure; exact ⟨by omega, by omega⟩
    · ipm frame
  | some p =>
    rcases p with ⟨kpkId, spkId⟩
    rcases hpko with ⟨hpko_len, hopk_pko, hw8_eq1, hw12_kpk, hw16_spk⟩
    have ⟨hch_ot_cap, hch_lr_cap, hv_ot, hv_lr⟩ := hkpk_dom kpkId spkId rfl
    have hw0_ne2 : (word32OfBytesLE pko20 0 - 2#32 == 0#32) = false := by
      cases opkUsedOpt with
      | none => rw [hopk_pko]; decide
      | some _ => rw [hopk_pko.1]; decide
    have hheld_mark_vt :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ (vt_slot_mark_kpk E.hctx))
    change HeldCtx ctx ⊢ HeldCtx ctx ∗ _ at hheld_mark_vt
    have hheld_poll_kpk : HeldCtx ctx ⊢
        HeldCtx ctx ∗ ptsToU64 (pl.atomAddr markKyberPreKeyUsedFutVtAtom.id + 24#64) .discarded
          (pl.atomAddr markKyberPreKeyUsedPollAtom.id) := by
      dsimp only [HeldCtx]
      exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (sepConj_mono_right _ (Entails.trans E.hs.vt_mark_kpk
          (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
    have hpko_split_4 : ptsTo (a.futPtr + 0x298#64) .full pko20 =
        (ptsToU32 (a.futPtr + 0x298#64) .full (word32OfBytesLE pko20 0) ∗
         ptsTo (a.futPtr + 0x29c#64) .full (pko20.drop 4)) := by
      rw [split_ptsTo_word32 (a.futPtr + 0x298#64) (n := 16) hpko_len,
          show (a.futPtr + 0x298#64) + 4#64 = a.futPtr + 0x29c#64 by bv_solve]
    have hpko_q_u32 :
        (ptsToU32 (a.futPtr + 0x298#64) .full (word32OfBytesLE pko20 0) ∗
         ptsTo (a.futPtr + 0x29c#64) .full (pko20.drop 4)) =
        (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
         ptsToU32 (a.futPtr + 0x2a8#64) .full spkId) := by
      rw [← hpko_split_4, split_ptsTo_word128 (a.futPtr + 0x298#64) (n := 4) hpko_len,
          split_ptsTo_word32 ((a.futPtr + 0x298#64) + 16#64) (n := 0) (by simp [hpko_len])]
      have hnil : List.drop 4 (List.drop 16 pko20) = [] := by simp [hpko_len]
      rw [hnil, AtomSep.ptsTo_nil, sepConj_emp, hw16_spk]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have hheld consuming [hctx] by hheld_in
    ipm have [hpko0, hpko_rest] consuming [hpko_pts] by Entails.of_eq hpko_split_4
    -- Step b44 -> b45 (word32OfBytesLE pko20 0 != 2)
    v5_ipm_do prog_steps_block
    rw [hw0_ne2]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Repack pko20 as u128 (0x298) + u32 (0x2a8), split hu2ac (16+4), hu2c8 (8+8)
    ipm have [hpko_q, hpko_spk] consuming [hpko0, hpko_rest] by Entails.of_eq hpko_q_u32
    ipm have [hu2ac_16, hu2bc_4] consuming [hu2ac] by
      Entails.of_eq (uninit_merge_off a.futPtr 0x2ac 16 4 0x2bc 20).symm
    ipm have [hu2c8_8, hu2d0_8] consuming [hu2c8] by
      Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16).symm
    -- Step b45 up to store .w128 at 0x2ac, then split 0x2ac into 4 x u32 for b45's load at 0x2b4!
    v5_ipm_do (prog_enter; prog_steps)
    have h2ac_split : ptsTo (a.futPtr + 0x2ac#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE pko20 0))) =
        (ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0) ∗
         ptsToU32 (a.futPtr + 0x2b0#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
         ptsToU32 (a.futPtr + 0x2b4#64) .full 1#32 ∗
         ptsToU32 (a.futPtr + 0x2b8#64) .full kpkId) := by
      have h := u128_pko_eq_4_u32 (a.futPtr + 0x2ac#64) hpko_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rw [hw8_eq1, hw12_kpk] at h
      exact h
    ipm have [h2ac_w0, h2b0_w1, h2b4_w2, h2b8_kpk] consuming [H] by Entails.of_eq h2ac_split
    -- Unfold MdpArgsBlock and project vt_slot_mark_kpk before finishing b45 -> b46
    ipm have [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] consuming [hargs] by
      (by dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl :
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ⊢ _)
    ipm have [hheld, hvt_mark] consuming [hheld] by hheld_mark_vt
    -- Finish b45 -> b46 up to callInd mark_kpk
    v5_ipm_do prog_steps
    ipm ctx rename H to h2bc_spk
    -- Indirect call: mark_kyber_pre_key_used (cc=7, nA=4, nR=2)
    mdp_ind 7, 4, 2, (E.hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kpkId spkId pa sa),
      markKyberPreKeyUsedSpec, [hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, by bv_solve, by bv_solve, rfl, by omega, by omega⟩
      · ipm frame
    ipm intro pure futK; ipm intro pure vtK; ipm intro hmk_call
    ipm have [pure hvtK_eq, hfutK, hheap1] from hyp hmk_call
    subst hvtK_eq
    mdp_step_ops
    ipm ctx rename H1 to h712_futK
    ipm ctx rename H to h720_vtK
    -- Project poll_mark_kpk fn ptr and unpack PreKeySignalMessageOwn for b18
    ipm have [hheld, hvt_pollK] consuming [hheld] by hheld_poll_kpk
    ipm have ⟨pure pad7Pm, pure hpm_p, hpm_msg, hpm_pk, hpm_ser, hpm_kp, hpm_bk, hpm_ik, hpm_reg, hpm_spk, hpm_ver, hpm_pad⟩ consuming [hpm] by
      (by dsimp only [PreKeySignalMessageOwn]; exact Entails.rfl :
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ⊢ _)
    rcases hpm_p with ⟨hct248, hpad7Pm⟩
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind_sret 1, 2,
      (E.hs.poll_mark_kpk_ok (ab 0 + 0x3f0#64) futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kpkId spkId dqCt dqFs tree chKpkOt chKpkLr pm.baseKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)),
      markKyberPreKeyUsedPollSpec, [hu3f0, hfutK, hot, hlr, hpm_bk, hopen, hfs, hheap1] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, h3f0_al, h3f0_48, hkpk_80, hch_ot_cap, hch_lr_cap, hv_ot, hv_lr, by omega, by omega⟩
      · ipm frame
    rcases hmk_eq : evalMarkKyberUsed tree.entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, chOt', chLr'⟩
    dsimp only
    ipm intro hpollK_post
    ipm have ⟨pure pa2, pure sa2, pure hp2_p, hpollK_res, hfutK1, hot1, hlr1, hpm_bk1, hopen1, hfs1, hheap2⟩ from hyp hpollK_post
    rcases hp2_p with ⟨hpa2, hsa2⟩
    -- Repack PreKeySignalMessageOwn and MdpArgsBlock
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
    ipm have hpm1 consuming [hpm_msg, hpm_pk, hpm_ser, hpm_kp, hpm_bk1, hpm_ik, hpm_reg, hpm_spk, hpm_ver, hpm_pad] by hpm_pack
    have hreclaim_pko40 :
        (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
         ptsToU32 (a.futPtr + 0x2a8#64) .full spkId ∗
         ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0) ∗
         ptsToU32 (a.futPtr + 0x2b0#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
         ptsToU32 (a.futPtr + 0x2b4#64) .full 1#32 ∗
         ptsToU32 (a.futPtr + 0x2b8#64) .full kpkId ∗
         ptsToU32 (a.futPtr + 0x2bc#64) .full spkId) ⊢ |==> ptsToUninit (a.futPtr + 0x298#64) 0x28 := by
      ipm enter as [hq, hs1, hw0, hw1, hw2, hw3, hw4]
      ipm update u0 consuming [hq] by u_reclaim16 _ _
      ipm update u1 consuming [hs1] by u_reclaim4 _ _
      ipm update u2 consuming [hw0] by u_reclaim4 _ _
      ipm update u3 consuming [hw1] by u_reclaim4 _ _
      ipm update u4 consuming [hw2] by u_reclaim4 _ _
      ipm update u5 consuming [hw3] by u_reclaim4 _ _
      ipm update u6 consuming [hw4] by u_reclaim4 _ _
      ipm have u01 consuming [u0, u1] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2a8#64) (m := 16) (n := 4) (k := 20) rfl (by bv_solve)
      ipm have u02 consuming [u01, u2] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2ac#64) (m := 20) (n := 4) (k := 24) rfl (by bv_solve)
      ipm have u03 consuming [u02, u3] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2b0#64) (m := 24) (n := 4) (k := 28) rfl (by bv_solve)
      ipm have u04 consuming [u03, u4] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2b4#64) (m := 28) (n := 4) (k := 32) rfl (by bv_solve)
      ipm have u05 consuming [u04, u5] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2b8#64) (m := 32) (n := 4) (k := 36) rfl (by bv_solve)
      ipm have u06 consuming [u05, u6] by u_merge (p := a.futPtr + 0x298#64) (q := a.futPtr + 0x2bc#64) (m := 36) (n := 4) (k := 0x28) rfl (by bv_solve)
      ipm exit; exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)
    have hargs_pack :
        (ptsToU64 (a.futPtr + 0x70#64) .full a.ctPtr ∗
         ptsToU64 (a.futPtr + 0x78#64) .full a.remoteAddrPtr ∗
         ptsToU64 (a.futPtr + 0x80#64) .full a.localAddrPtr ∗
         ptsToU64 (a.futPtr + 0x88#64) .full a.sessionStorePtr ∗
         ptsToU64 (a.futPtr + 0x90#64) .full (pl.atomAddr ExtDepsStoresLayout.sessionStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0x98#64) .full a.identityStorePtr ∗
         ptsToU64 (a.futPtr + 0xa0#64) .full (pl.atomAddr ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0xa8#64) .full a.preKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0xb0#64) .full (pl.atomAddr ExtDepsStoresLayout.preKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0xb8#64) .full a.signedPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0xc0#64) .full (pl.atomAddr ExtDepsStoresLayout.signedPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0xc8#64) .full a.kyberPreKeyStorePtr ∗
         ptsToU64 (a.futPtr + 0xd0#64) .full (pl.atomAddr ExtDepsStoresLayout.kyberPreKeyStoreVtAtom.id) ∗
         ptsToU64 (a.futPtr + 0xd8#64) .full a.csprngPtr) ⊢ MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
      dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    cases okK with
    | false =>
      have hspe_ent : PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) false ⊢
          ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)),
            ⌜(w0 ≠ resultOkNeg2Word ∧ w0 ≠ (-3#64 : BitVec 64)) ∧ tail40.length = 40⌝ ∗
            ptsToU64 (ab 0 + 0x3f0#64) .full w0 ∗ ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full tail40 ∗
            ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
              PollReadyVecResultOwn m.Block a.pollSretPtr none) := by
        dsimp only [PollReadyUnitResultOwn, PollReadyVecResultOwn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact relocHead_speAny m.Block (ab 0 + 0x3f0#64) a.pollSretPtr hsret48
      ipm have hspe_rel consuming [hpollK_res] by hspe_ent
      ipm have ⟨pure w0, pure tail40, pure hw0_p, h3f0_w0, h3f8_40, hspe_wand⟩ from hyp hspe_rel
      rcases hw0_p with ⟨⟨hw0_ne2, hw0_ne3⟩, ht40⟩
      ipm have h3f8_40 consuming [h3f8_40] by
        Entails.of_eq (by rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_solve] :
          ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full tail40 = ptsTo (ab 0 + 0x3f8#64) .full tail40)
      -- Finish b18 -> b47 (w0 + 3 != 0)
      mdp_step_ops
      have hne3 : (!(w0 + 3#64 == 0#64)) = true := by
        simp [beq_eq_false_iff_ne.mpr (neg3_add3_ne_zero hw0_ne3)]
      rw [hne3]; simp only [↓reduceIte]
      -- At b47 (ElimBupd): convert BoxedFuture32MarkKyberOwn -> BoxedFutRawOwn
      ipm update hfutK_raw consuming [hfutK1] by
        boxedFut32MarkKyber_to_raw m.Block futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kpkId spkId 1#8
      ipm have hctx consuming [hheld] by hheld_out
      ipm goal apply by mdp_fut_drop_v5 .markKpk E ab retPost tailPost a (pa := pa2) (sa := sa2)
        (futPtr := futK) (w23 := w0) (tail40 := tail40) ht40
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [h712_futK]; · ipm goal exact h712_futK
      ipm goal split left [h720_vtK]; · ipm goal exact h720_vtK
      ipm goal split left [hfutK_raw]; · ipm goal exact hfutK_raw
      ipm goal split left [hu2f0]; · ipm goal exact hu2f0
      ipm goal split left [h3f0_w0]; · ipm goal exact h3f0_w0
      ipm goal split left [h3f8_40]; · ipm goal exact h3f8_40
      ipm goal split left [hheap2]; · ipm goal exact hheap2
      ipm intro hdropK
      ipm have [hctx2, hu2c8_2, h2f0_36, hu3f0_2, hheap3] from hyp hdropK
      ipm have hheld_e consuming [hctx2] by hheld_in
      -- Step b51 -> b78 -> b79 (w0 + 2 != 0)
      v5_ipm_do prog_steps_block
      have hne2 : (!(w0 + 2#64 == 0#64)) = true := by
        simp [beq_eq_false_iff_ne.mpr (neg2_add2_ne_zero hw0_ne2)]
      rw [hne2]; simp only [↓reduceIte]
      v5_ipm_do prog_steps_block
      -- At b79 (ElimBupd): reclaim pko40 and repack MdpArgsBlock, then call 3b1.mdp_store_err_free_pt_b79
      ipm update hu298_40 consuming [hpko_q, hpko_spk, h2ac_w0, h2b0_w1, h2b4_w2, h2b8_kpk, h2bc_spk] by
        hreclaim_pko40
      ipm have hargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by hargs_pack
      ipm goal apply by mdp_store_err_free_pt_b79 E ab retPost tailPost a (pa := pa2) (sa := sa2)
        (errScratchPtr := ab 0 + 0x2f0#64) (w22 := (word32OfBytesLE tail40 0).zeroExtend 64) (w0 := w0)
        (pt := pt) (tail40 := tail40) (prev := prev) (curr := some sd'') ht40 (by bv_solve)
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [hpt]; · ipm goal exact hpt
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hst]; · ipm goal exact hst
      ipm goal split left [h2f0_36]; · ipm goal exact h2f0_36
      ipm goal split left [hu380]; · ipm goal exact hu380
      ipm goal split left [hheap3]; · ipm goal exact hheap3
      ipm intro herr_post
      ipm have [hrec_u, hpt_u, hs0, hs8, hst1, hu2f0_2, h380_36, hheap4] from hyp herr_post
      ipm have hs0_8 consuming [hs0, hs8] by
        (Entails.rfl : (ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) ⊢ _)
      ipm have hsret_err consuming [hs0_8, hspe_wand] by sepImp_mp_swap _ _
      ipm have hctx_e consuming [hheld_e] by hheld_out
      ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa2
      ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
      ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ tail40
      ipm goal apply hyp hk3
      ipm goal split left []
      · ipm goal pure; exact ⟨by omega, by omega, ht40⟩
      · ipm frame
    | true =>
      have hunit_ent : PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) true ⊢
          ∃ₛ tail40 : List (BitVec 8), ⌜(ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
            ptsToU64 (ab 0 + 0x3f0#64) .full (-2#64) ∗ ptsTo (ab 0 + 0x3f8#64) .full tail40 := by
        dsimp only [PollReadyUnitResultOwn]; simp only [↓reduceIte, resultOkNeg2Word,
          show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_solve]
        exact Entails.rfl
      ipm have ⟨pure tail40, pure hunit_p, h3f0_w0, h3f8_40⟩ consuming [hpollK_res] by hunit_ent
      rcases hunit_p with ⟨_, ht40⟩
      -- Finish b18 -> b47 (-2 + 3 != 0)
      mdp_step_ops
      simp only [show (!(-2#64 + 3#64 == 0#64)) = true by decide, ↓reduceIte]
      -- At b47 (ElimBupd): convert BoxedFuture32MarkKyberOwn -> BoxedFutRawOwn
      ipm update hfutK_raw consuming [hfutK1] by
        boxedFut32MarkKyber_to_raw m.Block futK a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kpkId spkId 1#8
      ipm have hctx consuming [hheld] by hheld_out
      ipm goal apply by mdp_fut_drop_v5 .markKpk E ab retPost tailPost a (pa := pa2) (sa := sa2)
        (futPtr := futK) (w23 := -2#64) (tail40 := tail40) ht40
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [h712_futK]; · ipm goal exact h712_futK
      ipm goal split left [h720_vtK]; · ipm goal exact h720_vtK
      ipm goal split left [hfutK_raw]; · ipm goal exact hfutK_raw
      ipm goal split left [hu2f0]; · ipm goal exact hu2f0
      ipm goal split left [h3f0_w0]; · ipm goal exact h3f0_w0
      ipm goal split left [h3f8_40]; · ipm goal exact h3f8_40
      ipm goal split left [hheap2]; · ipm goal exact hheap2
      ipm intro hdropK
      ipm have [hctx2, hu2c8_2, h2f0_36, hu3f0_2, hheap3] from hyp hdropK
      ipm have hheld2 consuming [hctx2] by hheld_in
      -- Step b51 -> b52 (-2 + 2 == 0)
      v5_ipm_do prog_steps_block
      simp only [show (!(-2#64 + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
      -- At b52 (ElimBupd): reclaim ab 0 + 0x2f0 (36B)
      ipm have h2f0_36 consuming [h2f0_36] by
        (Entails.rfl : ptsTo (ab 0 + MdpFutDropSite.markKpk.dstOff) .full (tail40.drop 4) ⊢
          ptsTo (ab 0 + 0x2f0#64) .full (tail40.drop 4))
      ipm update hu2f0_2 consuming [h2f0_36] by forget_ptsTo_len (ab 0 + 0x2f0#64) (tail40.drop 4) 36 (by simp [ht40])
      cases opkUsedOpt with
      | none =>
        ipm have h2ac_w0 consuming [h2ac_w0] by
          Entails.of_eq (by rw [hopk_pko] : ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0) =
            ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32)
        v5_ipm_do prog_steps_block
        -- At b54 (ElimBupd): reclaim pko40, repack MdpArgsBlock, apply hcont
        ipm have h2ac_w0 consuming [h2ac_w0] by
          Entails.of_eq (by rw [hopk_pko] : ptsToU32 (a.futPtr + 0x2ac#64) .full 0#32 =
            ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0))
        ipm update hu298_40 consuming [hpko_q, hpko_spk, h2ac_w0, h2b0_w1, h2b4_w2, h2b8_kpk, h2bc_spk] by
          hreclaim_pko40
        ipm have hargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by hargs_pack
        ipm have hctx_n consuming [hheld2] by hheld_out
        ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa2
        ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa2
        ipm goal apply hyp hk2
        ipm goal split left []
        · ipm goal pure; exact ⟨by omega, by omega⟩
        · ipm frame
      | some opkId =>
        rcases hopk_pko with ⟨hw0_eq1, hw4_opk⟩
        have ⟨hch_opk_cap, hv_opk, ⟨bOpk, rOpk, hget_opk⟩⟩ := hopk_dom kpkId spkId opkId rfl rfl
        have hheld_rem_vt :=
          Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ (vt_slot_remove_opk E.hctx))
        change HeldCtx ctx ⊢ HeldCtx ctx ∗ _ at hheld_rem_vt
        have hheld_poll_opk : HeldCtx ctx ⊢
            HeldCtx ctx ∗ ptsToU64 (pl.atomAddr removePreKeyFutVtAtom.id + 24#64) .discarded
              (pl.atomAddr removePreKeyPollAtom.id) := by
          dsimp only [HeldCtx]
          exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
            (sepConj_mono_right _ (Entails.trans E.hs.vt_remove_opk
              (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
        ipm have h2ac_w0 consuming [h2ac_w0] by
          Entails.of_eq (by rw [hw0_eq1] : ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0) =
            ptsToU32 (a.futPtr + 0x2ac#64) .full 1#32)
        ipm have h2b0_w1 consuming [h2b0_w1] by
          Entails.of_eq (by rw [hw4_opk] : ptsToU32 (a.futPtr + 0x2b0#64) .full (word32OfBytesLE (pko20.drop 4) 0) =
            ptsToU32 (a.futPtr + 0x2b0#64) .full opkId)
        ipm have [hu2c8_8b, hu2d0_8b] consuming [hu2c8_2] by
          Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16).symm
        -- Step b52 -> b53, then project vt_slot_remove_opk for b53's load + callInd
        v5_ipm_do prog_steps_block
        ipm have [hheld2, hvt_rem] consuming [hheld2] by hheld_rem_vt
        v5_ipm_do (prog_enter; prog_steps)
        refine mdp_envs_rhs
          (mdp_wp_ind_2 (xs := [_, _]) 2 2
            (by dsimp [removePreKeySpec, boxed16IdTraitSpec, mdpMcs]; omega)
            (E.hs.remove_opk_ok a.preKeyStorePtr opkId pa2 sa2) (by rfl) (by decide +kernel) (by rfl) rfl
            (fun _ => by dsimp only [removePreKeySpec, boxed16IdTraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
            (fun _ _ => by dsimp only [removePreKeySpec, boxed16IdTraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)) ?_
        ipm goal split left [hheap3]
        · dsimp only [removePreKeySpec, boxed16IdTraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, by bv_solve, by omega, by omega⟩
          · ipm frame
        dsimp only [removePreKeySpec, boxed16IdTraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]
        ipm intro pure futO; ipm intro pure vtO; ipm intro hrem_call
        ipm have [pure hvtO_eq, hfutO, hheap4] from hyp hrem_call
        subst hvtO_eq
        mdp_step_ops
        ipm ctx rename H1 to h712_futO
        ipm ctx rename H to h720_vtO
        ipm have [hheld2, hvt_pollO] consuming [hheld2] by hheld_poll_opk
        v5_ipm_do (prog_enter; prog_steps)
        mdp_ind_sret 1, 2,
          (E.hs.poll_remove_opk_ok (ab 0 + 0x3f0#64) futO a.preKeyStorePtr opkId dqFs tree chOpk
            (pa2 - mallocPhysCost 16) (sa2 - mallocSlotsCost 16)),
          removePreKeyPollSpec, [hu3f0_2, hfutO, hopk, hopen1, hfs1, hheap4] by
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, rfl, h3f0_al, h3f0_48, hch_opk_cap, hv_opk, by omega, by omega⟩
          · ipm frame
        rw [hget_opk]
        ipm intro hpollO_post
        ipm have ⟨pure pa3, pure sa3, pure hp3_p, hpollO_res, hfutO1, hopen2, hfs2, hheap5⟩ from hyp hpollO_post
        rcases hp3_p with ⟨hpa3, hsa3⟩
        ipm have [hpollO_unit, hopk1] consuming [hpollO_res] by
          (Entails.rfl : (PollReadyUnitResultOwn m.Block (ab 0 + 0x3f0#64) true ∗ _) ⊢ _)
        ipm have ⟨pure tail40O, pure hunitO_p, h3f0_w0O, h3f8_40O⟩ consuming [hpollO_unit] by hunit_ent
        rcases hunitO_p with ⟨_, ht40O⟩
        mdp_step_ops
        simp only [show (!(-2#64 + 3#64 == 0#64)) = true by decide, ↓reduceIte]
        -- At b33 (ElimBupd): convert BoxedFuture16IdOwn -> BoxedFutRawOwn
        ipm update hfutO_raw consuming [hfutO1] by
          boxedFut16Id_to_raw m.Block futO a.preKeyStorePtr opkId 1#8
        ipm have hctx3 consuming [hheld2] by hheld_out
        ipm goal apply by mdp_fut_drop_v5 .removeOpk E ab retPost tailPost a (pa := pa3) (sa := sa3)
          (futPtr := futO) (w23 := -2#64) (tail40 := tail40O) ht40O
        ipm goal split left [hctx3]; · ipm goal exact hctx3
        ipm goal split left [h712_futO]; · ipm goal exact h712_futO
        ipm goal split left [h720_vtO]; · ipm goal exact h720_vtO
        ipm goal split left [hfutO_raw]; · ipm goal exact hfutO_raw
        ipm goal split left [hu320]; · ipm goal exact hu320
        ipm goal split left [h3f0_w0O]; · ipm goal exact h3f0_w0O
        ipm goal split left [h3f8_40O]; · ipm goal exact h3f8_40O
        ipm goal split left [hheap5]; · ipm goal exact hheap5
        ipm intro hdropO
        ipm have [hctx4, hu2c8_3, h320_36, hu3f0_3, hheap6] from hyp hdropO
        ipm have hheld3 consuming [hctx4] by hheld_in
        -- Step b37 -> b54 (-2 + 2 == 0)
        v5_ipm_do prog_steps_block
        simp only [show (-2#64 + 2#64 == 0#64) = true by decide, ↓reduceIte]
        -- At b54 (ElimBupd): reclaim ab 0 + 0x320 (36B) and pko40, repack MdpArgsBlock
        ipm have h320_36 consuming [h320_36] by
          (Entails.rfl : ptsTo (ab 0 + MdpFutDropSite.removeOpk.dstOff) .full (tail40O.drop 4) ⊢
            ptsTo (ab 0 + 0x320#64) .full (tail40O.drop 4))
        ipm update hu320_2 consuming [h320_36] by forget_ptsTo_len (ab 0 + 0x320#64) (tail40O.drop 4) 36 (by simp [ht40O])
        ipm have h2ac_w0 consuming [h2ac_w0] by
          Entails.of_eq (by rw [hw0_eq1] : ptsToU32 (a.futPtr + 0x2ac#64) .full 1#32 =
            ptsToU32 (a.futPtr + 0x2ac#64) .full (word32OfBytesLE pko20 0))
        ipm have h2b0_w1 consuming [h2b0_w1] by
          Entails.of_eq (by rw [hw4_opk] : ptsToU32 (a.futPtr + 0x2b0#64) .full opkId =
            ptsToU32 (a.futPtr + 0x2b0#64) .full (word32OfBytesLE (pko20.drop 4) 0))
        ipm update hu298_40 consuming [hpko_q, hpko_spk, h2ac_w0, h2b0_w1, h2b4_w2, h2b8_kpk, h2bc_spk] by
          hreclaim_pko40
        ipm have hargs consuming [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13] by hargs_pack
        ipm have hctx_o consuming [hheld3] by hheld_out
        ipm have hk1 consuming [hcont] by AtomSep.sepForall_elim _ pa3
        ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ sa3
        ipm goal apply hyp hk2
        ipm goal split left []
        · ipm goal pure; exact ⟨by omega, by omega⟩
        · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2
