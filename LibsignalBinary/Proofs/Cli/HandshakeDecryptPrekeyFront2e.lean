/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage A Part 2e (`Cli.HandshakeDecryptPrekeyFront2e`)

ProofLib V5 proof of:
- layout/byte helpers for `IdentityKeyPairAt`, `RecipientParamsOwn`, and `PreKeySignalMessageOwn`
- shared `KemKeyPairOwn` error cleanup (`b224..b228 -> b234`)
- `initialize_bob_session` `Err` (`b223 -> b224`) and `Ok` + `get_local_registration_id` dispatch (`b195 -> b120`)
- `get_identity_key_pair` polling + `idKpFut` drop (`b97 -> b126..b130 -> b193` / `b131 -> b229`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (
  FsTree leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp ptsTo_append ptsTo_nil
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_l1 cliHsMsgDecryptPrekey_hints
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word SignalProtocolErrorAnyOwn RustBoxSliceOwn
  PublicKeyAt IdentityKeyAt PrivateKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn PreKeySignalMessageOwn
  RecipientParamsOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  DynFutureVtableLoaded noopRetSpec
  DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair
  PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  getLocalRegistrationIdSpec getIdentityKeyPairPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp RelocAt reloc_pure reloc_pair)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_ptsTo_len reloc_u8 reloc_boxSlice reloc_pubKey reloc_privKey reloc_idKey reloc_keyPair
  relocHead_speAny split_ptsTo_word64 split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn boxedFut16Self_to_raw vt_slot_get_local_reg
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpSymAddr mdpMcs mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load sepImp_mp_swap
  ab0_bound ab0_mod8 u_split u_split_ab u_reclaim8 forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv MdpPpiFutErrOwn MdpPpiStackErrOwn
  u_reclaim1 split_tail40_words5 mdp_ppi_err_from_b234 mdp_ppi_drop_kpk_err_b229
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  split_8_for_w32_4 split_8_for_w32_1 split_4_to_3_1 split_4_to_1_3 join_3_4_to_7
  u_reclaim_keyPair heldCtx_proj
)

/-! ## 1. Local V5 Helpers & Byte / Layout / Reloc Lemmas -/

local instance instMdpElimBupdWpOpsStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} :
    AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ProofLib.Core.V5.MidProg.empty
    (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
    w addrVar valVar rest env k

private theorem uninit_merge_0 (p : BitVec 64) (m n k : Nat)
    (h : m + n = k := by decide) (hbnd : k ≤ 2 ^ 64 := by decide) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p k := by
  have h0 := uninit_merge_off p 0 m n m k (by omega) h (by omega)
  simpa using h0

theorem split_ptsTo32_dq (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE (bs.drop 16) 0)) := by
  have h1 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have hw0 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have hw1 : leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlen]), List.drop_zero,
        List.take_of_length_le (by simp [hlen])]
  have hlen16 : (bs.take 16).length = 16 := by simp [hlen]
  unfold ptsToU128; rw [hw0, hw1]; conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hlen]), hlen16]

theorem reloc_kemKeyPair (block : BitVec 64 → Nat → SepProp) (ek dk : List (BitVec 8)) :
    RelocAt (fun p => KemKeyPairOwn block p .full ek dk) .full 32 := by
  intro src dst hdst; unfold KemKeyPairOwn
  refine pure_sepConj_elim_left fun ⟨_, hek, hdk⟩ => ?_
  have hp := reloc_pair (reloc_boxSlice block .full ek) (reloc_boxSlice block .full dk) src dst hdst
  refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only; rw [pure_eq_emp ⟨hdst, hek, hdk⟩, emp_sepConj]; exact sepImp_mp _ _

theorem reloc_optKeyPair (opt : Option KeyPair) :
    RelocAt (fun p => OptKeyPairAt p .full opt) .full 65 := by
  cases opt with
  | none =>
    intro src dst hdst; unfold OptKeyPairAt
    refine sepExists_elim fun t64 => pure_sepConj_elim_left fun ⟨_, hl64⟩ => ?_
    have hp := reloc_pair (reloc_u8 .full 0#8) (reloc_ptsTo_len .full t64 64 hl64) src dst hdst
    refine Entails.trans hp (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t64))
    rw [pure_eq_emp ⟨hdst, hl64⟩, emp_sepConj]; exact Entails.rfl
  | some kp =>
    unfold OptKeyPairAt; exact reloc_pure (reloc_pair (reloc_u8 .full 1#8) (reloc_keyPair .full kp))

theorem reloc_idKeyPair (ik : IdentityKey) (sk : PrivateKey) :
    RelocAt (fun p => IdentityKeyPairAt p .full ik sk) .full 64 := by
  unfold IdentityKeyPairAt; exact reloc_pure (reloc_pair (reloc_idKey .full ik) (reloc_privKey .full sk))

/-- Splits `(0#8 @ sret) ∗ IdentityKeyPairAt (sret + 1)` into GP-register/stack words for `b126`,
and folds `ourIk` (`0..32` + `skHead7` at `32..39`) and `ourIdSk` (`32..64`) for `b193`. -/
theorem split_id_kp_sret_1 (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ skHead7 : List (BitVec 8),
      ∃ wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64, ∃ a63 : BitVec 8,
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 (sret + 8#64) .full wMid0 ∗ ptsToU64 (sret + 16#64) .full wMid1 ∗
        ptsToU64 (sret + 24#64) .full wMid2 ∗ ptsToU64 (sret + 32#64) .full wMid3 ∗
        ptsToU64 (sret + 40#64) .full wMid4 ∗ ptsToU64 (sret + 48#64) .full wMid5 ∗
        ptsToU64 (sret + 56#64) .full w55 ∗ ptsToU8 (sret + 64#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗
        ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) ⊢
        ptsTo dst .full ourIk.publicKey.bytes.toList ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗
        ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5 ∗
        ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        ptsTo (dst + 32#64) .full ourIdSk.bytes.toList) := by
  let kp : KeyPair := ⟨ourIk.publicKey, ourIdSk⟩
  have hpk32 : kp.publicKey.bytes.toList.length = 32 := kp.publicKey.bytes.2
  have hsk32 : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.2
  rcases h_pk : kp.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, pkTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_pk] at hpk32; simp at hpk32; done)
  have hl25 : pkTail25.length = 25 := by rw [h_pk] at hpk32; simp at hpk32; omega
  let skBs := kp.privateKey.bytes.toList; let skHead7 := skBs.take 7; let mid32 := pkTail25 ++ skHead7; let mid16 := (skBs.drop 7).take 16
  let wMid0 := word64OfBytesLE mid32 0; let wMid1 := word64OfBytesLE (mid32.drop 8) 0
  let wMid2 := word64OfBytesLE (mid32.drop 16) 0; let wMid3 := word64OfBytesLE (mid32.drop 24) 0
  let wMid4 := word64OfBytesLE mid16 0; let wMid5 := word64OfBytesLE (mid16.drop 8) 0
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl32 : mid32.length = 32 := by simp [mid32, hl25, hl7]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩; · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [List.getD_eq_getElem?_getD, show skBs[31]? = (skBs.drop 31)[0]? by simp [List.getElem?_drop], h31, hr0]; rfl
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  have hmid32_sp : ∀ p : BitVec 64, ptsTo p .full mid32 = (ptsToU64 p .full wMid0 ∗ ptsToU64 (p + 8#64) .full wMid1 ∗ ptsToU64 (p + 16#64) .full wMid2 ∗ ptsToU64 (p + 24#64) .full wMid3) := fun p => by
    rw [split_ptsTo_word64 p (n := 24) hl32, split_ptsTo_word64 (p + 8#64) (n := 16) (by simp [hl32]), split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 8) (by simp [hl32]), split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hl32]), show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 mid32))) = [] by simp [hl32], ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hmid16_sp : ∀ p : BitVec 64, ptsTo p .full mid16 = (ptsToU64 p .full wMid4 ∗ ptsToU64 (p + 8#64) .full wMid5) := fun p => by
    rw [split_ptsTo_word64 p (n := 8) hl16, split_ptsTo_word64 (p + 8#64) (n := 0) (by simp [hl16]), show List.drop 8 (List.drop 8 mid16) = [] by simp [hl16], ptsTo_nil, sepConj_emp]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full kp.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_pk, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: pkTail25) = [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8]) (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have hl_eq : [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) = [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63]))) := by simp [mid32, List.append_assoc]
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32 ++ (mid16 ++ (leBytes64 w55 ++ [a63]))) (by simp [hl32, hl16])
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full) (bs1 := mid32) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl32, hl16])
    have s3 := ptsTo_append (addr := sret + 40#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])
    have s4 := ptsTo_append (addr := sret + 56#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    rw [show BitVec.ofNat 64 mid32.length = 32#64 by simp [hl32], show (sret + 8#64) + 32#64 = sret + 40#64 by bv_omega] at s2
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (sret + 40#64) + 16#64 = sret + 56#64 by bv_omega] at s3
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (sret + 56#64) + 8#64 = sret + 64#64 by bv_omega] at s4
    rw [j1, j0, hl_eq, s1, s2, s3, s4, hmid32_sp (sret + 8#64), hmid16_sp (sret + 40#64)]
    dsimp only [ptsToU64, ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  · have hjm : (ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3) = ptsTo (dst + 7#64) .full mid32 := by
      have hm := (hmid32_sp (dst + 7#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm ⊢; exact hm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ (ptsToU64 (dst + 7#64) .full wMid0 ∗ ptsToU64 (dst + 15#64) .full wMid1 ∗ ptsToU64 (dst + 23#64) .full wMid2 ∗ ptsToU64 (dst + 31#64) .full wMid3)) ?_
    rw [hjm]
    have jp0 := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := mid32) (by simp [hl32])).symm
    have sp0 := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at jp0
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25).length = 32#64 by simp [hl25]] at sp0
    have hpk_list : [a0, a1, a2, a3, a4, a5, a6] ++ mid32 = ([a0, a1, a2, a3, a4, a5, a6] ++ pkTail25) ++ skHead7 := by simp [mid32]
    rw [jp0, hpk_list, sp0, show [a0, a1, a2, a3, a4, a5, a6] ++ pkTail25 = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: pkTail25 from rfl]; exact Entails.rfl
  · have hjm4 : (ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5) = ptsTo (dst + 39#64) .full mid16 := by
      have hm := (hmid16_sp (dst + 39#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm; exact hm
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (dst + 32#64) .full skHead7 ∗ (ptsToU64 (dst + 39#64) .full wMid4 ∗ ptsToU64 (dst + 47#64) .full wMid5) ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ?_
    rw [hjm4]; dsimp only [ptsToU64, ptsToU8]
    have jp3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    have jp2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    have jp1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at jp3
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at jp2
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at jp1
    change (ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗ ptsTo (dst + 55#64) .full (leBytes64 w55) ∗ ptsTo (dst + 63#64) .full [a63]) ⊢ ptsTo (dst + 32#64) .full skBs
    rw [jp3, jp2, jp1, ← hsk_eq]; simp only [List.append_assoc]; exact Entails.rfl

theorem split_ptsTo65_qwords4_u8 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 65) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
        ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
        ptsToU8 (p + 64#64) .full (bs.getD 64 0#8)) := by
  have hb64 : bs.drop 64 = [bs.getD 64 0#8] := by
    rcases hd : bs.drop 64 with _ | ⟨b64, rest⟩; · exfalso; simpa [hlen] using congrArg List.length hd
    have hr0 : rest = [] := by simpa [hlen] using congrArg List.length hd
    rw [List.getD_eq_getElem?_getD, show bs[64]? = (bs.drop 64)[0]? by simp [List.getElem?_drop], hd, hr0]; rfl
  rw [split_ptsTo_word128 p (n := 49) hlen,
    split_ptsTo_word128 (p + 16#64) (n := 33) (by simp [hlen]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 17) (by simp [hlen]),
    split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 1) (by simp [hlen])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, hb64]; rfl

theorem pksm_lens_bob (block : BitVec 64 → Nat → SepProp) (ctPtr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (kp : KyberPayload) (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dq pm innerAddrs ⊢
      RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗
      PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
      IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      ((RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗
        PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
        IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey) -∗
        PreKeySignalMessageOwn block ctPtr dq pm innerAddrs) := by
  unfold PreKeySignalMessageOwn; rw [hkp]; dsimp only [OptKyberPayloadOwn]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hb248, hl7⟩ => ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun pad4 => ?_
  let Rest := SignalMessageOwn block ctPtr dq pm.message innerAddrs ∗
    OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
    ptsToU32 ((ctPtr + 0x90#64) + 16#64) dq kp.preKeyId ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dq pad4 ∗
    ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dq pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm : _ ⊢ ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗ (RustBoxSliceOwn block (ctPtr + 0x90#64) dq kp.ciphertext ∗ PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗ IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗ Rest)) ?_
  refine pure_sepConj_elim_left fun ⟨hb24, hl4⟩ => ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hb248, hl7⟩, pure_eq_emp ⟨hb24, hl4⟩]; simp only [emp_sepConj]; dsimp only [Rest]; sep_perm

theorem forget_recipientParams_keep_kem (block : BitVec 64 → Nat → SepProp)
    (ptr ctBoxPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey) (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) :
    RecipientParamsOwn block ptr ctBoxPtr .full ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ⊢
      |==> (ptsToUninit ptr 0xc0 ∗ KemKeyPairOwn block (ptr + 0xc0#64) .full kpkPub kpkSec ∗ ptsToUninit (ptr + 0xe0#64) 0x50) := by
  dsimp only [RecipientParamsOwn]
  ipm enter as h
  ipm have ⟨pure pad6, pure h304, hid, hspk, htik, htek, hkem, hct, hopk, hss, hpad6⟩ from hyp h
  ipm have ⟨pure bsId, pure hlId, hbsId, _⟩ consuming [hid] by reloc_idKeyPair ourIk ourIdSk ptr ptr (by omega)
  ipm have ⟨pure bsSpk, pure hlSpk, hbsSpk, _⟩ consuming [hspk] by reloc_keyPair .full ourSpkKp (ptr + 0x40#64) (ptr + 0x40#64) (by bv_omega)
  ipm have ⟨pure bsTik, pure hlTik, hbsTik, _⟩ consuming [htik] by reloc_idKey .full theirIk (ptr + 0x80#64) (ptr + 0x80#64) (by bv_omega)
  ipm have ⟨pure bsTek, pure hlTek, hbsTek, _⟩ consuming [htek] by reloc_pubKey .full theirEk (ptr + 0xa0#64) (ptr + 0xa0#64) (by bv_omega)
  ipm have ⟨pure bsOpk, pure hlOpk, hbsOpk, _⟩ consuming [hopk] by reloc_optKeyPair ourOpkKp (ptr + 0xe8#64) (ptr + 0xe8#64) (by bv_omega)
  ipm update u0 consuming [hbsId] by forget_ptsTo_len ptr bsId 64 hlId
  ipm update u40 consuming [hbsSpk] by forget_ptsTo_len (ptr + 0x40#64) bsSpk 64 hlSpk
  ipm update u80 consuming [hbsTik] by forget_ptsTo_len (ptr + 0x80#64) bsTik 32 hlTik
  ipm update ua0 consuming [hbsTek] by forget_ptsTo_len (ptr + 0xa0#64) bsTek 32 hlTek
  ipm have u0_80 consuming [u0, u40] by Entails.of_eq (uninit_merge_0 ptr 0x40 0x40 0x80)
  ipm have u0_a0 consuming [u0_80, u80] by Entails.of_eq (uninit_merge_0 ptr 0x80 0x20 0xa0)
  ipm have u0_c0 consuming [u0_a0, ua0] by Entails.of_eq (uninit_merge_0 ptr 0xa0 0x20 0xc0)
  ipm update ue0 consuming [hct] by u_reclaim8 _ _
  ipm update ue8 consuming [hbsOpk] by forget_ptsTo_len (ptr + 0xe8#64) bsOpk 65 hlOpk
  ipm update u129 consuming [hss] by u_reclaim1 _ _
  ipm update u12a consuming [hpad6] by forget_ptsTo_len (ptr + 0x12a#64) pad6 6 h304.2
  ipm have ue0_49 consuming [ue0, ue8] by Entails.of_eq (uninit_merge_off ptr 0xe0 8 65 0xe8 73)
  ipm have ue0_4a consuming [ue0_49, u129] by Entails.of_eq (uninit_merge_off ptr 0xe0 73 1 0x129 74)
  ipm have ue0_50 consuming [ue0_4a, u12a] by Entails.of_eq (uninit_merge_off ptr 0xe0 74 6 0x12a 80)
  ipm goal apply by AtomSep.bupd_intro
  ipm frame

theorem pack_recipientParams (block : BitVec 64 → Nat → SepProp) (futPtr ctPtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey) (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (pad6 : List (BitVec 8))
    (hfut_lt : futPtr.toNat + 0x7d8 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo (futPtr + 1624#64) .full ourIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 1656#64) .full ourIdSk.bytes.toList ∗
     ptsTo (futPtr + 1688#64) .full ourSpkKp.publicKey.bytes.toList ∗
     ptsTo (futPtr + 1720#64) .full ourSpkKp.privateKey.bytes.toList ∗
     ptsTo (futPtr + 1752#64) .full theirIk.publicKey.bytes.toList ∗
     ptsTo (futPtr + 1784#64) .full theirEk.bytes.toList ∗
     KemKeyPairOwn block (futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToU64 (futPtr + 1848#64) .full (ctPtr + 0x90#64) ∗
     OptKeyPairAt (futPtr + 0x740#64) .full ourOpkKp ∗
     ptsToU8 (futPtr + 1921#64) .full (if selfSess then 1#8 else 0#8) ∗
     ptsTo (futPtr + 1922#64) .full pad6) ⊢
      RecipientParamsOwn block (futPtr + 0x658#64) (ctPtr + 0x90#64) .full
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  unfold RecipientParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad6)
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [pure_eq_emp (by first | exact ⟨by bv_omega, hl6⟩ | bv_omega)]
  simp only [emp_sepConj]; sep_perm

/-! ## 2. Shared `KemKeyPairOwn` Error Drop (`b224..b228 -> b234`) & `b223` (`initialize_bob_session = Err`) -/

set_option maxHeartbeats 600000 in
/-- Steps `b224..b228 -> b234`: frees `KemKeyPairOwn (a.futPtr + 0x718)` (`ek` 1568B + `dk` 3168B),
checks `[a.futPtr + 0x4f1] = 0#8` (`tbz` taken -> `b234`), and exits via `mdp_ppi_err_from_b234`.
Shared by `initialize_bob_session = .error` (`b223`) and `get_local_registration_id = none` (`b196`). -/
theorem mdp_ppi_err_drop_kem_b224 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {w0 v22 v23 : BitVec 64} {tail40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hw0_ne3 : w0 ≠ (-3#64 : BitVec 64)) (hw0_ne2 : w0 ≠ resultOkNeg2Word)
    (ht40 : tail40.length = 40)
    (h23 : v23.truncate 32 = (word64OfBytesLE tail40 0).truncate 32)
    (h22 : v22.truncate 32 = (word64OfBytesLE tail40 0 >>> 32).truncate 32) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x225 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToU64 (ab 0 + 0x70#64) .full w0 ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     Frame ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa ∗ Frame) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 224
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
       .int .w64 (ab 0 + 3216#64), .int .w64 v22, .int .w64 v23,
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, h3d8,
                h488, h4f1, h4f2, h4f3, hkem, h738,
                hu00_70, hs70, hu78_10, hs88, hs90, hu98_18, hsb0, hub8_18, hsd0, hud8,
                hheap, hspe_w, hframe, hk]
  dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
  ipm have [pure hkem_p, hek_box, hdk_box] from hyp hkem
  ipm have ⟨pure ekPtr, pure hek_p, hek_p0, hek_l0, hek_body⟩ from hyp hek_box
  ipm have ⟨pure dkPtr, pure hdk_p, hdk_p0, hdk_l0, hdk_body⟩ from hyp hdk_box
  have hek_b_eq :
      (if kpkPub.length = 0 then emp else ptsTo ekPtr .full kpkPub ∗ if Dfrac.full = Dfrac.full then m.Block ekPtr kpkPub.length else emp) =
      (ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568) := by
    simp only [hkem_p.2.1, show (1568 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hdk_b_eq :
      (if kpkSec.length = 0 then emp else ptsTo dkPtr .full kpkSec ∗ if Dfrac.full = Dfrac.full then m.Block dkPtr kpkSec.length else emp) =
      (ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) := by
    simp only [hkem_p.2.2, show (3168 : Nat) ≠ 0 by decide, ↓reduceIte]
  ipm have [hek_bs, hek_blk] consuming [hek_body] by Entails.of_eq hek_b_eq
  ipm have [hdk_bs, hdk_blk] consuming [hdk_body] by Entails.of_eq hdk_b_eq
  ipm have hek_l0' consuming [hek_l0] by
    Entails.of_eq (show ptsToU64 ((a.futPtr + 0x718#64) + 8#64) .full (BitVec.ofNat 64 kpkPub.length) =
        ptsToU64 (a.futPtr + 0x720#64) .full 1568#64 by
      rw [show (a.futPtr + 0x718#64) + 8#64 = a.futPtr + 0x720#64 by bv_omega, hkem_p.2.1])
  ipm have hdk_p0' consuming [hdk_p0] by
    Entails.of_eq (show ptsToU64 ((a.futPtr + 0x718#64) + 16#64) .full dkPtr =
        ptsToU64 (a.futPtr + 0x728#64) .full dkPtr by
      rw [show (a.futPtr + 0x718#64) + 16#64 = a.futPtr + 0x728#64 by bv_omega])
  ipm have hdk_l0' consuming [hdk_l0] by
    Entails.of_eq (show ptsToU64 (((a.futPtr + 0x718#64) + 16#64) + 8#64) .full (BitVec.ofNat 64 kpkSec.length) =
        ptsToU64 (a.futPtr + 0x730#64) .full 3168#64 by
      rw [show ((a.futPtr + 0x718#64) + 16#64) + 8#64 = a.futPtr + 0x730#64 by bv_omega, hkem_p.2.2])
  -- Step b224 (cbz 1568 -> false -> b225) -> dealloc ekPtr -> b226 (cbz 3168 -> false -> b227) -> dealloc dkPtr -> b228 (tbz 0 -> b234)!
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hek_u consuming [hek_bs] by forget_ptsTo_len ekPtr kpkPub 1568 hkem_p.2.1
  mdp_exec 1, 5, 3, 0, E.deallocOk ekPtr 1568 pa sa, freeBlockNoRefundSpec,
    [hek_u, hek_blk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hek_p.2.2.1⟩
    ipm frame
  ipm intro hheap
  dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_enter; prog_steps)
  ipm update hdk_u consuming [hdk_bs] by forget_ptsTo_len dkPtr kpkSec 3168 hkem_p.2.2
  mdp_exec 1, 5, 3, 0, E.deallocOk dkPtr 3168 pa sa, freeBlockNoRefundSpec,
    [hdk_u, hdk_blk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hdk_p.2.2.1⟩
    ipm frame
  ipm intro hheap
  dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
  v5_ipm_do (prog_enter; prog_steps_block)
  -- Now at b234! Reclaim ourSpkKp, futPtr + 0x4f1, futPtr + 0x718..0x738, stack 0x70/0x88!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 234 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  ipm update u398 consuming [hspk] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
  ipm have u398_60 consuming [u398, h3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x40 0x20 0x3d8 0x60)
  ipm update u4f1 consuming [h4f1] by u_reclaim1 _ _
  ipm have u488_6a consuming [h488, u4f1] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
  ipm update u718 consuming [hek_p0] by u_reclaim8 _ _
  ipm update u720 consuming [hek_l0'] by u_reclaim8 _ _
  ipm update u728 consuming [hdk_p0'] by u_reclaim8 _ _
  ipm update u730 consuming [hdk_l0'] by u_reclaim8 _ _
  ipm have u4f3_a consuming [h4f3, u718] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x225 8 0x718 0x22d)
  ipm have u4f3_b consuming [u4f3_a, u720] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x22d 8 0x720 0x235)
  ipm have u4f3_c consuming [u4f3_b, u728] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x235 8 0x728 0x23d)
  ipm have u4f3_d consuming [u4f3_c, u730] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x23d 8 0x730 0x245)
  ipm have u4f3_all consuming [u4f3_d, h738] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x245 0xa0 0x738 0x2e5)
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  have h234 := mdp_ppi_err_from_b234 E ab retPost tailPost a prev curr pa sa w0
    (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE (tail40.drop 24) 0 >>> 8#64) v22 v23 (word64OfBytesLE (tail40.drop 8) 0)
    ha hw0_ne3 hw0_ne2 ht40 h23 h22 rfl rfl rfl
  dsimp only [mdpWpBlock, MdpPpiFutErrOwn, MdpPpiStackErrOwn] at h234
  ipm goal apply by h234
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, u398_60, u488_6a, h4f2, u4f3_all]; · ipm frame
  ipm goal split left [hu00_90, hs90, hu98_18, hsb0, hub8_18, hsd0, hud8]; · ipm frame
  ipm goal split left [hspe_w]; · ipm goal exact hspe_w
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hpr, hf0', h2c0', h2c1', hs_all, hheap']
  ipm goal apply hyp hk
  ipm frame

set_option maxHeartbeats 600000 in
/-- Steps `b223 -> b224 -> retPost []`: handles `initialize_bob_session = .error err`. -/
theorem mdp_bob_err_b223 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wSpe : BitVec 64} {bs40 : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hwSpe_ne3 : wSpe ≠ (-3#64 : BitVec 64)) (hwSpe_ne2 : wSpe ≠ resultOkNeg2Word)
    (hl40 : bs40.length = 40) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x225 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x738#64) 0xa0 ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full wSpe ∗ ptsTo (a.futPtr + 0x258#64) .full bs40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     Frame ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa ∗ Frame) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 223
      [.int .w64 a.futPtr, .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
       .int .w64 (ab 0 + 0x380#64), .int .w64 (word64OfBytesLE (bs40.drop 24) 0),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (word64OfBytesLE (bs40.drop 16) 0), .int .w64 wSpe,
       .int .w64 (word64OfBytesLE bs40 0), .int .w64 (word64OfBytesLE (bs40.drop 32) 0)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, h3d8,
                h488, h4f1, h4f2, h4f3, hkem, h738,
                hu00_70, hu70_8, hu78_10, hu88_8, hs90, hu98_10, hsa8, hub0_8, hsb8, hsc0, hsc8, hud0_8, hud8,
                hheap, hspe_w, hframe, hk]
  v5_ipm_do (prog_enter; prog_steps_block)
  -- Stores in reverse order: H (0xd0, t2), H1 (0x70, wSpe), H11 (0xb0, t4), H111 (0x88, t1)
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 224 args) :=
    fun _ => mdp_wpBlock_elimBupd_of_pures_load
      [(.const .w64 1824#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
  ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
  ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
  ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
  ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
  ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 0x10)
  ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
  have h224 := mdp_ppi_err_drop_kem_b224 E ab retPost tailPost a (pa := pa) (sa := sa)
    (w0 := wSpe) (v22 := word64OfBytesLE bs40 0 >>> 32#64) (v23 := word64OfBytesLE bs40 0)
    (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp)
    (kpkPub := kpkPub) (kpkSec := kpkSec) (Frame := Frame)
    ha hwSpe_ne3 hwSpe_ne2 hl40 rfl rfl
  dsimp only [mdpWpBlock] at h224
  ipm goal apply by h224
  dsimp only [ptsToU64]; ipm frame

/-! ## 3. `initialize_bob_session = Ok` Staging + `get_local_registration_id` Dispatch (`b195 -> b120`) -/

set_option maxHeartbeats 600000 in
/-- Steps `b195 -> b120`: copies `SessionStructureOwn` (`344` B) from `ab 0 + 0x3f0` to `a.futPtr + 0x4f8`,
stores `a.futPtr + 0x4f8` at `a.futPtr + 0x650`, dispatches `identity_store.get_local_registration_id()`,
stores `(localRegFut, vt)` at `a.futPtr + 0x788..0x798`, and jumps to `b120`. -/
theorem mdp_bob_ok_b195 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {paB saB : Nat} {w0 : BitVec 64} {bs336 : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa16 : mallocPhysCost 16 ≤ paB) (hsa16 : mallocSlotsCost 16 ≤ saB)
    (hl336 : bs336.length = 336) :
    (ctx ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x4f8#64) 0x158 ∗
     ptsToUninit (a.futPtr + 0x650#64) 8 ∗
     ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
     ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
     ptsToUninit (a.futPtr + 0x788#64) 8 ∗
     ptsToUninit (a.futPtr + 0x790#64) 8 ∗
     ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0x3f0#64) .full w0 ∗
     ptsTo (ab 0 + 0x3f8#64) .full bs336 ∗
     ptsToUninit (ab 0 + 0xaa0#64) 288 ∗
     ((ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336) -∗
       SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0) ∗
     m.Heap paB saB ∗ Frame ∗
     (∀ₛ (localRegFut : BitVec 64),
      (ctx ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
       ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
       ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
       ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
       ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (ab 0 + 0x3f0#64) 344 ∗
       ptsToUninit (ab 0 + 0xaa0#64) 288 ∗
       m.Heap (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) ∗ Frame) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 120
        [.int .w64 localRegFut, .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 195
      [.int .w64 a.futPtr, .int .w64 (word64OfBytesLE (bs336.drop 16) 0),
       .int .w64 (ab 0 + 0x380#64), .int .w64 (word64OfBytesLE (bs336.drop 32) 0),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (word64OfBytesLE (bs336.drop 24) 0), .int .w64 w0,
       .int .w64 (word64OfBytesLE bs336 0), .int .w64 (word64OfBytesLE (bs336.drop 8) 0),
       .int .w64 (word64OfBytesLE (bs336.drop 40) 0)] := by
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h336_sp : ∀ p : BitVec 64, ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
       ptsTo (p + 48#64) .full (bs336.drop 48)) := fun p => by
    rw [split_ptsTo_word64 p (n := 328) hl336, split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
      split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
      split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
      split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
      split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  ipm enter as [hctx, henv, hspk, h3d8, hf4f8_u, hf650_u, hf658_u, hkem, hf738_u,
                hf788_u, hf790_u, hf798_u, hs90, hsa8, hsb8, hsc8, hs3f0, hs3f8, huaa0_288,
                hss_w, hheap, hframe, hok]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  dsimp only [MdpPpiEnv]
  ipm have [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16] from hyp henv
  -- Split hs3f8 (336B) into 6*u64 + 288B tail (ab 0 + 0x428)
  have hs_sp := h336_sp (ab 0 + 0x3f8#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  ipm have [ht0, ht1, ht2, ht3, ht4, ht5, htail288] consuming [hs3f8] by Entails.of_eq hs_sp
  -- Split hf4f8_u (0x158 = 344B) into 7*u64 + 288B at a.futPtr + 0x530
  ipm have [uf4f8, uf500_r] consuming [hf4f8_u] by u_split_ab a.futPtr 0x4f8 8 336 0x500
  ipm have [uf500, uf508_r] consuming [uf500_r] by u_split_ab a.futPtr 0x500 8 328 0x508
  ipm have [uf508, uf510_r] consuming [uf508_r] by u_split_ab a.futPtr 0x508 8 320 0x510
  ipm have [uf510, uf518_r] consuming [uf510_r] by u_split_ab a.futPtr 0x510 8 312 0x518
  ipm have [uf518, uf520_r] consuming [uf518_r] by u_split_ab a.futPtr 0x518 8 304 0x520
  ipm have [uf520, uf528_r] consuming [uf520_r] by u_split_ab a.futPtr 0x520 8 296 0x528
  ipm have [uf528, uf530] consuming [uf528_r] by u_split_ab a.futPtr 0x528 8 288 0x530
  -- Step b195 to memcpy #1 (ab 0 + 0xaa0 <- ab 0 + 0x428, 288B)
  v5_ipm_do (prog_enter; prog_steps)
  have hmc_len : (bs336.drop 48).length = 288 := by simp [hl336]
  have hmc_aa0 : (ab 0 + 0xaa0#64).toNat + 288 ≤ 2 ^ 64 := ab0_bound hab (off := 0xaa0) (len := 288) (by omega)
  have hmc_428 : (ab 0 + 0x428#64).toNat + 288 ≤ 2 ^ 64 := ab0_bound hab (off := 0x428) (len := 288) (by omega)
  have hmc_530 : (a.futPtr + 0x530#64).toNat + 288 ≤ 2 ^ 64 := by bv_omega
  mdp_exec 0, 3, 3, 1, E.memcpyOk .full (bs336.drop 48), memcpyUninitSpec,
    [huaa0_288, htail288] by
    ipm goal split left []; · ipm goal pure; exact ⟨hmc_len, hmc_aa0, hmc_428⟩
    ipm frame
  ipm intro pure _rM1; ipm intro [haa0_bs, htail288, pure _]
  -- Step to memcpy #2 (a.futPtr + 0x530 <- ab 0 + 0xaa0, 288B); stores 7 words at a.futPtr + 0x4f8..0x528 first!
  v5_ipm_do prog_steps
  -- Stores in reverse: H (0x528, t5), H1 (0x520, t4), H11 (0x518, t3), H111 (0x510, t2), H1111 (0x508, t1), H11111 (0x500, t0), H111111 (0x4f8, w0)
  ipm have hf528 consuming [H] by (show _ ⊢ ptsToU64 (a.futPtr + 0x528#64) .full (word64OfBytesLE (bs336.drop 40) 0) from Entails.rfl)
  ipm have hf520 consuming [H1] by (show _ ⊢ ptsToU64 (a.futPtr + 0x520#64) .full (word64OfBytesLE (bs336.drop 32) 0) from Entails.rfl)
  ipm have hf518 consuming [H11] by (show _ ⊢ ptsToU64 (a.futPtr + 0x518#64) .full (word64OfBytesLE (bs336.drop 24) 0) from Entails.rfl)
  ipm have hf510 consuming [H111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x510#64) .full (word64OfBytesLE (bs336.drop 16) 0) from Entails.rfl)
  ipm have hf508 consuming [H1111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x508#64) .full (word64OfBytesLE (bs336.drop 8) 0) from Entails.rfl)
  ipm have hf500 consuming [H11111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x500#64) .full (word64OfBytesLE bs336 0) from Entails.rfl)
  ipm have hf4f8 consuming [H111111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x4f8#64) .full w0 from Entails.rfl)
  mdp_exec 0, 3, 3, 1, E.memcpyOk .full (bs336.drop 48), memcpyUninitSpec,
    [uf530, haa0_bs] by
    ipm goal split left []; · ipm goal pure; exact ⟨hmc_len, hmc_530, hmc_aa0⟩
    ipm frame
  ipm intro pure _rM2; ipm intro [hf530_bs, haa0_bs, pure _]
  -- Reassemble SessionStructureOwn (a.futPtr + 0x4f8) bobSd0
  have hd_jn := (h336_sp (a.futPtr + 0x500#64)).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
  ipm have hf500_all consuming [hf500, hf508, hf510, hf518, hf520, hf528, hf530_bs] by Entails.of_eq hd_jn
  ipm have hbob_ss consuming [hf4f8, hf500_all, hss_w] by
    Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo (a.futPtr + 0x500#64) .full bs336)
        (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0))
  -- Step to indirect call identity_store.get_local_registration_id() (cc=18 1->2)!
  v5_ipm_do prog_steps
  ipm have hf650 consuming [H] by (show _ ⊢ ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) from Entails.rfl)
  ipm have [hctx_h, hvt_lr] consuming [hctx_h] by heldCtx_proj (vt_slot_get_local_reg E.hctx)
  v5_ipm_do prog_steps
  mdp_ind 18, 1, 2, E.hs.get_local_reg_ok a.identityStorePtr paB saB,
    getLocalRegistrationIdSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa16, hsa16⟩
    ipm frame
  ipm intro pure localRegFut; ipm intro pure lrVt; ipm intro [pure hlr_vt, hlr_bf, hheap']
  subst hlr_vt
  v5_ipm_do prog_steps_block
  -- Stores in reverse: H (0x790, vt), H1 (0x788, localRegFut)
  -- Reclaim ab 0 + 0x3f0..0x548 (344B) and ab 0 + 0xaa0..0xbc0 (288B) at b120!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 120 args) :=
    fun _ => mdp_wpBlock_elimBupd_of_pures_load
      [(.const .w64 24#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm have hs3f8_all consuming [ht0, ht1, ht2, ht3, ht4, ht5, htail288] by Entails.of_eq hs_sp.symm
  ipm update u3f0 consuming [hs3f0] by u_reclaim8 _ _
  ipm update u3f8 consuming [hs3f8_all] by forget_ptsTo_len (ab 0 + 0x3f8#64) bs336 336 hl336
  ipm have hu3f0_344 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 336 0x3f8 344)
  ipm update huaa0_u consuming [haa0_bs] by forget_ptsTo_len (ab 0 + 0xaa0#64) (bs336.drop 48) 288 hmc_len
  ipm have hok1 consuming [hok] by AtomSep.sepForall_elim _ localRegFut
  ipm goal apply hyp hok1
  dsimp only [HeldCtx, MdpPpiEnv, ptsToU64]; ipm frame

/-! ## 4. `get_identity_key_pair` Poll + `idKpFut` Drop (`b97 -> b126..b130 -> b193` / `b229`) -/

private theorem mdp_drop_id_kp_fut_b127_b130 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64} (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (idKpFut w24 w22 w25 : BitVec 64) (paI saI : Nat) :
    (HeldCtx ctx ∗
     BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 1#8 ∗
     m.Heap paI saI ∗
     ((HeldCtx ctx ∗ m.Heap paI saI) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 130
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 w24, .int .w64 a.cxPtr,
         .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
         .int .w64 w22, .int .w64 w25])) ⊢
    if (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = true then
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 128
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 w24, .int .w64 a.cxPtr,
         .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
         .int .w64 idKpFut, .int .w64 w22, .int .w64 w25,
         .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id)]
    else
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 127
        [.int .w64 (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 w24, .int .w64 a.cxPtr,
         .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
         .int .w64 idKpFut, .int .w64 w22, .int .w64 w25,
         .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id)] := by
  ipm enter as [hctx_d, hbf_d, hh_d, hk_d]
  cases hdz : (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) with
  | true =>
    simp only [↓reduceIte]
    ipm have [hctx_d, hvt_d] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_id_kp
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp, _hvt0, hvt8, _hvt10, _hvt18] from hyp hvt_d
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hctx_d, hvt_d2] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_id_kp
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp2, _hvt02, _hvt82, hvt102, _hvt182] from hyp hvt_d2
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf_d] by boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk idKpFut 16 paI saI, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hh_d] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hh_d'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    ipm goal apply hyp hk_d; ipm frame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind 4, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm goal pure
    ipm intro pure _r0; ipm intro _
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    ipm have [hctx_d, hvt_d] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_id_kp
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp, _hvt0, hvt8, _hvt10, _hvt18] from hyp hvt_d
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hctx_d, hvt_d2] consuming [hctx_d] by heldCtx_proj E.hs.vt_get_id_kp
    dsimp only [DynFutureVtableLoaded]
    ipm have [_hp2, _hvt02, _hvt82, hvt102, _hvt182] from hyp hvt_d2
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf_d] by boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk idKpFut 16 paI saI, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hh_d] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hh_d'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    ipm goal apply hyp hk_d; ipm frame

set_option maxHeartbeats 1200000 in
private theorem mdp_b126_to_b130 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : MdpEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64} (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (idKpFut : BitVec 64)
    (tag b0 b1 b2 b3 b4 b5 b6 b63 : BitVec 8)
    (w0 w1 w2 w3 w4 w5 w55 : BitVec 64) (paI saI : Nat) :
    (HeldCtx ctx ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
     BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 1#8 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗ ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0x90#64) 8 ∗ ptsToUninit (ab 0 + 0xa8#64) 8 ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗ ptsToUninit (ab 0 + 0xb8#64) 8 ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     ptsToUninit (ab 0 + 0x3d8#64) 4 ∗ ptsToUninit (ab 0 + 0x3dc#64) 3 ∗
     ptsTo (ab 0 + 0x3f0#64) .full [tag, b0, b1, b2, b3, b4, b5, b6] ∗
     ptsToU64 (ab 0 + 0x3f8#64) .full w0 ∗ ptsToU64 (ab 0 + 0x400#64) .full w1 ∗
     ptsToU64 (ab 0 + 0x408#64) .full w2 ∗ ptsToU64 (ab 0 + 0x410#64) .full w3 ∗
     ptsToU64 (ab 0 + 0x418#64) .full w4 ∗ ptsToU64 (ab 0 + 0x420#64) .full w5 ∗
     ptsToU64 (ab 0 + 0x428#64) .full w55 ∗ ptsToU8 (ab 0 + 0x430#64) .full b63 ∗
     ptsToUninit (ab 0 + 0xc00#64) 8 ∗ ptsToUninit (ab 0 + 0xc08#64) 1 ∗
     m.Heap paI saI ∗
     ((HeldCtx ctx ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
       ptsToU64 (ab 0 + 0x70#64) .full w0 ∗ ptsToU64 (ab 0 + 0x88#64) .full w2 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full w5 ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xd0#64) .full w3 ∗
       ptsTo (ab 0 + 0x3d8#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
       ptsTo (ab 0 + 0x3f0#64) .full [tag, b0, b1, b2] ∗
       ptsToU32 (ab 0 + 0x3f4#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
       ptsToU64 (ab 0 + 0x3f8#64) .full w0 ∗ ptsToU64 (ab 0 + 0x400#64) .full w1 ∗
       ptsToU64 (ab 0 + 0x408#64) .full w2 ∗ ptsToU64 (ab 0 + 0x410#64) .full w3 ∗
       ptsToU64 (ab 0 + 0x418#64) .full w4 ∗ ptsToU64 (ab 0 + 0x420#64) .full w5 ∗
       ptsToU64 (ab 0 + 0x428#64) .full w55 ∗ ptsToU8 (ab 0 + 0x430#64) .full b63 ∗
       ptsToU64 (ab 0 + 0xc00#64) .full w55 ∗ ptsToU8 (ab 0 + 0xc08#64) .full b63 ∗
       m.Heap paI saI) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 130
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 w4, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (tag.zeroExtend 64), .int .w64 w1])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 126
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (tag.zeroExtend 64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx_h, hf4f8, hf500, hbf, hu70_8, hu88_8, hu90_8, hua8_8, hub0_8, hub8_8, hud0_8,
                hu3d8_4, hu3dc_3, h3f0_8, hw0, hw1, hw2, hw3, hw4, hw5, hw55, ha63, huc00_8, huc08_1,
                hheap, hk]
  ipm have [h3f0_b0, h3f1_w, h3f5_3] consuming [h3f0_8] by Entails.of_eq (split_8_for_w32_1 (ab 0 + 0x3f0#64) tag b0 b1 b2 b3 b4 b5 b6)
  ipm have h3f1_w consuming [h3f1_w] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x3f0#64) + 1#64 = (ab 0 + 0x380#64) + 0x71#64))
  v5_ipm_do (prog_enter; prog_steps)
  ipm have h3f1_w consuming [h3f1_w] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x380#64) + 0x71#64 = (ab 0 + 0x3f0#64) + 1#64))
  ipm have h3f0_8' consuming [h3f0_b0, h3f1_w, h3f5_3] by Entails.of_eq (split_8_for_w32_1 (ab 0 + 0x3f0#64) tag b0 b1 b2 b3 b4 b5 b6).symm
  ipm have [h3f0_4, h3f4_w] consuming [h3f0_8'] by Entails.of_eq (split_8_for_w32_4 (ab 0 + 0x3f0#64) tag b0 b1 b2 b3 b4 b5 b6)
  ipm have h3f4_w consuming [h3f4_w] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x3f0#64) + 4#64 = ab 0 + 0x3f4#64))
  v5_ipm_do prog_steps
  ipm have hs_a8 consuming [H1] by (show _ ⊢ ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) from Entails.rfl)
  ipm have h3d8_w consuming [H] by (show _ ⊢ ptsToU32 (ab 0 + 0x3d8#64) .full (word32OfBytesLE [b0, b1, b2, b3] 0) from Entails.rfl)
  ipm have [h3d8_3, h3db_1] consuming [h3d8_w] by Entails.of_eq (split_4_to_3_1 (ab 0 + 0x3d8#64) b0 b1 b2 b3)
  ipm update u3db_1 consuming [h3db_1] by u_reclaim1 _ _
  ipm have u3db_1 consuming [u3db_1] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 1) (by bv_omega : (ab 0 + 0x3d8#64) + 3#64 = ab 0 + 0x3db#64))
  ipm have hu3db_4 consuming [u3db_1, hu3dc_3] by Entails.of_eq (uninit_merge_off (ab 0) 0x3db 1 3 0x3dc 4)
  ipm have hu3db_4 consuming [hu3db_4] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 4) (by bv_omega : ab 0 + 0x3db#64 = (ab 0 + 0x380#64) + 0x5b#64))
  ipm have [hctx_h, hvt'] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_id_kp
  dsimp only [DynFutureVtableLoaded]
  ipm have [_hp', hvt0', _hvt8', _hvt10', _hvt18'] from hyp hvt'
  v5_ipm_do prog_steps_block
  ipm have hs_b8 consuming [H] by (show _ ⊢ ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) from Entails.rfl)
  ipm have hs_b0 consuming [H1] by (show _ ⊢ ptsToU64 (ab 0 + 0xb0#64) .full w5 from Entails.rfl)
  ipm have hs_d0 consuming [H11] by (show _ ⊢ ptsToU64 (ab 0 + 0xd0#64) .full w3 from Entails.rfl)
  ipm have hs_c00 consuming [H111] by (show _ ⊢ ptsToU64 (ab 0 + 0xc00#64) .full w55 from Entails.rfl)
  ipm have hs_90 consuming [H1111] by (show _ ⊢ ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) from Entails.rfl)
  ipm have hs_88 consuming [H11111] by (show _ ⊢ ptsToU64 (ab 0 + 0x88#64) .full w2 from Entails.rfl)
  ipm have hs_70 consuming [H111111] by (show _ ⊢ ptsToU64 (ab 0 + 0x70#64) .full w0 from Entails.rfl)
  ipm have hs_c08 consuming [H1111111] by (show _ ⊢ ptsToU8 (ab 0 + 0xc08#64) .full b63 from Entails.rfl)
  ipm have hs_3db consuming [H11111111] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full (word32OfBytesLE [b3, b4, b5, b6] 0))
      (by bv_omega : (ab 0 + 0x380#64) + 0x5b#64 = (ab 0 + 0x3d8#64) + 3#64))
  ipm have h3d8_7 consuming [h3d8_3, hs_3db] by Entails.of_eq (join_3_4_to_7 (ab 0 + 0x3d8#64) b0 b1 b2 b3 b4 b5 b6)
  have hdrop_fut := mdp_drop_id_kp_fut_b127_b130 E (ab := ab) retPost tailPost a idKpFut w4 (tag.zeroExtend 64) w1 paI saI
  dsimp only [mdpWpBlock] at hdrop_fut
  ipm goal apply by hdrop_fut
  ipm goal split left [hctx_h]; · ipm goal exact hctx_h
  ipm goal split left [hbf]; · ipm goal exact hbf
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hctx_h, hheap]
  ipm goal apply hyp hk; ipm frame

set_option maxHeartbeats 1200000 in
/-- Steps `b97 -> b126..b130`: polls `idKpFut`, drops and deallocates `idKpFut`, and routes:
- `evalGetIdentityKeyPair = none` -> `b131 -> b229` via `mdp_ppi_drop_kpk_err_b229` -> `retPost []`;
- `evalGetIdentityKeyPair = some (ourIk, ourIdSk)` -> `b193` with `(ourIk, ourIdSk)` unpacked across
  `ab 0 + 0x3d8` (`[a0..a6]`), `ab 0 + 0x70, 0x88, 0xb0, 0xd0, 0xc00, 0xc08`, and `x23 = wMid1, x27 = wMid4`. -/
theorem mdp_id_kp_poll_b97 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqIdOwn dqFs : Dfrac} {tree : FsTree} {chIdOwn : DirChanges}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : sops.keyPollPhys ≤ pa) (hsa : sops.keyPollSlots ≤ sa)
    (hv_id : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (herr : ∀ (paE saE : Nat),
      evalGetIdentityKeyPair tree.entries chIdOwn = none →
      pa - sops.keyPollPhys ≤ paE → sa - sops.keyPollSlots ≤ saE →
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame ⊢ retPost [])
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (paI saI : Nat)
        (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
        (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64),
      evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) →
      pa - sops.keyPollPhys ≤ paI → sa - sops.keyPollSlots ≤ saI →
      (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3 ⊢
       ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
       ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7) →
      (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
       ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
       ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63 ⊢
       ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList) →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0x70 ∗
        ptsToU64 (ab 0 + 0x70#64) .full wMid0 ∗
        ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
        ptsToU64 (ab 0 + 0x88#64) .full wMid2 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full wMid5 ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full wMid3 ∗
        ptsToUninit (ab 0 + 0xd8#64) 0x300 ∗
        ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (ab 0 + 0x3df#64) 0x821 ∗
        ptsToU64 (ab 0 + 0xc00#64) .full w55 ∗
        ptsToU8 (ab 0 + 0xc08#64) .full a63 ∗
        ptsToUninit (ab 0 + 0xc09#64) 0x77 ∗
        m.Heap paI saI ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 193
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 wMid4, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x2c8#64), .int .w64 wMid1]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
     ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
     ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
     OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
     DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
      [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h3f0_72 : (ab 0 + 0x3f0#64).toNat + 72 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 72) (by omega)
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, hkem,
                hf488, hf490, hopk, hf4f1, hf4f2, hf4f3, hf4f8, hf500, hf508, hbf,
                hdirId, hopen, hfs, hu00_90, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hud8,
                hheap, hframe]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  ipm have [hctx_h, hvt] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_id_kp
  dsimp only [DynFutureVtableLoaded]
  ipm have [_hp, _hvt0, _hvt8, _hvt10, hvt18] from hyp hvt
  -- Split ab 0 + 0xd8 (0xba8) to carve out 0x3d8 (7B), 0x3f0 (72B), 0xc00 (8B), 0xc08 (1B)
  ipm have [hud8_300, hu3d8_r] consuming [hud8] by u_split_ab (ab 0) 0xd8 0x300 0x8a8 0x3d8
  ipm have [hu3d8_4, hu3dc_r] consuming [hu3d8_r] by u_split_ab (ab 0) 0x3d8 4 0x8a4 0x3dc
  ipm have [hu3dc_3, hu3df_r] consuming [hu3dc_r] by u_split_ab (ab 0) 0x3dc 3 0x8a1 0x3df
  ipm have [hu3df_11, hu3f0_r] consuming [hu3df_r] by u_split_ab (ab 0) 0x3df 17 0x890 0x3f0
  ipm have [hu3f0_72, hu438_r] consuming [hu3f0_r] by u_split_ab (ab 0) 0x3f0 72 0x848 0x438
  ipm have [hu438_7c8, huc00_r] consuming [hu438_r] by u_split_ab (ab 0) 0x438 0x7c8 0x80 0xc00
  ipm have [huc00_8, huc08_r] consuming [huc00_r] by u_split_ab (ab 0) 0xc00 8 0x78 0xc08
  ipm have [huc08_1, huc09_77] consuming [huc08_r] by u_split_ab (ab 0) 0xc08 1 0x77 0xc09
  -- Step b97: poll idKpFut (cc=1 2:sret)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind_sret 1, 2,
    E.hs.poll_get_id_kp_ok (ab 0 + 0x3f0#64) idKpFut a.identityStorePtr dqIdOwn dqFs tree chIdOwn pa sa,
    getIdentityKeyPairPollSpec, [hu3f0_72, hbf, hdirId, hopen, hfs, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h3f0_al, h3f0_72, hv_id, hpa, hsa⟩
    ipm frame
  ipm intro ⟨pure paI, pure saI, pure hpI, hres, hbf, hdirId, hopen, hfs, hheap⟩
  -- Split ab 0 (0x90) -> 0x70 + 8 + 0x10 + 8 and reclaim hs90/hsa8/hsb0/hsb8/hsd0 for b126 overwrites
  ipm have [hu00_70, hu70_r] consuming [hu00_90] by u_split (p := ab 0) (k := 0x90) (m := 0x70) (n := 0x20) (by decide) rfl
  ipm have [hu70_8, hu78_r] consuming [hu70_r] by u_split_ab (ab 0) 0x70 8 0x18 0x78
  ipm have [hu78_10, hu88_8] consuming [hu78_r] by u_split_ab (ab 0) 0x78 0x10 8 0x88
  v5_ipm_do (repeat prog_pure)
  ipm update hu90_8 consuming [hs90] by u_reclaim8 _ _
  ipm update hua8_8 consuming [hsa8] by u_reclaim8 _ _
  ipm update hub0_8 consuming [hsb0] by u_reclaim8 _ _
  ipm update hub8_8 consuming [hsb8] by u_reclaim8 _ _
  ipm update hud0_8 consuming [hsd0] by u_reclaim8 _ _
  -- Helper: shared b126 tail (drop & free idKpFut) after b126 stores, branching on w22[0] -> b193 / b131
  cases hid_ev : evalGetIdentityKeyPair tree.entries chIdOwn with
  | none =>
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    ipm have ⟨pure pad7, pure pad16, pure hpad_lens, htag1, hpad7, hspe, hpad16⟩ from hyp hres
    ipm have ⟨pure w0, pure tail40, pure hw0, hspe_w0, hspe_t40, hspe_w⟩ consuming [hspe] by
      relocHead_speAny m.Block ((ab 0 + 0x3f0#64) + 8#64) (a.futPtr + 0x250#64) (by bv_omega)
    -- Step b97 branch (1#8 ≠ 2#8 -> b126)
    v5_ipm_do prog_steps_block
    -- Unpack [1#8] ++ pad7 for b126 loads at +0x3f1 (w32) and +0x3f4 (w32)
    rcases h_p7 : pad7 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, pRest⟩⟩⟩⟩⟩⟩⟩
      <;> try (exfalso; rw [h_p7] at hpad_lens; simp at hpad_lens; done)
    have hpRest : pRest = [] := by rw [h_p7] at hpad_lens; simp at hpad_lens; exact hpad_lens.2.1
    subst hpRest
    have hp8_eq : (ptsToU8 (ab 0 + 0x3f0#64) .full 1#8 ∗ ptsTo ((ab 0 + 0x3f0#64) + 1#64) .full [p0, p1, p2, p3, p4, p5, p6]) =
        ptsTo (ab 0 + 0x3f0#64) .full [1#8, p0, p1, p2, p3, p4, p5, p6] := by
      dsimp only [ptsToU8]
      exact (ptsTo_append (addr := ab 0 + 0x3f0#64) (dq := .full) (bs1 := [1#8]) (bs2 := [p0, p1, p2, p3, p4, p5, p6]) (by simp)).symm
    ipm have h3f0_8 consuming [htag1, hpad7] by Entails.of_eq hp8_eq
    -- Split pad16 -> u64 @ 0x428 + u8 @ 0x430 + 7B @ 0x431
    have hp16_sp : ptsTo ((ab 0 + 0x3f0#64) + 56#64) .full pad16 =
        (ptsToU64 (ab 0 + 0x428#64) .full (word64OfBytesLE pad16 0) ∗
         ptsToU8 (ab 0 + 0x430#64) .full (pad16.getD 8 0#8) ∗
         ptsTo (ab 0 + 0x431#64) .full (pad16.drop 9)) := by
      rw [show (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64 by bv_omega,
          split_ptsTo_word64 (ab 0 + 0x428#64) (n := 8) hpad_lens.2.2]
      rcases hd8 : pad16.drop 8 with _ | ⟨b8, r7⟩
      · exfalso; simpa [hpad_lens.2.2] using congrArg List.length hd8
      have hb8 : pad16.getD 8 0#8 = b8 := by
        rw [List.getD_eq_getElem?_getD, show pad16[8]? = (pad16.drop 8)[0]? by simp [List.getElem?_drop], hd8]; rfl
      have hr7 : pad16.drop 9 = r7 := by
        rw [show pad16.drop 9 = (pad16.drop 8).drop 1 by simp [List.drop_drop], hd8]; rfl
      have hr7_len : r7.length = 7 := by
        have hlen := congrArg List.length hd8; simp [hpad_lens.2.2] at hlen; omega
      rw [hb8, hr7, show (ab 0 + 0x428#64) + 8#64 = ab 0 + 0x430#64 by bv_omega]
      have ha := ptsTo_append (addr := ab 0 + 0x430#64) (dq := .full) (bs1 := [b8]) (bs2 := r7) (by simp [hr7_len])
      dsimp only [ptsToU8]
      rw [show b8 :: r7 = [b8] ++ r7 from rfl, ha,
          show BitVec.ofNat 64 ([b8] : List (BitVec 8)).length = 1#64 from rfl,
          show (ab 0 + 0x430#64) + 1#64 = ab 0 + 0x431#64 by bv_omega]
    ipm have [h428_w, h430_b, h431_7] consuming [hpad16] by Entails.of_eq hp16_sp
    have h40_sp := split_tail40_words5 ((ab 0 + 0x3f0#64) + 16#64) hw0.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp
    ipm have hspe_w0 consuming [hspe_w0] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full w0) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    ipm have hspe_t40 consuming [hspe_t40] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full tail40) (by bv_omega : ((ab 0 + 0x3f0#64) + 8#64) + 8#64 = ab 0 + 0x400#64))
    ipm have [ht0, ht1, ht2, ht3, ht4] consuming [hspe_t40] by Entails.of_eq h40_sp
    -- Step b126..b129 -> b130 via shared helper!
    have hb126 := mdp_b126_to_b130 E (ab := ab) retPost tailPost a idKpFut
      1#8 p0 p1 p2 p3 p4 p5 p6 (pad16.getD 8 0#8)
      w0 (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      (word64OfBytesLE (tail40.drop 16) 0) (word64OfBytesLE (tail40.drop 24) 0)
      (word64OfBytesLE (tail40.drop 32) 0) (word64OfBytesLE pad16 0) paI saI
    dsimp only [mdpWpBlock] at hb126
    ipm goal apply by hb126
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hf4f8]; · ipm goal exact hf4f8
    ipm goal split left [hf500]; · ipm goal exact hf500
    ipm goal split left [hbf]; · ipm goal exact hbf
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hua8_8]; · ipm goal exact hua8_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hu3d8_4]; · ipm goal exact hu3d8_4
    ipm goal split left [hu3dc_3]; · ipm goal exact hu3dc_3
    ipm goal split left [h3f0_8]; · ipm goal exact h3f0_8
    ipm goal split left [hspe_w0]; · ipm goal exact hspe_w0
    ipm goal split left [ht0]; · ipm goal exact ht0
    ipm goal split left [ht1]; · ipm goal exact ht1
    ipm goal split left [ht2]; · ipm goal exact ht2
    ipm goal split left [ht3]; · ipm goal exact ht3
    ipm goal split left [ht4]; · ipm goal exact ht4
    ipm goal split left [h428_w]; · ipm goal exact h428_w
    ipm goal split left [h430_b]; · ipm goal exact h430_b
    ipm goal split left [huc00_8]; · ipm goal exact huc00_8
    ipm goal split left [huc08_1]; · ipm goal exact huc08_1
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro [hctx_h, hf4f8, hf500, hs_70, hs_88, hs_90, hs_a8, hs_b0, hs_b8, hs_d0,
               h3d8_7, h3f0_4, h3f4_w, hspe_w0, ht0, ht1, ht2, ht3, ht4, h428_w, h430_b,
               hs_c00, hs_c08, hheap]
    -- Step b130 (tbz 1#64, #0 -> false -> b131) -> b131 (tbnz 1#8, #0 -> true -> b229)!
    v5_ipm_do (prog_enter; prog_steps_block)
    simp only [show (BitVec.zeroExtend 64 1#8 &&& 1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps_block)
    -- Now at b229! Reclaim ourSpkKp, optOpk, futPtr + 0x488..0x7d8, stack scratch!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 229 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load
        [(.const .w64 992#64, []), (.bin .add .w64, [12, 0])] .w64 0 _ (by rfl) (by rfl)
    ipm update u398 consuming [hspk] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
    ipm have ⟨pure opkBs, pure hlOpk, hopk_bs, _⟩ consuming [hopk] by
      reloc_optKeyPair ourOpkKp (a.futPtr + 0x4b0#64) (a.futPtr + 0x4b0#64) (by bv_omega)
    ipm update uf488 consuming [hf488] by u_reclaim8 _ _
    ipm update uf4b0 consuming [hopk_bs] by forget_ptsTo_len (a.futPtr + 0x4b0#64) opkBs 65 hlOpk
    ipm update uf4f1 consuming [hf4f1] by u_reclaim1 _ _
    ipm have uf488_28 consuming [uf488, hf490] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 8 0x20 0x490 0x28)
    ipm have uf488_69 consuming [uf488_28, uf4b0] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x28 65 0x4b0 0x69)
    ipm have uf488_6a consuming [uf488_69, uf4f1] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
    ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
    ipm update uf500 consuming [hf500] by u_reclaim8 _ _
    ipm have uf4f3_d consuming [hf4f3, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
    ipm have uf4f3_15 consuming [uf4f3_d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
    ipm have uf4f3_all consuming [uf4f3_15, hf508] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
    -- Reclaim stack slots
    ipm update u70 consuming [hs_70] by u_reclaim8 _ _
    ipm update u88 consuming [hs_88] by u_reclaim8 _ _
    ipm update ua8 consuming [hs_a8] by u_reclaim8 _ _
    ipm update ub8 consuming [hs_b8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
    ipm update u3d8_7 consuming [h3d8_7] by forget_ptsTo_len (ab 0 + 0x3d8#64) [p0, p1, p2, p3, p4, p5, p6] 7 rfl
    ipm update u3f0_4 consuming [h3f0_4] by forget_ptsTo_len (ab 0 + 0x3f0#64) [1#8, p0, p1, p2] 4 rfl
    ipm update u3f4_4 consuming [h3f4_w] by u_reclaim4 _ _
    ipm update u3f8 consuming [hspe_w0] by u_reclaim8 _ _
    ipm update u400 consuming [ht0] by u_reclaim8 _ _
    ipm update u408 consuming [ht1] by u_reclaim8 _ _
    ipm update u410 consuming [ht2] by u_reclaim8 _ _
    ipm update u418 consuming [ht3] by u_reclaim8 _ _
    ipm update u420 consuming [ht4] by u_reclaim8 _ _
    ipm update u428 consuming [h428_w] by u_reclaim8 _ _
    ipm update u430 consuming [h430_b] by u_reclaim1 _ _
    ipm update u431 consuming [h431_7] by forget_ptsTo_len (ab 0 + 0x431#64) (pad16.drop 9) 7 (by simp [hpad_lens.2.2])
    ipm update uc00 consuming [hs_c00] by u_reclaim8 _ _
    ipm update uc08 consuming [hs_c08] by u_reclaim1 _ _
    ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
    ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
    ipm have hu00_90' consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 0x10)
    ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 0x10 8 0xc8 0x18)
    ipm have ud8_a consuming [hud8_300, u3d8_7] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x300 7 0x3d8 0x307)
    ipm have ud8_b consuming [ud8_a, hu3df_11] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x307 17 0x3df 0x318)
    ipm have u3f0_8 consuming [u3f0_4, u3f4_4] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 4 4 0x3f4 8)
    ipm have ud8_c consuming [ud8_b, u3f0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
    ipm have ud8_d consuming [ud8_c, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 8 0x3f8 0x328)
    ipm have ud8_e consuming [ud8_d, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 8 0x400 0x330)
    ipm have ud8_f consuming [ud8_e, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 8 0x408 0x338)
    ipm have ud8_g consuming [ud8_f, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x338 8 0x410 0x340)
    ipm have ud8_h consuming [ud8_g, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x340 8 0x418 0x348)
    ipm have ud8_i consuming [ud8_h, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 8 0x420 0x350)
    ipm have ud8_j consuming [ud8_i, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 8 0x428 0x358)
    ipm have ud8_k consuming [ud8_j, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x358 1 0x430 0x359)
    ipm have ud8_l consuming [ud8_k, u431] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x359 7 0x431 0x360)
    ipm have ud8_m consuming [ud8_l, hu438_7c8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x360 0x7c8 0x438 0xb28)
    ipm have ud8_n consuming [ud8_m, uc00] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xb28 8 0xc00 0xb30)
    ipm have ud8_o consuming [ud8_n, uc08] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xb30 1 0xc08 0xb31)
    ipm have hud8_all consuming [ud8_o, huc09_77] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xb31 0x77 0xc09 0xba8)
    have h229 := mdp_ppi_drop_kpk_err_b229 E ab retPost tailPost a [] curr' paI saI kpkPub kpkSec w0
      (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
      (word64OfBytesLE (tail40.drop 24) 0 >>> 8#64) (word64OfBytesLE tail40 0 >>> 32#64)
      (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      ha hw0.1.2 hw0.1.1 hw0.2 rfl rfl rfl rfl rfl
    dsimp only [mdpWpBlock, MdpPpiStackErrOwn] at h229
    ipm goal apply by h229
    ipm goal split left [hctx_h]; · dsimp only [HeldCtx]; ipm goal exact hctx_h
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0]; · ipm goal exact hf0
    ipm goal split left [hargs]; · ipm goal exact hargs
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [h250]; · ipm goal exact h250
    ipm goal split left [h2c0]; · ipm goal exact h2c0
    ipm goal split left [h2c1]; · ipm goal exact h2c1
    ipm goal split left [henv]; · ipm goal exact henv
    ipm goal split left [u398]; · ipm goal exact u398
    ipm goal split left [hkem]; · ipm goal exact hkem
    ipm goal split left [uf488_6a]; · ipm goal exact uf488_6a
    ipm goal split left [hf4f2]; · ipm goal exact hf4f2
    ipm goal split left [uf4f3_all]; · ipm goal exact uf4f3_all
    ipm goal split left [hu00_90', hs_90, hu98_18, hs_b0, hub8_18, hs_d0, hud8_all]; · ipm frame
    ipm goal split left [hspe_w]; ·
      ipm have hspe_w consuming [hspe_w] by
        Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full)
          (by bv_omega : a.futPtr + 0x250#64 + 8#64 = a.futPtr + 0x258#64))
      ipm goal exact hspe_w
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro [hpr, hf0', h2c0', h2c1', hs_all, hheap']
    ipm goal apply by herr paI saI hid_ev hpI.1 hpI.2
    ipm frame
  | some p =>
    rcases p with ⟨ourIk, ourIdSk⟩
    dsimp only [PollReadyIdentityKeyPairResultOwn]
    ipm have ⟨pure pad7K, pure hpad7K, htag0, hid_kp, hpad7_pts⟩ from hyp hres
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63,
            hid_sp, hfold_ik, hfold_sk⟩ := split_id_kp_sret_1 (ab 0 + 0x3f0#64) (a.futPtr + 0x798#64) ourIk ourIdSk
    -- Step b97 branch (0#8 ≠ 2#8 -> b126)
    v5_ipm_do prog_steps_block
    ipm have hid_kp consuming [hid_kp] by
      Entails.of_eq (congrArg (fun p => IdentityKeyPairAt p .full ourIk ourIdSk)
        (by bv_omega : (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid_sp
    ipm have [h3f0_8, hw0, hw1, hw2, hw3, hw4, hw5, hw55, ha63] consuming [htag0, hid_kp] by hid_sp
    -- Step b126..b129 -> b130 via shared helper!
    have hb126 := mdp_b126_to_b130 E (ab := ab) retPost tailPost a idKpFut
      0#8 a0 a1 a2 a3 a4 a5 a6 a63 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 paI saI
    dsimp only [mdpWpBlock] at hb126
    ipm goal apply by hb126
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hf4f8]; · ipm goal exact hf4f8
    ipm goal split left [hf500]; · ipm goal exact hf500
    ipm goal split left [hbf]; · ipm goal exact hbf
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hua8_8]; · ipm goal exact hua8_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hu3d8_4]; · ipm goal exact hu3d8_4
    ipm goal split left [hu3dc_3]; · ipm goal exact hu3dc_3
    ipm goal split left [h3f0_8]; · ipm goal exact h3f0_8
    ipm goal split left [hw0]; · ipm goal exact hw0
    ipm goal split left [hw1]; · ipm goal exact hw1
    ipm goal split left [hw2]; · ipm goal exact hw2
    ipm goal split left [hw3]; · ipm goal exact hw3
    ipm goal split left [hw4]; · ipm goal exact hw4
    ipm goal split left [hw5]; · ipm goal exact hw5
    ipm goal split left [hw55]; · ipm goal exact hw55
    ipm goal split left [ha63]; · ipm goal exact ha63
    ipm goal split left [huc00_8]; · ipm goal exact huc00_8
    ipm goal split left [huc08_1]; · ipm goal exact huc08_1
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro [hctx_h, hf4f8, hf500, hs_70, hs_88, hs_90, hs_a8, hs_b0, hs_b8, hs_d0,
               h3d8_7, h3f0_4, h3f4_w, hw0, hw1, hw2, hw3, hw4, hw5, hw55, ha63,
               hs_c00, hs_c08, hheap]
    -- Step b130 (tbz 0#64, #0 -> true -> b193)!
    v5_ipm_do (prog_enter; prog_steps_block)
    simp only [show (BitVec.zeroExtend 64 0#8 &&& 1#64 == 0#64) = true by decide, ↓reduceIte]
    -- Reclaim futPtr + 0x4f8/0x500 and ab 0 + 0x3f0..0x438 at b193!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 193 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 984, [])] .w32 0 _ (by rfl) (by rfl)
    ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
    ipm update uf500 consuming [hf500] by u_reclaim8 _ _
    ipm have uf4f3_d consuming [hf4f3, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
    ipm have uf4f3_15 consuming [uf4f3_d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
    ipm have uf4f3_all consuming [uf4f3_15, hf508] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
    ipm update u3f0_4 consuming [h3f0_4] by forget_ptsTo_len (ab 0 + 0x3f0#64) [0#8, a0, a1, a2] 4 rfl
    ipm update u3f4_4 consuming [h3f4_w] by u_reclaim4 _ _
    ipm update u3f8 consuming [hw0] by u_reclaim8 _ _
    ipm update u400 consuming [hw1] by u_reclaim8 _ _
    ipm update u408 consuming [hw2] by u_reclaim8 _ _
    ipm update u410 consuming [hw3] by u_reclaim8 _ _
    ipm update u418 consuming [hw4] by u_reclaim8 _ _
    ipm update u420 consuming [hw5] by u_reclaim8 _ _
    ipm update u428 consuming [hw55] by u_reclaim8 _ _
    ipm update u430 consuming [ha63] by u_reclaim1 _ _
    ipm have hpad7_pts consuming [hpad7_pts] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full pad7K) (by bv_omega : (ab 0 + 0x3f0#64) + 65#64 = ab 0 + 0x431#64))
    ipm update u431 consuming [hpad7_pts] by forget_ptsTo_len (ab 0 + 0x431#64) pad7K 7 hpad7K.2
    ipm have u3f0_8 consuming [u3f0_4, u3f4_4] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 4 4 0x3f4 8)
    ipm have u3df_19 consuming [hu3df_11, u3f0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 17 8 0x3f0 25)
    ipm have u3df_a consuming [u3df_19, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 25 8 0x3f8 33)
    ipm have u3df_b consuming [u3df_a, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 33 8 0x400 41)
    ipm have u3df_c consuming [u3df_b, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 41 8 0x408 49)
    ipm have u3df_d consuming [u3df_c, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 49 8 0x410 57)
    ipm have u3df_e consuming [u3df_d, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 57 8 0x418 65)
    ipm have u3df_f consuming [u3df_e, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 65 8 0x420 73)
    ipm have u3df_g consuming [u3df_f, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 73 8 0x428 81)
    ipm have u3df_h consuming [u3df_g, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 81 1 0x430 82)
    ipm have u3df_i consuming [u3df_h, u431] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 82 7 0x431 89)
    ipm have hu3df_all consuming [u3df_i, hu438_7c8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3df 89 0x7c8 0x438 0x821)
    have hok' := hok ourIk ourIdSk paI saI a0 a1 a2 a3 a4 a5 a6 a63 skHead7
      wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 hid_ev hpI.1 hpI.2 hfold_ik hfold_sk
    dsimp only [mdpWpBlock] at hok'
    ipm goal apply by hok'
    dsimp only [HeldCtx]; ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
