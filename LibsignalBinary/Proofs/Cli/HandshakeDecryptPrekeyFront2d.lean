/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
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
# `message_decrypt_prekey` Stage A Part 2d (`Cli.HandshakeDecryptPrekeyFront2d`)

ProofLib V5 proof of `get_pre_key` polling (`b117`), future drop (`b161..b165`),
`PreKeyRecord::key_pair` (`b166`, fractional `Qp.half` borrow/unborrow), error cleanup
(`b167..b171`, `b209 -> b229`), unaligned `KeyPair` copy (`b219..b222 -> b579 -> b97`),
and combined `get_kyber_pre_key` + optional `get_pre_key` (`b114 -> b97`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d

open Arm64 (
  FsTree leBytes32 leBytes64 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Qp Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_nil ptsTo_split_own ptsTo_agree extract_pers word64OfBytesLE_leBytes64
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
open CryptoGames.LibsignalSession (ShaCompress KeyPair SignalProtocolError)
open CryptoVerification.RecordCodecs (PreKeyRecord SignedPreKeyRecordStructure)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  SignalProtocolErrorAnyOwn SignalProtocolErrorOwn RustVecU8Own
  KeyPairAt KemKeyPairOwn PreKeyRecordOwn ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes OptKeyPairAt PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityKeyPairFutVtAtom getPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  DynFutureVtableLoaded noopRetSpec
  DirValidRead SpkFileBounded oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  evalGetPreKey evalGetKyberPreKey PollReadyPreKeyResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec getPreKeyPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode CurveKeyPairSerdeResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt preKeyRecordKeyPairSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (relocHead_speAny)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn boxedFut16Id_to_raw
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpSymAddr mdpMcs mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  ab0_bound ab0_mod8 u_split u_split_ab u_reclaim8 forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv MdpPpiStackErrOwn
  u_reclaim1 split_tail40_words5 mdp_ppi_drop_kpk_err_b229
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  spe_err_to_any cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn
  unpack_vecU8_full forget_vec_to_opt split_kp_sret_1
  split_8_for_w32_4 split_8_for_w32_1 split_4_to_3_1 split_4_to_1_3 join_3_4_to_7
  u_reclaim_keyPair heldCtx_proj
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c (
  mdp_dispatch_id_kp_b579 mdp_front_get_kpk_b114
)

/-! ## 1. Local V5 Helpers & Fractional `Qp.half` Borrow/Unborrow for `&PreKeyRecord` (`56` B) -/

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

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := fun h => by
  have hq : Qp.half.val = Qp.full.val := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢ ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) (pure_sepConj_elim_left fun heq => ?_)
  subst heq; refine pure_sepConj_intro_left rfl ?_; rw [ptsTo_half_split]; exact Entails.rfl

private theorem ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢ ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64; refine Entails.trans (ptsTo_half_merge_agree (by simp)) (pure_sepConj_elim_left fun heq => ?_)
  exact pure_sepConj_intro_left (by simpa only [word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) heq) Entails.rfl

/-- Caller's retained `Qp.half` witness for a stack-copied `PreKeyRecord` (`56` B at `recPtr`). -/
private def PreKeyRecHalfWitness (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    (capPub : Nat) (pubPtr : BitVec 64) (pubBs : List (BitVec 8))
    (capPriv : Nat) (privPtr : BitVec 64) (privBs : List (BitVec 8))
    (opkId : BitVec 32) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr (.own Qp.half) (BitVec.ofNat 64 capPub) ∗
  ptsToU64 (recPtr + 8#64) (.own Qp.half) pubPtr ∗
  ptsToU64 (recPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 pubBs.length) ∗
  ptsTo pubPtr (.own Qp.half) pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
  ptsToU64 (recPtr + 24#64) (.own Qp.half) (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (recPtr + 32#64) (.own Qp.half) privPtr ∗
  ptsToU64 (recPtr + 40#64) (.own Qp.half) (BitVec.ofNat 64 privBs.length) ∗
  ptsTo privPtr (.own Qp.half) privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
  ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)

private theorem vec_borrow_half (block : BitVec 64 → Nat → SepProp) {hdrPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs := by
  dsimp only [ptsToU64]
  rw [ptsTo_half_split hdrPtr, ptsTo_half_split (hdrPtr + 8#64), ptsTo_half_split (hdrPtr + 16#64), ptsTo_half_split bufPtr]
  have hbody : ptsTo bufPtr (.own Qp.half) bs =
      (if cap = 0 then emp else ptsTo bufPtr (.own Qp.half) bs ∗
        (if Dfrac.own Qp.half = Dfrac.full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) := by
    cases cap with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  have hpack : (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr (.own Qp.half) bs) ⊢ RustVecU8Own block hdrPtr (.own Qp.half) bs := by
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hbody]; dsimp only [ptsToU64]; sep_perm
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem vec_unborrow_to_opt (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
     ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
     ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr (.own Qp.half) bs ∗ VecTailOwn block bufPtr bs.length cap) ⊢
      |==> (ptsToUninit hdrPtr 24 ∗ OptBlockOwn block bufPtr cap) := by
  dsimp only [RustVecU8Own]
  ipm enter as [hv, hc2, hp2, hl2, hbs2, htail]
  ipm have ⟨pure cap', pure bufPtr', pure hv_p, hc1, hp1, hl1, hbody⟩ from hyp hv
  have hbody_eq : (if cap' = 0 then emp else ptsTo bufPtr' (.own Qp.half) bs ∗
      (if Dfrac.own Qp.half = Dfrac.full then ptsToUninit (bufPtr' + BitVec.ofNat 64 bs.length) (cap' - bs.length) ∗ block bufPtr' cap' else emp)) =
      ptsTo bufPtr' (.own Qp.half) bs := by
    cases cap' with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  ipm have hbs1 consuming [hbody] by Entails.of_eq hbody_eq
  ipm have [pure _heqC, hcFull] consuming [hc1, hc2] by ptsToU64_half_merge_agree
  ipm have [pure heqP, hpFull] consuming [hp1, hp2] by ptsToU64_half_merge_agree
  ipm have [pure _heqL, hlFull] consuming [hl1, hl2] by ptsToU64_half_merge_agree
  subst heqP
  ipm have [pure _heqB, hbsFull] consuming [hbs1, hbs2] by ptsTo_half_merge_agree (bs1 := bs) (bs2 := bs) rfl
  ipm update u0 consuming [hcFull] by u_reclaim8 _ _
  ipm update u8 consuming [hpFull] by u_reclaim8 _ _
  ipm update u16 consuming [hlFull] by u_reclaim8 _ _
  ipm have u0_16 consuming [u0, u8] by Entails.of_eq (uninit_merge_0 hdrPtr 8 8 16)
  ipm have u0_24 consuming [u0_16, u16] by Entails.of_eq (uninit_merge_0 hdrPtr 16 8 24)
  ipm update hopt consuming [hbsFull, htail] by forget_vec_to_opt block bufPtr' bs cap hle hbnd
  ipm goal apply by AtomSep.bupd_intro
  ipm frame

private theorem preKeyRecord_borrow_half (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64} {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hrec : recPtr.toNat + 56 ≤ 2 ^ 64) (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63) (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63) (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (ptsToU64 recPtr .full (BitVec.ofNat 64 capPub) ∗ ptsToU64 (recPtr + 8#64) .full pubPtr ∗
     ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 pubBs.length) ∗
     ptsTo pubPtr .full pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
     ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (recPtr + 32#64) .full privPtr ∗
     ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 privBs.length) ∗
     ptsTo privPtr .full privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
     ptsTo (recPtr + 48#64) .full (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4 := by
  have hv1 := vec_borrow_half block (hdrPtr := recPtr) (by omega) hpub_le hcapPub63 hpub_ne hpub_bnd
  have hv2 := vec_borrow_half block (hdrPtr := recPtr + 24#64) (by bv_omega) hpriv_le hcapPriv63 hpriv_ne hpriv_bnd
  rw [ptsTo_half_split (recPtr + 48#64) (leBytes32 opkId ++ pad4)]
  have hid_sp : ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4) =
      (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4) := by
    have hp := ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half) (bs1 := leBytes32 opkId) (bs2 := pad4) (by simp [hl4])
    dsimp only [ptsToU32]; simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  have hpack : (RustVecU8Own block recPtr (.own Qp.half) pubBs ∗
      RustVecU8Own block (recPtr + 24#64) (.own Qp.half) privBs ∗
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId := by
    rw [hid_sp]; unfold PreKeyRecordOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨hrec, hl4⟩, emp_sepConj]; sep_perm
  unfold PreKeyRecHalfWitness; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem preKeyRecord_unborrow_to_opt (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64} {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
     PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4) ⊢
      |==> (ptsToUninit recPtr 56 ∗ OptBlockOwn block pubPtr capPub ∗ OptBlockOwn block privPtr capPriv) := by
  dsimp only [PreKeyRecordOwn, PreKeyRecHalfWitness]
  ipm enter as [hrec, hw]
  ipm have ⟨pure pad4', pure hrec_p, hv1, hv2, hid1, hp4_1⟩ from hyp hrec
  ipm have [hc1, hp1, hl1, hbs1, ht1, hc2, hp2, hl2, hbs2, ht2, hid2] from hyp hw
  have hid_jn : (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4') =
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4') := by
    have hp := (ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half) (bs1 := leBytes32 opkId) (bs2 := pad4') (by simp [hrec_p.2])).symm
    dsimp only [ptsToU32]; simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  ipm have hid1' consuming [hid1, hp4_1] by Entails.of_eq hid_jn
  ipm have [pure _heqId, hidFull] consuming [hid1', hid2] by
    ptsTo_half_merge_agree (addr := recPtr + 48#64) (bs1 := leBytes32 opkId ++ pad4') (bs2 := leBytes32 opkId ++ pad4) (by simp [hrec_p.2, hl4])
  ipm update u48 consuming [hidFull] by forget_ptsTo_len (recPtr + 48#64) (leBytes32 opkId ++ pad4) 8 (by simp [hl4])
  ipm update [u0_24, hoptPub] consuming [hv1, hc1, hp1, hl1, hbs1, ht1] by
    vec_unborrow_to_opt block recPtr pubPtr capPub pubBs hpub_le hpub_bnd
  ipm have hp2' consuming [hp2] by Entails.of_eq (congrArg (fun p => ptsToU64 p (.own Qp.half) privPtr) (by bv_omega : recPtr + 32#64 = (recPtr + 24#64) + 8#64))
  ipm have hl2' consuming [hl2] by Entails.of_eq (congrArg (fun p => ptsToU64 p (.own Qp.half) (BitVec.ofNat 64 privBs.length)) (by bv_omega : recPtr + 40#64 = (recPtr + 24#64) + 16#64))
  ipm update [u24_24, hoptPriv] consuming [hv2, hc2, hp2', hl2', hbs2, ht2] by
    vec_unborrow_to_opt block (recPtr + 24#64) privPtr capPriv privBs hpriv_le hpriv_bnd
  ipm have u0_48 consuming [u0_24, u24_24] by Entails.of_eq (uninit_merge_0 recPtr 24 24 48)
  ipm have u0_56 consuming [u0_48, u48] by Entails.of_eq (uninit_merge_0 recPtr 48 8 56)
  ipm goal apply by AtomSep.bupd_intro
  ipm frame

/-! ## 2. `get_pre_key` Future Drop (`b161..b165`) -/

set_option maxHeartbeats 600000 in
/-- Steps `b161..b165`: drops `opkFut` (`BoxedFuture16IdOwn`), spills `0xaa8, 0xab8, 0xac0, 0xad0`
to stack slots `0x70, 0x88, 0xd0, 0xb0`, and branches on `wAa0 == -1` to `b209` (`Err`) or `b166` (`Ok`). -/
private theorem mdp_drop_opk_fut_b161 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (opkFut wAa0 wAa8 wAb0 wAb8 wAc0 wAc8 wAd0 : BitVec 64)
    (id : BitVec 32) {pa sa : Nat} :
    (HeldCtx ctx ∗
     BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr id 1#8 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
     ptsToU64 (ab 0 + 0xaa8#64) .full wAa8 ∗
     ptsToU64 (ab 0 + 0xab0#64) .full wAb0 ∗
     ptsToU64 (ab 0 + 0xab8#64) .full wAb8 ∗
     ptsToU64 (ab 0 + 0xac0#64) .full wAc0 ∗
     ptsToU64 (ab 0 + 0xac8#64) .full wAc8 ∗
     ptsToU64 (ab 0 + 0xad0#64) .full wAd0 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0x90#64) 8 ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 8 ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     m.Heap pa sa ∗
     ((HeldCtx ctx ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
       ptsToU64 (ab 0 + 0xaa8#64) .full wAa8 ∗
       ptsToU64 (ab 0 + 0xab0#64) .full wAb0 ∗
       ptsToU64 (ab 0 + 0xab8#64) .full wAb8 ∗
       ptsToU64 (ab 0 + 0xac0#64) .full wAc0 ∗
       ptsToU64 (ab 0 + 0xac8#64) .full wAc8 ∗
       ptsToU64 (ab 0 + 0xad0#64) .full wAd0 ∗
       ptsToU64 (ab 0 + 0x70#64) .full wAa8 ∗
       ptsToU64 (ab 0 + 0x88#64) .full wAb8 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full wAd0 ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xd0#64) .full wAc0 ∗
       m.Heap pa sa) -∗
      if (wAa0 + 1#64 == 0#64) then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 209
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 wAc8, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 wAb0, .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 166
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 wAc8, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 wAa0, .int .w64 wAb0, .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 161
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x390#64), .int .w64 wAa0, .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hbf, h4f8, h500, haa8, hab0, hab8, hac0, hac8, had0,
                u70, u88, u90, ub0, ub8, ud0, hheap, hk]
  ipm have [hctx, hvt] consuming [hctx] by heldCtx_proj E.hs.vt_get_opk
  dsimp only [DynFutureVtableLoaded]
  ipm have [hvt0, hvt8, hvt10, _hvt18] from hyp hvt
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hsd0 consuming [H] by Entails.rfl
  ipm have hs90 consuming [H1] by Entails.rfl
  ipm have hs88 consuming [H11] by Entails.rfl
  ipm have hsb8 consuming [H111] by Entails.rfl
  ipm have hsb0 consuming [H1111] by Entails.rfl
  ipm have hs70 consuming [H11111] by Entails.rfl
  cases hdrop0 : (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) with
  | true =>
    simp only [↓reduceIte]
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_opk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk opkFut 16 pa sa, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hheap'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm goal apply hyp hk
    dsimp only [ptsToU64]; ipm frame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind 4, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by
      ipm goal pure
    ipm intro pure _r0; ipm intro _
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_opk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk opkFut 16 pa sa, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hheap'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm goal apply hyp hk
    dsimp only [ptsToU64]; ipm frame

/-! ## 3. `PreKeyRecord::key_pair` Error Cleanup (`b167..b171 -> b229`) -/

set_option maxHeartbeats 800000 in
private theorem mdp_opk_err_b167 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa capPub capPriv : Nat}
    {pubPtr privPtr wB0 : BitVec 64}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {err : SignalProtocolError}
    (ha : MdpArgsValid a)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) :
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
     ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x320 ∗
     SignalProtocolErrorOwn m.Block (ab 0 + 0x3f8#64) .full err ∗
     ptsToUninit (ab 0 + 0x428#64) 0x858 ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 167
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 a.cxPtr,
       .int .w64 (ab 0 + 3216#64), .int .w64 (BitVec.ofNat 64 capPub),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, hkem,
                hf488, hf490, hf4f1, h4f2, hf4f3, hu00_70, hs70, hu78_10, hs88, hs90,
                hu98_18, hsb0, hub8_18, hsd0, hud8_320, hspe, hu428_858,
                hblkPub, hblkPriv, hheap, hret]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  ipm have hspe_any consuming [hspe] by spe_err_to_any m.Block (ab 0 + 0x3f8#64) err
  ipm have hspe_rel consuming [hspe_any] by relocHead_speAny m.Block (ab 0 + 0x3f8#64) (a.futPtr + 0x250#64) hfut250_48
  ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
  rcases hspe_p with ⟨⟨hw0_ne2, hw0_ne3⟩, ht40⟩
  ipm have hspe_w consuming [hspe_w] by
    Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) (by bv_omega : (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64))
  have htl40_w5 : ptsTo ((ab 0 + 0x3f8#64) + 8#64) .full tail40 =
      (ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE tail40 0) ∗
       ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
       ptsToU64 (ab 0 + 0x410#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
       ptsToU64 (ab 0 + 0x418#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
       ptsToU64 (ab 0 + 0x420#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
    rw [show (ab 0 + 0x3f8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
        split_tail40_words5 (ab 0 + 0x400#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
  -- Reclaim hsb0 right at b167 entry (b167 starts with loads, then overwrites ab 0 + 0xb0 with ht4)
  v5_ipm_do (prog_enter; repeat prog_pure)
  ipm update ub0_old consuming [hsb0] by u_reclaim8 _ _
  v5_ipm_do prog_steps
  ipm have hsb0_new consuming [H] by Entails.rfl
  -- Step 1: conditional dealloc pubPtr (b167 -> b168 -> b169)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 169
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 169
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 168
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (BitVec.ofNat 64 capPub),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, h70, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPub == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPub63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk pubPtr capPub pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpub_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk1; ipm frame
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hs70]; · ipm goal exact hs70
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs70, hheap]
  -- Step 2: conditional dealloc privPtr (b169 -> b170 -> b171)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 171
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 171
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 w0,
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 170
          [.int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 w0, .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 8) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, hd0, hh, hk2]
    by_cases h0 : capPriv = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk2; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPriv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPriv63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk privPtr capPriv pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpriv_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk2; ipm frame
  dsimp only [mdpWpBlock] at hstep2
  ipm goal apply by hstep2
  ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hsd0, hheap]
  -- Step b171: overwrites ab 0 + 0xd0 with t2, reads futPtr + 0x4f1 (= 1#8 -> tbnz taken -> b229)!
  v5_ipm_do (prog_enter; repeat prog_pure)
  ipm update ud0_old consuming [hsd0] by u_reclaim8 _ _
  v5_ipm_do prog_steps_block
  ipm have hsd0_new consuming [H] by Entails.rfl
  -- Now at b229! Reclaim ourSpkKp, futPtr + 0x488/0x4f1, and stack slots, then apply mdp_ppi_drop_kpk_err_b229!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 229 args) :=
    fun _ => mdp_wpBlock_elimBupd_of_pures_load
      [(.const .w64 992#64, []), (.bin .add .w64, [12, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm update u398_40 consuming [hspk_kp] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
  ipm update uf488 consuming [hf488] by u_reclaim8 _ _
  ipm update uf4f1 consuming [hf4f1] by u_reclaim1 _ _
  ipm have uf488_69 consuming [uf488, hf490] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 8 0x61 0x490 0x69)
  ipm have uf488_6a consuming [uf488_69, uf4f1] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm update u3f8 consuming [hw0_pts] by u_reclaim8 _ _
  ipm update u400 consuming [ht0] by u_reclaim8 _ _
  ipm update u408 consuming [ht1] by u_reclaim8 _ _
  ipm update u410 consuming [ht2] by u_reclaim8 _ _
  ipm update u418 consuming [ht3] by u_reclaim8 _ _
  ipm update u420 consuming [ht4] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm have u3f8_16 consuming [u3f8, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 8 8 0x400 16)
  ipm have u3f8_24 consuming [u3f8_16, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 16 8 0x408 24)
  ipm have u3f8_32 consuming [u3f8_24, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 24 8 0x410 32)
  ipm have u3f8_40 consuming [u3f8_32, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 32 8 0x418 40)
  ipm have u3f8_48 consuming [u3f8_40, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 40 8 0x420 48)
  ipm have hud8_350 consuming [hud8_320, u3f8_48] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 48 0x3f8 0x350)
  ipm have hud8_ba8 consuming [hud8_350, hu428_858] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 0x858 0x428 0xba8)
  have h229 := mdp_ppi_drop_kpk_err_b229 E ab retPost tailPost a [] curr' pa sa kpkPub kpkSec w0
    (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
    (word64OfBytesLE tail40 0 >>> 32)
    (word64OfBytesLE tail40 0)
    (word64OfBytesLE (tail40.drop 8) 0)
    ha hw0_ne3 hw0_ne2 ht40
    rfl rfl rfl rfl (by simp)
  dsimp only [mdpWpBlock] at h229
  ipm goal apply by h229
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0]; · ipm goal exact hf0
  ipm goal split left [hargs]; · ipm goal exact hargs
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [h250]; · ipm goal exact h250
  ipm goal split left [h2c0]; · ipm goal exact h2c0
  ipm goal split left [h2c1]; · ipm goal exact h2c1
  ipm goal split left [henv]; · ipm goal exact henv
  ipm goal split left [u398_40]; · ipm goal exact u398_40
  ipm goal split left [hkem]; · ipm goal exact hkem
  ipm goal split left [uf488_6a]; · ipm goal exact uf488_6a
  ipm goal split left [h4f2]; · ipm goal exact h4f2
  ipm goal split left [hf4f3]; · ipm goal exact hf4f3
  ipm goal split left [hu00_90, hs90, hu98_18, hsb0_new, hub8_18, hsd0_new, hud8_ba8]
  · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
  ipm goal split left [hspe_w]; · ipm goal exact hspe_w
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal exact hret

/-! ## 4. `PreKeyRecord::key_pair` Ok Path (`b219..b222 -> b579 -> b97`) -/

set_option maxHeartbeats 1200000 in
/-- Steps `b219..b222 -> b579 -> b97`: unaligned 64-byte copy of `ourOpkKp` from `ab 0 + 0x3f1`
to `a.futPtr + 0x4b1` with tag `1#8` at `a.futPtr + 0x4b0`, frees `opkRec`'s 2 `Vec<u8>` buffers,
and dispatches `get_identity_key_pair()` via `mdp_dispatch_id_kp_b579` into `b97`. -/
private theorem mdp_opk_ok_b219 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa capPub capPriv : Nat}
    {pubPtr privPtr opkFut wB0 : BitVec 64}
    {ourSpkKp ourOpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa16 : mallocPhysCost 16 ≤ pa) (hsa16 : mallocSlotsCost 16 ≤ sa)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) :
    (HeldCtx ctx ∗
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
     ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x318 ∗
     ptsToU8 (ab 0 + 0x3f0#64) .full 0#8 ∗
     KeyPairAt (ab 0 + 0x3f1#64) .full ourOpkKp ∗
     ptsToUninit (ab 0 + 0x431#64) 0x84f ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (idKpFut : BitVec 64),
      ((ctx ∗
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
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16) ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
         [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 219
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (BitVec.ofNat 64 capPub), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, hkem,
                hf488, hf490_61, hf4f1, h4f2, hf4f3, hf4f8, hf500, hf508,
                hu00_70, hs70, hu78_10, hs88, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0,
                hud8_318, hkp0, hkp64, hu431_84f, hblkPub, hblkPriv, hheap, hframe, hok_k]
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hf4b1_64 : (a.futPtr + 0x4b1#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  -- Split KeyPairAt at ab 0 + 0x3f0..0x431 into 7 chunks via split_kp_sret_1
  rcases split_kp_sret_1 (ab 0 + 0x3f0#64) (a.futPtr + 0x4b1#64) ourOpkKp hf4b1_64 with
    ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hkp_sp, hkp_join⟩
  ipm have hkp64 consuming [hkp64] by
    Entails.of_eq (congrArg (fun p => KeyPairAt p .full ourOpkKp) (by bv_omega : ab 0 + 0x3f1#64 = (ab 0 + 0x3f0#64) + 1#64))
  ipm have [hkp_head8, hkp_q0, hkp_w2, hkp_w3, hkp_q4, hkp_w55, hkp_a63] consuming [hkp0, hkp64] by hkp_sp
  -- Normalize chunk addresses to match b219's addressing (sp+off and x26+off where x26 = ab 0 + 0x380)
  ipm have hkp_q0 consuming [hkp_q0] by
    Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid0) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = (ab 0 + 0x380#64) + 0x78#64))
  ipm have hkp_w2 consuming [hkp_w2] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full wMid2) (by bv_omega : (ab 0 + 0x3f0#64) + 24#64 = ab 0 + 0x408#64))
  ipm have hkp_w3 consuming [hkp_w3] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full wMid3) (by bv_omega : (ab 0 + 0x3f0#64) + 32#64 = ab 0 + 0x410#64))
  ipm have hkp_q4 consuming [hkp_q4] by
    Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid4) (by bv_omega : (ab 0 + 0x3f0#64) + 40#64 = (ab 0 + 0x380#64) + 0x98#64))
  ipm have hkp_w55 consuming [hkp_w55] by
    Entails.of_eq (congrArg (fun p => ptsToU64 p .full w55) (by bv_omega : (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64))
  ipm have hkp_a63 consuming [hkp_a63] by
    Entails.of_eq (congrArg (fun p => ptsToU8 p .full a63) (by bv_omega : (ab 0 + 0x3f0#64) + 64#64 = ab 0 + 0x430#64))
  -- Split a.futPtr + 0x490 (0x61) into 0x20 | 0x4b0 (1) | 0x4b1 (4, 3) | 0x4b8 (16) | 0x4c8 (8) | 0x4d0 (8) | 0x4d8 (16) | 0x4e8 (8) | 0x4f0 (1)
  ipm have [hf490_20, hf4b0_41] consuming [hf490_61] by u_split_ab a.futPtr 0x490 0x20 0x41 0x4b0
  ipm have [hf4b0_1, hf4b1_40] consuming [hf4b0_41] by u_split_ab a.futPtr 0x4b0 1 64 0x4b1
  ipm have [hf4b1_4, hf4b5_3c] consuming [hf4b1_40] by u_split_ab a.futPtr 0x4b1 4 60 0x4b5
  ipm have [hf4b5_3, hf4b8_39] consuming [hf4b5_3c] by u_split_ab a.futPtr 0x4b5 3 57 0x4b8
  ipm have [hf4b8_16, hf4c8_29] consuming [hf4b8_39] by u_split_ab a.futPtr 0x4b8 16 41 0x4c8
  ipm have [hf4c8_8, hf4d0_21] consuming [hf4c8_29] by u_split_ab a.futPtr 0x4c8 8 33 0x4d0
  ipm have [hf4d0_8, hf4d8_19] consuming [hf4d0_21] by u_split_ab a.futPtr 0x4d0 8 25 0x4d8
  ipm have [hf4d8_16, hf4e8_9] consuming [hf4d8_19] by u_split_ab a.futPtr 0x4d8 16 9 0x4e8
  ipm have [hf4e8_8, hf4f0_1] consuming [hf4e8_9] by u_split_ab a.futPtr 0x4e8 8 1 0x4f0
  -- Normalize [x24 + 0x1f0] and [x24 + 0x210] where x24 = a.futPtr + 0x2c8
  ipm have hf4b8_16' consuming [hf4b8_16] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 16) (by bv_omega : a.futPtr + 0x4b8#64 = (a.futPtr + 0x2c8#64) + 0x1f0#64))
  ipm have hf4d8_16' consuming [hf4d8_16] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 16) (by bv_omega : a.futPtr + 0x4d8#64 = (a.futPtr + 0x2c8#64) + 0x210#64))
  -- Split hud8_318 for ab 0 + 0x280 (8B), 0x288 (1B), 0x3c0 (3B + 4B)
  ipm have [hud8_1a8, hu280_170] consuming [hud8_318] by u_split_ab (ab 0) 0xd8 0x1a8 0x170 0x280
  ipm have [hu280_8, hu288_168] consuming [hu280_170] by u_split_ab (ab 0) 0x280 8 0x168 0x288
  ipm have [hu288_1, hu289_167] consuming [hu288_168] by u_split_ab (ab 0) 0x288 1 0x167 0x289
  ipm have [hu289_137, hu3c0_30] consuming [hu289_167] by u_split_ab (ab 0) 0x289 0x137 0x30 0x3c0
  ipm have [hu3c0_3, hu3c3_2d] consuming [hu3c0_30] by u_split_ab (ab 0) 0x3c0 3 0x2d 0x3c3
  ipm have [hu3c3_4, hu3c7_29] consuming [hu3c3_2d] by u_split_ab (ab 0) 0x3c3 4 0x29 0x3c7
  ipm have hu3c3_4' consuming [hu3c3_4] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 4) (by bv_omega : ab 0 + 0x3c3#64 = (ab 0 + 0x380#64) + 0x43#64))
  -- Step 1 of b219: split hkp_head8 for `ldr w8, [sp, #0x3f4]`
  ipm have [hkp_lo4, hkp_hi4] consuming [hkp_head8] by
    Entails.of_eq (split_8_for_w32_4 (ab 0 + 0x3f0#64) 0#8 a0 a1 a2 a3 a4 a5 a6)
  ipm have hkp_hi4 consuming [hkp_hi4] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x3f0#64) + 4#64 = ab 0 + 0x3f4#64))
  v5_ipm_do (prog_enter; prog_steps)
  -- Re-split hkp_head8 for `ldur w9, [x26, #0x71]` (x26 + 0x71 = ab 0 + 0x3f1)
  ipm have hkp_hi4 consuming [hkp_hi4] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : ab 0 + 0x3f4#64 = (ab 0 + 0x3f0#64) + 4#64))
  ipm have hkp_head8 consuming [hkp_lo4, hkp_hi4] by
    Entails.of_eq (split_8_for_w32_4 (ab 0 + 0x3f0#64) 0#8 a0 a1 a2 a3 a4 a5 a6).symm
  ipm have [hkp_b0, hkp_w1, hkp_tail3] consuming [hkp_head8] by
    Entails.of_eq (split_8_for_w32_1 (ab 0 + 0x3f0#64) 0#8 a0 a1 a2 a3 a4 a5 a6)
  ipm have hkp_w1 consuming [hkp_w1] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x3f0#64) + 1#64 = (ab 0 + 0x380#64) + 0x71#64))
  -- Step until `str w9, [sp, #0x3c0]` (stops after `stur w8, [x26, #0x43]` writes to 0x3c3!)
  v5_ipm_do prog_steps
  ipm have h3c3_w consuming [H] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full _) (by bv_omega : (ab 0 + 0x380#64) + 0x43#64 = ab 0 + 0x3c3#64))
  ipm have [h3c3_b, h3c4_3] consuming [h3c3_w] by Entails.of_eq (split_4_to_1_3 (ab 0 + 0x3c3#64) a3 a4 a5 a6)
  ipm update u3c3_1 consuming [h3c3_b] by u_reclaim1 _ _
  ipm have hu3c0_4 consuming [hu3c0_3, u3c3_1] by Entails.of_eq (uninit_merge_off (ab 0) 0x3c0 3 1 0x3c3 4)
  -- Step through `str w9, [sp, #0x3c0]`, `strb w8, [sp, #0x288]` (stops before `ldur w8, [x26, #0x43]`!)
  v5_ipm_do prog_steps
  ipm have hs288 consuming [H] by Entails.rfl
  ipm have [h3c0_3, h3c3_b'] consuming [H1] by Entails.of_eq (split_4_to_3_1 (ab 0 + 0x3c0#64) a0 a1 a2 a3)
  have h3c3_4_eq : (ptsToU8 ((ab 0 + 0x3c0#64) + 3#64) .full a3 ∗ ptsTo ((ab 0 + 0x3c3#64) + 1#64) .full [a4, a5, a6]) =
      ptsToU32 ((ab 0 + 0x380#64) + 0x43#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0) := by
    rw [show (ab 0 + 0x3c0#64) + 3#64 = ab 0 + 0x3c3#64 by bv_omega,
        show (ab 0 + 0x380#64) + 0x43#64 = ab 0 + 0x3c3#64 by bv_omega]
    exact (split_4_to_1_3 (ab 0 + 0x3c3#64) a3 a4 a5 a6).symm
  ipm have h3c3_w' consuming [h3c3_b', h3c4_3] by Entails.of_eq h3c3_4_eq
  -- Step through `ldur w8, [x26, #0x43]`, `str x10, [sp, #0x280]`, `str w9, [x10]` (stops before `str w8, [x19, #0x4b4]`!)
  v5_ipm_do prog_steps
  ipm have hs280 consuming [H1] by Entails.rfl
  ipm have [hf4b1_3, hf4b4_1] consuming [H] by Entails.of_eq (split_4_to_3_1 (a.futPtr + 0x4b1#64) a0 a1 a2 a3)
  ipm update uf4b4_1 consuming [hf4b4_1] by u_reclaim1 _ _
  ipm have uf4b4_1 consuming [uf4b4_1] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 1) (by bv_omega : (a.futPtr + 0x4b1#64) + 3#64 = a.futPtr + 0x4b4#64))
  ipm have hf4b4_4 consuming [uf4b4_1, hf4b5_3] by Entails.of_eq (uninit_merge_off a.futPtr 0x4b4 1 3 0x4b5 4)
  -- Finish b219 stores to a.futPtr + 0x4b4..0x4f1 and branch on capPub!
  v5_ipm_do prog_steps_block
  -- Fold OptKeyPairAt (a.futPtr + 0x4b0) (some ourOpkKp)!
  -- Stores in reverse order: H (0x4b0, 1#8), H1 (0x4f0, a63), H11 (0x4d8, qMid4), H111 (0x4e8, w55),
  -- H1111 (0x4d0, wMid3), H11111 (0x4c8, wMid2), H111111 (0x4b8, qMid0), H1111111 (0x4b4, a3..a6)
  ipm have hf4b0_1_w consuming [H] by Entails.rfl
  ipm have hf4f0_w consuming [H1] by Entails.rfl
  ipm have hf4d8_w consuming [H11] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full _) (by bv_omega : (a.futPtr + 0x2c8#64) + 0x210#64 = a.futPtr + 0x4d8#64))
  ipm have hf4e8_w consuming [H111] by Entails.rfl
  ipm have hf4d0_w consuming [H1111] by Entails.rfl
  ipm have hf4c8_w consuming [H11111] by Entails.rfl
  ipm have hf4b8_w consuming [H111111] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full _) (by bv_omega : (a.futPtr + 0x2c8#64) + 0x1f0#64 = a.futPtr + 0x4b8#64))
  ipm have hf4b4_w consuming [H1111111] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full _) (by bv_omega : a.futPtr + 0x4b4#64 = (a.futPtr + 0x4b1#64) + 3#64))
  ipm have hf4b1_7 consuming [hf4b1_3, hf4b4_w] by Entails.of_eq (join_3_4_to_7 (a.futPtr + 0x4b1#64) a0 a1 a2 a3 a4 a5 a6)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, ptsToU64, ptsToU8] at hkp_join
  ipm have hopk_kp consuming [hf4b1_7, hf4b8_w, hf4c8_w, hf4d0_w, hf4d8_w, hf4e8_w, hf4f0_w] by hkp_join
  ipm have hopt_opk consuming [hf4b0_1_w, hopk_kp] by
    (show (ptsTo (a.futPtr + 0x4b0#64) .full [1#8] ∗ KeyPairAt (a.futPtr + 0x4b1#64) .full ourOpkKp) ⊢
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) from by
      dsimp only [OptKeyPairAt, ptsToU8]
      rw [show (a.futPtr + 0x4b0#64) + 1#64 = a.futPtr + 0x4b1#64 by bv_omega]
      exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
  -- Step 1: conditional dealloc pubPtr (b219 -> b220 -> b221)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x70#64) .full pubPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 221
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 221
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 220
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 (BitVec.ofNat 64 capPub),
           .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, h70, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPub == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPub63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk pubPtr capPub pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpub_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk1; ipm frame
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hs70]; · ipm goal exact hs70
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs70, hheap]
  -- Step 2: conditional dealloc privPtr (b221 -> b222 -> b579)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 579
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
           .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 579
          [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
           .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 222
          [.int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, hd0, hh, hk2]
    by_cases h0 : capPriv = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk2; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capPriv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapPriv63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk privPtr capPriv pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpriv_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk2; ipm frame
  dsimp only [mdpWpBlock] at hstep2
  ipm goal apply by hstep2
  ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hsd0, hheap]
  -- Now at b579! Reclaim stack scratch back into ab 0 (0x90) + ab 0 + 0xd8 (0xba8)!
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 579 args) :=
    fun _ => mdp_wpBlock_elimBupd_of_pures_load
      [(.const .w64 1056#64, []), (.bin .add .w64, [9, 0])] .w64 0 _ (by rfl) (by rfl)
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm update u280 consuming [H111111112] by u_reclaim8 _ _
  ipm update u288 consuming [H113] by u_reclaim1 _ _
  ipm update u3c0 consuming [h3c0_3] by forget_ptsTo_len (ab 0 + 0x3c0#64) [a0, a1, a2] 3 rfl
  ipm have h3c3_w' consuming [h3c3_w'] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x380#64) + 0x43#64 = ab 0 + 0x3c3#64))
  ipm update u3c3 consuming [h3c3_w'] by u_reclaim4 _ _
  ipm update u3f0 consuming [hkp_b0] by u_reclaim1 _ _
  ipm have hkp_w1 consuming [hkp_w1] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full _) (by bv_omega : (ab 0 + 0x380#64) + 0x71#64 = ab 0 + 0x3f1#64))
  ipm update u3f1 consuming [hkp_w1] by u_reclaim4 _ _
  ipm have hkp_tail3 consuming [hkp_tail3] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full [a4, a5, a6]) (by bv_omega : (ab 0 + 0x3f0#64) + 5#64 = ab 0 + 0x3f5#64))
  ipm update u3f5 consuming [hkp_tail3] by forget_ptsTo_len (ab 0 + 0x3f5#64) [a4, a5, a6] 3 rfl
  ipm have hkp_q0 consuming [hkp_q0] by
    Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid0) (by bv_omega : (ab 0 + 0x380#64) + 0x78#64 = ab 0 + 0x3f8#64))
  ipm update u3f8 consuming [hkp_q0] by u_reclaim16 _ _
  ipm update u408 consuming [hkp_w2] by u_reclaim8 _ _
  ipm update u410 consuming [hkp_w3] by u_reclaim8 _ _
  ipm have hkp_q4 consuming [hkp_q4] by
    Entails.of_eq (congrArg (fun p => ptsToU128 p .full qMid4) (by bv_omega : (ab 0 + 0x380#64) + 0x98#64 = ab 0 + 0x418#64))
  ipm update u418 consuming [hkp_q4] by u_reclaim16 _ _
  ipm update u428 consuming [hkp_w55] by u_reclaim8 _ _
  ipm update u430 consuming [hkp_a63] by u_reclaim1 _ _
  ipm have ud8_288 consuming [hud8_1a8, u280] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x1a8 8 0x280 0x1b0)
  ipm have ud8_289 consuming [ud8_288, u288] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x1b0 1 0x288 0x1b1)
  ipm have ud8_3c0 consuming [ud8_289, hu289_137] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x1b1 0x137 0x289 0x2e8)
  ipm have u3c0_7 consuming [u3c0, u3c3] by Entails.of_eq (uninit_merge_off (ab 0) 0x3c0 3 4 0x3c3 7)
  ipm have ud8_3c7 consuming [ud8_3c0, u3c0_7] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x2e8 7 0x3c0 0x2ef)
  ipm have ud8_3f0 consuming [ud8_3c7, hu3c7_29] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x2ef 0x29 0x3c7 0x318)
  ipm have u3f0_5 consuming [u3f0, u3f1] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 1 4 0x3f1 5)
  ipm have u3f0_8 consuming [u3f0_5, u3f5] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 5 3 0x3f5 8)
  ipm have u3f0_24 consuming [u3f0_8, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 16 0x3f8 24)
  ipm have u3f0_32 consuming [u3f0_24, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
  ipm have u3f0_40 consuming [u3f0_32, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 8 0x410 40)
  ipm have u3f0_56 consuming [u3f0_40, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 40 16 0x418 56)
  ipm have u3f0_64 consuming [u3f0_56, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 56 8 0x428 64)
  ipm have u3f0_65 consuming [u3f0_64, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 1 0x430 65)
  ipm have ud8_431 consuming [ud8_3f0, u3f0_65] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 65 0x3f0 0x359)
  ipm have hud8_ba8 consuming [ud8_431, hu431_84f] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x359 0x84f 0x431 0xba8)
  -- Unpack MdpPpiEnv to call mdp_dispatch_id_kp_b579!
  dsimp only [MdpPpiEnv]
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  have h579 := mdp_dispatch_id_kp_b579 E ab retPost tailPost a
    (pa := pa) (sa := sa) (futOld := opkFut) (vtOld := pl.atomAddr getPreKeyFutVtAtom.id) hpa16 hsa16
  dsimp only [mdpWpBlock] at h579
  ipm goal apply by h579
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [h418]; · ipm goal exact h418
  ipm goal split left [h420]; · ipm goal exact h420
  ipm goal split left [hf4f8]; · ipm goal exact hf4f8
  ipm goal split left [hf500]; · ipm goal exact hf500
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure idKpFut
  ipm intro [hctx, h418, h420, hf4f8, hf500, hid_bf, hheap1]
  ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ idKpFut
  ipm goal apply hyp h1
  dsimp only [HeldCtx, MdpPpiEnv, ptsToU64, ptsToU8] at *
  ipm frame

/-! ## 5. Main `get_pre_key` Theorem (`b117 -> b97`) & Combined `b114 -> b97` -/

set_option maxHeartbeats 800000 in
/-- Verifies `b117` (`+0x0968`): polls `get_pre_key`, drops `opkFut`, copies `PreKeyRecord` to
`ab 0 + 0x940`, calls `PreKeyRecord::key_pair` under a fractional `Qp.half` borrow, unborrows,
and either exits on error via `b229` or copies `ourOpkKp` and dispatches `get_identity_key_pair`
into `b97`. -/
theorem mdp_front_get_opk_b117 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {opkId : BitVec 32} {opkFut wB0 wD0 : BitVec 64}
    {dqOpk dqFs : Dfrac} {tree : FsTree} {chOpk : DirChanges}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : 200000 + sops.keyPollPhys ≤ pa) (hsa : 64 + sops.keyPollSlots ≤ sa)
    (hv_opk : DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat)) :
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
     ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
     DirOwn m.Block a.preKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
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
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
      ⌜(evalGetPreKey tree.entries chOpk opkId = none ∨
        ∃ opkRec err,
          evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
          curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .error err) ∧
       pa - sops.keyPollPhys ≤ paE ∧ sa - sops.keyPollSlots ≤ saE⌝ -∗
      ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (opkRec : PreKeyRecord) (ourOpkKp : KeyPair)
         (idKpFut wB0' wD0' : BitVec 64) (paN saN : Nat),
      ⌜evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
       curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp ∧
       pa - (200000 + sops.keyPollPhys) ≤ paN ∧ sa - (64 + sops.keyPollSlots) ≤ saN⌝ -∗
      ((ctx ∗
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
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full wB0' ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full wD0' ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap paN saN ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
         [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 117
      [.int .w64 opkFut, .int .w64 (pl.atomAddr getPreKeyFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, hkem,
                hf488, hf490, hf4f1, h4f2, hf4f3, hf4f8, hf500, hf508, hopk_bf, hdirOpk,
                hopen, hfs, hs0, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hsd8,
                hheap, hframe, herr_k, hok_k]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  ipm have [hctx_h, hvt_opk] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_opk
  dsimp only [DynFutureVtableLoaded]
  ipm have [_h0, _h8, _h10, hvt18] from hyp hvt_opk
  -- Split ab 0 + 0xd8 -> 0x318 | 0x3f0 (72B) | 0x438 (0x508) | 0x940 (56B) | 0x978 (0x128) | 0xaa0 (56B) | 0xad8 (0x1a8)
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_72, hu438_848] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 72 0x848 0x438
  ipm have [hu438_508, hu940_340] consuming [hu438_848] by u_split_ab (ab 0) 0x438 0x508 0x340 0x940
  ipm have [hu940_56, hu978_308] consuming [hu940_340] by u_split_ab (ab 0) 0x940 56 0x308 0x978
  ipm have [hu978_128, huaa0_1e0] consuming [hu978_308] by u_split_ab (ab 0) 0x978 0x128 0x1e0 0xaa0
  ipm have [huaa0_56, huad8_1a8] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 56 0x1a8 0xad8
  -- Step b117 and poll get_pre_key (cc=1, 2:sret)
  v5_ipm_do (prog_enter; prog_steps)
  have haa0_al : (ab 0 + 0xaa0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0xaa0) (by omega) (by omega)
  have haa0_56 : (ab 0 + 0xaa0#64).toNat + 56 ≤ 2 ^ 64 := ab0_bound hab (off := 0xaa0) (len := 56) (by omega)
  mdp_ind_sret 1, 2,
    E.hs.poll_get_opk_ok (ab 0 + 0xaa0#64) opkFut a.preKeyStorePtr opkId dqOpk dqFs tree chOpk pa sa,
    getPreKeyPollSpec, [huaa0_56, hopk_bf, hdirOpk, hopen, hfs, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, rfl, haa0_al, haa0_56, hv_opk, by omega, by omega⟩
    · ipm frame
  ipm intro hpoll_post
  ipm have ⟨pure paO, pure saO, pure hpO, hres, hopk_bf1, hdirOpk, hopen, hfs, hheapO⟩ from hyp hpoll_post
  -- Split ab 0 (0x90) -> 0x70 | 0x70 (8) | 0x78 (0x10) | 0x88 (8)
  ipm have [hu00_70, hu70_20] consuming [hs0] by u_split (p := ab 0) (k := 0x90) (m := 0x70) (n := 0x20) (by decide) rfl
  ipm have [hu70_8, hu78_18] consuming [hu70_20] by u_split_ab (ab 0) 0x70 8 0x18 0x78
  ipm have [hu78_10, hu88_8] consuming [hu78_18] by u_split_ab (ab 0) 0x78 0x10 8 0x88
  v5_ipm_do prog_pure
  ipm update hu90_8 consuming [hs90] by u_reclaim8 _ _
  ipm update hub0_8 consuming [hsb0] by u_reclaim8 _ _
  ipm update hub8_8 consuming [hsb8] by u_reclaim8 _ _
  ipm update hud0_8 consuming [hsd0] by u_reclaim8 _ _
  cases hopk_ev : evalGetPreKey tree.entries chOpk opkId with
  | none =>
    dsimp only [PollReadyPreKeyResultOwn]
    ipm have ⟨pure _, hw_neg1, hspe_any⟩ from hyp hres
    have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
    have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    ipm have hspe_rel consuming [hspe_any] by
      relocHead_speAny m.Block ((ab 0 + 0xaa0#64) + 8#64) (a.futPtr + 0x250#64) hfut250_48
    ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
    rcases hspe_p with ⟨⟨hw0_ne2, hw0_ne3⟩, htl40_len⟩
    ipm have hspe_w consuming [hspe_w] by
      Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) (by bv_omega : (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64))
    ipm have hw0_pts consuming [hw0_pts] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full w0) (by bv_omega : (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64))
    have htl40_w5 : ptsTo (((ab 0 + 0xaa0#64) + 8#64) + 8#64) .full tail40 =
        (ptsToU64 (ab 0 + 0xab0#64) .full (word64OfBytesLE tail40 0) ∗
         ptsToU64 (ab 0 + 0xab8#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
         ptsToU64 (ab 0 + 0xac0#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
         ptsToU64 (ab 0 + 0xac8#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
         ptsToU64 (ab 0 + 0xad0#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
      rw [show ((ab 0 + 0xaa0#64) + 8#64) + 8#64 = ab 0 + 0xab0#64 by bv_omega,
          split_tail40_words5 (ab 0 + 0xab0#64) htl40_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
    v5_ipm_do prog_steps_block
    -- Call mdp_drop_opk_fut_b161!
    have h161 := mdp_drop_opk_fut_b161 E ab retPost tailPost a opkFut vecNoneNicheWord
      w0 (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      (word64OfBytesLE (tail40.drop 16) 0) (word64OfBytesLE (tail40.drop 24) 0)
      (word64OfBytesLE (tail40.drop 32) 0) opkId (pa := paO) (sa := saO)
    dsimp only [mdpWpBlock] at h161
    ipm goal apply by h161
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hopk_bf1]; · ipm goal exact hopk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hw0_pts]; · ipm goal exact hw0_pts
    ipm goal split left [ht0]; · ipm goal exact ht0
    ipm goal split left [ht1]; · ipm goal exact ht1
    ipm goal split left [ht2]; · ipm goal exact ht2
    ipm goal split left [ht3]; · ipm goal exact ht3
    ipm goal split left [ht4]; · ipm goal exact ht4
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hheapO]; · ipm goal exact hheapO
    ipm intro [hctx_h, hf4f8, hf500, hw0_pts, ht0, ht1, ht2, ht3, ht4,
               hs70, hs88, hs90, hsb0, hsb8, hsd0, hheapO]
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    -- Step b209 (reads futPtr + 0x4f1 = 1#8 -> tbnz taken -> b229)!
    v5_ipm_do (prog_enter; prog_steps_block)
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 229 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load
        [(.const .w64 992#64, []), (.bin .add .w64, [12, 0])] .w64 0 _ (by rfl) (by rfl)
    ipm update u398_40 consuming [hspk_kp] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
    ipm update uf488 consuming [hf488] by u_reclaim8 _ _
    ipm update uf4f1 consuming [hf4f1] by u_reclaim1 _ _
    ipm have uf488_69 consuming [uf488, hf490] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 8 0x61 0x490 0x69)
    ipm have uf488_6a consuming [uf488_69, uf4f1] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
    ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
    ipm update uf500 consuming [hf500] by u_reclaim8 _ _
    ipm have uf4f3_0d consuming [hf4f3, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
    ipm have uf4f3_15 consuming [uf4f3_0d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
    ipm have h4f3_all consuming [uf4f3_15, hf508] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
    ipm update u70 consuming [hs70] by u_reclaim8 _ _
    ipm update u88 consuming [hs88] by u_reclaim8 _ _
    ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
    ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
    ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
    ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
    ipm update uaa0 consuming [hw_neg1] by u_reclaim8 _ _
    ipm update uaa8 consuming [hw0_pts] by u_reclaim8 _ _
    ipm update uab0 consuming [ht0] by u_reclaim8 _ _
    ipm update uab8 consuming [ht1] by u_reclaim8 _ _
    ipm update uac0 consuming [ht2] by u_reclaim8 _ _
    ipm update uac8 consuming [ht3] by u_reclaim8 _ _
    ipm update uad0 consuming [ht4] by u_reclaim8 _ _
    ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
    ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
    ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have ub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    ipm have hub8_18 consuming [ub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
    ipm have uaa0_16 consuming [uaa0, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 8 8 0xaa8 16)
    ipm have uaa0_24 consuming [uaa0_16, uab0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 16 8 0xab0 24)
    ipm have uaa0_32 consuming [uaa0_24, uab8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 24 8 0xab8 32)
    ipm have uaa0_40 consuming [uaa0_32, uac0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 8 0xac0 40)
    ipm have uaa0_48 consuming [uaa0_40, uac8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 40 8 0xac8 48)
    ipm have uaa0_56 consuming [uaa0_48, uad0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 48 8 0xad0 56)
    ipm have ud8_438 consuming [hud8_318, hu3f0_72] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 72 0x3f0 0x360)
    ipm have ud8_940 consuming [ud8_438, hu438_508] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x360 0x508 0x438 0x868)
    ipm have ud8_978 consuming [ud8_940, hu940_56] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x868 56 0x940 0x8a0)
    ipm have ud8_aa0 consuming [ud8_978, hu978_128] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x8a0 0x128 0x978 0x9c8)
    ipm have ud8_ad8 consuming [ud8_aa0, uaa0_56] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 56 0xaa0 0xa00)
    ipm have hud8_ba8 consuming [ud8_ad8, huad8_1a8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xa00 0x1a8 0xad8 0xba8)
    have h229 := mdp_ppi_drop_kpk_err_b229 E ab retPost tailPost a [] curr' paO saO kpkPub kpkSec w0
      (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
      (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
      (word64OfBytesLE tail40 0 >>> 32)
      (word64OfBytesLE tail40 0)
      (word64OfBytesLE (tail40.drop 8) 0)
      ha hw0_ne3 hw0_ne2 htl40_len
      rfl rfl rfl rfl (by simp)
    dsimp only [mdpWpBlock] at h229
    ipm goal apply by h229
    ipm goal split left [hctx_h]; · dsimp only [HeldCtx] at *; ipm goal exact hctx_h
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0]; · ipm goal exact hf0
    ipm goal split left [hargs]; · ipm goal exact hargs
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [h250]; · ipm goal exact h250
    ipm goal split left [h2c0]; · ipm goal exact h2c0
    ipm goal split left [h2c1]; · ipm goal exact h2c1
    ipm goal split left [henv]; · ipm goal exact henv
    ipm goal split left [u398_40]; · ipm goal exact u398_40
    ipm goal split left [hkem]; · ipm goal exact hkem
    ipm goal split left [uf488_6a]; · ipm goal exact uf488_6a
    ipm goal split left [h4f2]; · ipm goal exact h4f2
    ipm goal split left [h4f3_all]; · ipm goal exact h4f3_all
    ipm goal split left [hu00_90, hs90, hu98_18, hsb0, hub8_18, hsd0, hud8_ba8]
    · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
    ipm goal split left [hspe_w]; · ipm goal exact hspe_w
    ipm goal split left [hheapO]; · ipm goal exact hheapO
    ipm intro hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paO
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saO
    ipm goal apply hyp herr2
    ipm goal split left []
    · ipm goal pure; exact ⟨Or.inl trivial, by omega, by omega⟩
    · ipm frame
  | some opkRec =>
    dsimp only [PollReadyPreKeyResultOwn, PreKeyRecordOwn]
    ipm have ⟨pure pad4Opk, pure hopk_p, hvPub, hvPriv, hidOpk, hpad4Opk⟩ from hyp hres
    ipm have hp1 consuming [hvPub] by unpack_vecU8_full m.Block (ab 0 + 0xaa0#64) opkRec.preKey.publicKey
    ipm have ⟨pure capPub, pure pubPtr, pure hpub_p, hcPub, hpPub, hlPub, hbsPub, htPub⟩ from hyp hp1
    ipm have hp2 consuming [hvPriv] by unpack_vecU8_full m.Block ((ab 0 + 0xaa0#64) + 24#64) opkRec.preKey.privateKey
    ipm have ⟨pure capPriv, pure privPtr, pure hpriv_p, hcPriv, hpPriv, hlPriv, hbsPriv, htPriv⟩ from hyp hp2
    rcases hpub_p with ⟨hlePub, hcPub63, hpub_ne, hpub_bnd⟩
    rcases hpriv_p with ⟨hlePriv, hcPriv63, hpriv_ne, hpriv_bnd⟩
    let idBs8 := leBytes32 opkRec.preKey.id ++ pad4Opk
    let wId8 := word64OfBytesLE idBs8 0
    have hid8_eq : leBytes64 wId8 = idBs8 := by
      dsimp only [wId8]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := idBs8) (off := 0) (by simp [idBs8, hopk_p.2])]; simp [idBs8, hopk_p.2]
    have hid8_jn : (ptsToU32 ((ab 0 + 0xaa0#64) + 48#64) .full opkRec.preKey.id ∗
        ptsTo ((ab 0 + 0xaa0#64) + 52#64) .full pad4Opk) = ptsToU64 (ab 0 + 0xad0#64) .full wId8 := by
      have hp := (ptsTo_append (addr := (ab 0 + 0xaa0#64) + 48#64) (dq := .full) (bs1 := leBytes32 opkRec.preKey.id) (bs2 := pad4Opk) (by simp [hopk_p.2])).symm
      dsimp only [ptsToU32, ptsToU64]; rw [hid8_eq]; simpa only [show (leBytes32 opkRec.preKey.id).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
    ipm have hid8 consuming [hidOpk, hpad4Opk] by Entails.of_eq hid8_jn
    ipm have hpPub consuming [hpPub] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full pubPtr) (by bv_omega : (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64))
    ipm have hlPub consuming [hlPub] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 opkRec.preKey.publicKey.length)) (by bv_omega : (ab 0 + 0xaa0#64) + 16#64 = ab 0 + 0xab0#64))
    ipm have hcPriv consuming [hcPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 capPriv)) (by bv_omega : (ab 0 + 0xaa0#64) + 24#64 = ab 0 + 0xab8#64))
    ipm have hpPriv consuming [hpPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full privPtr) (by bv_omega : ((ab 0 + 0xaa0#64) + 24#64) + 8#64 = ab 0 + 0xac0#64))
    ipm have hlPriv consuming [hlPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 opkRec.preKey.privateKey.length)) (by bv_omega : ((ab 0 + 0xaa0#64) + 24#64) + 16#64 = ab 0 + 0xac8#64))
    have ⟨hnot2, hnot1⟩ := cap64_not_niche hcPub63
    have hpub_ne2 : (BitVec.ofNat 64 capPub + 2#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnot2; dsimp only [resultOkNeg2Word]; bv_omega
    have hpub_ne1 : (BitVec.ofNat 64 capPub + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnot1; dsimp only [vecNoneNicheWord]; bv_omega
    v5_ipm_do prog_steps_block
    rw [hpub_ne2]; simp only [Bool.not_false, ↓reduceIte]
    -- Call mdp_drop_opk_fut_b161!
    have h161 := mdp_drop_opk_fut_b161 E ab retPost tailPost a opkFut (BitVec.ofNat 64 capPub)
      pubPtr (BitVec.ofNat 64 opkRec.preKey.publicKey.length) (BitVec.ofNat 64 capPriv)
      privPtr (BitVec.ofNat 64 opkRec.preKey.privateKey.length) wId8 opkId (pa := paO) (sa := saO)
    dsimp only [mdpWpBlock] at h161
    ipm goal apply by h161
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hopk_bf1]; · ipm goal exact hopk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hpPub]; · ipm goal exact hpPub
    ipm goal split left [hlPub]; · ipm goal exact hlPub
    ipm goal split left [hcPriv]; · ipm goal exact hcPriv
    ipm goal split left [hpPriv]; · ipm goal exact hpPriv
    ipm goal split left [hlPriv]; · ipm goal exact hlPriv
    ipm goal split left [hid8]; · ipm goal exact hid8
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hheapO]; · ipm goal exact hheapO
    ipm intro [hctx_h, hf4f8, hf500, hpPub, hlPub, hcPriv, hpPriv, hlPriv, hid8,
               hs70, hs88, hs90, hsb0, hsb8, hsd0, hheapO]
    rw [hpub_ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b166: split hu940_56 into 7 u64 slots, copy PreKeyRecord, borrow Qp.half, call PreKeyRecord::key_pair (sym=25, cc=11, 1:sret)!
    ipm have [u940_8, u948_48] consuming [hu940_56] by u_split_ab (ab 0) 0x940 8 48 0x948
    ipm have [u948_8, u950_40] consuming [u948_48] by u_split_ab (ab 0) 0x948 8 40 0x950
    ipm have [u950_8, u958_32] consuming [u950_40] by u_split_ab (ab 0) 0x950 8 32 0x958
    ipm have [u958_8, u960_24] consuming [u958_32] by u_split_ab (ab 0) 0x958 8 24 0x960
    ipm have [u960_8, u968_16] consuming [u960_24] by u_split_ab (ab 0) 0x960 8 16 0x968
    ipm have [u968_8, u970_8] consuming [u968_16] by u_split_ab (ab 0) 0x968 8 8 0x970
    v5_ipm_do (prog_enter; prog_steps)
    -- Stores to ab 0 + 0x940..0x978 in reverse order: H (0x970, wId8), H1 (0x960, privPtr),
    -- H11 (0x958, capPriv), H111 (0x968, priv.len), H1111 (0x948, pubPtr), H11111 (0x950, pub.len), H111111 (0x940, capPub)
    ipm have h970 consuming [H] by
      Entails.of_eq (show ptsTo (ab 0 + 0x970#64) .full (Val.encodeLE .w64 (.int .w64 wId8)) =
          ptsTo ((ab 0 + 0x940#64) + 48#64) .full (leBytes32 opkRec.preKey.id ++ pad4Opk) by
        dsimp only [Val.encodeLE]
        rw [show leBytes64 wId8 = leBytes32 opkRec.preKey.id ++ pad4Opk from hid8_eq,
            show ab 0 + 0x970#64 = (ab 0 + 0x940#64) + 48#64 by bv_omega])
    ipm have h960 consuming [H1] by
      Entails.of_eq (show ptsTo (ab 0 + 0x960#64) .full (Val.encodeLE .w64 (.int .w64 privPtr)) =
          ptsToU64 ((ab 0 + 0x940#64) + 32#64) .full privPtr by
        dsimp only [Val.encodeLE, ptsToU64]; rw [show ab 0 + 0x960#64 = (ab 0 + 0x940#64) + 32#64 by bv_omega])
    ipm have h958 consuming [H11] by
      Entails.of_eq (show ptsTo (ab 0 + 0x958#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 capPriv))) =
          ptsToU64 ((ab 0 + 0x940#64) + 24#64) .full (BitVec.ofNat 64 capPriv) by
        dsimp only [Val.encodeLE, ptsToU64]; rw [show ab 0 + 0x958#64 = (ab 0 + 0x940#64) + 24#64 by bv_omega])
    ipm have h968 consuming [H111] by
      Entails.of_eq (show ptsTo (ab 0 + 0x968#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 opkRec.preKey.privateKey.length))) =
          ptsToU64 ((ab 0 + 0x940#64) + 40#64) .full (BitVec.ofNat 64 opkRec.preKey.privateKey.length) by
        dsimp only [Val.encodeLE, ptsToU64]; rw [show ab 0 + 0x968#64 = (ab 0 + 0x940#64) + 40#64 by bv_omega])
    ipm have h948 consuming [H1111] by
      Entails.of_eq (show ptsTo (ab 0 + 0x948#64) .full (Val.encodeLE .w64 (.int .w64 pubPtr)) =
          ptsToU64 ((ab 0 + 0x940#64) + 8#64) .full pubPtr by
        dsimp only [Val.encodeLE, ptsToU64]; rw [show ab 0 + 0x948#64 = (ab 0 + 0x940#64) + 8#64 by bv_omega])
    ipm have h950 consuming [H11111] by
      Entails.of_eq (show ptsTo (ab 0 + 0x950#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 opkRec.preKey.publicKey.length))) =
          ptsToU64 ((ab 0 + 0x940#64) + 16#64) .full (BitVec.ofNat 64 opkRec.preKey.publicKey.length) by
        dsimp only [Val.encodeLE, ptsToU64]; rw [show ab 0 + 0x950#64 = (ab 0 + 0x940#64) + 16#64 by bv_omega])
    ipm have h940 consuming [H111111] by
      Entails.of_eq (show ptsTo (ab 0 + 0x940#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 capPub))) =
          ptsToU64 (ab 0 + 0x940#64) .full (BitVec.ofNat 64 capPub) by rfl)
    have h940_56 : (ab 0 + 0x940#64).toNat + 56 ≤ 2 ^ 64 := ab0_bound hab (off := 0x940) (len := 56) (by omega)
    have h3f0_72 : (ab 0 + 0x3f0#64).toNat + 72 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 72) (by omega)
    ipm have [hpk_half, hpk_wit] consuming [h940, h948, h950, hbsPub, htPub, h958, h960, h968, hbsPriv, htPriv, h970] by
      preKeyRecord_borrow_half m.Block (ab 0 + 0x940#64) h940_56 hopk_p.2
        hlePub hcPub63 hpub_ne hpub_bnd hlePriv hcPriv63 hpriv_ne hpriv_bnd
    mdp_sret 25, 11, 1,
      E.hproto.pre_key_record_kp_ok (ab 0 + 0x3f0#64) (ab 0 + 0x940#64) (.own Qp.half)
        opkRec.preKey.publicKey opkRec.preKey.privateKey opkRec.preKey.id,
      preKeyRecordKeyPairSpec, [hu3f0_72, hpk_half] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, h3f0_72⟩
      · ipm frame
    ipm intro hkp_post
    ipm have [hkp_res, hpk_half] from hyp hkp_post
    -- Advance past leading pure op so wpOps starts with Op.load (ElimBupd), then unborrow + reclaim 0xaa0..0xad8!
    v5_ipm_do prog_pure
    ipm update [hu940_56', hblkPub, hblkPriv] consuming [hpk_half, hpk_wit] by
      preKeyRecord_unborrow_to_opt m.Block (ab 0 + 0x940#64) hopk_p.2 hlePub hpub_bnd hlePriv hpriv_bnd
    ipm update uaa0 consuming [hcPub] by u_reclaim8 _ _
    ipm update uaa8 consuming [hpPub] by u_reclaim8 _ _
    ipm update uab0 consuming [hlPub] by u_reclaim8 _ _
    ipm update uab8 consuming [hcPriv] by u_reclaim8 _ _
    ipm update uac0 consuming [hpPriv] by u_reclaim8 _ _
    ipm update uac8 consuming [hlPriv] by u_reclaim8 _ _
    ipm update uad0 consuming [hid8] by u_reclaim8 _ _
    ipm have uaa0_16 consuming [uaa0, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 8 8 0xaa8 16)
    ipm have uaa0_24 consuming [uaa0_16, uab0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 16 8 0xab0 24)
    ipm have uaa0_32 consuming [uaa0_24, uab8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 24 8 0xab8 32)
    ipm have uaa0_40 consuming [uaa0_32, uac0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 8 0xac0 40)
    ipm have uaa0_48 consuming [uaa0_40, uac8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 40 8 0xac8 48)
    ipm have uaa0_56 consuming [uaa0_48, uad0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 48 8 0xad0 56)
    ipm have hu438_540 consuming [hu438_508, hu940_56'] by Entails.of_eq (uninit_merge_off (ab 0) 0x438 0x508 56 0x940 0x540)
    ipm have hu438_668 consuming [hu438_540, hu978_128] by Entails.of_eq (uninit_merge_off (ab 0) 0x438 0x540 0x128 0x978 0x668)
    ipm have hu438_6a0 consuming [hu438_668, uaa0_56] by Entails.of_eq (uninit_merge_off (ab 0) 0x438 0x668 56 0xaa0 0x6a0)
    ipm have hu438_848 consuming [hu438_6a0, huad8_1a8] by Entails.of_eq (uninit_merge_off (ab 0) 0x438 0x6a0 0x1a8 0xad8 0x848)
    -- Case split on curveKeyPairDecode
    cases hdec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
    | error err =>
      dsimp only [CurveKeyPairSerdeResultOwn]
      ipm have ⟨pure p7, pure t16, pure he_p, htag1, hp7, hspe, ht16⟩ from hyp hkp_res
      v5_ipm_do prog_steps_block
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 167 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1016, [])] .w64 0 _ (by rfl) (by rfl)
      ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
      ipm update uf500 consuming [hf500] by u_reclaim8 _ _
      ipm have uf4f3_0d consuming [hf4f3, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
      ipm have uf4f3_15 consuming [uf4f3_0d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
      ipm have h4f3_all consuming [uf4f3_15, hf508] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
      ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
      ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
      ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
      ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
      ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
      ipm have ub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
      ipm have hub8_18 consuming [ub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
      ipm update u3f0 consuming [htag1] by u_reclaim1 _ _
      ipm update u3f1 consuming [hp7] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 1#64) p7 7 he_p.2.1
      ipm have u3f1 consuming [u3f1] by
        Entails.of_eq (congrArg (fun p => ptsToUninit p 7) (by bv_omega : (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64))
      ipm have u3f0_8 consuming [u3f0, u3f1] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 1 7 0x3f1 8)
      ipm have hud8_320 consuming [hud8_318, u3f0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
      ipm update u428 consuming [ht16] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 56#64) t16 16 he_p.2.2
      ipm have u428 consuming [u428] by
        Entails.of_eq (congrArg (fun p => ptsToUninit p 16) (by bv_omega : (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64))
      ipm have hu428_858 consuming [u428, hu438_848] by Entails.of_eq (uninit_merge_off (ab 0) 0x428 16 0x848 0x438 0x858)
      ipm have hspe consuming [hspe] by
        Entails.of_eq (congrArg (fun p => SignalProtocolErrorOwn m.Block p .full err) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
      have h167 := mdp_opk_err_b167 E ab retPost tailPost a (pa := paO) (sa := saO)
        (capPub := capPub) (capPriv := capPriv) (pubPtr := pubPtr) (privPtr := privPtr)
        (wB0 := wId8) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec)
        (curr' := curr') (err := err) ha hcPub63 hcPriv63 hpub_ne hpriv_ne
      dsimp only [mdpWpBlock] at h167
      ipm goal apply by h167
      ipm goal split left [hctx_h]; · dsimp only [HeldCtx] at *; ipm goal exact hctx_h
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0]; · ipm goal exact hf0
      ipm goal split left [hargs]; · ipm goal exact hargs
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [h250]; · ipm goal exact h250
      ipm goal split left [h2c0]; · ipm goal exact h2c0
      ipm goal split left [h2c1]; · ipm goal exact h2c1
      ipm goal split left [henv]; · ipm goal exact henv
      ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
      ipm goal split left [hkem]; · ipm goal exact hkem
      ipm goal split left [hf488]; · ipm goal exact hf488
      ipm goal split left [hf490]; · ipm goal exact hf490
      ipm goal split left [hf4f1]; · ipm goal exact hf4f1
      ipm goal split left [h4f2]; · ipm goal exact h4f2
      ipm goal split left [h4f3_all]; · ipm goal exact h4f3_all
      ipm goal split left [hu00_70]; · ipm goal exact hu00_70
      ipm goal split left [hs70]; · ipm goal exact hs70
      ipm goal split left [hu78_10]; · ipm goal exact hu78_10
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_18]; · ipm goal exact hu98_18
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hub8_18]; · ipm goal exact hub8_18
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_320]; · ipm goal exact hud8_320
      ipm goal split left [hspe]; · ipm goal exact hspe
      ipm goal split left [hu428_858]; · ipm goal exact hu428_858
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hheapO]; · ipm goal exact hheapO
      ipm intro hex
      ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paO
      ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saO
      ipm goal apply hyp herr2
      ipm goal split left []
      · ipm goal pure; exact ⟨Or.inr ⟨opkRec, err, rfl, hdec⟩, by omega, by omega⟩
      · ipm frame
    | ok ourOpkKp =>
      dsimp only [CurveKeyPairSerdeResultOwn]
      ipm have ⟨pure p7, pure ho_p, htag0, hkp64, hp7⟩ from hyp hkp_res
      v5_ipm_do prog_steps_block
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 219 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1012, [])] .w32 0 _ (by rfl) (by rfl)
      ipm update u431 consuming [hp7] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 65#64) p7 7 ho_p.2
      ipm have u431 consuming [u431] by
        Entails.of_eq (congrArg (fun p => ptsToUninit p 7) (by bv_omega : (ab 0 + 0x3f0#64) + 65#64 = ab 0 + 0x431#64))
      ipm have hu431_84f consuming [u431, hu438_848] by Entails.of_eq (uninit_merge_off (ab 0) 0x431 7 0x848 0x438 0x84f)
      ipm have hkp64 consuming [hkp64] by
        Entails.of_eq (congrArg (fun p => KeyPairAt p .full ourOpkKp) (by bv_omega : (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64))
      have hpaO_16 : mallocPhysCost 16 ≤ paO := by
        have : mallocPhysCost 16 ≤ 200000 := by decide
        omega
      have hsaO_16 : mallocSlotsCost 16 ≤ saO := by
        have : mallocSlotsCost 16 ≤ 64 := by decide
        omega
      have h219 := mdp_opk_ok_b219 E ab retPost tailPost a (pa := paO) (sa := saO)
        (capPub := capPub) (capPriv := capPriv) (pubPtr := pubPtr) (privPtr := privPtr)
        (opkFut := opkFut) (wB0 := wId8) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp)
        (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
        (Frame := DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
        ha hpaO_16 hsaO_16 hcPub63 hcPriv63 hpub_ne hpriv_ne
      dsimp only [mdpWpBlock] at h219
      ipm goal apply by h219
      ipm goal split left [hctx_h]; · ipm goal exact hctx_h
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0]; · ipm goal exact hf0
      ipm goal split left [hargs]; · ipm goal exact hargs
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [h250]; · ipm goal exact h250
      ipm goal split left [h2c0]; · ipm goal exact h2c0
      ipm goal split left [h2c1]; · ipm goal exact h2c1
      ipm goal split left [henv]; · ipm goal exact henv
      ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
      ipm goal split left [hkem]; · ipm goal exact hkem
      ipm goal split left [hf488]; · ipm goal exact hf488
      ipm goal split left [hf490]; · ipm goal exact hf490
      ipm goal split left [hf4f1]; · ipm goal exact hf4f1
      ipm goal split left [h4f2]; · ipm goal exact h4f2
      ipm goal split left [hf4f3]; · ipm goal exact hf4f3
      ipm goal split left [hf4f8]; · ipm goal exact hf4f8
      ipm goal split left [hf500]; · ipm goal exact hf500
      ipm goal split left [hf508]; · ipm goal exact hf508
      ipm goal split left [hu00_70]; · ipm goal exact hu00_70
      ipm goal split left [hs70]; · ipm goal exact hs70
      ipm goal split left [hu78_10]; · ipm goal exact hu78_10
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [hsa8]; · ipm goal exact hsa8
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc0]; · ipm goal exact hsc0
      ipm goal split left [hsc8]; · ipm goal exact hsc8
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_318]; · ipm goal exact hud8_318
      ipm goal split left [htag0]; · ipm goal exact htag0
      ipm goal split left [hkp64]; · ipm goal exact hkp64
      ipm goal split left [hu431_84f]; · ipm goal exact hu431_84f
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hheapO]; · ipm goal exact hheapO
      ipm goal split left [hdirOpk, hopen, hfs, hframe]; · ipm frame
      ipm intro pure idKpFut; ipm intro h97_in
      ipm have [h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15,
                h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
                h31, h32, h33, h34, h35, h36] from hyp h97_in
      ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ opkRec
      ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ ourOpkKp
      ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ idKpFut
      ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ wId8
      ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ privPtr
      ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ (paO - mallocPhysCost 16)
      ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ (saO - mallocSlotsCost 16)
      ipm goal apply hyp h7
      ipm goal split left []
      · ipm goal pure
        have hc1 : mallocPhysCost 16 ≤ 200000 := by decide
        have hc2 : mallocSlotsCost 16 ≤ 64 := by decide
        exact ⟨rfl, hdec, by omega, by omega⟩
      · ipm frame

set_option maxHeartbeats 600000 in
/-- Combined `b114 -> b97` stage: composes `mdp_front_get_kpk_b114` (`Front2c`) and
`mdp_front_get_opk_b117` (`Front2d`) across both `pm.preKeyId = none` and `pm.preKeyId = some opkId`. -/
theorem mdp_front_kpk_opk_b114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {kpkFut wB0 wD0 : BitVec 64}
    {dqCt dqOpk dqKpkOt dqKpkLr dqFs : Dfrac} {tree : FsTree} {chOpk chKpkOt chKpkLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a) (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hpa : 2400000 + sops.kpkPollPhys + sops.keyPollPhys ≤ pa)
    (hsa : 192 + sops.kpkPollSlots + sops.keyPollSlots ≤ sa)
    (hkp_eq : pm.kyberPayload = some kp)
    (hv_kpk_ot : DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded tree.entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded tree.entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hv_opk : ∀ opkId, pm.preKeyId = some opkId →
      DirValidRead tree oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (herr : ∀ (paE saE : Nat),
      ((evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = none ∨
        ∃ kpkRec,
          evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
          kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = none) ∨
       ∃ kpkRec kpkPub kpkSec opkId,
         evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
         kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
         pm.preKeyId = some opkId ∧
         (evalGetPreKey tree.entries chOpk opkId = none ∨
          ∃ opkRec err,
            evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
            curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .error err)) →
      pa - (2400000 + sops.kpkPollPhys + sops.keyPollPhys) ≤ paE →
      sa - (192 + sops.kpkPollSlots + sops.keyPollSlots) ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.preKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) ⊢ retPost [])
    (hok : ∀ (kpkRec : SignedPreKeyRecordStructure) (kpkPub kpkSec : List (BitVec 8))
        (ourOpkKp : Option KeyPair) (idKpFut wB0' wD0' : BitVec 64) (paN saN : Nat),
      evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec →
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) →
      ((pm.preKeyId = none ∧ ourOpkKp = none) ∨
       ∃ opkId opkRec kp',
         pm.preKeyId = some opkId ∧
         evalGetPreKey tree.entries chOpk opkId = some opkRec ∧
         curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok kp' ∧
         ourOpkKp = some kp') →
      pa - (2400000 + sops.kpkPollPhys + sops.keyPollPhys) ≤ paN →
      sa - (192 + sops.kpkPollSlots + sops.keyPollSlots) ≤ saN →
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
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.preKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗
       ptsToUninit (ab 0) 0x90 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
       ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full wB0' ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
       ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (ab 0 + 0xd0#64) .full wD0' ∗
       ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
       m.Heap paN saN ∗ Frame) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
        [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
         .int .w64 (a.futPtr + 0x4f2#64)]) :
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
     ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     DirOwn m.Block a.preKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
     DirOwn m.Block a.kyberPreKeyStorePtr
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
     DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
       (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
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
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 114
      [.int .w64 kpkFut, .int .w64 (pl.atomAddr getKyberPreKeyFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, h3d8, h488,
                h4f2, hf4f3, hf4f8, hf500, hf508, hkpk_bf, hpm, hdirOpk, hdirOt, hdirLr,
                hopen, hfs, hs0, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hsd8,
                hheap, hframe]
  have h114 := mdp_front_get_kpk_b114 E hab retPost tailPost a (pa := pa) (sa := sa)
    (kpkFut := kpkFut) (wB0 := wB0) (wD0 := wD0)
    (dqCt := dqCt) (dqKpkOt := dqKpkOt) (dqKpkLr := dqKpkLr) (dqFs := dqFs)
    (tree := tree) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr)
    (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourSpkKp := ourSpkKp) (curr' := curr')
    (Frame := DirOwn m.Block a.preKeyStorePtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ Frame)
    ha hkpk_80 (by omega) (by omega) hkp_eq hv_kpk_ot hv_kpk_lr hb_kpk_ot hb_kpk_lr
  dsimp only [mdpWpBlock] at h114
  ipm goal apply by h114
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0]; · ipm goal exact hf0
  ipm goal split left [hargs]; · ipm goal exact hargs
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [h250]; · ipm goal exact h250
  ipm goal split left [h2c0]; · ipm goal exact h2c0
  ipm goal split left [h2c1]; · ipm goal exact h2c1
  ipm goal split left [henv]; · ipm goal exact henv
  ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
  ipm goal split left [h3d8]; · ipm goal exact h3d8
  ipm goal split left [h488]; · ipm goal exact h488
  ipm goal split left [h4f2]; · ipm goal exact h4f2
  ipm goal split left [hf4f3]; · ipm goal exact hf4f3
  ipm goal split left [hf4f8]; · ipm goal exact hf4f8
  ipm goal split left [hf500]; · ipm goal exact hf500
  ipm goal split left [hf508]; · ipm goal exact hf508
  ipm goal split left [hkpk_bf]; · ipm goal exact hkpk_bf
  ipm goal split left [hpm]; · ipm goal exact hpm
  ipm goal split left [hdirOt]; · ipm goal exact hdirOt
  ipm goal split left [hdirLr]; · ipm goal exact hdirLr
  ipm goal split left [hopen]; · ipm goal exact hopen
  ipm goal split left [hfs]; · ipm goal exact hfs
  ipm goal split left [hs0]; · ipm goal exact hs0
  ipm goal split left [hs90]; · ipm goal exact hs90
  ipm goal split left [hu98_10]; · ipm goal exact hu98_10
  ipm goal split left [hsa8]; · ipm goal exact hsa8
  ipm goal split left [hsb0]; · ipm goal exact hsb0
  ipm goal split left [hsb8]; · ipm goal exact hsb8
  ipm goal split left [hsc0]; · ipm goal exact hsc0
  ipm goal split left [hsc8]; · ipm goal exact hsc8
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [hsd8]; · ipm goal exact hsd8
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal split left [hdirOpk, hframe]; · ipm frame
  -- Branch 1: kpk error
  ipm goal split left []
  · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE; ipm intro hex
    ipm have [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] from hyp hex
    ipm have [e12a, e12b] from hyp e12
    ipm goal apply by herr paE saE (Or.inl hpE.1) (by omega) (by omega)
    ipm frame
  -- Branch 2: pm.preKeyId = none -> already at b97!
  ipm goal split left []
  · ipm intro pure kpkRec; ipm intro pure kpkPub; ipm intro pure kpkSec
    ipm intro pure idKpFut; ipm intro pure wB0'; ipm intro pure wD0'; ipm intro pure paN; ipm intro pure saN
    ipm intro pure hpN; ipm intro h97_in
    ipm have [n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12, n13, n14, n15,
              n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30,
              n31, n32, n33, n34, n35, n36, n37, n38] from hyp h97_in
    ipm have [n38a, n38b] from hyp n38
    have h97 := hok kpkRec kpkPub kpkSec none idKpFut wB0' wD0' paN saN
      hpN.1 hpN.2.1 (Or.inl ⟨hpN.2.2.1, rfl⟩) (by omega) (by omega)
    dsimp only [mdpWpBlock] at h97
    ipm goal apply by h97
    ipm frame
  -- Branch 3: pm.preKeyId = some opkId -> b117 -> mdp_front_get_opk_b117!
  · ipm intro pure kpkRec; ipm intro pure kpkPub; ipm intro pure kpkSec
    ipm intro pure opkId; ipm intro pure opkFut; ipm intro pure wB0'; ipm intro pure wD0'
    ipm intro pure paO; ipm intro pure saO; ipm intro pure hpO; ipm intro h117_in
    ipm have [o01, o02, o03, o04, o05, o06, o07, o08, o09, o10, o11, o12, o13, o14, o15,
              o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30,
              o31, o32, o33, o34, o35, o36, o37] from hyp h117_in
    ipm have [o37a, o37b] from hyp o37
    have h117 := mdp_front_get_opk_b117 E hab retPost tailPost a (pa := paO) (sa := saO)
      (opkId := opkId) (opkFut := opkFut) (wB0 := wB0') (wD0 := wD0')
      (dqOpk := dqOpk) (dqFs := dqFs) (tree := tree) (chOpk := chOpk)
      (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
      (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗ Frame)
      ha (by omega) (by omega) (hv_opk opkId hpO.2.2.1)
    dsimp only [mdpWpBlock] at h117
    ipm goal apply by h117
    ipm goal split left [o01]; · ipm goal exact o01
    ipm goal split left [o02]; · ipm goal exact o02
    ipm goal split left [o03]; · ipm goal exact o03
    ipm goal split left [o04]; · ipm goal exact o04
    ipm goal split left [o05]; · ipm goal exact o05
    ipm goal split left [o06]; · ipm goal exact o06
    ipm goal split left [o07]; · ipm goal exact o07
    ipm goal split left [o08]; · ipm goal exact o08
    ipm goal split left [o09]; · ipm goal exact o09
    ipm goal split left [o10]; · ipm goal exact o10
    ipm goal split left [o11]; · ipm goal exact o11
    ipm goal split left [o12]; · ipm goal exact o12
    ipm goal split left [o13]; · ipm goal exact o13
    ipm goal split left [o14]; · ipm goal exact o14
    ipm goal split left [o15]; · ipm goal exact o15
    ipm goal split left [o16]; · ipm goal exact o16
    ipm goal split left [o17]; · ipm goal exact o17
    ipm goal split left [o18]; · ipm goal exact o18
    ipm goal split left [o19]; · ipm goal exact o19
    ipm goal split left [o20]; · ipm goal exact o20
    ipm goal split left [o37a]; · ipm goal exact o37a
    ipm goal split left [o24]; · ipm goal exact o24
    ipm goal split left [o25]; · ipm goal exact o25
    ipm goal split left [o26]; · ipm goal exact o26
    ipm goal split left [o27]; · ipm goal exact o27
    ipm goal split left [o28]; · ipm goal exact o28
    ipm goal split left [o29]; · ipm goal exact o29
    ipm goal split left [o30]; · ipm goal exact o30
    ipm goal split left [o31]; · ipm goal exact o31
    ipm goal split left [o32]; · ipm goal exact o32
    ipm goal split left [o33]; · ipm goal exact o33
    ipm goal split left [o34]; · ipm goal exact o34
    ipm goal split left [o35]; · ipm goal exact o35
    ipm goal split left [o36]; · ipm goal exact o36
    ipm goal split left [o21, o22, o23, o37b]; · ipm frame
    ipm goal split left []
    · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE; ipm intro hex
      ipm have [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] from hyp hex
      ipm have [e10a, e10b, e10c, e10d] from hyp e10
      ipm goal apply by herr paE saE
        (Or.inr ⟨kpkRec, kpkPub, kpkSec, opkId, hpO.1, hpO.2.1, hpO.2.2.1, hpE.1⟩) (by omega) (by omega)
      ipm frame
    · ipm intro pure opkRec; ipm intro pure ourOpkKp; ipm intro pure idKpFut
      ipm intro pure wB0''; ipm intro pure wD0''; ipm intro pure paN; ipm intro pure saN
      ipm intro pure hpN; ipm intro h97_in
      ipm have [n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12, n13, n14, n15,
                n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30,
                n31, n32, n33, n34, n35, n36] from hyp h97_in
      ipm have [n36a, n36b, n36c, n36d] from hyp n36
      have h97 := hok kpkRec kpkPub kpkSec (some ourOpkKp) idKpFut wB0'' wD0'' paN saN
        hpO.1 hpO.2.1 (Or.inr ⟨opkId, opkRec, ourOpkKp, hpO.2.2.1, hpN.1, hpN.2.1, rfl⟩)
        (by omega) (by omega)
      dsimp only [mdpWpBlock] at h97
      ipm goal apply by h97
      ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d
