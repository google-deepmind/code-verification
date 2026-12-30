/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `message_decrypt_prekey` Stage A Part 2c (`Cli.HandshakeDecryptPrekeyFront2c`)

ProofLib V5 proof of `get_kyber_pre_key` (`b114`, `b143..b160`, `b200`, `b211..b218`,
`b576`, `b578`, `b579`), plus the shared `get_identity_key_pair` dispatch `mdp_dispatch_id_kp_b579`
used by both `Front2c` (`pm.preKeyId = none`) and `Front2d` (`pm.preKeyId = some opkId`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c
open scoped LibsignalBinary.Proofs.Common.FastSep

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (
  FsTree leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepImp_intro ptsTo_append ptsTo_nil
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (ShaCompress KeyPair)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off30Atom libsignal_cli_handshake_cst16_off30AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn SignalProtocolErrorValOwn ResultNeg2AnyErrOwn
  RustBoxSliceOwn RustVecU8Own KeyPairAt KemKeyPairOwn ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes SignedPreKeyRecordStructureOwn OptPreKeyIdAt OptKeyPairAt OptKyberPayloadOwn
  PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityKeyPairFutVtAtom getPreKeyFutVtAtom getKyberPreKeyFutVtAtom
  DynFutureVtableLoaded noopRetSpec
  DirValidRead SpkFileBounded oneTimeKyberDirBytes lastResortKyberDirBytes evalGetKyberPreKey
  PollReadySignedPreKeyResultOwn BoxedFuture16SelfOwn BoxedFuture16IdOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed16IdTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
  getIdentityKeyPairSpec getPreKeySpec getKyberPreKeyPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairOpt kemKeyPairHeapAfter kemKeyPairFromPubPrivSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec handshake_drop_glue_spe_val_raw_ok)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  pack_rustVecU8Own_full_exact ptsToU64_pair_eq hrm_ctx_drop_spe hrm_ctx_spe_jt
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  relocHead_speAny split_ptsTo_word64 split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn boxedFut16Id_to_raw vt_slot_get_id_kp vt_slot_get_opk
  hrm_ctx_lanon_89 hrm_ctx_hs_cst16_30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid mdpAllocSpec
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load instMdpElimUninitWpOpsLoad
  sepImp_mp_swap ab0_bound ab0_mod8 u_split u_split_ab u_reclaim8 forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdpSymAddr_19 u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_materialize_post)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv MdpPpiFutErrOwn MdpPpiStackErrOwn
  u_reclaim1 split_tail40_words5 mdp_ppi_err_from_b234
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn
  unpack_vecU8_full forget_vec_to_opt rustBoxSlice_ptr_lens
  u_reclaim_keyPair heldCtx_proj
)

/-! ## 1. Local V5 Helpers, Symbol Bridges & `KemKeyPair` Pure Lemmas -/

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

set_option hygiene false in
local macro "mdp_ind_id" ccId:num "," nA:num "," nR:num "," hok:term "," spec:ident ","
    "[" preHs:ident,* "]" " by " preTac:tacticSeq : tactic => do
  let lem ← match nR.getNat with
    | 0 => `(term| mdp_wp_ind_0)
    | 1 => `(term| mdp_wp_ind_1)
    | 2 => `(term| mdp_wp_ind_2)
    | _ => Lean.Macro.throwUnsupported
  let xsList ← match nA.getNat with
    | 0 => `(term| [])
    | 1 => `(term| [_])
    | 2 => `(term| [_, _])
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
    try dsimp only
    refine mdp_envs_rhs
      ($lem (xs := $xsList) $ccId $nA
        (by dsimp [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpMcs]; first | omega | (simp only [Nat.max_def]; split <;> omega))
        ($hok) (by rfl) (by decide +kernel) (by rfl) rfl
        (fun _ => by dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)
        (fun _ _ => by dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, aapcs64GprVals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> rfl)) ?_
    ipm goal split left [$preHs,*]
    · dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; focus $preTac
    dsimp only [$spec:ident, boxed16IdTraitSpec, boxed16SelfTraitSpec, boxed24AddrTraitSpec, boxed32Ptr3TraitSpec, mdpRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, mdpWpOps]))

private theorem mdpSymAddr_16 (pl : LinkPlacement) :
    mdpSymAddr pl 16 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem mdpSymAddr_17 (pl : LinkPlacement) :
    mdpSymAddr pl 17 = pl.atomAddr libsignal_cli_handshake_cst16_off30AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem cst16_30_u128 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded
      libsignal_cli_handshake_cst16_off30Atom.bytes =
      ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off30AtomId) .discarded
        (21#64 ++ (speTagBaseWord + 24#64)) := by
  have hbytes : libsignal_cli_handshake_cst16_off30Atom.bytes =
      leBytes128 (21#64 ++ (speTagBaseWord + 24#64)) := by decide
  rw [hbytes]; rfl

private theorem lanon_89_u128_u64 (p : BitVec 64) :
    ptsTo p .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes ⊢
      ptsToU128 p .discarded (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0) ∗
      ptsToU64 (p + 13#64) .discarded (word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 13) 0) := by
  have h1 : lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0) ++
      lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 16 := by decide
  have h2 : lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes =
      lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.take 13 ++
      leBytes64 (word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 13) 0) := by decide
  have h1eq : ptsTo p .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes =
      (ptsToU128 p .discarded (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0) ∗
       ptsTo (p + 16#64) .discarded (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 16)) := by
    conv_lhs => rw [h1]
    exact ptsTo_append (addr := p) (dq := .discarded) (by decide)
  have h2eq : ptsTo p .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes =
      (ptsTo p .discarded (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.take 13) ∗
       ptsToU64 (p + 13#64) .discarded (word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 13) 0)) := by
    conv_lhs => rw [h2]
    exact ptsTo_append (addr := p) (dq := .discarded) (by decide)
  ipm enter as h
  ipm have [ha, hb] consuming [h] by AtomSep.pers_dup (P := ptsTo p .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes)
  ipm have [ha1, _ha2] consuming [ha] by Entails.of_eq h1eq
  ipm have [_hb1, hb2] consuming [hb] by Entails.of_eq h2eq
  ipm frame

private theorem kemKeyPairHeapAfter_exists {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pubBs privBs : List (BitVec 8)) (pa sa : Nat) :
    kemKeyPairHeapAfter m pubBs privBs pa sa ⊢
      ∃ₛ pa' sa' : Nat,
        ⌜pa - mallocPhysCost 1568 - mallocPhysCost 3168 ≤ pa' ∧
         sa - mallocSlotsCost 1568 - mallocSlotsCost 3168 ≤ sa'⌝ ∗
        m.Heap pa' sa' := by
  unfold kemKeyPairHeapAfter; split
  · split
    · refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 1568 - mallocPhysCost 3168))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168))
      rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩, emp_sepConj]; exact Entails.rfl
    · refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 1568 + VerifiedLibraries.Mallocng.Pure.freePhysRefund 1568))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 1568))
      rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; exact Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; exact Entails.rfl

private theorem kemKeyPairHeapAfter_eq_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pubBs privBs ek dk : List (BitVec 8)} (pa sa : Nat)
    (hsome : kemKeyPairOpt pubBs privBs = some (ek, dk)) :
    kemKeyPairHeapAfter m pubBs privBs pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168) (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hsome; split at hsome
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hsome

private theorem signedPreKeyRecord_unpack (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (rec : SignedPreKeyRecordStructure) :
    SignedPreKeyRecordStructureOwn block p .full rec ⊢
      ∃ₛ (capPub capPriv capSig : Nat) (pubPtr privPtr sigPtr : BitVec 64) (pad4 : List (BitVec 8)),
        ⌜p.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧
         rec.publicKey.length ≤ capPub ∧ capPub < 2 ^ 63 ∧ pubPtr ≠ 0#64 ∧ pubPtr.toNat + capPub ≤ 2 ^ 64 ∧
         rec.privateKey.length ≤ capPriv ∧ capPriv < 2 ^ 63 ∧ privPtr ≠ 0#64 ∧ privPtr.toNat + capPriv ≤ 2 ^ 64 ∧
         rec.signature.length ≤ capSig ∧ capSig < 2 ^ 63 ∧ sigPtr ≠ 0#64 ∧ sigPtr.toNat + capSig ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 capPub) ∗
        ptsToU64 (p + 8#64) .full pubPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rec.publicKey.length) ∗
        ptsTo pubPtr .full rec.publicKey ∗ VecTailOwn block pubPtr rec.publicKey.length capPub ∗
        ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 capPriv) ∗
        ptsToU64 (p + 32#64) .full privPtr ∗
        ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 rec.privateKey.length) ∗
        ptsTo privPtr .full rec.privateKey ∗ VecTailOwn block privPtr rec.privateKey.length capPriv ∗
        ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (p + 56#64) .full sigPtr ∗
        ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 rec.signature.length) ∗
        ptsTo sigPtr .full rec.signature ∗ VecTailOwn block sigPtr rec.signature.length capSig ∗
        ptsToU64 (p + 72#64) .full rec.timestamp ∗
        ptsToU32 (p + 80#64) .full rec.id ∗
        ptsTo (p + 84#64) .full pad4 := by
  dsimp only [SignedPreKeyRecordStructureOwn]
  ipm enter as h
  ipm have ⟨pure pad4, pure hp, hvPub, hvPriv, hvSig, hts, hid, hpad4⟩ from hyp h
  ipm have hp1 consuming [hvPub] by unpack_vecU8_full block p rec.publicKey
  ipm have ⟨pure capPub, pure pubPtr, pure hpub_p, hcPub, hpPub, hlPub, hbsPub, htPub⟩ from hyp hp1
  ipm have hp2 consuming [hvPriv] by unpack_vecU8_full block (p + 24#64) rec.privateKey
  ipm have ⟨pure capPriv, pure privPtr, pure hpriv_p, hcPriv, hpPriv, hlPriv, hbsPriv, htPriv⟩ from hyp hp2
  ipm have hp3 consuming [hvSig] by unpack_vecU8_full block (p + 48#64) rec.signature
  ipm have ⟨pure capSig, pure sigPtr, pure hsig_p, hcSig, hpSig, hlSig, hbsSig, htSig⟩ from hyp hp3
  ipm goal exists capPub; ipm goal exists capPriv; ipm goal exists capSig
  ipm goal exists pubPtr; ipm goal exists privPtr; ipm goal exists sigPtr; ipm goal exists pad4
  ipm goal split left []
  · ipm goal pure
    exact ⟨hp.1, hp.2, hpub_p.1, hpub_p.2.1, hpub_p.2.2.1, hpub_p.2.2.2,
      hpriv_p.1, hpriv_p.2.1, hpriv_p.2.2.1, hpriv_p.2.2.2,
      hsig_p.1, hsig_p.2.1, hsig_p.2.2.1, hsig_p.2.2.2⟩
  · simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
    ipm frame

private theorem pksm_borrow_kp_and_opk {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm innerAddrs ⊢
      OptPreKeyIdAt (ptr + 0x78#64) dq pm.preKeyId ∗
      OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload ∗
      ((OptPreKeyIdAt (ptr + 0x78#64) dq pm.preKeyId ∗
        OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload) -∗
       PreKeySignalMessageOwn block ptr dq pm innerAddrs) := by
  dsimp only [PreKeySignalMessageOwn]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_perm

private theorem ptsTo4_eq_u32 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo p dq bs = ptsToU32 p dq (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)]
  have : bs.drop 0 = bs := List.drop_zero
  rw [this, List.take_of_length_le (by omega)]

/-! ## 2. Shared `get_identity_key_pair` Dispatch (`b579 -> b97`) -/

set_option maxHeartbeats 400000 in
/-- Dispatches `identity_store.get_identity_key_pair()` (`b579 -> b97`), storing the 16-byte
`BoxedFuture16SelfOwn` fat pointer at `a.futPtr + 0x4f8..0x508`. Shared by `Front2c`
(`pm.preKeyId = none`) and `Front2d` (`pm.preKeyId = some opkId`). -/
theorem mdp_dispatch_id_kp_b579 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa : Nat} {futOld vtOld : BitVec 64}
    (hpa : mallocPhysCost 16 ≤ pa) (hsa : mallocSlotsCost 16 ≤ sa) :
    (HeldCtx ctx ∗
     ptsToU64 (a.futPtr + 0x418#64) .full a.identityStorePtr ∗
     ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full futOld ∗
     ptsToU64 (a.futPtr + 0x500#64) .full vtOld ∗
     m.Heap pa sa ∗
     (∀ₛ (idKpFut : BitVec 64),
      (HeldCtx ctx ∗
       ptsToU64 (a.futPtr + 0x418#64) .full a.identityStorePtr ∗
       ptsToU64 (a.futPtr + 0x420#64) .full (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.identityStoreVtAtom.id) ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
       BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
       m.Heap (pa - mallocPhysCost 16) (sa - mallocSlotsCost 16)) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
        [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
         .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 579
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, h418, h420, h4f8, h500, hheap, hk]
  ipm have [hctx, hvt_id] consuming [hctx] by heldCtx_proj (vt_slot_get_id_kp E.hctx)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_ind_id 18, 1, 2, E.hs.get_id_kp_ok a.identityStorePtr pa sa,
    getIdentityKeyPairSpec, [hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, hpa, hsa⟩
    · ipm frame
  ipm intro pure idKpFut; ipm intro pure idVt; ipm intro hid_post
  ipm have [pure hid_vt, hid_bf, hheap1] from hyp hid_post
  subst hid_vt
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have h500' consuming [H] by Entails.rfl
  ipm have h4f8' consuming [H1] by Entails.rfl
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ idKpFut
  ipm goal apply hyp hk1
  dsimp only [ptsToU64]; ipm frame

/-! ## 3. `get_kyber_pre_key` Future Drop (`b143..b147`) -/

set_option maxHeartbeats 600000 in
/-- Steps `b143..b147`: drops `kpkFut` (`BoxedFuture16IdOwn`), spills `0x408, 0x410, 0x420, 0x428`
to stack slots `0x88, 0xd0, 0xb0, 0x70`, and branches on `w3f0 == -1` to `b200` (`Err`) or `b148` (`Ok`). -/
private theorem mdp_drop_kpk_fut_b143 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (kpkFut w3f0 w3f8 w400 w408 w410 w418 w420 w428 : BitVec 64)
    (id : BitVec 32) {pa sa : Nat} :
    (HeldCtx ctx ∗
     BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr id 1#8 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
     ptsToU64 (ab 0 + 0x3f8#64) .full w3f8 ∗
     ptsToU64 (ab 0 + 0x400#64) .full w400 ∗
     ptsToU64 (ab 0 + 0x408#64) .full w408 ∗
     ptsToU64 (ab 0 + 0x410#64) .full w410 ∗
     ptsToU64 (ab 0 + 0x418#64) .full w418 ∗
     ptsToU64 (ab 0 + 0x420#64) .full w420 ∗
     ptsToU64 (ab 0 + 0x428#64) .full w428 ∗
     ptsToUninit (ab 0 + 0x70#64) 8 ∗
     ptsToUninit (ab 0 + 0x88#64) 8 ∗
     ptsToUninit (ab 0 + 0x90#64) 8 ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 8 ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     m.Heap pa sa ∗
     ((HeldCtx ctx ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
       ptsToU64 (ab 0 + 0x3f8#64) .full w3f8 ∗
       ptsToU64 (ab 0 + 0x400#64) .full w400 ∗
       ptsToU64 (ab 0 + 0x408#64) .full w408 ∗
       ptsToU64 (ab 0 + 0x410#64) .full w410 ∗
       ptsToU64 (ab 0 + 0x418#64) .full w418 ∗
       ptsToU64 (ab 0 + 0x420#64) .full w420 ∗
       ptsToU64 (ab 0 + 0x428#64) .full w428 ∗
       ptsToU64 (ab 0 + 0x70#64) .full w428 ∗
       ptsToU64 (ab 0 + 0x88#64) .full w408 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full w420 ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xd0#64) .full w410 ∗
       m.Heap pa sa) -∗
      if (w3f0 + 1#64 == 0#64) then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 200
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 w418, .int .w64 (ab 0 + 3216#64), .int .w64 w400, .int .w64 w3f8,
           .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 148
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 w418, .int .w64 w3f0, .int .w64 (ab 0 + 3216#64), .int .w64 w400,
           .int .w64 w3f8, .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 143
      [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 w3f0, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hbf, h4f8, h500, h3f8, h400, h408, h410, h418, h420, h428,
                u70, u88, u90, ub0, ub8, ud0, hheap, hk]
  ipm have [hctx, hvt] consuming [hctx] by heldCtx_proj E.hs.vt_get_kpk
  dsimp only [DynFutureVtableLoaded]
  ipm have [hvt0, hvt8, hvt10, _hvt18] from hyp hvt
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hs70 consuming [H] by Entails.rfl
  ipm have hsd0 consuming [H1] by Entails.rfl
  ipm have hsb8 consuming [H11] by Entails.rfl
  ipm have hsb0 consuming [H111] by Entails.rfl
  ipm have hs90 consuming [H1111] by Entails.rfl
  ipm have hs88 consuming [H11111] by Entails.rfl
  cases hdrop0 : (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) with
  | true =>
    simp only [↓reduceIte]
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_kpk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk kpkFut 16 pa sa, freeBlockNoRefundSpec,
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
    ipm have [hctx, hvt'] consuming [hctx] by heldCtx_proj E.hs.vt_get_kpk
    dsimp only [DynFutureVtableLoaded]
    ipm have [_h0', hvt8', hvt10', _h18'] from hyp hvt'
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hraw consuming [hbf] by boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr id 1#8
    dsimp only [BoxedFutRawOwn]
    ipm have [pure hne_fut, hfu16, hfblk16] from hyp hraw
    mdp_exec 1, 5, 3, 0, E.deallocOk kpkFut 16 pa sa, freeBlockNoRefundSpec,
      [hfu16, hfblk16, hheap] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hne_fut.1⟩
      ipm frame
    ipm intro hheap'
    dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm goal apply hyp hk
    dsimp only [ptsToU64]; ipm frame

/-! ## 4. `kem::KeyPair` Decode Error Cleanup (`b211..b218 -> b234`) -/

set_option maxHeartbeats 800000 in
private theorem mdp_kpk_serde_err_b211 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa capPub capPriv capSig : Nat}
    {pubPtr privPtr sigPtr w0 : BitVec 64} {tail40 : List (BitVec 8)}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData}
    (ha : MdpArgsValid a)
    (hw0_ne3 : w0 ≠ (-3#64 : BitVec 64)) (hw0_ne2 : w0 ≠ resultOkNeg2Word)
    (ht40 : tail40.length = 40)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64) :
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
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     ptsToUninit (ab 0) 0x68 ∗
     ptsToUninit (ab 0 + 0x68#64) 8 ∗
     ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x9c8 ∗
     ptsToU64 (ab 0 + 0xaa0#64) .full w0 ∗
     ptsTo (ab 0 + 0xaa8#64) .full tail40 ∗
     ptsToUninit (ab 0 + 0xad0#64) 0x1b0 ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     OptBlockOwn m.Block sigPtr capSig ∗
     ((ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo (a.futPtr + 0x258#64) .full tail40) -∗
       SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗ m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 211
      [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (BitVec.ofNat 64 capPub),
       .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
       .int .w64 (word64OfBytesLE tail40 0), .int .w64 pubPtr, .int .w64 w0,
       .int .w64 (word64OfBytesLE (tail40.drop 8) 0)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, h3d8, h488,
                h4f2, h4f3, hu00_68, hu68_8, hs70, hu78_10, hs88, hs90, hu98_10, hsa8, hsb0,
                hsb8, hsc0, hsc8, hsd0, hud8_9c8, haa0, haa8, huad0_1b0,
                hblkPub, hblkPriv, hblkSig, hspe_w, hheap, hret]
  have htl40_w5 : ptsTo (ab 0 + 0xaa8#64) .full tail40 =
      (ptsToU64 (ab 0 + 0xaa8#64) .full (word64OfBytesLE tail40 0) ∗
       ptsToU64 (ab 0 + 0xab0#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
       ptsToU64 (ab 0 + 0xab8#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
       ptsToU64 (ab 0 + 0xac0#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
       ptsToU64 (ab 0 + 0xac8#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
    rw [split_tail40_words5 (ab 0 + 0xaa8#64) ht40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm have [ht0, ht1, ht2, ht3, ht4] consuming [haa8] by Entails.of_eq htl40_w5
  -- Step b211: loads [ab 0 + 0xac8] (ht4), stores w(drop 8) at [ab 0 + 0x68], branches on capPub == 0
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hs68 consuming [H] by Entails.rfl
  -- Step 1: conditional dealloc pubPtr (b211 -> b212 -> b213)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ m.Heap pa sa ∗
       (m.Heap pa sa -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 213
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 w0])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 213
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 w0]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 212
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (BitVec.ofNat 64 capPub),
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 pubPtr, .int .w64 w0] := by
    ipm enter as [hb, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm goal exact hh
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
      ipm goal apply hyp hk1; ipm goal exact hh'
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hheap
  -- Step 2: conditional dealloc privPtr (b213 -> b214 -> b215)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 215
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 w0])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 215
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 (ab 0 + 3216#64),
           .int .w64 (word64OfBytesLE (tail40.drop 32) 0), .int .w64 (word64OfBytesLE (tail40.drop 16) 0),
           .int .w64 (word64OfBytesLE tail40 0), .int .w64 w0]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 214
          [.int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr, .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 0x380#64), .int .w64 (word64OfBytesLE (tail40.drop 24) 0),
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 w0] := by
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
  -- Step 3: conditional dealloc sigPtr (b215 -> b216 -> b217)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep3 :
      (OptBlockOwn m.Block sigPtr capSig ∗ ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 217
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 w0])) ⊢
      if (BitVec.ofNat 64 capSig == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 217
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 w0]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 216
          [.int .w64 (BitVec.ofNat 64 capSig), .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (word64OfBytesLE (tail40.drop 24) 0), .int .w64 a.cxPtr,
           .int .w64 (ab 0 + 3216#64), .int .w64 (word64OfBytesLE (tail40.drop 32) 0),
           .int .w64 (word64OfBytesLE (tail40.drop 16) 0), .int .w64 (word64OfBytesLE tail40 0),
           .int .w64 w0] := by
    ipm enter as [hb, h70, hh, hk3]
    by_cases h0 : capSig = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk3; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capSig == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapSig63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk sigPtr capSig pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsig_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk3; ipm frame
  dsimp only [mdpWpBlock] at hstep3
  ipm goal apply by hstep3
  ipm goal split left [hblkSig]; · ipm goal exact hblkSig
  ipm goal split left [hs70]; · ipm goal exact hs70
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs70, hheap]
  -- Step b217 -> b218 -> b234!
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_do (prog_enter; prog_steps_block)
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  ipm have hsd0_new consuming [H] by Entails.rfl
  ipm have hsb0_new consuming [H1] by Entails.rfl
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 234 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  -- Reclaim ourSpkKp + stack scratch into MdpPpiFutErrOwn + MdpPpiStackErrOwn
  ipm update u398_40 consuming [hspk_kp] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
  ipm have u398_60 consuming [u398_40, h3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x40 0x20 0x3d8 0x60)
  ipm update u68 consuming [hs68] by u_reclaim8 _ _
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm update ua8 consuming [hsa8] by u_reclaim8 _ _
  ipm update ub8 consuming [hsb8] by u_reclaim8 _ _
  ipm update uc0 consuming [hsc0] by u_reclaim8 _ _
  ipm update uc8 consuming [hsc8] by u_reclaim8 _ _
  ipm update uaa0 consuming [haa0] by u_reclaim8 _ _
  ipm update ut0 consuming [ht0] by u_reclaim8 _ _
  ipm update ut1 consuming [ht1] by u_reclaim8 _ _
  ipm update ut2 consuming [ht2] by u_reclaim8 _ _
  ipm update ut3 consuming [ht3] by u_reclaim8 _ _
  ipm update ut4 consuming [ht4] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_68, u68] by Entails.of_eq (uninit_merge_0 (ab 0) 0x68 8 0x70)
  ipm have m1 consuming [m0, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m2 consuming [m1, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m2, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
  ipm have ub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
  ipm have hub8_18 consuming [ub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
  ipm have uaa0_16 consuming [uaa0, ut0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 8 8 0xaa8 16)
  ipm have uaa0_24 consuming [uaa0_16, ut1] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 16 8 0xab0 24)
  ipm have uaa0_32 consuming [uaa0_24, ut2] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 24 8 0xab8 32)
  ipm have uaa0_40 consuming [uaa0_32, ut3] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 8 0xac0 40)
  ipm have uaa0_48 consuming [uaa0_40, ut4] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 40 8 0xac8 48)
  ipm have hud8_9f8 consuming [hud8_9c8, uaa0_48] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 48 0xaa0 0x9f8)
  ipm have hud8_ba8 consuming [hud8_9f8, huad0_1b0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9f8 0x1b0 0xad0 0xba8)
  have h234 := mdp_ppi_err_from_b234 E ab retPost tailPost a [] curr' pa sa w0
    (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
    (BitVec.zeroExtend 64 ((word64OfBytesLE tail40 0 >>> 32).truncate 32))
    (BitVec.zeroExtend 64 ((word64OfBytesLE tail40 0).truncate 32))
    (word64OfBytesLE (tail40.drop 8) 0)
    ha hw0_ne3 hw0_ne2 ht40
    (by simp) (by simp) rfl (by simp) (by simp)
  dsimp only [mdpWpBlock] at h234
  ipm goal apply by h234
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, u398_60, h488, h4f2, h4f3]
  · dsimp only [MdpPpiFutErrOwn]; ipm frame
  ipm goal split left [hu00_90, hs90, hu98_18, hsb0_new, hub8_18, hsd0_new, hud8_ba8]
  · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
  ipm goal split left [hspe_w]; · ipm goal exact hspe_w
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm goal exact hret

/-! ## 5. `kem::KeyPair` Ok Path (`b149..b160` / `b576..b579` -> `b117` / `b97`) -/

set_option maxHeartbeats 1200000 in
/-- Steps `b149..b160` / `b576..b579`: stores `KemKeyPair` at `futPtr + 0x3d8..0x3f8` and
drop-flag `1#8` at `futPtr + 0x4f1`, frees `kpkRec`'s 3 `Vec<u8>` buffers, allocates and drops
the eager `"missing pq ciphertext"` `SignalProtocolError`, checks `MaxLogOffCtx`, and dispatches
on `pm.preKeyId` (`none -> b579 -> b97`, `some opkId -> b160 -> b117`). -/
private theorem mdp_kpk_ok_b149 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa capPub capPriv capSig : Nat}
    {pubPtr privPtr sigPtr ekPtr dkPtr kpkFut : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : mallocPhysCost 21 + mallocPhysCost 16 ≤ pa)
    (hsa : mallocSlotsCost 21 + mallocSlotsCost 16 ≤ sa)
    (hkp_eq : pm.kyberPayload = some kp)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hcapSig63 : capSig < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64) (hsig_ne : sigPtr ≠ 0#64) :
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
     ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
     ptsToUninit (a.futPtr + 0x488#64) 0x6a ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full kpkFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ((ptsToU64 (a.futPtr + 0x3d8#64) .full ekPtr ∗
       ptsToU64 (a.futPtr + 0x3e0#64) .full (BitVec.ofNat 64 1568) ∗
       ptsToU64 (a.futPtr + 0x3e8#64) .full dkPtr ∗
       ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 3168)) -∗
      KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec) ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     OptBlockOwn m.Block pubPtr capPub ∗
     OptBlockOwn m.Block privPtr capPriv ∗
     OptBlockOwn m.Block sigPtr capSig ∗
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (idKpFut : BitVec 64),
      ⌜pm.preKeyId = none⌝ -∗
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
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap (pa - mallocPhysCost 21 - mallocPhysCost 16)
          (sa - mallocSlotsCost 21 - mallocSlotsCost 16) ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
         [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)])) ∗
     (∀ₛ (opkId : BitVec 32) (opkFut : BitVec 64),
      ⌜pm.preKeyId = some opkId⌝ -∗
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
        ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (ab 0 + 0xb0#64) .full (BitVec.ofNat 64 capSig) ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (ab 0 + 0xd0#64) .full privPtr ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap (pa - mallocPhysCost 21 - mallocPhysCost 16)
          (sa - mallocSlotsCost 21 - mallocSlotsCost 16) ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 117
         [.int .w64 opkFut, .int .w64 (pl.atomAddr getPreKeyFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 149
      [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (BitVec.ofNat 64 3168), .int .w64 (BitVec.ofNat 64 capPub),
       .int .w64 (ab 0 + 3216#64), .int .w64 dkPtr, .int .w64 ekPtr,
       .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 1568)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, h3d8, h488,
                h4f2, hf4f3, hf4f8, hf500, hf508, hpm, hkem_w,
                hu00_70, hs70, hu78_10, hs88, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0,
                hud8_ba8, hblkPub, hblkPriv, hblkSig, hheap, hframe, hnone_k, hsome_k]
  -- Split futPtr + 0x3d8 (32B) and futPtr + 0x488 (0x6a = 8 + 0x61 + 1)
  ipm have [hf3d8, hf3e0_18] consuming [h3d8] by u_split_ab a.futPtr 0x3d8 8 24 0x3e0
  ipm have [hf3e0, hf3e8_10] consuming [hf3e0_18] by u_split_ab a.futPtr 0x3e0 8 16 0x3e8
  ipm have [hf3e8, hf3f0] consuming [hf3e8_10] by u_split_ab a.futPtr 0x3e8 8 8 0x3f0
  ipm have [hf488, hf490_62] consuming [h488] by u_split_ab a.futPtr 0x488 8 0x62 0x490
  ipm have [hf490_61, hf4f1] consuming [hf490_62] by u_split_ab a.futPtr 0x490 0x61 1 0x4f1
  -- Step b149: writes KemKeyPair to futPtr + 0x3d8..0x3f8 and 1#8 to futPtr + 0x4f1
  v5_ipm_do (prog_enter; prog_steps)
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have hkem3 consuming [H] by Entails.rfl
  ipm have hkem2 consuming [H1] by Entails.rfl
  ipm have hkem1 consuming [H11] by Entails.rfl
  ipm have hf4f1_1 consuming [H111] by Entails.rfl
  ipm have hkem0 consuming [H1111] by Entails.rfl
  -- Fold KemKeyPairOwn!
  ipm have hkem consuming [hkem0, hkem1, hkem2, hkem3, hkem_w] by
    (show (ptsToU64 (a.futPtr + 0x3d8#64) .full ekPtr ∗
           ptsToU64 (a.futPtr + 0x3e0#64) .full (BitVec.ofNat 64 1568) ∗
           ptsToU64 (a.futPtr + 0x3e8#64) .full dkPtr ∗
           ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 3168) ∗
           ((ptsToU64 (a.futPtr + 0x3d8#64) .full ekPtr ∗
             ptsToU64 (a.futPtr + 0x3e0#64) .full (BitVec.ofNat 64 1568) ∗
             ptsToU64 (a.futPtr + 0x3e8#64) .full dkPtr ∗
             ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 3168)) -∗
            KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec)) ⊢
          KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec from by
      ipm enter as [a0, a1, a2, a3, hw]; ipm goal apply hyp hw; ipm frame)
  -- Step 1: conditional dealloc pubPtr (b149 -> b150 -> b151)
  have hstep1 :
      (OptBlockOwn m.Block pubPtr capPub ∗ m.Heap pa sa ∗
       (m.Heap pa sa -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 151
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 3216#64)])) ⊢
      if (BitVec.ofNat 64 capPub == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 151
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (ab 0 + 3216#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 150
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (BitVec.ofNat 64 capPub), .int .w64 (ab 0 + 3216#64), .int .w64 pubPtr] := by
    ipm enter as [hb, hh, hk1]
    by_cases h0 : capPub = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk1; ipm goal exact hh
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
      ipm goal apply hyp hk1; ipm goal exact hh'
  dsimp only [mdpWpBlock] at hstep1
  ipm goal apply by hstep1
  ipm goal split left [hblkPub]; · ipm goal exact hblkPub
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hheap
  -- Step 2: conditional dealloc privPtr (b151 -> b152 -> b153)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep2 :
      (OptBlockOwn m.Block privPtr capPriv ∗ m.Heap pa sa ∗
       (m.Heap pa sa -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 153
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capPriv == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 153
          [.int .w64 a.futPtr, .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 152
          [.int .w64 privPtr, .int .w64 (BitVec.ofNat 64 capPriv), .int .w64 a.futPtr,
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, hh, hk2]
    by_cases h0 : capPriv = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk2; ipm goal exact hh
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
      ipm goal apply hyp hk2; ipm goal exact hh'
  dsimp only [mdpWpBlock] at hstep2
  ipm goal apply by hstep2
  ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hheap
  -- Step 3: conditional dealloc sigPtr (b153 -> b154 -> b155)
  v5_ipm_do (prog_enter; prog_steps)
  have hstep3 :
      (OptBlockOwn m.Block sigPtr capSig ∗ ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗ m.Heap pa sa ∗
       ((ptsToU64 (ab 0 + 0x70#64) .full sigPtr ∗ m.Heap pa sa) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 155
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x4f2#64)])) ⊢
      if (BitVec.ofNat 64 capSig == 0#64) = true then
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 155
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x2c8#64),
           .int .w64 (a.futPtr + 0x4f2#64)]
      else
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 154
          [.int .w64 (BitVec.ofNat 64 capSig), .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64),
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
    ipm enter as [hb, h70, hh, hk3]
    by_cases h0 : capSig = 0
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte, beq_self_eq_true]
      ipm goal apply hyp hk3; ipm frame
    · dsimp only [OptBlockOwn]
      simp only [h0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 capSig == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact h0 ((cap64_zero_iff hcapSig63).1 h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [huP, hblkP] from hyp hb
      v5_ipm_do (prog_enter; prog_steps)
      mdp_exec 1, 5, 3, 0, E.deallocOk sigPtr capSig pa sa, freeBlockNoRefundSpec,
        [huP, hblkP, hh] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hsig_ne⟩
        ipm frame
      ipm intro hh'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      ipm goal apply hyp hk3; ipm frame
  dsimp only [mdpWpBlock] at hstep3
  ipm goal apply by hstep3
  ipm goal split left [hblkSig]; · ipm goal exact hblkSig
  ipm goal split left [hs70]; · ipm goal exact hs70
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro [hs70, hheap]
  -- Now at b155: unpack MdpPpiEnv and borrow OptPreKeyIdAt + OptKyberPayloadOwn
  dsimp only [MdpPpiEnv]
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  ipm have [hopk_opt, hkp_opt, hpm_w] consuming [hpm] by pksm_borrow_kp_and_opk a.ctPtr dqCt pm innerAddrs
  ipm have hkp_opt_s consuming [hkp_opt] by
    Entails.of_eq (congrArg (OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt) hkp_eq)
  ipm have ⟨pure pad4Kp, pure hkp_p, hct_box, hkid, hkp_pad4⟩ consuming [hkp_opt_s] by
    (show OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt (some kp) ⊢
        ∃ₛ pad4, ⌜(a.ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
          RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
          ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4 from Entails.rfl)
  ipm have hct_lens consuming [hct_box] by rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext
  ipm have ⟨pure ctBufPtr, pure hct_ne, hct_ptr, hct_w⟩ from hyp hct_lens
  -- Step b155: rust_no_alloc_shim_is_unstable_v2 (sym=14, cc=15, 0->0) + rust_alloc (sym=15, cc=14, 2->1)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
    ipm goal pure
  ipm intro _
  v5_ipm_do prog_steps
  have hpa21 : mallocPhysCost 21 ≤ pa := by omega
  have hsa21 : mallocSlotsCost 21 ≤ sa := by omega
  mdp_exec 15, 14, 2, 1, E.allocOk 21 1 pa sa, mdpAllocSpec, [hheap] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, by omega, by dsimp [MAX_MALLOC_REQ]; omega, by omega, by omega, hpa21, hsa21⟩
    · ipm frame
  ipm intro pure bufPtr; ipm intro halloc_post
  ipm have [pure hbuf_p, hbuf_u21, hbuf_blk21, hheap1] from hyp halloc_post
  rcases hbuf_p with ⟨hbuf_nz, _hbuf_al, hbuf_bnd⟩
  v5_ipm_do prog_steps_block
  have hbuf_nz_b : (bufPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hbuf_nz
  rw [hbuf_nz_b]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split ab 0 + 0xd8 (0xba8) -> 0x318 | 0x3f0 (48B: 16, 8, 8, 1, 15) | 0x420 (0x860)
  ipm have [hud8_318, hu3f0_890] consuming [hud8_ba8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_48, hu420_860] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 48 0x860 0x420
  ipm have [hu3f0_16, hu400_32] consuming [hu3f0_48] by u_split_ab (ab 0) 0x3f0 16 32 0x400
  ipm have [hu400_8, hu408_24] consuming [hu400_32] by u_split_ab (ab 0) 0x400 8 24 0x408
  ipm have [hu408_8, hu410_16] consuming [hu408_24] by u_split_ab (ab 0) 0x408 8 16 0x410
  ipm have [hu410_1, hu411_15] consuming [hu410_16] by u_split_ab (ab 0) 0x410 1 15 0x411
  -- Split bufPtr 21B -> 16B + 5B for overlapping str q0 + stur x8 at +13
  ipm have [hbuf_u16, hbuf_u5] consuming [hbuf_u21] by
    u_split (p := bufPtr) (k := 21) (m := 16) (n := 5) (by decide) rfl
  -- Step b156: materialize hu411_15 at first load, then project rodata and step up to str q0, [bufPtr]!
  v5_ipm_do (prog_enter; repeat prog_pure)
  ipm goal apply by mdp_materialize_post (ab 0 + 0x411#64) 15
  ipm goal split left [hu411_15]; · ipm goal exact hu411_15
  ipm intro pure pad15; ipm intro pure hpad15; ipm intro h411_15
  ipm have [hctx, hro89] consuming [hctx] by heldCtx_proj (hrm_ctx_lanon_89 E.hctx)
  ipm have hro89' consuming [hro89] by
    Entails.of_eq (show ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id) .discarded
        lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes =
        ptsTo ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
          (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 16) .discarded
          lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes by
      rw [← mdpSymAddr_16 pl]; rfl)
  ipm have [hro89_16, hro89_8] consuming [hro89'] by
    lanon_89_u128_u64 ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 16)
  ipm have [hctx, hro30] consuming [hctx] by heldCtx_proj (hrm_ctx_hs_cst16_30 E.hctx)
  ipm have hro30' consuming [hro30] by
    Entails.of_eq (show ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded
        libsignal_cli_handshake_cst16_off30Atom.bytes =
        ptsToU128 ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
          (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 17) .discarded
          (21#64 ++ (speTagBaseWord + 24#64)) by
      rw [cst16_30_u128 pl, ← mdpSymAddr_17 pl]; rfl)
  v5_ipm_do prog_steps
  ipm have hbuf_16 consuming [H] by Entails.rfl
  ipm have h400_ptr consuming [H1] by Entails.rfl
  ipm have h410_3 consuming [H11] by Entails.rfl
  let q89 := word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0
  let w89 := word64OfBytesLE (lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes.drop 13) 0
  have h16_split : ptsTo bufPtr .full (leBytes128 q89) =
      (ptsTo bufPtr .full ((leBytes128 q89).take 13) ∗ ptsTo (bufPtr + 13#64) .full ((leBytes128 q89).drop 13)) := by
    have hlen : (leBytes128 q89).length = 16 := by decide
    have happ : (leBytes128 q89).take 13 ++ (leBytes128 q89).drop 13 = leBytes128 q89 := List.take_append_drop 13 _
    conv_lhs => rw [← happ]
    exact ptsTo_append (addr := bufPtr) (dq := .full) (by simp [hlen])
  ipm have [hbuf_13, hbuf_3] consuming [hbuf_16] by Entails.of_eq h16_split
  ipm update hbuf_u3 consuming [hbuf_3] by forget_ptsTo_len (bufPtr + 13#64) ((leBytes128 q89).drop 13) 3 (by decide)
  ipm have hbuf_u8 consuming [hbuf_u3, hbuf_u5] by
    Entails.of_eq (uninit_merge_off bufPtr 13 3 5 16 8)
  -- Finish b156 (stur x8 [bufPtr + 13], str 21 [ab 0 + 0x408], str q0 [ab 0 + 0x3f0], cbz ctBufPtr)!
  ipm have hu3f0_16' consuming [hu3f0_16] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 16) (by bv_omega : ab 0 + 0x3f0#64 = (ab 0 + 0x380#64) + 112#64))
  v5_ipm_do prog_steps_block
  have hct_ne_b : (ctBufPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hct_ne
  rw [hct_ne_b]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm have h3f0_q consuming [H] by Entails.rfl
  ipm have h408_21 consuming [H1] by Entails.rfl
  ipm have hbuf_8 consuming [H11] by Entails.rfl
  -- Assemble 21B string + SignalProtocolErrorValOwn at ab 0 + 0x3f0!
  let str21 := (leBytes128 q89).take 13 ++ leBytes64 w89
  have hstr21_len : str21.length = 21 := by decide
  ipm have hbuf_21 consuming [hbuf_13, hbuf_8] by
    Entails.of_eq (ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := (leBytes128 q89).take 13) (bs2 := leBytes64 w89) (by decide)).symm
  have h3f0_48 : (ab 0 + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 48) (by omega)
  have hspe_pack :
      (ptsTo ((ab 0 + 0x380#64) + 112#64) .full (leBytes128 (21#64 ++ (speTagBaseWord + 24#64))) ∗
       ptsTo (ab 0 + 0x400#64) .full (leBytes64 bufPtr) ∗
       ptsTo (ab 0 + 0x408#64) .full (leBytes64 21#64) ∗
       ptsTo (ab 0 + 0x410#64) .full [3#8] ∗
       ptsTo (ab 0 + 0x411#64) .full pad15 ∗
       ptsTo bufPtr .full str21 ∗ m.Block bufPtr 21) ⊢
      SignalProtocolErrorValOwn m.Block (ab 0 + 0x3f0#64) .full (.withString 24 str21 (3#8 :: pad15)) := by
    have hq_pair : ptsTo ((ab 0 + 0x380#64) + 112#64) .full (leBytes128 (21#64 ++ (speTagBaseWord + 24#64))) =
        (ptsToU64 (ab 0 + 0x3f0#64) .full (speTagBaseWord + 24#64) ∗
         ptsToU64 (ab 0 + 0x3f8#64) .full 21#64) := by
      have hle : leBytes128 (21#64 ++ (speTagBaseWord + 24#64)) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by decide
      rw [show (ab 0 + 0x380#64) + 112#64 = ab 0 + 0x3f0#64 by bv_omega, hle,
          ← ptsToU64_pair_eq (ab 0 + 0x3f0#64) (speTagBaseWord + 24#64) 21#64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht16 : (ptsTo (ab 0 + 0x410#64) .full [3#8] ∗ ptsTo (ab 0 + 0x411#64) .full pad15) =
        ptsTo ((ab 0 + 0x3f0#64) + 32#64) .full (3#8 :: pad15) := by
      have hp := (ptsTo_append (addr := ab 0 + 0x410#64) (dq := .full) (bs1 := [3#8]) (bs2 := pad15) (by simp [hpad15])).symm
      simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using hp
    have h3f8_24 : ((ab 0 + 0x3f0#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
      exact ab0_bound hab (off := 0x3f8) (len := 24) (by omega)
    have hvec := pack_rustVecU8Own_full_exact (block := m.Block)
      (hdrPtr := (ab 0 + 0x3f0#64) + 8#64) (bufPtr := bufPtr) (bs := str21)
      ⟨h3f8_24, Nat.le_refl _,
       by rw [hstr21_len]; decide, hbuf_nz, by rw [hstr21_len]; exact hbuf_bnd⟩
      (by rw [hstr21_len]; decide)
    rw [hstr21_len] at hvec
    dsimp only [SignalProtocolErrorValOwn]
    rw [pure_eq_emp ⟨h3f0_48, by decide, by simp [hpad15]⟩, emp_sepConj]
    dsimp only [ptsToU64] at hvec hq_pair ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq_pair ht16 hvec ⊢
    rw [hq_pair]
    refine Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
      (sepConj_mono_right _ (sepConj_mono_left _ hvec))
  ipm have hspe_val consuming [h3f0_q, H1113, h408_21, H1112, h411_15, hbuf_21, hbuf_blk21] by hspe_pack
  -- Step b157: call drop_glue<SignalProtocolError> (sym=18, cc=9, 1->1)
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 18, 9, 1, 1,
    handshake_drop_glue_spe_val_raw_ok m (ab 0 + 0x3f0#64) (.withString 24 str21 (3#8 :: pad15))
      (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) E.hpl.no_veneers
      (hrm_ctx_drop_spe E.hctx) (hrm_ctx_spe_jt E.hctx)
      (fun ptr req => E.deallocOk ptr req (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)),
    dropGlueSpeValSpec, [hspe_val, hheap1] by
    ipm goal split left []; · ipm goal pure; rfl
    ipm frame
  ipm intro pure _rdrop; ipm intro hdrop_post
  ipm have [hu3f0_48', hheap2] from hyp hdrop_post
  -- Re-merge ab 0 + 0xd8..0xc80 and restore OptKyberPayloadOwn
  ipm have hud8_348 consuming [hud8_318, hu3f0_48'] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 48 0x3f0 0x348)
  ipm have hud8_ba8' consuming [hud8_348, hu420_860] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 0x860 0x420 0xba8)
  ipm have hct_box consuming [hct_ptr, hct_w] by sepImp_mp_swap _ _
  ipm have hkp_opt' consuming [hct_box, hkid, hkp_pad4] by
    (show (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
           ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
           ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp) ⊢
        OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload from by
      rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]
      ipm enter as [a1, a2, a3]
      ipm goal exists pad4Kp
      ipm goal split left []; · ipm goal pure; exact hkp_p
      ipm frame)
  -- Reclaim ab 0 + 0x70 and ab 0 + 0x88 right after stepping past leading pure ops!
  v5_ipm_do (repeat prog_pure)
  ipm update u70 consuming [hs70] by u_reclaim8 _ _
  ipm update u88 consuming [hs88] by u_reclaim8 _ _
  ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
  ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
  ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
  -- Project MaxLogOffCtx at sym=19 right before stepping b157 loads!
  ipm have [hctx, hlog] consuming [hctx] by heldCtx_proj E.hproto.maxLogOff
  ipm have hlog' consuming [hlog] by
    Entails.of_eq (by
      dsimp only [MaxLogOffCtx]; rw [← mdpSymAddr_19 pl]; rfl :
      MaxLogOffCtx pl = ptsToU64
        ((progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
          (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 19) .discarded 0#64)
  -- Case split on pm.preKeyId
  have hpa16 : mallocPhysCost 16 ≤ pa - mallocPhysCost 21 := by omega
  have hsa16 : mallocSlotsCost 16 ≤ sa - mallocSlotsCost 21 := by omega
  cases hopk_id : pm.preKeyId with
  | none =>
    ipm have ⟨pure tail4, pure ht4_p, htag0, htail4⟩ consuming [hopk_opt] by
      (show OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none ⊢
          ∃ₛ tail4, ⌜(a.ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
            ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4 from Entails.rfl)
    ipm have htail4_u32 consuming [htail4] by Entails.of_eq (ptsTo4_eq_u32 ((a.ctPtr + 0x78#64) + 4#64) dqCt ht4_p.2)
    ipm have htail4_u32' consuming [htail4_u32] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt (word32OfBytesLE tail4 0)) (by bv_omega : (a.ctPtr + 0x78#64) + 4#64 = a.ctPtr + 0x7c#64))
    v5_ipm_do prog_steps_block
    ipm have hf488_ct consuming [H] by Entails.rfl
    -- Re-assemble OptPreKeyIdAt -> PreKeySignalMessageOwn
    ipm have htail4_u32 consuming [htail4_u32'] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt (word32OfBytesLE tail4 0)) (by bv_omega : a.ctPtr + 0x7c#64 = (a.ctPtr + 0x78#64) + 4#64))
    ipm have htail4 consuming [htail4_u32] by Entails.of_eq (ptsTo4_eq_u32 ((a.ctPtr + 0x78#64) + 4#64) dqCt ht4_p.2).symm
    ipm have hopk_opt' consuming [htag0, htail4] by
      (show (ptsToU32 (a.ctPtr + 0x78#64) dqCt 0#32 ∗ ptsTo ((a.ctPtr + 0x78#64) + 4#64) dqCt tail4) ⊢
          OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none from by
        dsimp only [OptPreKeyIdAt]
        ipm enter as [a1, a2]; ipm goal exists tail4; ipm goal split left []; · ipm goal pure; exact ht4_p
        ipm frame)
    ipm have hpm' consuming [hopk_opt', hkp_opt', hpm_w] by
      (show (OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none ∗
             OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
             ((OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none ∗
               OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload) -∗
              PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) ⊢
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs from by
        ipm enter as [a1, a2, hw]; ipm goal apply hyp hw; ipm frame)
    -- Step b576 (cmp 0#64, #1; b.ls b578) -> b578 (strb 0, [futPtr + 0x4b0]) -> b579!
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hf490_20, hf4b0_41] consuming [hf490_61] by u_split_ab a.futPtr 0x490 0x20 0x41 0x4b0
    ipm have [hf4b0_1, hf4b1_64] consuming [hf4b0_41] by u_split_ab a.futPtr 0x4b0 1 64 0x4b1
    v5_ipm_do (prog_enter; repeat prog_pure)
    ipm goal apply by mdp_materialize_post (a.futPtr + 0x4b1#64) 64
    ipm goal split left [hf4b1_64]; · ipm goal exact hf4b1_64
    ipm intro pure tail64; ipm intro pure ht64_len; ipm intro hf4b1_pts
    v5_ipm_do prog_steps_block
    ipm have hf4b0_0 consuming [H] by Entails.rfl
    have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
    ipm have hoptkp0 consuming [hf4b0_0, hf4b1_pts] by
      (show (ptsToU8 (a.futPtr + 0x4b0#64) .full 0#8 ∗ ptsTo (a.futPtr + 0x4b1#64) .full tail64) ⊢
          OptKeyPairAt (a.futPtr + 0x4b0#64) .full none from by
        dsimp only [OptKeyPairAt]
        ipm enter as [a1, a2]; ipm goal exists tail64
        ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, ht64_len⟩
        rw [show (a.futPtr + 0x4b0#64) + 1#64 = a.futPtr + 0x4b1#64 by bv_omega]; ipm frame)
    -- Call mdp_dispatch_id_kp_b579!
    have h579 := mdp_dispatch_id_kp_b579 E ab retPost tailPost a
      (pa := pa - mallocPhysCost 21) (sa := sa - mallocSlotsCost 21)
      (futOld := kpkFut) (vtOld := pl.atomAddr getKyberPreKeyFutVtAtom.id) hpa16 hsa16
    dsimp only [mdpWpBlock] at h579
    ipm goal apply by h579
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [h418]; · ipm goal exact h418
    ipm goal split left [h420]; · ipm goal exact h420
    ipm goal split left [hf4f8]; · ipm goal exact hf4f8
    ipm goal split left [hf500]; · ipm goal exact hf500
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro pure idKpFut
    ipm intro [hctx, h418, h420, hf4f8, hf500, hid_bf, hheap3]
    ipm have h1 consuming [hnone_k] by AtomSep.sepForall_elim _ idKpFut
    ipm goal apply hyp h1
    ipm goal split left []; · ipm goal pure; rfl
    dsimp only [HeldCtx, MdpPpiEnv, ptsToU64, ptsToU8] at *
    ipm frame
  | some opkId =>
    ipm have ⟨pure hopk8, htag1, hopk_id_pts⟩ consuming [hopk_opt] by
      (show OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) ⊢
          ⌜(a.ctPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗ ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId from Entails.rfl)
    ipm have hopk_id_pts' consuming [hopk_id_pts] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt opkId) (by bv_omega : (a.ctPtr + 0x78#64) + 4#64 = a.ctPtr + 0x7c#64))
    v5_ipm_do prog_steps_block
    ipm have hf488_ct consuming [H] by Entails.rfl
    -- Re-assemble OptPreKeyIdAt -> PreKeySignalMessageOwn
    ipm have hopk_id_pts consuming [hopk_id_pts'] by
      Entails.of_eq (congrArg (fun p => ptsToU32 p dqCt opkId) (by bv_omega : a.ctPtr + 0x7c#64 = (a.ctPtr + 0x78#64) + 4#64))
    ipm have hopk_opt' consuming [htag1, hopk_id_pts] by
      (show (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗ ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) ⊢
          OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) from by
        dsimp only [OptPreKeyIdAt]
        exact pure_sepConj_intro_left hopk8 Entails.rfl)
    ipm have hpm' consuming [hopk_opt', hkp_opt', hpm_w] by
      (show (OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) ∗
             OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
             ((OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) ∗
               OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload) -∗
              PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) ⊢
            PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs from by
        ipm enter as [a1, a2, hw]; ipm goal apply hyp hw; ipm frame)
    -- Step b158 (cmp 0#64, #2; b.ls b160) -> b160 (get_pre_key, cc=2, 2->2) -> b117!
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have [hctx, hvt_opk] consuming [hctx] by heldCtx_proj (vt_slot_get_opk E.hctx)
    v5_ipm_do (prog_enter; prog_steps)
    mdp_ind_id 2, 2, 2,
      E.hs.get_opk_ok a.preKeyStorePtr opkId (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21),
      getPreKeySpec, [hheap2] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, by bv_omega, hpa16, hsa16⟩
      · ipm frame
    ipm intro pure opkFut; ipm intro pure opkVt; ipm intro hopk_post
    ipm have [pure hopk_vt, hopk_bf, hheap3] from hyp hopk_post
    subst hopk_vt
    v5_ipm_do prog_steps_block
    ipm have hf500' consuming [H] by Entails.rfl
    ipm have hf4f8' consuming [H1] by Entails.rfl
    ipm have h1 consuming [hsome_k] by AtomSep.sepForall_elim _ opkId
    ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ opkFut
    ipm goal apply hyp h2
    ipm goal split left []; · ipm goal pure; rfl
    dsimp only [HeldCtx, MdpPpiEnv, ptsToU64, ptsToU8] at *
    ipm frame

/-! ## 6. Main `get_kyber_pre_key` Stage A Theorem (`b114 -> b117 / b97`) -/

set_option maxHeartbeats 800000 in
/-- Verifies `b114` (`+0x0934`): polls `get_kyber_pre_key`, drops `kpkFut`, decodes
`kem::KeyPair::from_public_and_private`, frees `kpkRec`'s 3 `Vec<u8>` buffers, allocates and
drops the dummy `"missing pq ciphertext"` error, and dispatches on `pm.preKeyId` (`none -> b97`,
`some opkId -> b117`, or error -> `retPost []`). -/
theorem mdp_front_get_kpk_b114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {kpkFut wB0 wD0 : BitVec 64}
    {dqCt dqKpkOt dqKpkLr dqFs : Dfrac} {tree : FsTree} {chKpkOt chKpkLr : DirChanges}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a) (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hpa : 2200000 + sops.kpkPollPhys ≤ pa) (hsa : 128 + sops.kpkPollSlots ≤ sa)
    (hkp_eq : pm.kyberPayload = some kp)
    (hv_kpk_ot : DirValidRead tree oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead tree lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded tree.entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded tree.entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat)) :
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
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
      ⌜(evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = none ∨
        ∃ kpkRec,
          evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
          kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = none) ∧
       pa - (2200000 + sops.kpkPollPhys) ≤ paE ∧ sa - (128 + sops.kpkPollSlots) ≤ saE⌝ -∗
      ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (kpkRec : SignedPreKeyRecordStructure) (kpkPub kpkSec : List (BitVec 8))
         (idKpFut wB0' wD0' : BitVec 64) (paN saN : Nat),
      ⌜evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
       kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
       pm.preKeyId = none ∧
       pa - (2200000 + sops.kpkPollPhys) ≤ paN ∧ sa - (128 + sops.kpkPollSlots) ≤ saN⌝ -∗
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
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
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
        m.Heap paN saN ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
         [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
          .int .w64 (a.futPtr + 0x4f2#64)])) ∗
     (∀ₛ (kpkRec : SignedPreKeyRecordStructure) (kpkPub kpkSec : List (BitVec 8))
         (opkId : BitVec 32) (opkFut wB0' wD0' : BitVec 64) (paO saO : Nat),
      ⌜evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
       kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
       pm.preKeyId = some opkId ∧
       pa - (2200000 + sops.kpkPollPhys) ≤ paO ∧ sa - (128 + sops.kpkPollSlots) ≤ saO⌝ -∗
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
        ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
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
        m.Heap paO saO ∗ Frame) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 117
         [.int .w64 opkFut, .int .w64 (pl.atomAddr getPreKeyFutVtAtom.id),
          .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
          .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 114
      [.int .w64 kpkFut, .int .w64 (pl.atomAddr getKyberPreKeyFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 (a.futPtr + 0x398#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk_kp, h3d8, h488,
                h4f2, hf4f3, hf4f8, hf500, hf508, hkpk_bf, hpm, hdirOt, hdirLr, hopen, hfs,
                hs0, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hsd8,
                hheap, hframe, herr_k, hnone_k, hsome_k]
  ipm have hctx_h consuming [hctx] by (show ctx ⊢ HeldCtx ctx from Entails.rfl)
  ipm have [hctx_h, hvt_kpk] consuming [hctx_h] by heldCtx_proj E.hs.vt_get_kpk
  dsimp only [DynFutureVtableLoaded]
  ipm have [_h0, _h8, _h10, hvt18] from hyp hvt_kpk
  -- Split ab 0 + 0xd8 -> 0x318 | 0x3f0 (88B) | 0x448 (0x838)
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_88, hu448_838] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 88 0x838 0x448
  -- Step b114 and poll get_kyber_pre_key (cc=1, 2:sret)
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by omega) (by omega)
  have h3f0_88 : (ab 0 + 0x3f0#64).toNat + 88 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 88) (by omega)
  mdp_ind_sret 1, 2,
    E.hs.poll_get_kpk_ok (ab 0 + 0x3f0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
      dqKpkOt dqKpkLr dqFs tree chKpkOt chKpkLr pa sa,
    getKyberPreKeyPollSpec, [hu3f0_88, hkpk_bf, hdirOt, hdirLr, hopen, hfs, hheap] by
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, h3f0_al, h3f0_88, hkpk_80, hv_kpk_ot, hv_kpk_lr, hb_kpk_ot, hb_kpk_lr,
        by omega, by omega⟩
    · ipm frame
  ipm intro hpoll_post
  ipm have ⟨pure paK, pure saK, pure hpK, hres, hkpk_bf1, hdirOt, hdirLr, hopen, hfs, hheapK⟩ from hyp hpoll_post
  -- Split ab 0 (0x90) -> 0x70 | 0x70 (8) | 0x78 (0x10) | 0x88 (8)
  ipm have [hu00_70, hu70_20] consuming [hs0] by u_split (p := ab 0) (k := 0x90) (m := 0x70) (n := 0x20) (by decide) rfl
  ipm have [hu70_8, hu78_18] consuming [hu70_20] by u_split_ab (ab 0) 0x70 8 0x18 0x78
  ipm have [hu78_10, hu88_8] consuming [hu78_18] by u_split_ab (ab 0) 0x78 0x10 8 0x88
  -- Advance past leading pure op so wpOps starts with Op.load (ElimBupd), then reclaim old slots
  v5_ipm_do prog_pure
  ipm update hu90_8 consuming [hs90] by u_reclaim8 _ _
  ipm update hub0_8 consuming [hsb0] by u_reclaim8 _ _
  ipm update hub8_8 consuming [hsb8] by u_reclaim8 _ _
  ipm update hud0_8 consuming [hsd0] by u_reclaim8 _ _
  -- Case split on evalGetKyberPreKey
  cases hkpk_ev : evalGetKyberPreKey tree.entries chKpkOt chKpkLr kp.preKeyId with
  | none =>
    dsimp only [PollReadySignedPreKeyResultOwn]
    ipm have ⟨pure tl32, pure htl32, hw_neg1, hspe_any, htl32_pts⟩ from hyp hres
    have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
    have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    ipm have hspe_rel consuming [hspe_any] by
      relocHead_speAny m.Block ((ab 0 + 0x3f0#64) + 8#64) (a.futPtr + 0x250#64) hfut250_48
    ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
    rcases hspe_p with ⟨⟨hw0_ne2, hw0_ne3⟩, htl40_len⟩
    ipm have hspe_w consuming [hspe_w] by
      Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) (by bv_omega : (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64))
    ipm have hw0_pts consuming [hw0_pts] by
      Entails.of_eq (congrArg (fun p => ptsToU64 p .full w0) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    have htl40_w5 : ptsTo (((ab 0 + 0x3f0#64) + 8#64) + 8#64) .full tail40 =
        (ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE tail40 0) ∗
         ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
         ptsToU64 (ab 0 + 0x410#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
         ptsToU64 (ab 0 + 0x418#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
         ptsToU64 (ab 0 + 0x420#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
      rw [show ((ab 0 + 0x3f0#64) + 8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
          split_tail40_words5 (ab 0 + 0x400#64) htl40_len]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
    have htl32_sp : ptsTo ((ab 0 + 0x3f0#64) + 56#64) .full tl32 =
        (ptsToU64 (ab 0 + 0x428#64) .full (word64OfBytesLE tl32 0) ∗
         ptsTo (ab 0 + 0x430#64) .full (tl32.drop 8)) := by
      rw [show (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64 by bv_omega,
          split_ptsTo_word64 (ab 0 + 0x428#64) (n := 24) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm have [h428, h430_24] consuming [htl32_pts] by Entails.of_eq htl32_sp
    v5_ipm_do prog_steps_block
    -- Call mdp_drop_kpk_fut_b143!
    have h143 := mdp_drop_kpk_fut_b143 E ab retPost tailPost a kpkFut vecNoneNicheWord
      w0 (word64OfBytesLE tail40 0) (word64OfBytesLE (tail40.drop 8) 0)
      (word64OfBytesLE (tail40.drop 16) 0) (word64OfBytesLE (tail40.drop 24) 0)
      (word64OfBytesLE (tail40.drop 32) 0) (word64OfBytesLE tl32 0) kp.preKeyId (pa := paK) (sa := saK)
    dsimp only [mdpWpBlock] at h143
    ipm goal apply by h143
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hkpk_bf1]; · ipm goal exact hkpk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hw0_pts]; · ipm goal exact hw0_pts
    ipm goal split left [ht0]; · ipm goal exact ht0
    ipm goal split left [ht1]; · ipm goal exact ht1
    ipm goal split left [ht2]; · ipm goal exact ht2
    ipm goal split left [ht3]; · ipm goal exact ht3
    ipm goal split left [ht4]; · ipm goal exact ht4
    ipm goal split left [h428]; · ipm goal exact h428
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hheapK]; · ipm goal exact hheapK
    ipm intro [hctx_h, hf4f8, hf500, hw0_pts, ht0, ht1, ht2, ht3, ht4, h428,
               hs70, hs88, hs90, hsb0, hsb8, hsd0, hheapK]
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    -- Step b200 -> b218 -> b234 -> mdp_ppi_err_from_b234!
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_enter; prog_steps_block)
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 234 args) :=
      fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
    -- Reclaim ourSpkKp, futPtr + 0x4f8/0x500, and stack scratch
    ipm update u398_40 consuming [hspk_kp] by u_reclaim_keyPair (a.futPtr + 0x398#64) ourSpkKp
    ipm have u398_60 consuming [u398_40, h3d8] by Entails.of_eq (uninit_merge_off a.futPtr 0x398 0x40 0x20 0x3d8 0x60)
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
    ipm update u3f0 consuming [hw_neg1] by u_reclaim8 _ _
    ipm update u3f8 consuming [hw0_pts] by u_reclaim8 _ _
    ipm update u400 consuming [ht0] by u_reclaim8 _ _
    ipm update u408 consuming [ht1] by u_reclaim8 _ _
    ipm update u410 consuming [ht2] by u_reclaim8 _ _
    ipm update u418 consuming [ht3] by u_reclaim8 _ _
    ipm update u420 consuming [ht4] by u_reclaim8 _ _
    ipm update u428 consuming [h428] by u_reclaim8 _ _
    ipm update u430 consuming [h430_24] by forget_ptsTo_len (ab 0 + 0x430#64) (tl32.drop 8) 24 (by simp [htl32.2])
    ipm have m0 consuming [hu00_70, u70] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
    ipm have m1 consuming [m0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
    ipm have hu00_90 consuming [m1, u88] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have ub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    ipm have hub8_18 consuming [ub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
    ipm have u3f0_16 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
    ipm have u3f0_32 consuming [u3f0_24, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
    ipm have u3f0_40 consuming [u3f0_32, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 8 0x410 40)
    ipm have u3f0_48 consuming [u3f0_40, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 40 8 0x418 48)
    ipm have u3f0_56 consuming [u3f0_48, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 8 0x420 56)
    ipm have u3f0_64 consuming [u3f0_56, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 56 8 0x428 64)
    ipm have u3f0_88 consuming [u3f0_64, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 24 0x430 88)
    ipm have hud8_448 consuming [hud8_318, u3f0_88] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 88 0x3f0 0x370)
    ipm have hud8_ba8 consuming [hud8_448, hu448_838] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x370 0x838 0x448 0xba8)
    have h234 := mdp_ppi_err_from_b234 E ab retPost tailPost a [] curr' paK saK w0
      (word64OfBytesLE (tail40.drop 24) 0) a.cxPtr (ab 0 + 3216#64)
      (word64OfBytesLE (tail40.drop 24) 0 >>> 8)
      (BitVec.zeroExtend 64 ((word64OfBytesLE tail40 0 >>> 32).truncate 32))
      (BitVec.zeroExtend 64 ((word64OfBytesLE tail40 0).truncate 32))
      (word64OfBytesLE (tail40.drop 8) 0)
      ha hw0_ne3 hw0_ne2 htl40_len
      (by simp) (by simp) rfl (by simp) (by simp)
    dsimp only [mdpWpBlock] at h234
    ipm goal apply by h234
    ipm goal split left [hctx_h]; · dsimp only [HeldCtx] at *; ipm goal exact hctx_h
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0, hargs, hrec, h250, h2c0, h2c1, henv, u398_60, h488, h4f2, h4f3_all]
    · dsimp only [MdpPpiFutErrOwn]; ipm frame
    ipm goal split left [hu00_90, hs90, hu98_18, hsb0, hub8_18, hsd0, hud8_ba8]
    · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
    ipm goal split left [hspe_w]; · ipm goal exact hspe_w
    ipm goal split left [hheapK]; · ipm goal exact hheapK
    ipm intro hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paK
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saK
    ipm goal apply hyp herr2
    ipm goal split left []
    · ipm goal pure; exact ⟨Or.inl trivial, by omega, by omega⟩
    · ipm frame
  | some kpkRec =>
    dsimp only [PollReadySignedPreKeyResultOwn]
    ipm have hk_un consuming [hres] by signedPreKeyRecord_unpack m.Block (ab 0 + 0x3f0#64) kpkRec
    ipm have ⟨pure capPub, pure capPriv, pure capSig, pure pubPtr, pure privPtr, pure sigPtr,
              pure pad4, pure hk_p,
              hcPub, hpPub, hlPub, hbsPub, htPub,
              hcPriv, hpPriv, hlPriv, hbsPriv, htPriv,
              hcSig, hpSig, hlSig, hbsSig, htSig, hts, hid, hpad4⟩ from hyp hk_un
    ipm have hpPub consuming [hpPub] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full pubPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
    ipm have hlPub consuming [hlPub] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 kpkRec.publicKey.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 16#64 = ab 0 + 0x400#64))
    ipm have hcPriv consuming [hcPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 capPriv)) (by bv_omega : (ab 0 + 0x3f0#64) + 24#64 = ab 0 + 0x408#64))
    ipm have hpPriv consuming [hpPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full privPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 32#64 = ab 0 + 0x410#64))
    ipm have hlPriv consuming [hlPriv] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 kpkRec.privateKey.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 40#64 = ab 0 + 0x418#64))
    ipm have hcSig consuming [hcSig] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 capSig)) (by bv_omega : (ab 0 + 0x3f0#64) + 48#64 = ab 0 + 0x420#64))
    ipm have hpSig consuming [hpSig] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full sigPtr) (by bv_omega : (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64))
    ipm have hlSig consuming [hlSig] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full (BitVec.ofNat 64 kpkRec.signature.length)) (by bv_omega : (ab 0 + 0x3f0#64) + 64#64 = ab 0 + 0x430#64))
    ipm have hts consuming [hts] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full kpkRec.timestamp) (by bv_omega : (ab 0 + 0x3f0#64) + 72#64 = ab 0 + 0x438#64))
    ipm have hid consuming [hid] by Entails.of_eq (congrArg (fun p => ptsToU32 p .full kpkRec.id) (by bv_omega : (ab 0 + 0x3f0#64) + 80#64 = ab 0 + 0x440#64))
    ipm have hpad4 consuming [hpad4] by Entails.of_eq (congrArg (fun p => ptsTo p .full pad4) (by bv_omega : (ab 0 + 0x3f0#64) + 84#64 = ab 0 + 0x444#64))
    rcases hk_p with ⟨_, hlp4, hlePub, hcPub63, hpub_ne, hpub_bnd,
      hlePriv, hcPriv63, hpriv_ne, hpriv_bnd, hleSig, hcSig63, hsig_ne, hsig_bnd⟩
    have ⟨hnot2, hnot1⟩ := cap64_not_niche hcPub63
    have hpub_ne2 : (BitVec.ofNat 64 capPub + 2#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnot2; dsimp only [resultOkNeg2Word]; bv_omega
    have hpub_ne1 : (BitVec.ofNat 64 capPub + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hnot1; dsimp only [vecNoneNicheWord]; bv_omega
    v5_ipm_do prog_steps_block
    rw [hpub_ne2]; simp only [Bool.not_false, ↓reduceIte]
    -- Call mdp_drop_kpk_fut_b143!
    have h143 := mdp_drop_kpk_fut_b143 E ab retPost tailPost a kpkFut (BitVec.ofNat 64 capPub)
      pubPtr (BitVec.ofNat 64 kpkRec.publicKey.length) (BitVec.ofNat 64 capPriv)
      privPtr (BitVec.ofNat 64 kpkRec.privateKey.length) (BitVec.ofNat 64 capSig)
      sigPtr kp.preKeyId (pa := paK) (sa := saK)
    dsimp only [mdpWpBlock] at h143
    ipm goal apply by h143
    ipm goal split left [hctx_h]; · ipm goal exact hctx_h
    ipm goal split left [hkpk_bf1]; · ipm goal exact hkpk_bf1
    ipm goal split left [hf4f8]; · dsimp only [ptsToU64]; ipm goal exact hf4f8
    ipm goal split left [hf500]; · dsimp only [ptsToU64]; ipm goal exact hf500
    ipm goal split left [hpPub]; · ipm goal exact hpPub
    ipm goal split left [hlPub]; · ipm goal exact hlPub
    ipm goal split left [hcPriv]; · ipm goal exact hcPriv
    ipm goal split left [hpPriv]; · ipm goal exact hpPriv
    ipm goal split left [hlPriv]; · ipm goal exact hlPriv
    ipm goal split left [hcSig]; · ipm goal exact hcSig
    ipm goal split left [hpSig]; · ipm goal exact hpSig
    ipm goal split left [hu70_8]; · ipm goal exact hu70_8
    ipm goal split left [hu88_8]; · ipm goal exact hu88_8
    ipm goal split left [hu90_8]; · ipm goal exact hu90_8
    ipm goal split left [hub0_8]; · ipm goal exact hub0_8
    ipm goal split left [hub8_8]; · ipm goal exact hub8_8
    ipm goal split left [hud0_8]; · ipm goal exact hud0_8
    ipm goal split left [hheapK]; · ipm goal exact hheapK
    ipm intro [hctx_h, hf4f8, hf500, hpPub, hlPub, hcPriv, hpPriv, hlPriv, hcSig, hpSig,
               hs70, hs88, hs90, hsb0, hsb8, hsd0, hheapK]
    rw [hpub_ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Reclaim 0x3f0..0x448 and split out 0xaa0 (48B) for kemKeyPairFromPubPrivSpec!
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 148 args) :=
      fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 208, [])] .w64 0 _ (by rfl) (by rfl)
    ipm update u3f0 consuming [hcPub] by u_reclaim8 _ _
    ipm update u3f8 consuming [hpPub] by u_reclaim8 _ _
    ipm update u400 consuming [hlPub] by u_reclaim8 _ _
    ipm update u408 consuming [hcPriv] by u_reclaim8 _ _
    ipm update u410 consuming [hpPriv] by u_reclaim8 _ _
    ipm update u418 consuming [hlPriv] by u_reclaim8 _ _
    ipm update u420 consuming [hcSig] by u_reclaim8 _ _
    ipm update u428 consuming [hpSig] by u_reclaim8 _ _
    ipm update u430 consuming [hlSig] by u_reclaim8 _ _
    ipm update u438 consuming [hts] by u_reclaim8 _ _
    ipm update u440 consuming [hid] by u_reclaim4 _ _
    ipm update u444 consuming [hpad4] by forget_ptsTo_len (ab 0 + 0x444#64) pad4 4 hlp4
    ipm have u3f0_16 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
    ipm have u3f0_32 consuming [u3f0_24, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
    ipm have u3f0_40 consuming [u3f0_32, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 8 0x410 40)
    ipm have u3f0_48 consuming [u3f0_40, u418] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 40 8 0x418 48)
    ipm have u3f0_56 consuming [u3f0_48, u420] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 8 0x420 56)
    ipm have u3f0_64 consuming [u3f0_56, u428] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 56 8 0x428 64)
    ipm have u3f0_72 consuming [u3f0_64, u430] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 8 0x430 72)
    ipm have u3f0_80 consuming [u3f0_72, u438] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 72 8 0x438 80)
    ipm have u3f0_84 consuming [u3f0_80, u440] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 80 4 0x440 84)
    ipm have u3f0_88 consuming [u3f0_84, u444] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 84 4 0x444 88)
    ipm have ud8_448 consuming [hud8_318, u3f0_88] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 88 0x3f0 0x370)
    ipm have ud8_ba8 consuming [ud8_448, hu448_838] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x370 0x838 0x448 0xba8)
    ipm have [hud8_9c8, huaa0_1e0] consuming [ud8_ba8] by u_split_ab (ab 0) 0xd8 0x9c8 0x1e0 0xaa0
    ipm have [huaa0_48, huad0_1b0] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 48 0x1b0 0xad0
    -- Reclaim ab 0 + 0xa8 (b148 overwrites it with x25 = a.futPtr + 0x4f2)
    ipm update ua8_old consuming [hsa8] by u_reclaim8 _ _
    -- Step b148 and call kem::KeyPair::from_public_and_private (sym=13, cc=13, 4:sret)
    v5_ipm_do (prog_enter; prog_steps)
    ipm have hsa8_new consuming [H] by Entails.rfl
    have haa0_48 : (ab 0 + 0xaa0#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0xaa0) (len := 48) (by omega)
    have hpaK_kem : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ paK := by
      have : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ 2200000 := by decide
      omega
    have hsaK_kem : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ saK := by
      have : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ 128 := by decide
      omega
    mdp_sret 13, 13, 4,
      E.hproto.kem_kp_serde_ok (ab 0 + 0xaa0#64) pubPtr privPtr .full .full
        kpkRec.publicKey kpkRec.privateKey paK saK,
      kemKeyPairFromPubPrivSpec, [huaa0_48, hbsPub, hbsPriv, hheapK] by
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, haa0_48, by omega, by omega, hpaK_kem, hsaK_kem⟩
      · ipm frame
    ipm intro hkem_post
    ipm have [hkem_res, hbsPub, hbsPriv, hheap_kem] from hyp hkem_post
    -- Advance past leading pure op so wpOps starts with Op.load (ElimBupd), then forget 3 vecs!
    v5_ipm_do prog_pure
    ipm update hblkPub consuming [hbsPub, htPub] by forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub hlePub hpub_bnd
    ipm update hblkPriv consuming [hbsPriv, htPriv] by forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv hlePriv hpriv_bnd
    ipm update hblkSig consuming [hbsSig, htSig] by forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig hleSig hsig_bnd
    -- Case split on kemKeyPairOpt
    cases hkem_ev : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]
      ipm have ⟨pure paK2, pure saK2, pure hpK2, hheapK2⟩ consuming [hheap_kem] by
        kemKeyPairHeapAfter_exists m kpkRec.publicKey kpkRec.privateKey paK saK
      have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
      have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
      ipm have hspe_rel consuming [hkem_res] by
        relocHead_speAny m.Block (ab 0 + 0xaa0#64) (a.futPtr + 0x250#64) hfut250_48
      ipm have ⟨pure w0, pure tail40, pure hspe_p, hw0_pts, htl40_pts, hspe_w⟩ from hyp hspe_rel
      rcases hspe_p with ⟨⟨hw0_ne2, hw0_ne3⟩, htl40_len⟩
      ipm have hspe_w consuming [hspe_w] by
        Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full w0 ∗ ptsTo p .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full) (by bv_omega : (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64))
      have htl40_w5 : ptsTo ((ab 0 + 0xaa0#64) + 8#64) .full tail40 =
          (ptsToU64 (ab 0 + 0xaa8#64) .full (word64OfBytesLE tail40 0) ∗
           ptsToU64 (ab 0 + 0xab0#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 0xab8#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 0xac0#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 0xac8#64) .full (word64OfBytesLE (tail40.drop 32) 0)) := by
        rw [show (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64 by bv_omega,
            split_tail40_words5 (ab 0 + 0xaa8#64) htl40_len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [ht0, ht1, ht2, ht3, ht4] consuming [htl40_pts] by Entails.of_eq htl40_w5
      have hw0_ne2_b : (w0 + 2#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hw0_ne2; dsimp only [resultOkNeg2Word]; bv_omega
      v5_ipm_do prog_steps_block
      rw [hw0_ne2_b]; simp only [Bool.not_false, ↓reduceIte]
      -- Reassemble tail40 at ab 0 + 0xaa8, reclaim futPtr + 0x4f8/0x500, split hu00_70 -> 0x68 + 8, call b211!
      have htl40_re : (ptsToU64 (ab 0 + 0xaa8#64) .full (word64OfBytesLE tail40 0) ∗
          ptsToU64 (ab 0 + 0xab0#64) .full (word64OfBytesLE (tail40.drop 8) 0) ∗
          ptsToU64 (ab 0 + 0xab8#64) .full (word64OfBytesLE (tail40.drop 16) 0) ∗
          ptsToU64 (ab 0 + 0xac0#64) .full (word64OfBytesLE (tail40.drop 24) 0) ∗
          ptsToU64 (ab 0 + 0xac8#64) .full (word64OfBytesLE (tail40.drop 32) 0)) =
          ptsTo (ab 0 + 0xaa8#64) .full tail40 := by
        rw [split_tail40_words5 (ab 0 + 0xaa8#64) htl40_len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have haa8_40 consuming [ht0, ht1, ht2, ht3, ht4] by Entails.of_eq htl40_re
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 211 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2760, [])] .w64 0 _ (by rfl) (by rfl)
      ipm update uf4f8 consuming [hf4f8] by u_reclaim8 _ _
      ipm update uf500 consuming [hf500] by u_reclaim8 _ _
      ipm have uf4f3_0d consuming [hf4f3, uf4f8] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 5 8 0x4f8 13)
      ipm have uf4f3_15 consuming [uf4f3_0d, uf500] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 13 8 0x500 21)
      ipm have h4f3_all consuming [uf4f3_15, hf508] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 21 0x2d0 0x508 0x2e5)
      ipm have [hu00_68, hu68_8] consuming [hu00_70] by u_split (p := ab 0) (k := 0x70) (m := 0x68) (n := 8) (by decide) rfl
      have h211 := mdp_kpk_serde_err_b211 E ab retPost tailPost a (pa := paK2) (sa := saK2)
        (capPub := capPub) (capPriv := capPriv) (capSig := capSig)
        (pubPtr := pubPtr) (privPtr := privPtr) (sigPtr := sigPtr)
        (w0 := w0) (tail40 := tail40) (ourSpkKp := ourSpkKp) (curr' := curr')
        ha hw0_ne3 hw0_ne2 htl40_len hcPub63 hcPriv63 hcSig63 hpub_ne hpriv_ne hsig_ne
      dsimp only [mdpWpBlock] at h211
      ipm goal apply by h211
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
      ipm goal split left [h3d8]; · ipm goal exact h3d8
      ipm goal split left [h488]; · ipm goal exact h488
      ipm goal split left [h4f2]; · ipm goal exact h4f2
      ipm goal split left [h4f3_all]; · ipm goal exact h4f3_all
      ipm goal split left [hu00_68]; · ipm goal exact hu00_68
      ipm goal split left [hu68_8]; · ipm goal exact hu68_8
      ipm goal split left [hs70]; · ipm goal exact hs70
      ipm goal split left [hu78_10]; · ipm goal exact hu78_10
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [hsa8_new]; · ipm goal exact hsa8_new
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc0]; · ipm goal exact hsc0
      ipm goal split left [hsc8]; · ipm goal exact hsc8
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_9c8]; · ipm goal exact hud8_9c8
      ipm goal split left [hw0_pts]; · ipm goal exact hw0_pts
      ipm goal split left [haa8_40]; · ipm goal exact haa8_40
      ipm goal split left [huad0_1b0]; · ipm goal exact huad0_1b0
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hblkSig]; · ipm goal exact hblkSig
      ipm goal split left [hspe_w]; · ipm goal exact hspe_w
      ipm goal split left [hheapK2]; · ipm goal exact hheapK2
      ipm intro hex
      ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paK2
      ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saK2
      ipm goal apply hyp herr2
      ipm goal split left []
      · ipm goal pure
        have h1 : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ 2200000 := by decide
        have h2 : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ 128 := by decide
        exact ⟨Or.inr ⟨kpkRec, by simp [hkem_ev]⟩, by omega, by omega⟩
      · ipm frame
    | some p =>
      rcases p with ⟨kpkPub, kpkSec⟩
      dsimp only [ResultNeg2AnyErrOwn]
      ipm have hheapK2 consuming [hheap_kem] by
        Entails.of_eq (kemKeyPairHeapAfter_eq_some m paK saK hkem_ev)
      ipm have ⟨pure pad8K, pure hpad8K, htag_neg2, hkem_at, hpad8_pts⟩ from hyp hkem_res
      -- Unpack KemKeyPairOwn at ab 0 + 0xaa8 into 4 u64 words + wand to a.futPtr + 0x3d8!
      dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
      ipm have ⟨pure hkem_p, ⟨pure ekPtr, pure hek_p, hek_ptr, hek_len, hek_body⟩,
                ⟨pure dkPtr, pure hdk_p, hdk_ptr, hdk_len, hdk_body⟩⟩ from hyp hkem_at
      have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
      have hek_len_eq : kpkPub.length = 1568 := hkem_p.2.1
      have hdk_len_eq : kpkSec.length = 3168 := hkem_p.2.2
      ipm have [hek_pts, hek_blk] consuming [hek_body] by
        Entails.of_eq (show (if kpkPub.length = 0 then emp else ptsTo ekPtr .full kpkPub ∗ if Dfrac.full = Dfrac.full then m.Block ekPtr kpkPub.length else emp) =
            (ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr kpkPub.length) by
          simp only [hek_len_eq, show (1568 : Nat) ≠ 0 by decide, ↓reduceIte])
      ipm have [hdk_pts, hdk_blk] consuming [hdk_body] by
        Entails.of_eq (show (if kpkSec.length = 0 then emp else ptsTo dkPtr .full kpkSec ∗ if Dfrac.full = Dfrac.full then m.Block dkPtr kpkSec.length else emp) =
            (ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr kpkSec.length) by
          simp only [hdk_len_eq, show (3168 : Nat) ≠ 0 by decide, ↓reduceIte])
      ipm have hek_ptr consuming [hek_ptr] by
        Entails.of_eq (congrArg (fun p => ptsToU64 p .full ekPtr) (by bv_omega : (ab 0 + 0xaa0#64) + 8#64 = ab 0 + 0xaa8#64))
      ipm have hek_len consuming [hek_len] by
        Entails.of_eq (show ptsToU64 (((ab 0 + 0xaa0#64) + 8#64) + 8#64) .full (BitVec.ofNat 64 kpkPub.length) =
            ptsToU64 (ab 0 + 0xab0#64) .full (BitVec.ofNat 64 1568) by
          rw [hek_len_eq, show ((ab 0 + 0xaa0#64) + 8#64) + 8#64 = ab 0 + 0xab0#64 by bv_omega])
      ipm have hdk_ptr consuming [hdk_ptr] by
        Entails.of_eq (congrArg (fun p => ptsToU64 p .full dkPtr) (by bv_omega : ((ab 0 + 0xaa0#64) + 8#64) + 16#64 = ab 0 + 0xab8#64))
      ipm have hdk_len consuming [hdk_len] by
        Entails.of_eq (show ptsToU64 ((((ab 0 + 0xaa0#64) + 8#64) + 16#64) + 8#64) .full (BitVec.ofNat 64 kpkSec.length) =
            ptsToU64 (ab 0 + 0xac0#64) .full (BitVec.ofNat 64 3168) by
          rw [hdk_len_eq, show (((ab 0 + 0xaa0#64) + 8#64) + 16#64) + 8#64 = ab 0 + 0xac0#64 by bv_omega])
      v5_ipm_do prog_steps_block
      simp only [show (resultOkNeg2Word + 2#64 == 0#64) = true by decide, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Reclaim ab 0 + 0xaa0..0xad0 back into ud8_ba8, then call mdp_kpk_ok_b149!
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 149 args) :=
        fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
      ipm update uaa0 consuming [htag_neg2] by u_reclaim8 _ _
      ipm update uaa8 consuming [hek_ptr] by u_reclaim8 _ _
      ipm update uab0 consuming [hek_len] by u_reclaim8 _ _
      ipm update uab8 consuming [hdk_ptr] by u_reclaim8 _ _
      ipm update uac0 consuming [hdk_len] by u_reclaim8 _ _
      ipm update uac8 consuming [hpad8_pts] by forget_ptsTo_len ((ab 0 + 0xaa0#64) + 40#64) pad8K 8 hpad8K.2.2
      ipm have uac8 consuming [uac8] by
        Entails.of_eq (congrArg (fun p => ptsToUninit p 8) (by bv_omega : (ab 0 + 0xaa0#64) + 40#64 = ab 0 + 0xac8#64))
      ipm have uaa0_16 consuming [uaa0, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 8 8 0xaa8 16)
      ipm have uaa0_24 consuming [uaa0_16, uab0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 16 8 0xab0 24)
      ipm have uaa0_32 consuming [uaa0_24, uab8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 24 8 0xab8 32)
      ipm have uaa0_40 consuming [uaa0_32, uac0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 8 0xac0 40)
      ipm have uaa0_48 consuming [uaa0_40, uac8] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 40 8 0xac8 48)
      ipm have hud8_9f8 consuming [hud8_9c8, uaa0_48] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 48 0xaa0 0x9f8)
      ipm have hud8_ba8 consuming [hud8_9f8, huad0_1b0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9f8 0x1b0 0xad0 0xba8)
      have hkem_pack :
          (ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr kpkPub.length ∗
           ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr kpkSec.length) ⊢
          ((ptsToU64 (a.futPtr + 0x3d8#64) .full ekPtr ∗
            ptsToU64 (a.futPtr + 0x3e0#64) .full (BitVec.ofNat 64 1568) ∗
            ptsToU64 (a.futPtr + 0x3e8#64) .full dkPtr ∗
            ptsToU64 (a.futPtr + 0x3f0#64) .full (BitVec.ofNat 64 3168)) -∗
           KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec) := by
        ipm enter as [hekP, hekB, hdkP, hdkB]
        ipm intro [h0, h1, h2, h3]
        dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hek_len_eq, hdk_len_eq⟩
        ipm goal split left [h0, h1, hekP, hekB]
        · ipm goal exists ekPtr
          ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hek_p.2.1, hek_p.2.2.1, hek_p.2.2.2⟩
          rw [hek_len_eq, show (a.futPtr + 0x3d8#64) + 8#64 = a.futPtr + 0x3e0#64 by bv_omega]
          simp only [show (1568 : Nat) ≠ 0 by decide, ↓reduceIte]
          ipm frame
        · ipm goal exists dkPtr
          ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hdk_p.2.1, hdk_p.2.2.1, hdk_p.2.2.2⟩
          rw [hdk_len_eq, show (a.futPtr + 0x3d8#64) + 16#64 = a.futPtr + 0x3e8#64 by bv_omega,
              show (a.futPtr + 0x3e8#64) + 8#64 = a.futPtr + 0x3f0#64 by bv_omega]
          simp only [show (3168 : Nat) ≠ 0 by decide, ↓reduceIte]
          ipm frame
      ipm have hkem_w consuming [hek_pts, hek_blk, hdk_pts, hdk_blk] by hkem_pack
      have hpaK2_ok : mallocPhysCost 21 + mallocPhysCost 16 ≤ paK - mallocPhysCost 1568 - mallocPhysCost 3168 := by
        have : mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21 + mallocPhysCost 16 ≤ 2200000 := by decide
        omega
      have hsaK2_ok : mallocSlotsCost 21 + mallocSlotsCost 16 ≤ saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 := by
        have : mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21 + mallocSlotsCost 16 ≤ 128 := by decide
        omega
      have h149 := mdp_kpk_ok_b149 E hab retPost tailPost a
        (pa := paK - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa := saK - mallocSlotsCost 1568 - mallocSlotsCost 3168)
        (capPub := capPub) (capPriv := capPriv) (capSig := capSig)
        (pubPtr := pubPtr) (privPtr := privPtr) (sigPtr := sigPtr)
        (ekPtr := ekPtr) (dkPtr := dkPtr) (kpkFut := kpkFut)
        (dqCt := dqCt) (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
        (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
        (Frame := DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
        ha hpaK2_ok hsaK2_ok hkp_eq hcPub63 hcPriv63 hcSig63 hpub_ne hpriv_ne hsig_ne
      dsimp only [mdpWpBlock] at h149
      ipm goal apply by h149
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
      ipm goal split left [h3d8]; · ipm goal exact h3d8
      ipm goal split left [h488]; · ipm goal exact h488
      ipm goal split left [h4f2]; · ipm goal exact h4f2
      ipm goal split left [hf4f3]; · ipm goal exact hf4f3
      ipm goal split left [hf4f8]; · ipm goal exact hf4f8
      ipm goal split left [hf500]; · ipm goal exact hf500
      ipm goal split left [hf508]; · ipm goal exact hf508
      ipm goal split left [hpm]; · ipm goal exact hpm
      ipm goal split left [hkem_w]; · ipm goal exact hkem_w
      ipm goal split left [hu00_70]; · ipm goal exact hu00_70
      ipm goal split left [hs70]; · ipm goal exact hs70
      ipm goal split left [hu78_10]; · ipm goal exact hu78_10
      ipm goal split left [hs88]; · ipm goal exact hs88
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [hsa8_new]; · ipm goal exact hsa8_new
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc0]; · ipm goal exact hsc0
      ipm goal split left [hsc8]; · ipm goal exact hsc8
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [hud8_ba8]; · ipm goal exact hud8_ba8
      ipm goal split left [hblkPub]; · ipm goal exact hblkPub
      ipm goal split left [hblkPriv]; · ipm goal exact hblkPriv
      ipm goal split left [hblkSig]; · ipm goal exact hblkSig
      ipm goal split left [hheapK2]; · ipm goal exact hheapK2
      ipm goal split left [hdirOt, hdirLr, hopen, hfs, hframe]; · ipm frame
      ipm goal split left [hnone_k]
      · ipm intro pure idKpFut; ipm intro pure hpre_none; ipm intro h97_in
        ipm have [h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15,
                  h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
                  h31, h32, h33, h34, h35, h36, h37, h38] from hyp h97_in
        ipm have h1 consuming [hnone_k] by AtomSep.sepForall_elim _ kpkRec
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ kpkPub
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ kpkSec
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ idKpFut
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 capSig)
        ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ privPtr
        ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ (paK - mallocPhysCost 1568 - mallocPhysCost 3168 - mallocPhysCost 21 - mallocPhysCost 16)
        ipm have h8 consuming [h7] by AtomSep.sepForall_elim _ (saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 - mallocSlotsCost 21 - mallocSlotsCost 16)
        ipm goal apply hyp h8
        ipm goal split left []
        · ipm goal pure
          have hc1 : mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21 + mallocPhysCost 16 ≤ 2200000 := by decide
          have hc2 : mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21 + mallocSlotsCost 16 ≤ 128 := by decide
          exact ⟨rfl, hkem_ev, hpre_none, by omega, by omega⟩
        · dsimp only [KemKeyPairOwn, RustBoxSliceOwn] at *; ipm frame
      · ipm intro pure opkId; ipm intro pure opkFut; ipm intro pure hpre_some; ipm intro h117_in
        ipm have [h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15,
                  h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
                  h31, h32, h33, h34, h35, h36, h37] from hyp h117_in
        ipm have h1 consuming [hsome_k] by AtomSep.sepForall_elim _ kpkRec
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ kpkPub
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ kpkSec
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ opkId
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ opkFut
        ipm have h6 consuming [h5] by AtomSep.sepForall_elim _ (BitVec.ofNat 64 capSig)
        ipm have h7 consuming [h6] by AtomSep.sepForall_elim _ privPtr
        ipm have h8 consuming [h7] by AtomSep.sepForall_elim _ (paK - mallocPhysCost 1568 - mallocPhysCost 3168 - mallocPhysCost 21 - mallocPhysCost 16)
        ipm have h9 consuming [h8] by AtomSep.sepForall_elim _ (saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 - mallocSlotsCost 21 - mallocSlotsCost 16)
        ipm goal apply hyp h9
        ipm goal split left []
        · ipm goal pure
          have hc1 : mallocPhysCost 1568 + mallocPhysCost 3168 + mallocPhysCost 21 + mallocPhysCost 16 ≤ 2200000 := by decide
          have hc2 : mallocSlotsCost 1568 + mallocSlotsCost 3168 + mallocSlotsCost 21 + mallocSlotsCost 16 ≤ 128 := by decide
          exact ⟨rfl, hkem_ev, hpre_some, by omega, by omega⟩
        · dsimp only [KemKeyPairOwn, RustBoxSliceOwn] at *; ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c
