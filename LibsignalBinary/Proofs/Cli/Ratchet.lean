/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt -- proof-setup: allow-public-import

/-!
# Top-Level `libsignal_cli_ratchet` Subsystem Contracts (`Cli.Ratchet`)

Wires `Cli.RatchetEncrypt` (`ratchet_encrypt_of_dom_ok`, `ratchet_encrypt_ok`),
`Cli.RatchetTryDecrypt` (`ratchet_try_decrypt_with_state_ok`), and `Cli.RatchetDecrypt`
(`ratchet_decrypt_signal_of_try_ok`) into end-to-end `ratchet_decrypt_signal_ok`,
`ratchet_decrypt_signal_of_dom_ok`, and `CliRatchetContracts` matching `Cli.HrmSpecs` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Ratchet

export LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetPhys ratchetSlots ratchetStack ratchetEncDom ratchetEncEval
)
export LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetDecSignalDom ratchetDecSignalEval
)
export LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
export LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (
  RatchetSmallPool ratchetSmallPool_of_mkMallocngIface
  ratchetSmallPool_of_ratchetDecrypt ratchetSmallPool_withFrame
)
export LibsignalBinary.Proofs.Cli.RatchetEncrypt (
  ratchet_encrypt_of_dom_ok ratchet_encrypt_ok
)
export LibsignalBinary.Proofs.Cli.RatchetTryDecrypt (
  ratchet_try_decrypt_with_state_ok
)
export LibsignalBinary.Proofs.Cli.RatchetDecrypt (
  ratchet_decrypt_signal_of_try_ok
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac Entails SepPersistent SepProp fsEntries pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps DirChanges ratchetDecryptSignalSpec ratchetEncryptSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx CliHrmPlacement cliHrmLoadedCtx_to_ratchetDecrypt
  ratchetDecryptSignalSym ratchetEncryptSym
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps)

/-- Canonical non-returning `SIGABRT` precondition folding `abortEnv` together with the live
full-permission filesystem `fsEntries .full curEntries` at panic sites inside `encrypt` /
`decrypt_signal`. -/
abbrev ratchetAbortPre (abortEnv : SepProp) : SepProp :=
  ∃ₛ curEntries : FsPath → Option FsEntry, abortEnv ∗ fsEntries .full curEntries

/-- Domain-monotonicity wrapper for `libsignal_cli_ratchet::decrypt_signal` over any
`hops.decSignalDom` refining `ratchetDecSignalDom`, parameterized over `htry`
(no `CliTryDecryptCodeCtx` required). -/
theorem ratchet_decrypt_signal_of_try_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : ∀ ent sm0 rn rd ln ld c1 c2 c3 tp,
      hops.decSignalDom ent sm0 rn rd ln ld c1 c2 c3 tp →
      ratchetDecSignalDom F K pops sops ent sm0 rn rd ln ld c1 c2 c3 tp)
    (heval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops sm.serialized.length ≤ hops.hrmPhys sm.serialized.length := by omega)
    (hslots : ratchetSlots pops sops sm.serialized.length ≤ hops.hrmSlots sm.serialized.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) := by
  let hops' : CliHrmModelOps := { hops with decSignalDom := ratchetDecSignalDom F K pops sops }
  have hok := ratchet_decrypt_signal_of_try_ok m hpool F K pops sops hops' abortEnv
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
    dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hpl (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hm hproto hs habort htry rfl heval hphys hslots hstack
  refine AbiCallOk.conseq (by dsimp only [ratchetDecryptSignalSpec, hops']; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => by dsimp only [ratchetDecryptSignalSpec, hops']; exact Entails.rfl) hok
  dsimp only [ratchetDecryptSignalSpec, hops']
  refine pure_sepConj_elim_left fun h => ?_
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, hdom_in, hpa_in, hsa_in⟩
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, hdom _ _ _ _ _ _ _ _ _ _ hdom_in, hpa_in, hsa_in⟩
    Entails.rfl

/-- End-to-end AAPCS64 contract for `libsignal_cli_ratchet::decrypt_signal` composing
`ratchet_decrypt_signal_of_try_ok` and `ratchet_try_decrypt_with_state_ok`. -/
theorem ratchet_decrypt_signal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : hops.decSignalDom = ratchetDecSignalDom F K pops sops := by rfl)
    (heval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops sm.serialized.length ≤ hops.hrmPhys sm.serialized.length := by omega)
    (hslots : ratchetSlots pops sops sm.serialized.length ≤ hops.hrmSlots sm.serialized.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        ratchet_try_decrypt_with_state_ok m F K pops sops abortPre
          hpl hndef_mc hctx htryCtx hs.runtimeCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) :=
  ratchet_decrypt_signal_of_try_ok m hpool F K pops sops hops abortEnv
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
    dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hpl (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hm hproto hs habort htry
    hdom heval hphys hslots hstack

/-- Domain-monotonicity wrapper for `libsignal_cli_ratchet::decrypt_signal` over any
`hops.decSignalDom` refining `ratchetDecSignalDom`. -/
theorem ratchet_decrypt_signal_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr : BitVec 64)
    (dqSm dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hdom : ∀ ent sm0 rn rd ln ld c1 c2 c3 tp,
      hops.decSignalDom ent sm0 rn rd ln ld c1 c2 c3 tp →
      ratchetDecSignalDom F K pops sops ent sm0 rn rd ln ld c1 c2 c3 tp)
    (heval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ratchetPhys pops sops sm.serialized.length ≤ hops.hrmPhys sm.serialized.length := by omega)
    (hslots : ratchetSlots pops sops sm.serialized.length ≤ hops.hrmSlots sm.serialized.length := by omega)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        ratchet_try_decrypt_with_state_ok m F K pops sops abortPre
          hpl hndef_mc hctx htryCtx hs.runtimeCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
      (ratchetDecryptSignalSpec m hops abortEnv
        sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
        dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSess tape physAvail slotsAvail) :=
  ratchet_decrypt_signal_of_try_dom_ok m hpool F K pops sops hops abortEnv
    sretPtr smPtr remotePtr localPtr sessPtr idPtr nextPtr
    dqSm dqR dqL dqFs dqTape entries sm smAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry habort hdom heval hphys hslots hstack

/-- Combined `Ratchet` subsystem `AbiCallOk` bundle (`encrypt` + `decrypt_signal`) matching the
`Ratchet` fields of `HrmSpecs.CliHrmContracts` (`Cli/MainRun.lean`). -/
structure CliRatchetContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hops : CliHrmModelOps) (abortEnv : SepProp) : Prop where
  encrypt_ok :
    ∀ sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp
          ent pt rn rd ln ld c1 c2 c3 tp pa sa)
  decrypt_signal_ok :
    ∀ sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (ratchetDecryptSignalSpec m hops abortEnv sr smp rp lp sp ip np dsm dr dl df dt
          ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa)

/-- Assembles `CliRatchetContracts` over any `hops` whose domains refine `ratchetEncFullDom` and
`ratchetDecSignalDom`, parameterized over `htry` (no `CliTryDecryptCodeCtx` required). -/
theorem cliRatchetContracts_of_try_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (henc_dom : ∀ ent pt rn rd ln ld c1 c2 c3 tp,
      hops.encDom ent pt rn rd ln ld c1 c2 c3 tp →
      ratchetEncFullDom F K pops sops ent pt rn rd ln ld c1 c2 c3 tp)
    (hdec_dom : ∀ ent sm0 rn rd ln ld c1 c2 c3 tp,
      hops.decSignalDom ent sm0 rn rd ln ld c1 c2 c3 tp →
      ratchetDecSignalDom F K pops sops ent sm0 rn rd ln ld c1 c2 c3 tp)
    (henc_eval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hdec_eval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ∀ n, ratchetPhys pops sops n ≤ hops.hrmPhys n)
    (hslots : ∀ n, ratchetSlots pops sops n ≤ hops.hrmSlots n)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack) :
    CliRatchetContracts onExit pl ctx m hops abortEnv where
  encrypt_ok := fun sr pp rp lp sp ip np dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa =>
    ratchet_encrypt_of_dom_ok m F K pops sops hops abortEnv sr pp rp lp sp ip np
      dp dr dl df dt dsp ent pt rn rd ln ld c1 c2 c3 tp pa sa
      hpl hctx hm hproto hs habort henc_dom henc_eval (hphys pt.length) (hslots pt.length) hstack
  decrypt_signal_ok := fun sr smp rp lp sp ip np dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa =>
    ratchet_decrypt_signal_of_try_dom_ok m hpool F K pops sops hops abortEnv sr smp rp lp sp ip np
      dsm dr dl df dt ent sm sa_opt rn rd ln ld c1 c2 c3 tp pa sa
      hpl hctx hm hproto hs htry habort hdec_dom hdec_eval
      (hphys sm.serialized.length) (hslots sm.serialized.length) hstack

/-- Assembles `CliRatchetContracts` over any `hops` whose domains refine `ratchetEncFullDom` and
`ratchetDecSignalDom`. -/
theorem cliRatchetContracts_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (henc_dom : ∀ ent pt rn rd ln ld c1 c2 c3 tp,
      hops.encDom ent pt rn rd ln ld c1 c2 c3 tp →
      ratchetEncFullDom F K pops sops ent pt rn rd ln ld c1 c2 c3 tp)
    (hdec_dom : ∀ ent sm0 rn rd ln ld c1 c2 c3 tp,
      hops.decSignalDom ent sm0 rn rd ln ld c1 c2 c3 tp →
      ratchetDecSignalDom F K pops sops ent sm0 rn rd ln ld c1 c2 c3 tp)
    (henc_eval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hdec_eval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ∀ n, ratchetPhys pops sops n ≤ hops.hrmPhys n)
    (hslots : ∀ n, ratchetSlots pops sops n ≤ hops.hrmSlots n)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        ratchet_try_decrypt_with_state_ok m F K pops sops abortPre
          hpl hndef_mc hctx htryCtx hs.runtimeCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    CliRatchetContracts onExit pl ctx m hops abortEnv :=
  cliRatchetContracts_of_try_dom_ok m hpool F K pops sops hops abortEnv
    hpl hctx hm hproto hs htry habort henc_dom hdec_dom henc_eval hdec_eval hphys hslots hstack

/-- Assembles `CliRatchetContracts` at exact `ratchetEncFullDom` and `ratchetDecSignalDom`. -/
theorem cliRatchetContracts_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (henc_dom : hops.encDom = ratchetEncFullDom F K pops sops := by rfl)
    (hdec_dom : hops.decSignalDom = ratchetDecSignalDom F K pops sops := by rfl)
    (henc_eval : hops.encEval = ratchetEncEval F K pops sops := by rfl)
    (hdec_eval : hops.decSignalEval = ratchetDecSignalEval F K pops sops := by rfl)
    (hphys : ∀ n, ratchetPhys pops sops n ≤ hops.hrmPhys n)
    (hslots : ∀ n, ratchetSlots pops sops n ≤ hops.hrmSlots n)
    (hstack : ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        ratchet_try_decrypt_with_state_ok m F K pops sops abortPre
          hpl hndef_mc hctx htryCtx hs.runtimeCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    CliRatchetContracts onExit pl ctx m hops abortEnv :=
  cliRatchetContracts_of_try_dom_ok m hpool F K pops sops hops abortEnv
    hpl hctx hm hproto hs htry habort
    (fun _ _ _ _ _ _ _ _ _ _ h => henc_dom ▸ h)
    (fun _ _ _ _ _ _ _ _ _ _ h => hdec_dom ▸ h)
    henc_eval hdec_eval hphys hslots hstack

end LibsignalBinary.Proofs.Cli.Ratchet
