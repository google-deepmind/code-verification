/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.AcceptCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2AdapterPure -- proof-setup: allow-public-import
import Batteries.Data.UInt
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvAtFactsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplRep
import Symbolic.Proofs.Swarm.CREF.TR.TrStateRkCkIk
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Xpl.RatchetHit
import Symbolic.Proofs.Swarm.TRREF.EncodeRecordPqInj
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HistOpkPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBRatchetPure

/-!
# Promote Record-State Tie for the DH-Ratchet Branch

Proves `prom_tieB_ratchet_leaf`, re-establishing `PureTRRecordStateInv` and `TRNsBound` when an
accepting promote call in the `PromDecSelRatchetDH` branch is explained by a model `Move.decrypt`
of Bob.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (setRecvChain chainKeyAt kdfCk maxForwardJumps)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open Proofs.libsignal.RngG Proofs.libsignal.Hooks2 Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

private theorem promRatchet_recordBytes_of_promAcceptOut
    {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {rec b : HwBytes} {mid : List MachineEvent} {sm : StateAndMessage} {pf : PreKeyFields}
    {sess sess' : Session (List (BitVec 8))}
    {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}
    (hOut : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt) :
    recordBytes (sessionToRecordRecPending sess') = sm.state :=
  _root_.Symbolic.Swarm.CREF.CliPure.recordBytes_of_promAcceptOut hOut

/-- Re-establishes `PureTRRecordStateInv` and `TRNsBound` for the `PromDecSelRatchetDH` branch
against a model `Move.decrypt` of Bob. -/
theorem prom_tieB_ratchet_leaf
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
    {rec b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {sess sess' : Session (List (BitVec 8))}
    {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}
    (hext : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interpretation) (hceh : ExternCryptoLawsHold interpretation)
    (hwf : ProtocolSetupWF r) (hik : IkShape interpretation r) (hS : S = compSemOf interpretation r)
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf sess sess' coins expected pt)
    (hsel : PromDecSelRatchetDH sess pf.inner mid coins) (g : Ghost) (ms₀ pre post : List Move)
    (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (hB : XplBlock interpretation r S who g ms₀
      (pre ++ .decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (promAccBlk b mid pt))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r (ms₀ ++ pre))
        (.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped) = some t →
      ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r S g (ms₀ ++ pre) pf.message
      (.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureTRRecordStateInv interpretation r S (pureTrSlots r) g (ms₀ ++ pre)
      (fun q => if q = r.bob then some rec else none))
    (hns : TRNsBound r (ms₀ ++ pre) e'.sent) (hrole : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r S g (ms₀ ++ pre))
    (habs : Symbolic.Swarm.CREF.TR.G1.G1cAttackerBuiltSeedExcl' interpretation r S g (ms₀ ++ pre)) :
    PureTRRecordStateInv interpretation r S (pureTrSlots r) g
        (ms₀ ++ pre ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = r.bob then some sm.state else none) ∧
      TRNsBound r (ms₀ ++ pre ++ [.decrypt r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) e'.sent := by
  obtain ⟨rngBytes, _, ck, ck_adv, ck_next, r1, r_adv, r2, _, newPqrState, pqrKey, st',
      hmid, hrng_len, _, _, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet, _, hrecv_spqr, _, _, hSt', hsess'_st, _⟩ :=
    prom_adapter_ratchetDH_out hC.out hsel
  subst hmid
  let ms := ms₀ ++ pre
  have hrng_blk : .rng rngBytes ∈ promAccBlk b [.rng rngBytes] pt := by simp [promAccBlk]
  obtain ⟨hRng, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    ratchet_of_matched (a2b_block_vis hB hpre hpost) hrng_blk (prom_accBlk_has_accept b [.rng rngBytes] pt)
  have hreach : (runTraceMoves r ms).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 ms.length; rwa [← List.append_assoc, List.take_left] at h
  have hrun : ModelRun r ms := by
    have h := hB.run; rw [← List.append_assoc] at h; exact modelRun_prefix_of_reachable h hreach
  have hJump' : (pf.inner.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps := by
    obtain ⟨_, _, _, _, _, _, _, hr1⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh; rw [hr1] at hJump; exact hJump
  exact Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_tieB_ratchet_tail_of_steps
    interpretation hceh r hwf S hS g ms e'.sent r.bob stateIdx msgIdx pqIdx spqrMsgIdx wrapped
    rec pf.message rngBytes sm.state sess sess' pf.inner newPqrState pqrKey
    st t msg c' seed spqr' key pqSalt ptTerm ck ck_adv ck_next r1 r_adv r2 st'
    hRng hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
    hreach hrun hB.pre.1 hcurR.1 (hcurR.2 t hmsg) hrr hns hrole hat
    hC.out.hcan_in hrng_len (parsePreKeyWire_inner_tryFrom hC.out.hpf)
    hFind hDh hNotLt hJump' hAdv hNext hSet hrecv_spqr hSt' hsess'_st
    (promRatchet_recordBytes_of_promAcceptOut hC.out).symm hC.out.hcanon_out

end Symbolic.Swarm.CREF.CliPure
