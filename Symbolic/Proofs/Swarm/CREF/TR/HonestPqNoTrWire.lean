/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import all DY.Bytes.Basic
import all DY.Bytes.AttackerKnowledge
import all DY.ALaCarte.Basic
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
import all Comparse.Basic
import all Comparse.Formats.Basic
import all Comparse.Formats.Derived
import all DY.Comparse
import all DY.EquationalTheory.Literal
import all DY.EquationalTheory.Concat
import all DY.EquationalTheory.KdfExtract
import all DY.EquationalTheory.DiffieHellman
import all DY.EquationalTheory.Sign
import all DY.Trace.BaseAttackerKnowledge
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRPq
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal

/-!
# Authentic Encrypt MAC and SPQR Ciphertext Provenance

Proves `honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr` via `SafeCoreBase`: on any reachable
composed trace, an attacker-known message whose MAC matches
`computeMac (trMsgKeys pqSalt mkSeed).macKey` either carries an honest
`SendMsg.SubF.pack ⟨st_s.spqr, randTerm t_c coinsLen⟩` ciphertext from an available state `st_s`,
or has all three message keys in `AttackerKnows`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (computeMac hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 lit)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-- Strengthened `Trunc8` input predicate: `inp` is either `AttackerKnows T` or comes from an honest
`trHonestWireMsg` whose `pq_msg = SendMsg.SubF.pack ⟨st_s.spqr, randTerm t_c coinsLen⟩` for a stored state
`(me, st_s)` at trace index `stH` (`TRStoredAt T me st_s stH`). -/
def TruncInputValidTRPqProv (T : ExecTrace) (inp : DY.Bytes) : Prop := inp.AttackerKnows T ∨
  ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m : DY.Bytes)
    (me : Participant) (stH t_c coinsLen : Nat) (st_s : TRState),
    TRStoredAt T me st_s stH ∧
    inp = hmac (trMsgKeys pqSalt seed).macKey (Concat.concat myIk (Concat.concat peerIk
        (trHonestWireMsg (dhPk a) ns pn (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m)
          (({ st := st_s.spqr, coins := randTerm t_c coinsLen } : DY.Spqr.SendMsg.SubF DY.Bytes).pack))))

theorem truncInputValidTRPqProv_mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTRPqProv T inp) : TruncInputValidTRPqProv T' inp := by
  rcases h with hak | ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, me, stH, t_c, coinsLen, st_s, hst, heq⟩
  · exact .inl (DY.Bytes.AttackerKnows_le inp T T' hle hak)
  · exact .inr ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, me, stH, t_c, coinsLen, st_s, hst.mono hle, heq⟩

abbrev truncSafeGenSpec : SafeSpec where
  PTrunc := TruncInputValidTRPqProv
  trunc_mono hle h := truncInputValidTRPqProv_mono hle h
  trunc_ak hm := by unfold TruncInputValidTRPqProv; exact .inl hm

abbrev TruncSafeGen : ExecTrace → DY.Bytes → Prop := SafeTerm truncSafeGenSpec

private theorem truncPqReachSpec : SafeReachSpec truncSafeGenSpec :=
  SafeReachSpec.ofTrueKdf (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun {tr tr3 tr6 tr7 me stateIdx coinsLen st pqSalt m coins wire mac}
        _ hst hle03 hle36 hle67 _ _ hwire hmac hcoins => by
      have hle07 : tr ≤ tr7 := Trace.le_trans _ _ _ hle03 (Trace.le_trans _ _ _ hle36 hle67)
      rw [hmac, hwire, hcoins]
      exact .trunc8 (by
        dsimp only [truncSafeGenSpec, TruncInputValidTRPqProv]
        exact .inr ⟨pqSalt, _, st.myIk, st.peerIk, st.dhs, st.ns, st.pn, m, me, stateIdx,
          tr.length + 1, coinsLen, st, hst.mono hle07, rfl⟩))

unseal DY.Bytes in
private theorem spqrEmptyMsg_sendMsg_false (st coins : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) = false := by
  dsimp only [DY.Spqr.spqrEmptyMsg, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
  rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
    ({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes)]

/-- For any reachable composed trace `runTraceMoves r₀ ms`, if an attacker-known term `t'` parses
via `parseTrSignalMsg t' = some msg'` with
`msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey peerIk myIk msg'.wire`, then either
`msg'.pqRatchet = SendMsg.SubF.pack ⟨st_s.spqr, randTerm t_c coinsLen⟩` for some
`st_s ∈ availableStates r₀ (runTraceMoves r₀ ms)`, or all three message keys of
`trMsgKeys pqSalt mkSeed` are `AttackerKnows (runTraceMoves r₀ ms)`. -/
theorem honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr
    {r₀ : ProtocolSetup} {ms : List Move} (hT : (runTraceMoves r₀ ms).Reachable reachability)
    {t' pqSalt mkSeed peerIk myIk : DY.Bytes} {msg' : TRSignalMsg} (ht'_ak : t'.AttackerKnows (runTraceMoves r₀ ms))
    (hparse' : parseTrSignalMsg t' = some msg')
    (hmac' : msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey peerIk myIk msg'.wire) :
    (∃ (st_s : TRState) (t_c coinsLen : Nat), st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧ msg'.pqRatchet =
        ({ st := st_s.spqr, coins := randTerm t_c coinsLen } : DY.Spqr.SendMsg.SubF DY.Bytes).pack ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false) ∨
    (((trMsgKeys pqSalt mkSeed).cipherKey).AttackerKnows (runTraceMoves r₀ ms) ∧
     ((trMsgKeys pqSalt mkSeed).macKey).AttackerKnows (runTraceMoves r₀ ms) ∧
     ((trMsgKeys pqSalt mkSeed).iv).AttackerKnows (runTraceMoves r₀ ms)) := by
  let T := runTraceMoves r₀ ms
  obtain ⟨x₀, hsplit, _, hpack, _, _, hpq_eq⟩ := parseTrSignalMsg_unpack hparse'
  have hsp_ak := Concat.attacker_knows_split t' (t'.length - Trunc.trunc8Length) T ht'_ak
  rw [hsplit] at hsp_ak
  have hmac_safe : TruncSafeGen T msg'.mac := safeTerm_of_attackerKnows_reachable truncPqReachSpec hT hsp_ak.2
  rw [hmac'] at hmac_safe; unfold computeMac at hmac_safe
  rcases (safeTerm_trunc8_iff _).mp hmac_safe with
    hinp_ak | ⟨pqSalt', seed', myIk', peerIk', a, ns, pn, m, me, stH, t_c, coinsLen, st_s, hst_at, hinp_eq⟩
  · right
    have hinp_safe := macKdfSafeTRPq_of_attackerKnows_reachable hT hinp_ak
    unfold hmac at hinp_safe
    rcases (macKdfSafeTRPq_kdfExtract_iff _ _).mp hinp_safe with
      ⟨hmackey_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨b1, hwr2⟩
    · have hmackey_safe := macKdfSafeTRPq_of_attackerKnows_reachable hT hmackey_ak
      dsimp [trMsgKeys, hkdfBlock2, hmac] at hmackey_safe
      rcases (macKdfSafeTRPq_kdfExtract_iff _ _).mp hmackey_safe with
        ⟨hprk_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨b1, hwr2⟩
      · have hinfo_ak : (lit "WhisperMessageKeys").AttackerKnows T := Literal.attacker_knows_literalToBytes _ T
        have hb1_ak : ((trMsgKeys pqSalt mkSeed).cipherKey).AttackerKnows T := by
          dsimp [trMsgKeys, hkdfBlock1, hmac]; exact KdfExtract.attacker_knows_kdfExtract _ _ T hprk_ak
            (Concat.attacker_knows_concat _ _ T hinfo_ak (Literal.attacker_knows_literalToBytes _ T))
        have hb3_ak : ((trMsgKeys pqSalt mkSeed).iv).AttackerKnows T := by
          dsimp [trMsgKeys, hkdfBlock3, hmac]; exact KdfExtract.attacker_knows_kdfExtract _ _ T hprk_ak
            (Concat.attacker_knows_concat _ _ T hmackey_ak
              (Concat.attacker_knows_concat _ _ T hinfo_ak (Literal.attacker_knows_literalToBytes _ T)))
        exact ⟨hb1_ak, hmackey_ak, hb3_ak⟩
      · exact False.elim (concat_ne_literal _ _ _ h01)
      · exact False.elim (concat_ne_literal _ _ _ h02)
      · exact False.elim (concat_ne_literal _ _ _ (concat_inj hwr1).2)
      · exact False.elim hwr2.ne_whisperMessageKeys
    · exact False.elim (concat_ne_literal _ _ _ h01)
    · exact False.elim (concat_ne_literal _ _ _ h02)
    · exact False.elim (concat_ne_literal _ _ _ (concat_inj hwr1).2)
    · rw [hpack] at hwr2; exact False.elim hwr2.ne_trWireMsg
  · left
    unfold hmac at hinp_eq
    rcases kdfExtract_inj hinp_eq with ⟨_, hconcat1⟩
    have hwire_honest := (concat_inj (concat_inj hconcat1).2).2
    have hx₀_eq := trWireMsg_pack_inj (hpack.symm.trans hwire_honest)
    have hpq_eq' : msg'.pqRatchet =
        ({ st := st_s.spqr, coins := randTerm t_c coinsLen } : DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
      hpq_eq.trans (congrArg TrWire.TrWireMsg.SubF.pqRatchet hx₀_eq)
    exact ⟨st_s, t_c, coinsLen, mem_availableStates_of_trStateStoredAt r₀ ms hst_at,
      hpq_eq', by rw [hpq_eq']; exact spqrEmptyMsg_sendMsg_false _ _⟩

end Symbolic.Swarm.CREF.TR
