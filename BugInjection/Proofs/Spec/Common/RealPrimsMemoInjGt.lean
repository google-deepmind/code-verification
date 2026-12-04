/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
public import BugInjection.Proofs.Spec.Common443.CompMemoInjGtDraws
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvBundle
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompPrefixInvIni
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PtDead
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive `MemoInjGt` and Post-`init` Send-Collision Refutation Helpers

Generalizes `CompMemoInjGt` (`memoInjGt_dhPk_compI0`, `memoInjGt_dh_compI0`,
`memoInjGt_kemEncap_snd_compI0`) and post-Call-0 plaintext memo-collision refutation from the
pinned table interpretation `compI0` to any extern interpretation satisfying
`ExternContractsHoldCli` and `HooksMatchInterpretation` (in particular `RealPrimsMatch` at
`realCliHooks`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address CliHooks)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent RunEvent)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BytesMatchEntry Compat EventMatchesEntry ExplainsMoves Ghost MatchedPrefix MemoCollisionOn
   Move MovesAnchored OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Records RecordsWF Sem
   VisEntry aliceVis assumedInjective concretizeAll concretizeDh concretizeDhPk concretizeKemSS
   eventBytes eventKind gamma gamma' node opaqueNode prefixTerms ptEntryAt ptEntryOfNextEncrypt
   randTerm runMoves runTraceMoves runVis setupPublic setupSecret setupTrace storedStates)
open DY.Libsignal.Composed.Refinement.Cli
  (CollisionAfterExplainedPrefix ExternContractsHoldCli HooksMatchInterpretation
   ReadCollisionCliClassical RealPrimsMatch realCliHooks)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_nil)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0_length init_draws_cliCoins0_eq_hb)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_collisionAfterExplainedPrefix_of_splits not_nextEventCollidesClassical_init
   not_nextEventCollidesClassical_send not_readCollisionCliClassical_of_no_recv)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (MemoInjGt bytes_rec_gAll forall2_exists_left memoInjGt_concat memoInjGt_draws_of_aliceVis
   memoInjGt_hkdfBlock1 memoInjGt_hkdfBlock2 memoInjGt_hmac memoInjGt_kemPk memoInjGt_lit
   memoInjGt_of_dhPk memoInjGt_pqxdhKdf_none memoInjGt_prefixTerms memoInjGt_serialize_local_tr
   memoInjGt_serializedIk memoInjGt_setupSecret memoInjGt_spqrInit memoInjGt_storedSecrets_of_inv
   not_pt_collision_of_ne_bytes setupPublic_2 setupPublic_4 setupPublic_6 setupSecret_1
   setupSecret_2 setupSecret_4)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvIni
  (movesAnchored_append_left' runMoves_cons_fst' storedSecrets_inv_of_no_setup)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
  (bundleBytes bundleBytes_getElem4_ne_one call0RngEvents call0RngEvents_drop_33_eq
   call0RngEvents_kind call0RngEvents_length call0RngEvents_take_1_eq rngDhsBytes
   rngDhsBytes_length rngEkBytes rngEkBytes_length trace_take_35_eq)

/-! ## 1. Primitive Output Lengths at `realCliHooks` / `CliHooks` -/

theorem realCliHooks_pubKey_length (a : List.Vector (BitVec 8) 32) :
    (realCliHooks.C.pubKey a).toList.length = 32 :=
  (realCliHooks.C.pubKey a).2

theorem realCliHooks_X_length (a b : List.Vector (BitVec 8) 32) :
    (realCliHooks.C.X a b).toList.length = 32 :=
  (realCliHooks.C.X a b).2

theorem hooks_encaps_drop_length (W : CliHooks)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList).drop 1568).length = 32 := by
  have h1 : (W.Q.encaps pk rand).1.toList.length = 1568 := (W.Q.encaps pk rand).1.2
  have h2 : (W.Q.encaps pk rand).2.toList.length = 32 := (W.Q.encaps pk rand).2.2
  have hdrop : ∀ {l1 l2 : List (BitVec 8)}, l1.length = 1568 → (l1 ++ l2).drop 1568 = l2 := by
    intro l1 l2 hl; rw [← hl]; exact List.drop_left
  rw [hdrop h1, h2]

theorem realCliHooks_encaps_drop_length
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((realCliHooks.Q.encaps pk rand).1.toList ++
      (realCliHooks.Q.encaps pk rand).2.toList).drop 1568).length = 32 :=
  hooks_encaps_drop_length realCliHooks pk rand

/-! ## 2. `MemoInjGt` for X25519 and Kyber-1024 Without `compI0` -/

theorem memoInjGt_dhPk_of_laws {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp)
    (hk : k < 32) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.DiffieHellman.dhPk sk) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show DY.DiffieHellman.dhPk sk = ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)] at hx
  simp only [concretizeDhPk, node,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hxsk
  · change k < ((interp x25519PublicKeySymbol [_]).getD []).length
    rw [hlaws.x25519_public_key_length]
    exact hk
  · exact hsk x hxsk hinj

theorem memoInjGt_dh_pack_of_laws {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp)
    (hk : k < 32) (hpk : MemoInjGt interp S g k pk) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (concretizeDh interp) (concretizeAll interp S g)] at hx
  simp only [concretizeDh, node,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
    bytes_rec_gAll] at hx
  rcases hx with rfl | hxpk | hxsk
  · change k < ((interp x25519AgreementSymbol [_, _]).getD []).length
    rw [hlaws.x25519_agreement_length]
    exact hk
  · exact hpk x hxpk hinj
  · exact hsk x hxsk hinj

theorem memoInjGt_dh_of_laws {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp)
    (hk : k < 32) (hpk : MemoInjGt interp S g k pk) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.DiffieHellman.dh pk sk) := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq
    rw [heq] at hv; simp only at hv; subst hv
    have hsk2 := memoInjGt_of_dhPk hpk
    split
    · exact memoInjGt_dh_pack_of_laws hlaws hk hpk hsk
    · exact memoInjGt_dh_pack_of_laws hlaws hk (memoInjGt_dhPk_of_laws hlaws hk hsk) hsk2
  · exact memoInjGt_dh_pack_of_laws hlaws hk hpk hsk

theorem memoInjGt_kemEncap_snd_of_hooks {interp : ExternInterpretation} {W : CliHooks}
    {S : Sem} {g : Ghost} {k : Nat} {pk e : DY.Bytes}
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 32) (hpk_len : (gamma interp S g pk).length = 1568)
    (hpk : MemoInjGt interp S g k pk) (he : MemoInjGt interp S g k e) :
    MemoInjGt interp S g k (DY.PQKem.kemEncap pk e).2 := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).2 =
      ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)] at hx
  dsimp only [concretizeKemSS] at hx
  split_ifs at hx with helen
  · simp only [node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
      bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll interp S g)).bytes, hpk_len⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll interp S g)).bytes, helen⟩
      change k < (((interp kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).drop 1568).length
      rw [hhooks.2.2.2.2.2.1 pkV eV, Option.getD_some, hooks_encaps_drop_length W pkV eV]
      exact hk
    · exact hpk x hxpk hinj
    · exact he x hxe hinj
  · simp only [opaqueNode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hinj) (fun h => he x h hinj)

/-- Real-primitive version of `memoInjGt_dhPk_compI0` under `ExternContractsHoldCli` and
`RealPrimsMatch`. -/
theorem memoInjGt_dhPk {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {sk : DY.Bytes}
    (hc : ExternContractsHoldCli interp) (_hReal : RealPrimsMatch interp)
    (hk : k < 32) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.DiffieHellman.dhPk sk) :=
  memoInjGt_dhPk_of_laws hc.1 hk hsk

/-- Real-primitive version of `memoInjGt_dh_compI0` under `ExternContractsHoldCli` and
`RealPrimsMatch`. -/
theorem memoInjGt_dh {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {pk sk : DY.Bytes}
    (hc : ExternContractsHoldCli interp) (_hReal : RealPrimsMatch interp)
    (hk : k < 32) (hpk : MemoInjGt interp S g k pk) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.DiffieHellman.dh pk sk) :=
  memoInjGt_dh_of_laws hc.1 hk hpk hsk

/-- Real-primitive version of `memoInjGt_kemEncap_snd_compI0` under `RealPrimsMatch` when `pk`
concretizes to 1568 bytes (such as `setupPublic r 6` under `Compat` + `ProtocolSetupWF`). -/
theorem memoInjGt_kemEncap_snd {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {pk e : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hk : k < 32) (hpk_len : (gamma interp S g pk).length = 1568)
    (hpk : MemoInjGt interp S g k pk) (he : MemoInjGt interp S g k e) :
    MemoInjGt interp S g k (DY.PQKem.kemEncap pk e).2 :=
  memoInjGt_kemEncap_snd_of_hooks hReal hk hpk_len hpk he

theorem memoInjGt_createChain_of_laws {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} {rk pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp)
    (hk : k < 32) (hrk : MemoInjGt interp S g k rk)
    (hpk : MemoInjGt interp S g k (DY.X25519.x25519Key pk)) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).1 ∧
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).2 := by
  have hprk := memoInjGt_hmac hk hrk (memoInjGt_dh_of_laws hlaws hk hpk hsk)
  have hinfo : MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") :=
    memoInjGt_lit interp S g k _
  exact ⟨memoInjGt_hkdfBlock1 hk hprk hinfo, memoInjGt_hkdfBlock2 hk hprk hinfo⟩

theorem memoInjGt_iniAliceStartState_of_laws {interp : ExternInterpretation} {S : Sem} {g : Ghost}
    {k : Nat} (tr : ExecTrace) (a b : Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (hlaws : ExternCryptoLawsHold interp)
    (hk : k < 32) (hikA : MemoInjGt interp S g k o.ikA) (hikB : MemoInjGt interp S g k o.ikB)
    (hspk : MemoInjGt interp S g k o.spk)
    (hspk_key : MemoInjGt interp S g k (DY.X25519.x25519Key o.spk))
    (hrk : MemoInjGt interp S g k o.keys.rk) (hck : MemoInjGt interp S g k o.keys.ck)
    (hpqr : MemoInjGt interp S g k o.keys.pqr)
    (hdhsA : MemoInjGt interp S g k (randTerm (tr.length + 2) 32)) :
    MemoInjGt interp S g k
      (Comparse.serialize
        (⟨a, CompPrefixInvAlice.iniAliceStartState tr b o⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hcc := memoInjGt_createChain_of_laws hlaws hk hrk hspk_key hdhsA
  refine memoInjGt_serialize_local_tr (memoInjGt_serializedIk hikA) (memoInjGt_serializedIk hikB)
    hcc.1 hdhsA hcc.2 (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hk hdhsA) hrk)
    (memoInjGt_spqrInit hpqr (memoInjGt_lit interp S g k _)) (fun d hd => ?_)
  simp only [CompPrefixInvAlice.iniAliceStartState, List.mem_singleton] at hd
  subst hd
  exact ⟨hspk, hck⟩

/-! ## 3. Post-Call-0 State Invariant and Prefix-Term Bounds -/

private theorem setupPublic_6_eq_pqpkPubTerm (r : Records) :
    setupPublic r 6 = r.pqpkPubTerm := rfl

section PrefixInv

attribute [local irreducible] setupPublic setupSecret

def IniPrefixStateSecretsInvAt (interp : ExternInterpretation) (r : Records) (S : Sem) (g : Ghost)
    (ms : List Move) (bun : HwBytes) (rs : List MachineEvent) : Prop :=
  (∀ j : Nat, ∀ e : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry,
    ((runTraceMoves r ms).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) = some e →
      e.st.state.sk = setupSecret r 0 ∨ e.st.state.sk = setupSecret r 1 ∨
      e.st.state.sk = setupSecret r 2 ∨ e.st.state.sk = setupSecret r 4 ∨
      (r.withOpk = true ∧ e.st.state.sk = randTerm 22 32)) ∧
  (∀ ls ∈ storedStates r (runTraceMoves r ms),
    ∃ (tr₁ : ExecTrace) (a : Participant) (ikA : DY.Bytes)
      (hb : DY.Libsignal.PQXDH.BundleHandles),
      (ikA = setupSecret r 0 ∨ ikA = setupSecret r 1) ∧
      List.Forall₂ (EventMatchesEntry interp r S g) (.recv bun :: rs)
        (aliceVis tr₁
          (CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ ikA
              (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb) ∧
      ls = ⟨a, CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
        (CompPrefixInvAlice.iniAliceOut tr₁ ikA
          (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)⟩)

theorem iniPrefixStateSecretsInvAt_of_matchedPrefix_ini
    {interp : ExternInterpretation} {r : Records} {S : Sem} {who : List Participant}
    {g : Ghost} {ms : List Move} {bun : HwBytes} {rs : List MachineEvent}
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hmp : MatchedPrefix interp r S who g ms (.recv bun :: rs))
    (hrs_len : rs.length = 34) (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hbun4 : bun[4]? ≠ some 1#8) :
    IniPrefixStateSecretsInvAt interp r S g ms bun rs := by
  have hmp_old : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms (.recv bun :: rs) :=
    Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
  have hNe : r.alice ≠ r.bob := hwf.1
  have hreach_all : (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability :=
    CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp_old ms [] (by simp)
  refine ⟨storedSecrets_inv_of_no_setup hwf hmp_old.2.1.2.1 hreach_all, ?_⟩
  intro ls hls
  let blk₁ : List MachineEvent := .recv bun :: rs
  have hhead₁ : ∀ e ∈ blk₁.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₁] at he; subst he; exact Or.inl rfl
  have hmp₁' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms ([] ++ blk₁) := by
    simpa using hmp_old
  obtain ⟨ms₀, δ₁, hms₁, hmp₀, hfor₁⟩ :=
    Symbolic.Swarm.CREF.matchedPrefix6_split hmp₁' hhead₁
      (CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp₁')
  have hB₁ : Symbolic.Swarm.CREF.XplBlock6 interp r S g ms₀ δ₁ [] blk₁ :=
    ⟨hmp₀, hms₁ ▸ hmp_old.2.1, hfor₁⟩
  have hne₁ : blk₁ ≠ [] := by simp [blk₁]
  have htail₁ : ∀ e ∈ blk₁.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; rw [hrs_kind e he]; decide
  obtain ⟨pre₁, m₀, post₁, rfl, hpre₁, ⟨hs₀, ha₀, hm₀⟩, hpost₁⟩ :=
    Symbolic.Swarm.CREF.xpl6_oneMove hB₁ hhead₁ hne₁ htail₁
  let pre := ms₀ ++ pre₁
  have htr₁_eq : (runMoves pre₁ (runTraceMoves r ms₀)).1 = (runMoves pre (setupTrace r)).1 := by
    dsimp [pre]
    rw [CompPrefixInvStruct.runMoves_append_fst, ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
  rw [htr₁_eq] at ha₀ hm₀ hpost₁
  have hpre : Symbolic.Swarm.CREF.MovesFrom Symbolic.Swarm.CREF.InvisibleNoEffect
      (setupTrace r) pre := by
    rw [Symbolic.Swarm.CREF.movesFrom_append, ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
    exact ⟨CompPrefixInvStruct.movesFrom_invisibleNoEffect_of_matchedPrefix_nil hmp₀, hpre₁⟩
  have hms_eq : ms = pre ++ m₀ :: post₁ := by simp [hms₁, pre, List.append_assoc]
  have hrun_ms : runTraceMoves r ms =
      (runMoves post₁ (m₀.next (runMoves pre (setupTrace r)).1)).1 := by
    rw [hms_eq, Symbolic.Swarm.CREF.xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst,
      runMoves_cons_fst']
  have hno₁ : CompPrefixInvStruct.NoTRState (runMoves pre (setupTrace r)).1 :=
    CompPrefixInvStruct.noTRState_of_movesFrom_invisibleNoEffect
      (CompPrefixInvStruct.noTRState_setupTrace r) hpre
  by_cases heff : Symbolic.Swarm.CREF.NoSessionEffect (runMoves pre (setupTrace r)).1 m₀
  · exfalso
    have hno_m₀ : CompPrefixInvStruct.NoTRState
        (m₀.next (runMoves pre (setupTrace r)).1) :=
      CompPrefixInvStruct.noTRState_of_noSessionEffect hno₁ heff
    have hno_ms : CompPrefixInvStruct.NoTRState (runTraceMoves r ms) := by
      rw [hrun_ms]
      exact CompPrefixInvStruct.noTRState_of_movesFrom_invisibleNoEffect hno_m₀ hpost₁
    unfold storedStates DY.Libsignal.Composed.Refinement.newIndices
      DY.ExecTrace.getLocalStateAt at hls
    simp only [List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at hls
    obtain ⟨j, _, ⟨ls'⟩, hat, _⟩ := hls
    rw [hno_ms j] at hat; cases hat
  · obtain ⟨a, b, idS, regB, hb, shown, rfl, _, hdone, hm₀_vis⟩ :=
      CompPrefixInvStruct.invert_ini_move_of_not_noSessionEffect hs₀ ha₀ hm₀ hrs_len hrs_kind heff
    have hreach₁ : (runMoves pre (setupTrace r)).1.Reachable DY.Libsignal.Composed.reachability := by
      rw [← Symbolic.Swarm.CREF.xpl_runTrace_eq]
      exact CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp_old pre
        (.aliceStart a b idS regB hb shown :: post₁) hms_eq
    have hnb_pre : CompSetupSecrecy.NoBrk r pre :=
      CompSetupSecrecy.noBrk_of_le
        (by
          rw [hms_eq, Symbolic.Swarm.CREF.xpl_runTrace_eq (ms := pre ++ _),
            CompPrefixInvStruct.runMoves_append_fst (ms₁ := pre),
            ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
          exact CompPrefixInvEnc.runMoves_le _ _) hnb
    have hs_pre : ∀ m ∈ pre, m.isSetup = false := fun m hm =>
      hmp_old.2.1.2.1 m (by rw [hms_eq]; exact List.mem_append_left _ hm)
    have ha_pre : MovesAnchored pre (setupTrace r) := by
      have ha_all := hmp_old.2.1.2.2.1.2.1
      rw [hms_eq] at ha_all
      exact movesAnchored_append_left' pre _ (setupTrace r) ha_all
    obtain ⟨rfl, rfl, _, _, ikA, _, _, hid, _, _, _, _, _, _, _, hnext⟩ :=
      CompPrefixInvBundle.pia_bundle_inv hNe hnb_pre hs_pre ha_pre hpre hreach₁ hdone hm₀_vis hbun4
    generalize (runMoves pre (setupTrace r)).1 = tr₁ at hrun_ms hno₁ hpost₁ hm₀_vis hnext
    let o := CompPrefixInvAlice.iniAliceOut tr₁ ikA
      (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    have hnext' : (Move.aliceStart a r.bob idS 6 hb shown).next tr₁ =
        CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob o := hnext
    unfold storedStates DY.Libsignal.Composed.Refinement.newIndices
      DY.ExecTrace.getLocalStateAt at hls
    simp only [List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at hls
    obtain ⟨j, _, ⟨ls'⟩, hat, rfl⟩ := hls
    rw [hrun_ms, CompPrefixInvEnc.at?_trSt_of_movesFrom_invisibleNoEffect hpost₁ j, hnext',
      CompPrefixInvAlice.at?_trSt_iniAliceStartTr_of_noTRState hno₁ a r.bob o j] at hat
    split_ifs at hat with hj
    injection hat with hls_eq
    have hls_eq' : ls' = ⟨a, CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o⟩ :=
      congrArg (fun e : Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry => e.st) hls_eq.symm
    subst hls_eq'; rw [hnext'] at hm₀_vis
    have hid' : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1 := by
      rcases hid with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    exact ⟨tr₁, a, ikA, hb, hid', hm₀_vis, rfl⟩

theorem memoInjGt_iniAliceStartState_of_aliceVis_hooks
    {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {g : Ghost} {k : Nat} {tr₁ : ExecTrace} {a : Participant}
    {ikA : DY.Bytes} {hb : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes}
    {rs : List MachineEvent}
    (hlaws : ExternCryptoLawsHold interp) (hhooks : HooksMatchInterpretation interp W)
    (hcompat : Compat interp r S g) (hwf : RecordsWF r) (hk : k < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry interp r S g) (.recv bun :: rs)
      (aliceVis tr₁
        (CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob
          (CompPrefixInvAlice.iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4)
            (setupPublic r 6) none)) hb))
    (hrs_ek : ∀ e ∈ rs.take 1, k < (Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, k < (Census443Defs.eventBytes e).length) :
    MemoInjGt interp S g k
      (Comparse.serialize
        (⟨a, CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
          (CompPrefixInvAlice.iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4)
            (setupPublic r 6) none)⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hNe : r.alice ≠ r.bob := hwf.1
  let o := CompPrefixInvAlice.iniAliceOut tr₁ ikA
    (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  obtain ⟨hek_draw, hent_draw, hdhs_draw⟩ :=
    memoInjGt_draws_of_aliceVis hk hm₀_vis
      (fun b hb => hrs_ek (.rng b) hb) (fun b hb => hrs_dhs (.rng b) hb)
  have hsec := memoInjGt_setupSecret hcompat hwf hk
  have hikA_gt : MemoInjGt interp S g k ikA := by rcases hid with rfl | rfl; exacts [hsec 0, hsec 1]
  have hikA_pk : MemoInjGt interp S g k o.ikA := memoInjGt_dhPk_of_laws hlaws hk hikA_gt
  have hikB_pk : MemoInjGt interp S g k o.ikB := by
    change MemoInjGt interp S g k (setupPublic r 2)
    rw [setupPublic_2 hNe, ← setupSecret_1 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 1)
  have hspk_pk : MemoInjGt interp S g k o.spk := by
    change MemoInjGt interp S g k (setupPublic r 4)
    rw [setupPublic_4 hNe, ← setupSecret_2 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 2)
  have hspk_key : MemoInjGt interp S g k (DY.X25519.x25519Key o.spk) := by
    change MemoInjGt interp S g k (DY.X25519.normalizeX25519Key (setupPublic r 4))
    rw [setupPublic_4 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← setupSecret_2 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 2)
  have hikB_key : MemoInjGt interp S g k (DY.X25519.x25519Key (setupPublic r 2)) := by
    change MemoInjGt interp S g k (DY.X25519.normalizeX25519Key (setupPublic r 2))
    rw [setupPublic_2 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← setupSecret_1 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 1)
  have hpq_pk : MemoInjGt interp S g k (setupPublic r 6) := by
    rw [setupPublic_6 hNe, ← setupSecret_4 hNe]
    exact memoInjGt_kemPk (hsec 4)
  have hpq_len : (gamma interp S g (setupPublic r 6)).length = 1568 := by
    rw [setupPublic_6_eq_pqpkPubTerm r, hcompat.2.1 r.pqpkPubTerm (by simp)]
    exact hwf.2.2.2.2.1
  have hkdf := memoInjGt_pqxdhKdf_none hk (memoInjGt_dh_of_laws hlaws hk hspk_key hikA_gt)
    (memoInjGt_dh_of_laws hlaws hk hikB_key hek_draw)
    (memoInjGt_dh_of_laws hlaws hk hspk_key hek_draw)
    (memoInjGt_kemEncap_snd_of_hooks hhooks hk hpq_len hpq_pk hent_draw)
  exact memoInjGt_iniAliceStartState_of_laws tr₁ a r.bob o hlaws hk
    hikA_pk hikB_pk hspk_pk hspk_key hkdf.1 hkdf.2.1 hkdf.2.2 hdhs_draw

theorem memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks
    {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {who : List Participant} {g : Ghost} {k : Nat} {ms : List Move}
    {bun : HwBytes} {rs : List MachineEvent}
    (hlaws : ExternCryptoLawsHold interp) (hhooks : HooksMatchInterpretation interp W)
    (hwf : RecordsWF r) (hmp : MatchedPrefix interp r S who g ms (.recv bun :: rs))
    (hinv : IniPrefixStateSecretsInvAt interp r S g ms bun rs) (hk : k < 32)
    (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hrs_ek : ∀ e ∈ rs.take 1, k < (Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, k < (Census443Defs.eventBytes e).length) :
    ∀ u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), MemoInjGt interp S g k u := by
  have hcompat : Compat interp r S g := hmp.1
  refine memoInjGt_prefixTerms ?_ ?_ (memoInjGt_storedSecrets_of_inv hcompat hwf hk hinv.1) ?_
  · intro v hv hv_kind
    obtain ⟨e, he, hem⟩ := forall2_exists_left hmp.2.2.2.2.2 hv
    have he_kind : eventKind e = .send := hem.1.trans hv_kind
    rcases List.mem_cons.mp he with rfl | hrs_mem <;>
      [cases he_kind; (rw [hrs_kind e hrs_mem] at he_kind; cases he_kind)]
  · intro ls hls
    obtain ⟨tr₁, a, ikA, hb, hid, hm₀_vis, rfl⟩ := hinv.2 ls hls
    exact memoInjGt_iniAliceStartState_of_aliceVis_hooks hlaws hhooks hcompat hwf hk hid hm₀_vis
      hrs_ek hrs_dhs
  · intro v hv hv_kind
    obtain ⟨e, he, hem⟩ := forall2_exists_left hmp.2.2.2.2.2 hv
    have he_kind : eventKind e = .pt := hem.1.trans hv_kind
    rcases List.mem_cons.mp he with rfl | hrs_mem <;>
      [cases he_kind; (rw [hrs_kind e hrs_mem] at he_kind; cases he_kind)]

end PrefixInv

/-! ## 4. Unified Post-Call-0 Plaintext Collision Refutation for `< 32`-Byte Plaintexts -/

private theorem call0RngEvents_take_1_gt {k : Nat} (hk : k < 32) :
    ∀ e ∈ call0RngEvents.take 1, k < (Census443Defs.eventBytes e).length := by
  intro e he
  rw [call0RngEvents_take_1_eq, List.mem_singleton] at he
  subst he
  show k < rngEkBytes.length
  rw [rngEkBytes_length]
  exact hk

private theorem call0RngEvents_drop_33_gt {k : Nat} (hk : k < 32) :
    ∀ e ∈ call0RngEvents.drop 33, k < (Census443Defs.eventBytes e).length := by
  intro e he
  rw [call0RngEvents_drop_33_eq, List.mem_singleton] at he
  subst he
  show k < rngDhsBytes.length
  rw [rngDhsBytes_length]
  exact hk

theorem ptDead_call0_of_hooks {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {who₀ : List Participant} {ok₀ : Nat → Bool}
    {g : Ghost} {ms : List Move} {pt : HwBytes}
    (hlaws : ExternCryptoLawsHold interp) (hhooks : HooksMatchInterpretation interp W)
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hlen : pt.length < 32)
    (hexp : ExplainsMoves interp r S who₀ ok₀ g ms (.recv bundleBytes :: call0RngEvents))
    (hem : EventMatchesEntry interp r S g (.pt pt) (ptEntryOfNextEncrypt r ms)) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (runTraceMoves r ms) (runVis r ms)
        (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms := by
  refine not_pt_collision_of_ne_bytes hem fun t ht x hx hinj hval_eq => ?_
  have hinv := iniPrefixStateSecretsInvAt_of_matchedPrefix_ini hwf hnb hexp.1
    call0RngEvents_length call0RngEvents_kind bundleBytes_getElem4_ne_one
  have hgt : pt.length < x.2.2.length := memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks
    hlaws hhooks hwf hexp.1 hinv hlen call0RngEvents_kind
    (call0RngEvents_take_1_gt hlen) (call0RngEvents_drop_33_gt hlen) t ht x hx hinj
  rw [hval_eq] at hgt
  exact Nat.lt_irrefl pt.length hgt

private theorem list_eq_two_splits {α : Type} {a b x : α} {xs ys : List α}
    (h : [a, b] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b]) ∨
    (xs = [a] ∧ x = b ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, xs⟩⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl, rfl⟩
  · simp at h

private theorem schedFits_cliBridge_evInit :
    SchedFits (callsOf [.run Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit])
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok := by
  have hcalls :
      callsOf [.run Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit] =
        [("alice", true)] := rfl
  rw [hcalls]
  refine ⟨by decide, fun k p b hget => ?_⟩
  rcases k with _ | k <;> simp at hget
  obtain ⟨rfl, rfl⟩ := hget
  rfl

/-- Refutes `CollisionAfterExplainedPrefix` for any `[.run ev0, .run ev1]` whose Call 0 equals
`CliBridge.evInit` and whose Call 1 is a `.send` of any `< 32`-byte plaintext (`k = 14` for
`"attack-at-dawn"`, `k = 9` for `"hello bob"`), under any `(interp, W)` satisfying
`ExternCryptoLawsHold interp` and `HooksMatchInterpretation interp W` (in particular
`RealPrimsMatch interp`). -/
theorem not_collisionAfterExplainedPrefix_init_send_lt32
    {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {ev0 ev1 : RunEvent} {peer : Address}
    (hlaws : ExternCryptoLawsHold interp) (hhooks : HooksMatchInterpretation interp W)
    (hwf : ProtocolSetupWF r)
    (h0 : ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit)
    (hcmd1 : ev1.cmd = .send peer)
    (hlen1 : ev1.input.length < 32) :
    ¬ CollisionAfterExplainedPrefix interp r S [.run ev0, .run ev1] := by
  subst h0
  let evInit0 := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit
  have hbf : BreakFree [.run evInit0, .run ev1] :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  refine not_collisionAfterExplainedPrefix_of_splits hbf ?_
  intro evs₁ ev evs₂ g ss vis hevs hex
  rcases list_eq_two_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
  · injection hev with hev'; subst hev'
    exact not_nextEventCollidesClassical_init rfl
  · injection hev with hev'; subst hev'
    have hnrc₁ : ¬ ReadCollisionCliClassical interp r S g ss [.run evInit0] := by
      refine not_readCollisionCliClassical_of_no_recv ?_
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_singleton] at hev'
      injection hev' with hev''; subst hev''; cases hcmd'
    refine not_nextEventCollidesClassical_send hwf schedFits_cliBridge_evInit hex hnrc₁ hcmd1 ?_
    intro τ ms hex_cli _ hnb hbme hmcol
    obtain ⟨hτ, hex_hw⟩ := CliCoinSplit.init_exit0_cut_eq (by decide) cliCoins0_length hex_cli
    subst hτ
    dsimp only [evInit0,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit] at hex_hw
    rw [init_draws_cliCoins0_eq_hb, trace_take_35_eq] at hex_hw
    have hem : EventMatchesEntry interp r S g (.pt ev.input) (ptEntryOfNextEncrypt r ms) :=
      ⟨rfl, by simpa [EventMatchesEntry, BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt,
        eventBytes] using hbme⟩
    have hmcol' : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (runTraceMoves r ms) (runVis r ms)
        (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms := by
      simpa [MemoCollisionOn, ptEntryAt, ptEntryOfNextEncrypt] using hmcol
    exact ptDead_call0_of_hooks hlaws hhooks hwf hnb hlen1 hex_hw hem hmcol'

/-- Specialization of `not_collisionAfterExplainedPrefix_init_send_lt32` to `RealPrimsMatch`. -/
theorem not_collisionAfterExplainedPrefix_init_send_lt32_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {ev0 ev1 : RunEvent} {peer : Address}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (h0 : ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit)
    (hcmd1 : ev1.cmd = .send peer)
    (hlen1 : ev1.input.length < 32) :
    ¬ CollisionAfterExplainedPrefix interp r S [.run ev0, .run ev1] :=
  not_collisionAfterExplainedPrefix_init_send_lt32 hc.1 hReal hwf h0 hcmd1 hlen1

end Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
