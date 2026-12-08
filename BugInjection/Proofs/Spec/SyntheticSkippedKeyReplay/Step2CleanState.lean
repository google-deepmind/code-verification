/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2DagWalk

/-!
# Clean Symbolic States and `SafeMemo2` State Invariants
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

section Step2CleanStateAndSafe

open DY.Libsignal.TripleRatchet
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.COMPOSED
open Symbolic.BugInjection (CompKyberCorrectOn fillFresh)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (compRecordsI0 compRecordsI0_randomsAt)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs registerIdentityTr genSignedPrekeyTr genPQPrekeyTr)

structure FitsPins (r : ProtocolSetup) : Prop where
  hwf : ProtocolSetupWF r
  ha : r.alice = "alice"
  hb : r.bob = "bob"
  hopk : r.withOpk = false
  hregA : r.regIdA = setup.regIdA
  hregB : r.regIdB = setup.regIdB
  hspkId : r.spkId = setup.spkId
  hkpkId : r.kpkId = setup.kpkId
  hsec0 : secretBytes r 0 = setup.aliceId
  hsec1 : secretBytes r 1 = setup.bobId
  hsec2 : secretBytes r 2 = setup.spk
  hsec3 : secretBytes r 3 = fillFresh 11 64
  hsec4 : secretBytes r 4 = fillFresh 16 64
  hsec5 : secretBytes r 5 = fillFresh 17 64
  hspkSig : r.opaqueBytes (setupPublic r 5) = setup.spkSig
  hpqpkPub : r.opaqueBytes (setupPublic r 6) = setup.kyberPk
  hpqpkSig : r.opaqueBytes (setupPublic r 7) = setup.kyberPkSig
  hkyberSec : r.kyberSecB = setup.kyberSec
  hkyberOk : CompKyberCorrectOn compI0 r setup.kyberCts

-- Clean Ghost overriding timestamps >= 22 with exact DAG witness draws and fixing addr = cleanAddrBs
def gClean (g : Ghost) : Ghost where
  σ t n :=
    if t < 22 then g.σ t n
    else if t = 22 ∧ n = 32 then dagBytes 67
    else if t = 23 ∧ n = 32 then dagBytes 69
    else if t = 24 ∧ n = 32 then dagBytes 72
    else if t = 31 ∧ n = 32 then ev1.input
    else if t = 32 then ev1.coins.take n
    else if t = 38 ∧ n = 32 then ev2.input
    else if t = 39 then ev2.coins.take n
    else if t = 45 ∧ n = 32 then dagBytes 127
    else List.replicate n 0
  addr _ := cleanAddrBs

theorem gClean_σ_lt22 (g : Ghost) {t n : Nat} (ht : t < 22) :
    (gClean g).σ t n = g.σ t n := by
  unfold gClean; simp [ht]

theorem setupRandomsAt_r0_eq :
    setupRandomsAt r0 = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] :=
  compRecordsI0_randomsAt setup

noncomputable abbrev setupTr1 : ExecTrace :=
  registerIdentityTr Trace.nil "alice"
noncomputable abbrev setupTr2 : ExecTrace :=
  registerIdentityTr setupTr1 "bob"
noncomputable abbrev setupTr3 : ExecTrace :=
  genSignedPrekeyTr setupTr2 "bob" (randTerm 5 32)
noncomputable abbrev setupTr0 : ExecTrace :=
  genPQPrekeyTr setupTr3 "bob" (randTerm 5 32)

theorem at?_append_of_some_loc {E E' : Type} [DY.ExecTraceTypes.Has E] [DY.ExecTraceTypes.Has E']
    {tr : ExecTrace} {e : E'} {i : Nat} {res : E} (h : tr.at? i = some res) :
    (tr.append e).at? i = some res := by
  have hle := DY.Trace.at?_le (EntryT := E) tr (tr.append e) i (DY.Trace.append_le tr e)
  rw [h] at hle; exact hle

theorem setupTrace_r0_eq : setupTrace r0 = setupTr0 := by
  have hunregA : (!DY.Libsignal.PQXDH.isRegisteredB Trace.nil "alice") = true := by
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
    simp [DY.Trace.length_eq_1]
  have hunregB : (!DY.Libsignal.PQXDH.isRegisteredB setupTr1 "bob") = true := by
    have h0 : setupTr1.length = 5 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    have hat0 : (setupTr1.at? 0 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat1 : (setupTr1.at? 1 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
        some (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP
          (.IdentityRegistered "alice" (DY.DiffieHellman.dhPk (randTerm 0 32))
            (DY.Signature.vk (randTerm 0 32)) true)) := by
      simp [setupTr1, registerIdentityTr, Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd,
        randTerm, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat2 : (setupTr1.at? 2 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat3 : (setupTr1.at? 3 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    have hat4 : (setupTr1.at? 4 : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
      simp [setupTr1, registerIdentityTr, DY.Trace.at?, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2,
        DY.Trace.at_eq_2]; rfl
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, h0]
    simp [List.range_succ, hat0, hat1, hat2, hat3, hat4]
  have hidB2 : setupTr2.at? 9 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "bob" { kind := .identity, sk := randTerm 5 32 }) := by
    have hlen1 : setupTr1.length = 5 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    unfold setupTr2 registerIdentityTr
    dsimp only; rw [hlen1]
    exact at?_append_eq_of_eq _ _ (by simp [hlen1])
  have hidB3 : setupTr3.at? 9 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "bob" { kind := .identity, sk := randTerm 5 32 }) := by
    unfold setupTr3 genSignedPrekeyTr
    exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc hidB2)))))
  have hruns : Runs (DY.Libsignal.Composed.Refinement.setupAct r0.alice r0.bob r0.withOpk) Trace.nil () setupTr0 := by
    unfold DY.Libsignal.Composed.Refinement.setupAct
    dsimp only [r0, compRecordsI0, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.registerIdentity hunregA) ?_
    have hrB := Runs.registerIdentity (p := "bob") hunregB
    have hlen1 : setupTr1.length + 4 = 9 := by
      simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
        DY.Trace.length_eq_1, DY.Trace.length_eq_2]
    rw [hlen1] at hrB
    refine Runs.bind hrB ?_
    refine Runs.bind (Runs.genSignedPrekey hidB2) ?_
    refine Runs.bind (Runs.genPQPrekey hidB3) ?_
    exact Symbolic.Proofs.Tests.Shared.Composed.Runs.Runs.pure () _
  exact hruns.2

theorem setupTrace_r0_len : (setupTrace r0).length = 22 := by
  rw [setupTrace_r0_eq]
  simp [setupTr0, setupTr3, setupTr2, setupTr1,
    genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr,
    DY.Trace.append_eq_1, DY.Trace.length_eq_1,
    DY.Trace.length_eq_2]

theorem setupSent_r0_eq :
    setupSent r0 =
      [DY.DiffieHellman.dhPk (randTerm 0 32),
       DY.Signature.vk (randTerm 0 32),
       DY.DiffieHellman.dhPk (randTerm 5 32),
       DY.Signature.vk (randTerm 5 32),
       DY.DiffieHellman.dhPk (randTerm 10 32),
       DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
         (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
       DY.PQKem.kemPk (randTerm 16 64),
       DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
         (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))] := by
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (newIndices Trace.nil (tr.append e)).filterMap (fun i => (tr.append e).getMessageSentAt i) =
        (newIndices Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) ++
          match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
              Option DY.Network.ExecEntryT) with
          | none => []
          | some entry => [entry.msg] := by
    intro E _ tr e
    have hcongr : ∀ (l : List Nat) (f g : Nat → Option DY.Bytes),
        (∀ i ∈ l, f i = g i) → l.filterMap f = l.filterMap g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, hfg x (.head _), ih (fun i hi => hfg i (.tail _ hi))]
    have hni : newIndices Trace.nil (tr.append e) = newIndices Trace.nil tr ++ [tr.length] := by
      unfold newIndices
      simp only [DY.Trace.length_eq_1, Nat.sub_zero,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        List.range'_concat, Nat.zero_add, Nat.one_mul]
    rw [hni, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    congr 1
    · refine hcongr _ _ _ fun i hi => ?_
      unfold newIndices at hi
      simp only [DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1,
        Nat.zero_add] at hi
      have hi2 : i < (tr.append e).length := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        omega
      simp only [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?, hi.2, hi2,
        ↓reduceDIte, DY.Trace.at_le tr (tr.append e) i hi.2 (DY.Trace.append_le tr e)]
    · simp only [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        Nat.lt_succ_self, ↓reduceDIte, DY.Trace.at_eq_2]
      cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option DY.Network.ExecEntryT) <;> rfl
  have hnil : (newIndices Trace.nil (Trace.nil : ExecTrace)).filterMap
      (fun i => (Trace.nil : ExecTrace).getMessageSentAt i) = [] := by
    simp [newIndices, DY.Trace.length_eq_1]
  have hnet : ∀ (tr : ExecTrace) (m : DY.Bytes),
      (newIndices Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m)).getMessageSentAt i) =
      (newIndices Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) ++ [m] :=
    fun tr m => hstep tr (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE m)
  have hrnd : ∀ (tr : ExecTrace) (n : Nat),
      (newIndices Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE n)).getMessageSentAt i) =
      (newIndices Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr n; rw [hstep]; exact List.append_nil _
  have hev : ∀ (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent),
      (newIndices Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP ev)).getMessageSentAt i) =
      (newIndices Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr ev; rw [hstep]; exact List.append_nil _
  have hst : ∀ (tr : ExecTrace) (me : DY.Participant) (s : DY.Libsignal.PQXDH.PQXDHState),
      (newIndices Trace.nil (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s))).filterMap
        (fun i => (tr.append (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP me s)).getMessageSentAt i) =
      (newIndices Trace.nil tr).filterMap (fun i => tr.getMessageSentAt i) := by
    intro tr me s; rw [hstep]; exact List.append_nil _
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.append_eq_1,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 registerIdentityTr
    simp [hl1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 genSignedPrekeyTr
    simp [hl2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [setupSent, setupTrace_r0_eq]
  unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
  unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
  unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
  unfold setupTr1 registerIdentityTr; dsimp only
  simp only [DY.Trace.length_eq_1, hnet, hrnd, hev, hst, hnil,
    List.nil_append, List.cons_append]
  rfl

theorem setupPublic_r0_5 :
    setupPublic r0 5 =
      DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupPublic_r0_6 :
    setupPublic r0 6 = DY.PQKem.kemPk (randTerm 16 64) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupPublic_r0_7 :
    setupPublic r0 7 =
      DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
  rw [setupPublic, setupSent_r0_eq]; rfl

theorem setupRandomsAt_eq_of_fits {r : ProtocolSetup} (hp : FitsPins r) :
    setupRandomsAt r = setupRandomsAt r0 := by
  unfold setupRandomsAt
  rw [setupTrace_eq_of_parties hp.ha hp.hb hp.hopk]

theorem setupPublic_eq_of_fits {r : ProtocolSetup} (hp : FitsPins r) (k : Nat) :
    setupPublic r k = setupPublic r0 k := by
  unfold setupPublic setupSent
  rw [setupTrace_eq_of_parties hp.ha hp.hb hp.hopk]

abbrev ikASkClean : DY.Bytes := randTerm 0 32
abbrev ikAPkClean : DY.Bytes := DY.DiffieHellman.dhPk ikASkClean
abbrev ikBSkClean : DY.Bytes := randTerm 5 32
abbrev ikBPkClean : DY.Bytes := DY.DiffieHellman.dhPk ikBSkClean
abbrev spkBSkClean : DY.Bytes := randTerm 10 32
abbrev spkBPkClean : DY.Bytes := DY.DiffieHellman.dhPk spkBSkClean
abbrev pqskBClean : DY.Bytes := randTerm 16 64
abbrev pqpkBClean : DY.Bytes := DY.PQKem.kemPk pqskBClean

noncomputable def oClean : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  CompTrace.aliceOut (setupTrace r0) ikASkClean ikBPkClean spkBPkClean pqpkBClean none

noncomputable def stA0Clean : TRState :=
  localAliceStartState (setupTrace r0) "bob" oClean

abbrev coins1Clean (cl1 : Nat) : DY.Bytes := randTerm 32 cl1
noncomputable def spqrA1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).1
noncomputable def salt1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).2.1
noncomputable def pqm1Clean (cl1 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Clean.spqr (coins1Clean cl1)).2.2
noncomputable def stA1Clean (cl1 : Nat) : TRState :=
  localEncState stA0Clean (coins1Clean cl1)
noncomputable def m1Clean (cl1 : Nat) : DY.Bytes :=
  localEncMsg stA0Clean (coins1Clean cl1) (salt1Clean cl1) (randTerm 31 32)

abbrev coins2Clean (cl2 : Nat) : DY.Bytes := randTerm 39 cl2
noncomputable def spqrA2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).1
noncomputable def salt2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).2.1
noncomputable def pqm2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend (spqrA1Clean cl1) (coins2Clean cl2)).2.2
noncomputable def stA2Clean (cl1 cl2 : Nat) : TRState :=
  localEncState (stA1Clean cl1) (coins2Clean cl2)
noncomputable def m2Clean (cl1 cl2 : Nat) : DY.Bytes :=
  localEncMsg (stA1Clean cl1) (coins2Clean cl2) (salt2Clean cl1 cl2) (randTerm 38 32)

-- Part 2C2: Alice oClean / stA0Clean / stA1Clean / stA2Clean DagTermAt & CleanDagHyp from SPQR pins

theorem agree_dhPk (pkSk sk : DY.Bytes) :
    DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk pkSk) sk =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk pkSk) sk := by
  unfold DY.Libsignal.PQXDH.agree DY.X25519.normalizeX25519Key
  dsimp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

theorem secretBytes_at_of_fits {r : ProtocolSetup} (hp : FitsPins r) :
    r.fresh 0 32 = setup.aliceId ∧
    r.fresh 5 32 = setup.bobId ∧
    r.fresh 10 32 = setup.spk ∧
    r.fresh 11 64 = fillFresh 11 64 ∧
    r.fresh 16 64 = fillFresh 16 64 ∧
    r.fresh 17 64 = fillFresh 17 64 := by
  have h0 := hp.hsec0; have h1 := hp.hsec1; have h2 := hp.hsec2
  have h3 := hp.hsec3; have h4 := hp.hsec4; have h5 := hp.hsec5
  unfold secretBytes at h0 h1 h2 h3 h4 h5
  rw [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end Step2CleanStateAndSafe

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
