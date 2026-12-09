/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixInv78a
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixInv38
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.NoFull
public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix40Enum
public import Symbolic.Proofs.Swarm.CREF.ModelBridge

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78b
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 Symbolic.BugInjection.Proofs.Common443 Symbolic.BugInjection.Proofs.Common443.CompI0Laws Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown hiding bytes_rec_gAll
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc Symbolic.BugInjection.Proofs.Common443.CompPrefixInvFresh Symbolic.BugInjection.Proofs.Common443.CompRX0Decomp Symbolic.BugInjection.Proofs.Common443.CompRX0Join Symbolic.BugInjection.Proofs.Common443.CompRX0NBSC38 Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40Enum Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixReach Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixSteps Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
attribute [local irreducible] Symbolic.BugInjection.hexBytes
def rng41Chars : List Char := chars_of_hex (rngAt 41)
theorem rngAt41_eq_hex : rngAt 41 = hexBytes (str_of_hex (rngAt 41)) := rfl
theorem rng41Str_eq : (str_of_hex (rngAt 41)) = String.ofList rng41Chars := rfl
theorem rngAt41_length : (rngAt 41).length = 32 := by
  have h : rngAt 41 = hexBytes.go SpecTop.hexDigit rng41Chars := by rw [rngAt41_eq_hex, rng41Str_eq, SpecTop.hexBytes_ofList]
  rw [h]; rfl
theorem seg40_eq_explicit : ∃ b_pt, seg 40 3 = [.recv (wireAt 40), .rng (rngAt 41), .accept b_pt] := ⟨_, rfl⟩
theorem seg43_eq_explicit : seg 43 35 = .recv (recvAt 43) :: PtDead78.call4Rng := rfl
theorem call4Rng_map_kind : PtDead78.call4Rng.map eventKind = List.replicate 34 .rng := by
  have h := seg43_kinds; rw [seg43_eq_explicit, List.map_cons, List.cons.injEq] at h; exact h.2
theorem call4Rng_length : PtDead78.call4Rng.length = 34 := by simpa using congrArg List.length call4Rng_map_kind
theorem call4Rng_kind : ∀ e ∈ PtDead78.call4Rng, eventKind e = .rng := fun _ he => List.eq_of_mem_replicate (call4Rng_map_kind ▸ List.mem_map_of_mem he)
def bundle43Chars : List Char := chars_of_hex (recvAt 43)
theorem recvAt43_eq_hex : recvAt 43 = hexBytes (str_of_hex (recvAt 43)) := rfl
theorem bundle43Str_eq : (str_of_hex (recvAt 43)) = String.ofList bundle43Chars := rfl
theorem bundle43_byte4_ne_one : (recvAt 43)[4]? ≠ some 1#8 := by
  have h : recvAt 43 = hexBytes.go SpecTop.hexDigit bundle43Chars := by rw [recvAt43_eq_hex, bundle43Str_eq, SpecTop.hexBytes_ofList]
  rw [h]; decide
theorem mem_storedStates_of_at?_trSt {r : Records} {ms : List Move} {j : Nat} {me : Participant} {st : DY.Libsignal.TripleRatchet.TRState} (hat : ((runTraceMoves r ms).at? j : Option TRStEntry) = some (TRStE me st)) : (⟨me, st⟩ : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState) ∈ storedStates r (runTraceMoves r ms) := by
  have hlt : j < (runTraceMoves r ms).length := XplSteps.xlt_of_at?_some hat
  have hge : (setupTrace r).length ≤ j := by
    by_contra hlt0
    have hle : setupTrace r ≤ runTraceMoves r ms := by rw [xpl_runTrace_eq]; exact Symbolic.Swarm.CREF.runMoves_le ms (setupTrace r)
    have hat0 : ((setupTrace r).at? j : Option TRStEntry) = some (TRStE me st) := by
      rw [← XplSteps.xat?_le_eq hle (Nat.lt_of_not_ge hlt0), hat]
    rw [noTRState_setupTrace r j] at hat0; cases hat0
  exact mem_storedStates_iff.mpr ⟨j, hge, hlt, hat⟩
theorem storedStates_step_encrypt {r : Records} {ms₀ pre₂ mid₃ : List Move} {m₂ : Move} {me₂ : Participant} {sIdx₂ cl₂ pq₂ : Nat} {st₂ : DY.Libsignal.TripleRatchet.TRState} (hpre₂ : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre₂) (henc₂ : m₂.next (runTraceMoves r (ms₀ ++ pre₂)) = encNextTr (runTraceMoves r (ms₀ ++ pre₂)) me₂ sIdx₂ st₂ cl₂ pq₂) (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next (runTraceMoves r (ms₀ ++ pre₂))) mid₃) {ls : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState} (hls : ls ∈ storedStates r (runTraceMoves r (ms₀ ++ pre₂ ++ m₂ :: mid₃))) : ls ∈ storedStates r (runTraceMoves r ms₀) ∨ ls = ⟨me₂, encSt (runTraceMoves r (ms₀ ++ pre₂)) st₂ cl₂⟩ := by
  have htr : runTraceMoves r (ms₀ ++ pre₂ ++ m₂ :: mid₃) = (runMoves mid₃ (m₂.next (runTraceMoves r (ms₀ ++ pre₂)))).1 := by rw [CompPrefixInvStruct.runTrace_append]; rfl
  rw [htr] at hls; obtain ⟨j, _, _, hat⟩ := mem_storedStates_iff.mp hls
  rw [at?_trSt_of_movesFrom_invisibleNoEffect hmid₃ j, henc₂, at?_trSt_encNextTr] at hat
  split_ifs at hat with hj
  · cases hat; exact Or.inr rfl
  · rw [CompPrefixInvStruct.runTrace_append, at?_trSt_of_movesFrom_invisibleNoEffect hpre₂ j] at hat
    cases hat_eq : ((runTraceMoves r ms₀).at? j : Option TRStEntry) with
    | none => rw [hat_eq] at hat; cases hat
    | some e => rw [hat_eq] at hat; injection hat with he; subst e; rcases ls with ⟨p, st⟩; exact Or.inl (mem_storedStates_of_at?_trSt hat_eq)
theorem runVis_append_invisible_one_invisible {r : Records} {ms₀ pre post : List Move} {m : Move} (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) (hpost : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post) : runVis r (ms₀ ++ pre ++ m :: post) = runVis r ms₀ ++ m.vis (runTraceMoves r (ms₀ ++ pre)) := by
  have h1 := runMoves_snd_of_movesFrom_invisibleNoEffect hpre; have h2 := runMoves_snd_of_movesFrom_invisibleNoEffect hpost
  have hassoc : ms₀ ++ pre ++ m :: post = ms₀ ++ (pre ++ m :: post) := by simp only [List.append_assoc]
  rw [hassoc, Symbolic.Swarm.CREF.runVis_append, runMoves_append_snd, runMoves_cons_snd, ← CompPrefixInvStruct.runTrace_append, h1, h2, List.nil_append, List.append_nil]
theorem aesSafe_pt78_pt38 : AesSafe (ptAt 78) (ptAt 38) := by
  refine ⟨?_, fun k iv => ?_⟩ <;> rw [PtDead78.ptAt38_eq_compAesPt2]
  · exact PtDead78.compAesPt2_ne_pt78
  · exact PtDead78.compAesPerm_compAesPt2_ne_pt78 k iv
def cliCoins2Fast : HwBytes :=
  hexBytes.go SpecTop.hexDigit
    ['6','7','6','9','f','5','a','2','6','b','9','7','2','f','f','c','b','5','e','c','b','c','d','b','5','c','b','2','5','7','7','3',
     'b','c','2','f','2','b','a','d','9','3','f','9','0','a','c','9','5','a','0','8','3','7','b','8','3','1','d','b','c','2','2','b',
     'f','d','0','8','6','e','b','7','3','1','e','0','6','5','6','9','7','7','e','4','8','1','5','9','f','2','7','3','3','5','9','c',
     'b','6','5','2','1','8','7','0','f','8','2','7','0','d','3','1','c','7','e','8','f','c','0','a','d','6','c','7','2','a','2','7']

theorem rep64_inits_not_mem_badAes38_78 : ∀ c ∈ cliCoins2Fast.inits, c ∉ badAes38_78 := by
  decide +kernel

theorem mem_rep64_inits_ne_and_perm_ne {b c : HwBytes} (hb : b = ptAt 38 ∨ b = ptAt 78)
    (hc : c ∈ cliCoins2Fast.inits) :
    c ≠ b ∧ ∀ k iv : HwBytes, compAesPerm k iv c ≠ b := by
  have hnot := rep64_inits_not_mem_badAes38_78 c hc
  refine ⟨fun heq => hnot (heq ▸ mem_badAes38_78 hb), fun k iv heq => ?_⟩
  have h16 := compAesPerm_length_ge_16 k iv c
  have hb6 := (ptAt38_or_ptAt78_len hb).1
  rw [heq] at h16; omega

theorem bobStart_vis_eq (tr : ExecTrace) (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (shown : Nat) : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr = (bobVis tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr) mh (bobOpkPk b kh tr)).take shown := by
  have hex := exposures_nil_of_not_leakKind (tr := tr) (m := Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown) rfl (fun h => nomatch h)
  rw [xpl_vis_eq, hex, List.append_nil]; rfl
end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78b
