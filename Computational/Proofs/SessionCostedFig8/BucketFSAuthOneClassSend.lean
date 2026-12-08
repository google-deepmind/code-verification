/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RestrictedReds -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BucketFSAuthCompat

/-!
# Per-Session Single Epoch-AD Class Bound for `redFSAuthMultiBucketProg`

Proves `redFSAuthMultiBucketProg_oneADClass_gen`: for every external session slot `j`, every
FS-AEAD query issued to session `j` by `redFSAuthMultiBucketProg.eval` carries header epoch
`k₀ = healEpoch tL + j / (q + 1)` (`queryADOutsideClass (fun h => h.1) k₀ = false`).-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthOneClassSend

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.CryptoGames.SM.Construction (Header PartyState healEpoch)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (redFSAuthMultiBucketProg)

/-- Single epoch-AD class bound (`k₀ = healEpoch tL + j / (q + 1)`) for `redFSAuthMultiBucketProg`. -/
theorem redFSAuthMultiBucketProg_oneADClass_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (q B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (j : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : MakesAtMostQueries A q) :
    ((redFSAuthMultiBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
        (q + 1) B Δcka qep maxSkip gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with
        | .inl _ => false
        | .inr ⟨s, o⟩ =>
          decide (s = j) &&
            _root_.CryptoGames.FSAEAD.queryADOutsideClass (SS := SS) (RS := RS)
              (fun h : Header T => h.1) (healEpoch tL + j / (q + 1)) (.inr o)) = true) 0 := by
  refine BucketFSAuthCompat.redFSAuthMultiBucketProg_queryBoundP_zero_gen
    (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
    (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    q B Δcka qep maxSkip gMain la tL par _
    (fun _ => by simp)
    (fun _ _ _ _ => by simp [_root_.CryptoGames.FSAEAD.queryADOutsideClass])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [_root_.CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [_root_.CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [_root_.CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [_root_.CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    A hA

end
end Computational.Proofs.SessionCostedFig8.BucketFSAuthOneClassSend
