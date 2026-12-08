/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Grow.Defs
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvB.Defs
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesAPure
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.StatesPure

/-!
# SPQR V1 `spqrRecvB` OOO-Bound Preservation and Byte-Length Growth

Proves `spqr_recv_growth`: for any `st msg st' : Bytes` and `k? : Option Bytes` with
`SpqrOooBounded st`, `st.length < 2^32`, and `spqrRecvB F K mac st msg = some (st', k?)`,
`SpqrOooBounded st'` holds and `st'.length ≤ st.length + 2^17`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPure

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF.SpqrSemOf
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.GrowthRecv
open BranchHelpers

namespace BranchHelpers

theorem spqrOooBounded_nil : SpqrOooBounded [] := by
  intro st hdec
  have hdec0 : PqRatchetState.decode [] = .ok { versionNegotiation := none, chain := none, inner := none } := rfl
  rw [hdec0] at hdec
  injection hdec with hst
  subst hst
  exact ⟨(by intro c hc; cases hc), (by intro v hv; cases hv)⟩

end BranchHelpers
open BranchHelpers

theorem spqr_recv_nil_growth (st : Bytes) : SpqrOooBounded ([] : Bytes) ∧ ([] : Bytes).length ≤ st.length + 2^17 :=
  ⟨BranchHelpers.spqrOooBounded_nil, Nat.zero_le _⟩

namespace BranchHelpers

theorem topResult_ofError_ok {α : Type} (x : α) : SpqrApiResult.ofError (.ok x) = .ok x := rfl

theorem except_bind_ok {ε α β : Type} (x : α) (f : α → Except ε β) : Bind.bind (Except.ok x) f = f x := rfl

theorem except_pure_eq {ε α : Type} (x : α) : (pure x : Except ε α) = Except.ok x := rfl

theorem except_ite_error_eq_ok {ε α : Type} {c : Prop} [Decidable c]
    {e : ε} {b : Except ε α} {y : α} (h : (if c then Except.error e else b) = Except.ok y) :
    b = Except.ok y := by
  split at h
  · cases h
  · exact h

theorem except_ite_or {ε α : Type} {c : Prop} [Decidable c]
    {a b : Except ε α} {y : α} (h : (if c then a else b) = Except.ok y) :
    a = Except.ok y ∨ b = Except.ok y := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem except_ite_bind_error_eq_ok {ε α β : Type} {c : Prop} [Decidable c]
    {e : ε} {f : α → Except ε β} {b : Except ε β} {y : β}
    (h : (if c then Bind.bind (Except.error e) f else b) = Except.ok y) :
    b = Except.ok y := by
  split at h
  · cases h
  · exact h

end BranchHelpers
open BranchHelpers

local macro "step_recv_v1_cont"
    "[" F:ident K:ident mac:ident st:ident prePb:ident deps:ident hkdf:ident mp:ident
        hb:ident hdec:ident hdeps:ident hhkdf:ident hrecv:ident "]"
    statePb:term "," hpre:term : tactic => `(tactic| (
    cases hinner : ($statePb).inner with
    | none =>
      rw [hinner] at $hrecv:ident
      change (Except.ok _ = Except.ok _) at $hrecv:ident
      injection $hrecv:ident with hrec
      injection hrec with hst _
      subst hst
      exact spqr_recv_nil_growth $st
    | some pb =>
      rw [hinner] at $hrecv:ident
      change (Bind.bind (($deps).msgDeserialize ($mp).epoch ($mp).remaining) _ = _) at $hrecv:ident
      cases hdes : ($deps).msgDeserialize ($mp).epoch ($mp).remaining with
      | error e => rw [hdes] at $hrecv:ident; cases $hrecv:ident
      | ok sckaMsg =>
        rw [hdes, except_bind_ok] at $hrecv:ident
        cases hfrom : ($deps).statesFromPb pb with
        | error e => rw [hfrom] at $hrecv:ident; cases $hrecv:ident
        | ok st0 =>
          rw [hfrom, except_bind_ok] at $hrecv:ident
          cases hstep : ($deps).statesRecv st0 sckaMsg with
          | error e => rw [hstep] at $hrecv:ident; cases $hrecv:ident
          | ok pair =>
            rcases pair with ⟨key, st1⟩
            rw [hstep, except_bind_ok] at $hrecv:ident
            apply except_ite_error_eq_ok at $hrecv:ident
            cases hcf : chainFrom $hkdf ($statePb).chain ($statePb).versionNegotiation with
            | error e => rw [hcf] at $hrecv:ident; cases $hrecv:ident
            | ok chain0 =>
              rw [hcf, topResult_ofError_ok, except_bind_ok] at $hrecv:ident
              cases hkey : key with
              | none =>
                rw [hkey] at $hrecv:ident
                change (Bind.bind (pure chain0) _ = _) at $hrecv:ident
                rw [except_pure_eq, except_bind_ok] at $hrecv:ident
                cases hrk : chain0.recvKey $hkdf (($mp).epoch - 1#64) ($mp).index with
                | error e => rw [hrk] at $hrecv:ident; cases $hrecv:ident
                | ok rkPair =>
                  rcases rkPair with ⟨chain2, msgKey⟩
                  rw [hrk] at $hrecv:ident
                  change (Except.ok _ = Except.ok _) at $hrecv:ident
                  injection $hrecv:ident with hrec
                  injection hrec with hst _
                  subst hst
                  rw [hkey] at hstep
                  subst $hdeps:ident $hhkdf:ident
                  have hlen_le := spqr_recv_v1_length_le $F $K $mac $st $prePb $statePb pb st0 st1
                    sckaMsg none chain0 chain0 chain2 (($mp).epoch - 1#64) ($mp).index msgKey
                    $hb $hdec ($hpre) hinner hfrom hstep hcf rfl hrk
                  exact ⟨spqr_recv_v1_oooBounded $F $K $mac $st $prePb $statePb st1 none
                          chain0 chain0 chain2 (($mp).epoch - 1#64) ($mp).index msgKey $hb $hdec ($hpre) hcf rfl hrk (by omega),
                         hlen_le⟩
              | some epochSecret =>
                rw [hkey] at $hrecv:ident
                change (Bind.bind (SpqrApiResult.ofChainPanic (chain0.addEpoch $hkdf epochSecret)) _ = _) at $hrecv:ident
                cases hadd : SpqrApiResult.ofChainPanic (chain0.addEpoch $hkdf epochSecret) with
                | error e => rw [hadd] at $hrecv:ident; cases $hrecv:ident
                | ok chain1 =>
                  rw [hadd, except_bind_ok] at $hrecv:ident
                  cases hrk : chain1.recvKey $hkdf (($mp).epoch - 1#64) ($mp).index with
                  | error e => rw [hrk] at $hrecv:ident; cases $hrecv:ident
                  | ok rkPair =>
                    rcases rkPair with ⟨chain2, msgKey⟩
                    rw [hrk] at $hrecv:ident
                    change (Except.ok _ = Except.ok _) at $hrecv:ident
                    injection $hrecv:ident with hrec
                    injection hrec with hst _
                    subst hst
                    rw [hkey] at hstep
                    subst $hdeps:ident $hhkdf:ident
                    have hlen_le := spqr_recv_v1_length_le $F $K $mac $st $prePb $statePb pb st0 st1
                      sckaMsg (some epochSecret) chain0 chain1 chain2 (($mp).epoch - 1#64) ($mp).index msgKey
                      $hb $hdec ($hpre) hinner hfrom hstep hcf hadd hrk
                    exact ⟨spqr_recv_v1_oooBounded $F $K $mac $st $prePb $statePb st1 (some epochSecret)
                            chain0 chain1 chain2 (($mp).epoch - 1#64) ($mp).index msgKey $hb $hdec ($hpre) hcf hadd hrk (by omega),
                           hlen_le⟩))

/-- `spqrRecvB` preserves `SpqrOooBounded` and grows the serialized SPQR state by at most `2^17`
bytes. -/
theorem spqr_recv_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st msg st' : Bytes) (k? : Option Bytes)
    (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32) (h : spqrRecvB F K mac st msg = some (st', k?)) :
    SpqrOooBounded st' ∧ st'.length ≤ st.length + 2^17 := by
  unfold spqrRecvB spqrV1RecvWithMac toSpqrRecvModel at h
  cases hrecv : recv (spqrDepsWithMac F K mac) (spqrHkdfWith F) st msg with
  | error e =>
    cases e <;> simp [hrecv] at h
  | ok r =>
    rcases r with ⟨r_state, r_key⟩
    simp [hrecv] at h
    rcases h with ⟨rfl, rfl⟩
    generalize hdeps : spqrDepsWithMac F K mac = deps at hrecv
    generalize hhkdf : spqrHkdfWith F = hkdf at hrecv
    unfold recv at hrecv
    cases hpre : msgPreamble msg with
    | error e => rw [hpre] at hrecv; cases hrecv
    | ok mp =>
      cases hdec : decodeState deps st with
      | error e => rw [hpre, topResult_ofError_ok, except_bind_ok, hdec] at hrecv; cases hrecv
      | ok prenegotiatedStatePb =>
        rw [hpre, topResult_ofError_ok, except_bind_ok, hdec, topResult_ofError_ok, except_bind_ok] at hrecv
        cases hvn_top : prenegotiatedStatePb.versionNegotiation <;> {
          rw (occs := .pos [1]) [hvn_top] at hrecv
          dsimp only at hrecv
          apply except_ite_error_eq_ok at hrecv
          apply except_ite_error_eq_ok at hrecv
          rcases except_ite_or hrecv with hrecv | hrecv
          · injection hrecv with hr
            injection hr with hst _
            subst hst
            exact spqr_recv_nil_growth st
          · rcases except_ite_or hrecv with hrecv | hrecv
            ·
              cases hcf : chainFrom hkdf prenegotiatedStatePb.chain prenegotiatedStatePb.versionNegotiation with
              | error e => rw [hcf] at hrecv; cases hrecv
              | ok chain0 =>
                rw [hcf, topResult_ofError_ok, except_bind_ok] at hrecv
                cases hrk : chain0.recvKey hkdf 0#64 mp.index with
                | error e => rw [hrk] at hrecv; cases hrecv
                | ok rkPair =>
                  rcases rkPair with ⟨chain1, rawKey⟩
                  rw [hrk] at hrecv
                  change (Except.ok _ = Except.ok _) at hrecv
                  injection hrecv with hr
                  injection hr with hst _
                  subst hst
                  subst hdeps hhkdf
                  exact ⟨spqr_recv_greater_oooBounded F K mac st prenegotiatedStatePb chain0 chain1 rawKey mp.index hb hlen hdec hcf hrk,
                         spqr_recv_greater_length_le F K mac st prenegotiatedStatePb chain0 chain1 rawKey mp.index hb hdec hcf hrk⟩
            ·
              rcases except_ite_or hrecv with hrecv | hrecv
              ·
                rw [except_pure_eq, except_bind_ok] at hrecv
                step_recv_v1_cont [F K mac st prenegotiatedStatePb deps hkdf mp hb hdec hdeps hhkdf hrecv]
                  prenegotiatedStatePb, PrenegotiatedStep.equal
              ·
                apply except_ite_bind_error_eq_ok at hrecv
                cases hvn : prenegotiatedStatePb.versionNegotiation with
                | none => rw [hvn] at hrecv; cases hrecv
                | some vn =>
                  rw [hvn] at hrecv
                  change (Bind.bind (pure vn) _ = _) at hrecv
                  rw [except_pure_eq, except_bind_ok] at hrecv
                  cases hv : Version.fromU8? mp.version with
                  | none => rw [hv] at hrecv; cases hrecv
                  | some v =>
                    rw [hv] at hrecv
                    change (Bind.bind (pure v) _ = _) at hrecv
                    rw [except_pure_eq, except_bind_ok] at hrecv
                    cases hdir : Direction.fromI32? vn.direction with
                    | none => rw [hdir] at hrecv; cases hrecv
                    | some dir =>
                      rw [hdir] at hrecv
                      change (Bind.bind (pure dir) _ = _) at hrecv
                      rw [except_pure_eq, except_bind_ok] at hrecv
                      cases hinit : initInner deps v dir vn.authKey with
                      | error e => rw [hinit] at hrecv; cases hrecv
                      | ok inner' =>
                        rw [hinit] at hrecv
                        change (Bind.bind (Except.ok inner') _ = _) at hrecv
                        rw [except_bind_ok] at hrecv
                        cases hcf_less : chainFrom hkdf prenegotiatedStatePb.chain (some vn) with
                        | error e => rw [hcf_less] at hrecv; cases hrecv
                        | ok chain' =>
                          rw [hcf_less, topResult_ofError_ok, except_bind_ok, except_pure_eq, except_bind_ok] at hrecv
                          step_recv_v1_cont [F K mac st prenegotiatedStatePb deps hkdf mp hb hdec hdeps hhkdf hrecv]
                            ({ inner := inner', versionNegotiation := none, chain := some chain'.intoPb } :
                              PqRatchetStatePB _),
                            (PrenegotiatedStep.less vn v dir inner' chain' hvn hdir hinit hcf_less)
        }

end Symbolic.Swarm.TRREF.GrowthRecvPure
