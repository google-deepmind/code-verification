/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename  -- proof-setup: allow-public-import SuppCA / simHaltedStepDispatchC appear in exported signatures

/-!
# Generic `SuppCA` dispatch for `simHaltedStepDispatchC` (`#22`, `#51` `F8ChalNatInv`)

**Not trusted.** Any base-state predicate `P` preserved by the send, corrupt and receive arms
(in answer-aware support `SuppCA`) is preserved by the halted step dispatcher. The arm
hypotheses are stated for arbitrary `cSend` / `cCorr` / `cRecv`, so the lemma is reusable for
`#52` (DF) as long as the dispatcher shape is shared.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env GhostStT Iface atomicSessionOps atomicSig smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simHaltedT
  simHaltedStepDispatchC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (recvHookInpT recvOutT)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_callSub1C
  suppCA_callSub2C)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvDispatch

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]

/-- Base-predicate preservation through `simHaltedStepDispatchC`. -/
theorem dispatch_base_pres
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I' : Iface (atomicSig ℓ Pt) T}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (Qa : (g : I'.Tag) → (I'.dom g).denote → (I'.cod g).denote → Prop)
    (q : ℕ)
    (cSend : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I'
      [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)))
    (cCorr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I'
      [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I'
      [recvHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (P : (simBaseT ℓ Pt).denote → Prop)
    (s : (simHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hSend : ∀ v, SuppCA tbl Qa cSend (.cons s (.cons qv .nil)) v → P v.2.1.1)
    (hCorr : ∀ v, SuppCA tbl Qa cCorr (.cons s.1 (.cons qv .nil)) v → P v.2.1)
    (hRecv : ∀ (x : (recvHookInpT ℓ Pt).denote) v, x.1 = s.1 →
      SuppCA tbl Qa cRecv (.cons x .nil) v → P v.2.1) :
    ∀ v, SuppCA tbl Qa (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) q cSend cCorr cRecv)
        (.cons s (.cons qv .nil)) v → P v.2.1.1 := by
  intro v hv
  obtain ⟨ve, -, hbr⟩ := hv
  cases ve with
  | none =>
      obtain ⟨vb, -, hb⟩ := hbr
      cases vb
      · obtain ⟨vc, hc, hret⟩ := hb
        obtain ⟨vs, vq, hvs, hvq, hcall⟩ := suppCA_callSub2C tbl Qa cCorr _ _ hc
        obtain ⟨vs', hvs', rfl⟩ := hvs
        cases hvs'
        cases hvq
        obtain ⟨a, b, -, hb', rfl⟩ := hret
        obtain ⟨b1, b2, hb1, -, rfl⟩ := hb'
        obtain ⟨vc', hvc', rfl⟩ := hb1
        cases hvc'
        exact hCorr vc hcall
      · exact hSend v hb
  | some xe =>
      obtain ⟨vi, -, hrest⟩ := hbr
      obtain ⟨vr, hr, hret⟩ := hrest
      obtain ⟨x, hx, hcall⟩ := suppCA_callSub1C tbl Qa cRecv _ hr
      obtain ⟨x1, x2, hx1, -, rfl⟩ := hx
      obtain ⟨vs, hvs, rfl⟩ := hx1
      cases hvs
      obtain ⟨a, b, -, hb', rfl⟩ := hret
      obtain ⟨b1, b2, hb1, -, rfl⟩ := hb'
      obtain ⟨vr', hvr', rfl⟩ := hb1
      cases hvr'
      exact hRecv _ vr rfl hcall

end Computational.Proofs.WordRAM.Session.F8ChalNatInvDispatch
