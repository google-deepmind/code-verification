/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0KemTrFit, E0KemDeliverPostSpec, CtxOK appear in public SessOK statements here
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub  -- proof-setup: allow-public-import kemOnDeliverPostAtomicE appears in public SessOK statements here
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl

/-!
# `Session/SpkEpoch0KemDlMain`

**Not trusted.** Piece (3) of the S3 deliver arm for ledger leaf #25 (`epoch0Red`):
`e0_kemOnDeliverPost : E0KemDeliverPostSpec`, i.e. the KemFail tracker update
`kemOnDeliverPostAtomicE` preserves `E0KemTrFit N` within `Bq + Bj + Br + Bt + e0KemDlB`.

The let-bound tuple `(qB, jOpt, rrOpt, tr)` is scrutinised by two `caseOpt`s and a `caseSum`;
every non-delivering branch returns `tr` unchanged (op-free projection, zero work), and the
delivering branch is `ok_kemTrackDeliver` (`2^35`). Purely structural; no caps.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (Env Expr Ty atomicSessionOps atomicSig)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK ok_caseOptE ok_letE ok_monoB
  ok_pairE ok_trivE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (kemTrackT
  kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0KemTrFit e0KemDlB
  E0KemDeliverPostSpec e0Ctx)
open Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl (ok_caseSumE ok_kemTrackDeliver)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0KemDlMain

section Comb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Generic-context form of `E0KemDeliverPostSpec`. -/
theorem ok_kemOnDeliverPost (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (jOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt .nat))
    (rrOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.opt (ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt))
    {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt) :
    CtxOK ctx P (.ret (kemOnDeliverPostAtomicE L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) := by
  unfold kemOnDeliverPostAtomicE eLet
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hq (ok_pairE ctx _ _ hj (ok_pairE ctx _ _ hr ht)))
    (Qu := fun _ t => E0KemTrFit ℓ w Pt N t) (Bb := 0 + 2 ^ 35) ?_ (by unfold e0KemDlB; omega)
  refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
  · -- `rrOpt = none`: return `tr`.
    exact ok_trivE ctx _ rfl fun ρ' hp _ => by
      rcases ρ' with _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩
      obtain ⟨⟨_, _, _, _, hft⟩, _⟩ := hp
      exact hft
  · refine ok_monoB ctx (B := 0 + 2 ^ 35) ?_
    refine ok_caseSumE ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
    · -- `inl` (refused): return `tr`.
      exact ok_trivE ctx _ rfl fun ρ' hp _ => by
        rcases ρ' with _ | ⟨u, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩
        obtain ⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩ := hp
        exact hft
    · refine ok_monoB ctx (B := 0 + 2 ^ 35) ?_
      refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
        (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
        (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial) ?_ ?_
      · -- `jOpt = none`: return `tr`.
        exact ok_trivE ctx _ rfl fun ρ' hp _ => by
          rcases ρ' with _ | ⟨y, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩
          obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp
          exact hft
      · -- deliver: `kemTrackDeliverAtomicE`.
        refine ok_monoB ctx (B := 0 + 0 + 0 + 2 ^ 35) ?_
        refine ok_kemTrackDeliver ctx L N hL _ _ _ (Bt := 0) (Bq := 0) (Bj := 0) ?_
          (ok_trivE ctx _ rfl fun _ _ _ => trivial) (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        exact ok_trivE ctx _ rfl fun ρ' hp _ => by
          rcases ρ' with _ | ⟨j, _ | ⟨y, _ | ⟨r, _ | ⟨⟨q, jo, rr, tr⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp
          exact hft

end Comb

section Certs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **Piece (3)** for leaf #25: the KemFail tracker deliver-post update preserves `E0KemTrFit`. -/
theorem e0_kemOnDeliverPost :
    E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam :=
  fun L N {_} {_} qBE jOptE rrOptE trE {_ _ _ _} hL _ hq hj hr ht =>
    ok_kemOnDeliverPost _ L N hL qBE jOptE rrOptE trE hq hj hr ht

end Certs

end Computational.Proofs.WordRAM.Session.SpkEpoch0KemDlMain
