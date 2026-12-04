/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN  -- proof-setup: allow-public-import

/-!
# `canonAuTGdhR` handle: level-tracking honest arm certificates (`AuthGdhHonCertsN`)

Untrusted, proof-side only.

Re-certifies the 12 `handle` arms of `clampIn1 (a1g2KindProgH S b)` with `qOutHon`, at the query
shape `AuthGdhHonQShp.auHonQShp` (send plaintexts at `L1`, receive `aeadCt` at `L2`), using the
level-preserving checker `AuthSigValLevQN.checkCompPostQN`. The response post is the tight shape
`auGdhHonRespShpN`:

* send `aeadCt` is `⟨64, 1, 0, 0, 0⟩` (`L1` only);
* receive `pt` is `⟨64, 0, 1, 0, 0⟩` (`L2` only);
* the `aRecvFresh` (`8`) constructor has `dk`, `rk`, `ck` at exactly `32` bytes; the `6`
  constructor likewise;
* the other key/header leaves are `≤ 2048` and `spqrMsg ≤ 16384`. No leaf carries `L4`.

`auGdhT_honHandle_postN` gives `ValLev L1 L2 L3 L4` for the response and `ValLev 0 0 0 L4` for the
honest state shape `auGdhHonStShp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Env)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery a1gArm_revealDh
  a1gArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_sendH
  a1gArm_genSPKH a1gArm_roRootQueryH a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen EnvLev TyLev ValLev tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOutSound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN (CheckPostGenQN checkCompPostQN
  checkPostGenQN_dispatchAuthQ tyLevNoL123 valLev_zero_of_noL123)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (qOutHon auHonAnsP qOutHon_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (auHonQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (auGdhHonStShp)

/-- Tight honest response shape: send `aeadCt` at `L1`, receive `pt` at `L2`, no `L4`. -/
@[expose] def auGdhHonRespShpN : TyLev authRespAtomicTy :=
  let c0 := BLen.const 0
  let c32 := BLen.const 32
  let c30k := BLen.const 2048
  let cPq := BLen.const 16384
  let bAe : BLen := ⟨64, 1, 0, 0, 0⟩
  let bPt : BLen := ⟨64, 0, 1, 0, 0⟩
  let pkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
    (tyLevConst c30k _, (c30k, (cPq, bAe)))
  ((),
  ((c30k, c30k),
  (c30k,
  ((c30k, c30k),
  (tyLevConst c30k _,
  (pkmShp,
  ((tyLevConst c32 _, (c32, (c32, pkmShp))),
  ((),
  ((tyLevConst c32 _, (c32, (c32, bPt))),
  (tyLevConst c32 _,
  ((c32, c32),
   tyLevConst c0 _)))))))))))

/-- Tight honest `handle` post shape (all arms). -/
@[expose] def auGdhHonHdlPostShpN : TyLev (.prod authRespAtomicTy a1g2ShadowStTy) :=
  (auGdhHonRespShpN, auGdhHonStShp)

section Certs

theorem auGdh_certHonN_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_initPrin (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_corrupt (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_genSPKH (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_genOPK (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_roQuery (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_revealDh (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

theorem auGdh_certHonN_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auGdhHonStShp (.cons auHonQShp .nil)))
      (a1gArm_registerKey (AuthKindFuels.ofBudget S b)) auGdhHonHdlPostShpN = true := by
  kernel_rfl

/-- Level-tracking honest `CheckPostGenQN` for the whole `a1g2KindProgH` `handle`. -/
theorem auGdh_checkPostGenQNHon_handle (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auGdhHonStShp (.cons auHonQShp .nil))
      (clampIn1 (a1g2KindProgH S b)).handle auGdhHonHdlPostShpN :=
  checkPostGenQN_dispatchAuthQ
    (.leaf (auGdh_certHonN_arm1 S b)) (.leaf (auGdh_certHonN_arm2 S b))
    (.leaf (auGdh_certHonN_arm3 S b)) (.leaf (auGdh_certHonN_arm4 S b))
    (.leaf (auGdh_certHonN_arm5 S b)) (.leaf (auGdh_certHonN_arm6 S b))
    (.leaf (auGdh_certHonN_arm7 S b)) (.leaf (auGdh_certHonN_arm8 S b))
    (.leaf (auGdh_certHonN_arm9 S b)) (.leaf (auGdh_certHonN_arm10 S b))
    (.leaf (auGdh_certHonN_arm11 S b)) (.leaf (auGdh_certHonN_arm12 S b))

end Certs

/-- The honest state shape has no `L1 .. L3` coefficients. -/
theorem auGdhHonStShp_noL123 : tyLevNoL123 a1g2ShadowStTy auGdhHonStShp = true := by
  kernel_rfl

/-! ## Raw honest handle post at the tight shapes -/

/-- **Raw level-tracking honest handle post.** Under any answer predicate `A` that implies
`auHonAnsP`, every supported output of the raw `handle` on an `EnvLev L1 L2 L3 L4`-bounded
`(state, query)` environment at `(auGdhHonStShp, auHonQShp)` has response shape
`auGdhHonRespShpN` at levels `L1 L2 L3 L4`, and state shape `auGdhHonStShp` at `0 0 0 L4`. -/
theorem auGdhT_honHandle_postN (S : Setup) (b : QueryBudget) {L1 L2 L3 L4 : ℕ}
    (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194) (hsum : L1 + L2 + L3 ≤ L4)
    (A : AnsPred pqAuthSigAndDdhIface) (hA : ∀ g x y, A g x y → auHonAnsP g x y) :
    ∀ (ρ : Env (a1g2ShadowStTy :: authQueryAtomicTy :: [])),
      EnvLev L1 L2 L3 L4 (.cons auGdhHonStShp (.cons auHonQShp .nil)) ρ →
      ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1g2KindProgH S b)).handle ρ),
        ValLev L1 L2 L3 L4 authRespAtomicTy auGdhHonRespShpN v.1 ∧
          ValLev 0 0 0 L4 a1g2ShadowStTy auGdhHonStShp v.2 := by
  have hQ : QOutSound L1 L2 L3 L4 A qOutHon := by
    intro g se sc x y hq hx hy
    exact qOutHon_sound g se sc x y hq hx (hA g x y hy)
  intro ρ hρ v hv
  have h := CheckPostGenQN.sound hL200 hsum A hQ (auGdh_checkPostGenQNHon_handle S b) ρ hρ v hv
  exact ⟨h.1, valLev_zero_of_noL123 _ _ auGdhHonStShp_noL123 h.2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonCertsN
