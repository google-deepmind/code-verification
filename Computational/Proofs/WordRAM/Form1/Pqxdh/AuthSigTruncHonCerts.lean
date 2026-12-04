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
# `canonAuTSigR` Honest-Run State & Level-Tracking Arm Certificates (`AuthSigTruncHonCerts`)

Untrusted proof module (`std3` axioms only, `0` raises).

* `auSigHonStShp`: honest-run `TyLev` shape on `a1s2ShadowStTy` sharing `auGdhHonStShp`'s
  canonical-width `fgSimTy` (`32`/`64`/`3168`/`1568` bytes on `authStateTy` tables) and
  `fgAuthShadowAuxTy`.
* `AuTSigHonestSt q_cap s`: `ValLev 0 0 0 (q_cap / 9) a1s2ShadowStTy auSigHonStShp s`.
* `auSig_certHonN_init` and `auSig_certHonN_arm1..12`: `checkCompPostQN qOutHon` certificates
  (`by kernel_rfl`) across `init` and all 12 `a1s2KindHandleH` arms, producing
  `auSigHonRespShpN` at levels `L1 L2 L3 L4` and preserving `auSigHonStShp` at `0 0 0 L4`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Env PB)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2ShadowStTy
  a1sArm_corrupt a1sArm_genOPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh
  a1sArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindProgH
  a1sArm_genSPKH a1sArm_roRootQueryH a1sArm_sendH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen EnvLev TyLev ValLev tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOutSound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN (CheckPostGenQN checkCompPostQN
  checkPostGenQN_dispatchAuthQ checkCompPostQN_sound tyLevNoL123 valLev_zero_of_noL123)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP qOutHon qOutHon_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQShp (auHonQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (auGdhHonStShp)

/-- Tight honest response shape: send `aeadCt` at `L1`, receive `pt` at `L2`, no `L4`. -/
@[expose] def auSigHonRespShpN : TyLev authRespAtomicTy :=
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

/-- Honest-run `TyLev` shape on `a1s2ShadowStTy`: canonical key widths on `authStateTy` tables
(`auGdhHonStShp.1.1.2`) and `fgAuthShadowAuxTy` (`auGdhHonStShp.2`). -/
@[expose] def auSigHonStShp : TyLev a1s2ShadowStTy :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let g30k : BLen := ⟨30000, 0, 0, 0, 1⟩
  let a1sStShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sStTy) :=
    (((tyLevConst c32 _, auGdhHonStShp.1.1.2), tyLevConst c0 _),
      (tyLevConst c0 _, (c32, (g30k, g30k))))
  (a1sStShp, auGdhHonStShp.2)

/-- Honest-run state predicate for `canonAuTSigR`. -/
@[expose] def AuTSigHonestSt (q_cap : ℕ) (s : a1s2ShadowStTy.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1s2ShadowStTy auSigHonStShp s

/-- Tight honest `handle` post shape on `a1s2ShadowStTy` (all 12 arms). -/
@[expose] def auSigHonHdlPostShpN : TyLev (.prod authRespAtomicTy a1s2ShadowStTy) :=
  (auSigHonRespShpN, auSigHonStShp)

/-- The honest state shape has no `L1 .. L3` coefficients. -/
theorem auSigHonStShp_noL123 : tyLevNoL123 a1s2ShadowStTy auSigHonStShp = true := by
  kernel_rfl

section Certs

theorem auSig_certHonN_init (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons (BLen.const 32 : TyLev (PB 32)) .nil)
      (a1s2KindProgH S b).init ((), auSigHonStShp) = true := by
  kernel_rfl

theorem auSig_certHonN_arm1 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_initPrin (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm2 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_corrupt (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm3 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon (.cons auHonQShp.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_genSPKH (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm4 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_genOPK (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm5 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_sendH S (AuthKindFuels.ofBudget S b) true) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm6 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_sendH S (AuthKindFuels.ofBudget S b) false) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm7 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_recv S (AuthKindFuels.ofBudget S b) true) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm8 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_recv S (AuthKindFuels.ofBudget S b) false) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm9 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_roQuery (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm10 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_roRootQueryH (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm11 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.1 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_revealDh (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

theorem auSig_certHonN_arm12 (S : Setup) (b : QueryBudget) :
    checkCompPostQN qOutHon
      (.cons auHonQShp.2.2.2.2.2.2.2.2.2.2.2 (.cons auSigHonStShp (.cons auHonQShp .nil)))
      (a1sArm_registerKey (AuthKindFuels.ofBudget S b)) auSigHonHdlPostShpN = true := by
  kernel_rfl

/-- Level-tracking honest `CheckPostGenQN` for the whole `a1s2KindProgH` `handle`. -/
theorem auSig_checkPostGenQNHon_handle (S : Setup) (b : QueryBudget) :
    CheckPostGenQN qOutHon (.cons auSigHonStShp (.cons auHonQShp .nil))
      (clampIn1 (a1s2KindProgH S b)).handle auSigHonHdlPostShpN :=
  checkPostGenQN_dispatchAuthQ
    (.leaf (auSig_certHonN_arm1 S b)) (.leaf (auSig_certHonN_arm2 S b))
    (.leaf (auSig_certHonN_arm3 S b)) (.leaf (auSig_certHonN_arm4 S b))
    (.leaf (auSig_certHonN_arm5 S b)) (.leaf (auSig_certHonN_arm6 S b))
    (.leaf (auSig_certHonN_arm7 S b)) (.leaf (auSig_certHonN_arm8 S b))
    (.leaf (auSig_certHonN_arm9 S b)) (.leaf (auSig_certHonN_arm10 S b))
    (.leaf (auSig_certHonN_arm11 S b)) (.leaf (auSig_certHonN_arm12 S b))

end Certs

/-- **Raw honest `init` post** at `(L1, L2, L3, L4) = (0, 0, 0, 0)` on a `≤ 32`-byte public key. -/
theorem auSigT_honInit_postN (S : Setup) (b : QueryBudget)
    (A : AnsPred pqAuthSigAndDdhIface) (hA : ∀ g x y, A g x y → auHonAnsP g x y)
    {pk : _root_.SignalPqxdh.Bytes} (hpk : pk.length ≤ 32) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (a1s2KindProgH S b).init (.cons pk .nil)),
      ValLev 0 0 0 0 a1s2ShadowStTy auSigHonStShp v.2 := by
  have hQ : QOutSound 0 0 0 0 A qOutHon := fun g se sc x y hq hx hy =>
    qOutHon_sound g se sc x y hq hx (hA g x y hy)
  have hρ : EnvLev 0 0 0 0 (.cons (BLen.const 32 : TyLev (PB 32)) .nil)
      (Env.cons (t := PB 32) pk .nil) :=
    ⟨by change pk.length ≤ 32; exact hpk, trivial⟩
  intro v hv
  exact (checkCompPostQN_sound (by norm_num) (by norm_num) A qOutHon hQ
    (a1s2KindProgH S b).init _ _ _ (auSig_certHonN_init S b) hρ v hv).2

/-- **Raw level-tracking honest `handle` post** on `a1s2KindProgH`: produces `auSigHonRespShpN`
at levels `L1 L2 L3 L4` and preserves `auSigHonStShp` at `0 0 0 L4`. -/
theorem auSigT_honHandle_postN (S : Setup) (b : QueryBudget) {L1 L2 L3 L4 : ℕ}
    (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194) (hsum : L1 + L2 + L3 ≤ L4)
    (A : AnsPred pqAuthSigAndDdhIface) (hA : ∀ g x y, A g x y → auHonAnsP g x y) :
    ∀ (ρ : Env (a1s2ShadowStTy :: authQueryAtomicTy :: [])),
      EnvLev L1 L2 L3 L4 (.cons auSigHonStShp (.cons auHonQShp .nil)) ρ →
      ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1s2KindProgH S b)).handle ρ),
        ValLev L1 L2 L3 L4 authRespAtomicTy auSigHonRespShpN v.1 ∧
          ValLev 0 0 0 L4 a1s2ShadowStTy auSigHonStShp v.2 := by
  have hQ : QOutSound L1 L2 L3 L4 A qOutHon := fun g se sc x y hq hx hy =>
    qOutHon_sound g se sc x y hq hx (hA g x y hy)
  intro ρ hρ v hv
  have h := CheckPostGenQN.sound hL200 hsum A hQ (auSig_checkPostGenQNHon_handle S b) ρ hρ v hv
  exact ⟨h.1, valLev_zero_of_noL123 _ _ auSigHonStShp_noL123 h.2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigTruncHonCerts
