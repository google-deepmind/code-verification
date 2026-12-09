/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `Auth.ck` Rename Invariance, State/Query/Response Shapes, & Base Arm Certificates
(`AuthCkSimBase4a0`, `#17`)

Untrusted proof module (`std3` axioms only). Proves `evalExprCk`/`evalCompCk`/`ExprCapsOK`/
`CompCapsOK` rename invariance, defines O(1) state/query/response shapes (`ckStShp`, `ckQShp`,
`ckRespShp`), and proves `init`/`finish`/base-arm `kernel_rfl` certificates.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0

open _root_.ReductionDsl (Comp Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy corruptFixedKB genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB
  registerFixedKB roAvlTy roBothAvlTy roRootAvlTy syncFixedShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (authCkRecvKB
  authCkSendKB prfCk1KeyKindProgH shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen EnvCkShp LN TyCk tyCkBot
  tyCkCapOk tyCkLeB tyCkNormSt tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOK evalCompCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (compCapsOKGen_rename
  evalCompGen_rename)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (evalExprCk_rename exprCapsOK_mapExpr
  exprCapsOK_rename)

noncomputable section ReflectiveBounds0

@[simp] theorem blen_mk_c (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).c = c := rfl
@[simp] theorem blen_mk_k1 (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).k1 = k1 := rfl
@[simp] theorem blen_mk_k2 (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).k2 = k2 := rfl
@[simp] theorem blen_mk_k3 (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).k3 = k3 := rfl
@[simp] theorem blen_mk_k4 (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).k4 = k4 := rfl
@[simp] theorem blen_mk_kq (c k1 k2 k3 k4 kq : ℕ) : (BLen.mk c k1 k2 k3 k4 kq).kq = kq := rfl

@[simp] theorem ln_mk_c (c k0 kst kh klq : ℕ) : (LN.mk c k0 kst kh klq).c = c := rfl
@[simp] theorem ln_mk_k0 (c k0 kst kh klq : ℕ) : (LN.mk c k0 kst kh klq).k0 = k0 := rfl
@[simp] theorem ln_mk_kst (c k0 kst kh klq : ℕ) : (LN.mk c k0 kst kh klq).kst = kst := rfl
@[simp] theorem ln_mk_kh (c k0 kst kh klq : ℕ) : (LN.mk c k0 kst kh klq).kh = kh := rfl
@[simp] theorem ln_mk_klq (c k0 kst kh klq : ℕ) : (LN.mk c k0 kst kh klq).klq = klq := rfl

theorem evalCompCk_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ {spqrSendCap : ℕ} {tight oneLip : Bool} {Δ : List (Ty pqAtomicSig)}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvCkShp Γ) (sh' : EnvCkShp Δ),
      (∀ {a} (v : Var Γ a), sh'.get (ξ v) = sh.get v) →
      evalCompCk spqrSendCap tight oneLip sh' (compRename ξ c) =
        evalCompCk spqrSendCap tight oneLip sh c :=
  fun ξ sh sh' hξ => evalCompGen_rename c ξ sh sh' hξ

theorem compCapsOK_rename {M0 H : ℕ}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : CompCapsOK M0 H (compRename ξ c) ↔ CompCapsOK M0 H c :=
  compCapsOKGen_rename ξ c

/-! ## §2. Explicit O(1) State/Query/Response Shapes & Base Arm Certificates -/

abbrev CkStTy : Ty pqAtomicSig :=
  .prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy) roBothAvlTy) shA

@[expose] def ckBundleShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy) :=
  (⟨0, 1, 0, 0, 0, 0⟩, ((), (⟨0, 0, 1, 0, 0, 0⟩, (⟨0, 0, 0, 0, 0, 1⟩,
    (((), ⟨0, 0, 0, 0, 0, 1⟩), ((), (⟨0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 1⟩)))))))

@[expose] def ckSendQShp : TyCk authSendQAtomicTy :=
  (LN.lit0, (LN.lit0, (ckBundleShp, (⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩))))

@[expose] def ckHdrShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.handshakeHdrTy) :=
  (⟨0, 1, 0, 0, 0, 0⟩, (⟨0, 0, 0, 0, 0, 1⟩, ((), ((), ((), ⟨0, 0, 0, 0, 0, 1⟩)))))

@[expose] def ckRecvQShp : TyCk authRecvQAtomicTy :=
  (LN.lit0, (LN.lit0, (LN.lit0, (ckHdrShp, (⟨0, 0, 1, 0, 0, 0⟩,
    (⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩))))))

@[expose] def ckQShp (S : Setup) : TyCk (authCodec S).Q :=
  (LN.lit0, (LN.lit0, ((LN.lit0, LN.lit0), ((LN.lit0, (LN.lit0, LN.lit0)),
    (ckSendQShp, (ckSendQShp, (ckRecvQShp, (ckRecvQShp,
      (⟨0, 1, 0, 0, 0, 0⟩, ((⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩),
        ((), ⟨0, 1, 0, 0, 0, 0⟩)))))))))))

@[expose] def ckRespBoundOf (B_sm B_lg : ℕ) : TyCk authRT :=
  ((), ((.const B_sm, .const B_sm), (.const B_sm, ((.const B_sm, .const B_sm),
    (tyCkBot (.const B_sm) LN.stBase _,
      ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg))),
        ((tyCkBot (.const B_sm) LN.stBase _,
          (.const B_sm, (.const B_sm,
            (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg)))))),
          ((), ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_sm, .const B_lg))),
            (tyCkBot (.const B_sm) LN.stBase _,
              ((.const B_sm, .const B_sm), tyCkBot (.const B_sm) LN.stBase _)))))))))))

theorem ckQShp_capOk (S : Setup) : tyCkCapOk (authCodec S).Q (ckQShp S) = true := by kernel_rfl

@[expose] def optAll {α : Type} (p : α → Bool) : Option α → Bool
  | some x => p x
  | none => false

@[expose] def ren2_02 {S₀ : _root_.ReductionDsl.Sig} {a b c d : Ty S₀} : ∀ {t : Ty S₀}, Var [a, c] t → Var [a, b, c, d] t
  | _, .zero => .zero
  | _, .succ .zero => .succ (.succ .zero)

end ReflectiveBounds0

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0
