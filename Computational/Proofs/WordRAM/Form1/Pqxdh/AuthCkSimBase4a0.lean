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

@[expose] def ckStShp : TyCk CkStTy :=
  let c0 : BLen := .const 0
  let c32 : BLen := .const 32
  let c15k : BLen := .const 14564
  let c30k : BLen := .const 29128
  let g200k : BLen := ⟨200000, 0, 0, 0, 0, 1⟩
  let g1m : BLen := ⟨1000000, 0, 0, 0, 0, 2⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let aseShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (g200k, (g200k, (g200k, ((), ((), ((), (c32, (c32, ((), ())))))))))))
  let authStShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) :=
    ((), ((), ((LN.stBase, (LN.stBase, tyCkBot c15k LN.stBase _)),
      (tyCkBot c30k LN.stBase _, (tyCkBot c15k LN.stBase _,
        ((LN.stBase, aseShp), (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
          (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
            (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _, (tyCkBot g1m LN.stBase _,
              ((LN.stBase, (g200k, dkShp)),
                ((LN.stBase, ((g200k, g200k), (c32, c32))), tyCkBot g200k LN.stBase _))))))))))))))))
  let iasShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :=
    (tyCkBot c0 LN.stBase _, (c15k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k, (g200k,
      (.const 932068, (g1m, (g1m, (g1m, (g1m, (dkShp,
        (c15k, (c15k, (c15k, (c15k, (c15k, (c15k, c15k)))))))))))))))))))))
  let ikrShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.initKemRecordTy) :=
    (tyCkBot c0 LN.stBase _, (g200k, (c30k, c30k)))
  let rkrShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvKemRecordTy) :=
    (LN.stBase, (LN.stBase, (c30k, (c30k, (g200k, c30k)))))
  let fhstShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy) :=
    ((authStShp, ((LN.stBase, ikrShp), ((LN.stBase, rkrShp), (LN.stBase, iasShp)))),
     (LN.stBase, (tyCkBot c15k LN.stBase _, tyCkBot c0 LN.stBase _)))
  let prfShp : TyCk (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy) :=
    ((), (LN.stBase, ((c32, c32), fhstShp)))
  let roAvlShp : TyCk roAvlTy :=
    (LN.stBase, (LN.stBase, ((g200k, dkShp), (LN.stBase, (LN.stBase, LN.stBase)))))
  let rootAvlShp : TyCk roRootAvlTy :=
    (LN.stBase, (LN.stBase, (((g200k, g200k), (c32, c32)), (LN.stBase, (LN.stBase, LN.stBase)))))
  let shShp : TyCk shA := (LN.stBase, (iasShp, (c15k, (c15k, c15k))))
  ((prfShp, (roAvlShp, rootAvlShp)), shShp)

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

abbrev ckRespShp : TyCk authRT := ckRespBoundOf 30000 932068

theorem ckStShp_norm : tyCkNormSt CkStTy ckStShp = ckStShp := by kernel_rfl
theorem ckRespShp_norm : tyCkNormSt authRT ckRespShp = ckRespShp := by kernel_rfl
theorem ckRespBound32_norm : tyCkNormSt authRT (ckRespBoundOf 32 32) = ckRespBoundOf 32 32 := by kernel_rfl
theorem ckRespBound32_stepSt :
    tyCkStepStB authRT (ckRespBoundOf 32 32) (tyCkNormSt authRT (ckRespBoundOf 32 32)) = true := by kernel_rfl
theorem ckStShp_capOk : tyCkCapOk CkStTy ckStShp = true := by kernel_rfl
theorem ckQShp_capOk (S : Setup) : tyCkCapOk (authCodec S).Q (ckQShp S) = true := by kernel_rfl

private theorem ck_init_clamp_rfl (S : Setup) (b : QueryBudget) :
    (match evalCompCk 932068 false false
        (.cons (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
        (clampIn1 (prfCk1KeyKindProgH S b)).init with
      | some (_, s') => tyCkLeB CkStTy s' ckStShp
      | none => false) = true := by kernel_rfl

theorem ck_init_clamp_eval_ok (S : Setup) (b : QueryBudget) :
    ∃ out, evalCompCk 932068 false false
      (.cons (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
      (clampIn1 (prfCk1KeyKindProgH S b)).init = some out ∧
      tyCkLeB CkStTy out.2 ckStShp = true := by
  have h := ck_init_clamp_rfl S b
  rcases he : evalCompCk 932068 false false
    (.cons (⟨1200000, 0, 0, 0, 0, 1⟩, ⟨1200000, 0, 0, 0, 0, 1⟩) .nil)
    (clampIn1 (prfCk1KeyKindProgH S b)).init with _ | out
  · rw [he] at h; nomatch h
  · rw [he] at h; exact ⟨out, he, h⟩

private theorem ck_init_raw_rfl (S : Setup) (b : QueryBudget) :
    (match evalCompCk 932068 false false (.cons (.const 32, .const 32) .nil)
        (prfCk1KeyKindProgH S b).init with
      | some (_, s') => tyCkLeB CkStTy s' ckStShp
      | none => false) = true := by kernel_rfl

theorem ck_init_raw_eval_ok (S : Setup) (b : QueryBudget) :
    ∃ out, evalCompCk 932068 false false (.cons (.const 32, .const 32) .nil)
      (prfCk1KeyKindProgH S b).init = some out ∧
      tyCkLeB CkStTy out.2 ckStShp = true := by
  have h := ck_init_raw_rfl S b
  rcases he : evalCompCk 932068 false false (.cons (.const 32, .const 32) .nil)
    (prfCk1KeyKindProgH S b).init with _ | out
  · rw [he] at h; nomatch h
  · rw [he] at h; exact ⟨out, he, h⟩

theorem ck_finish_tight_ok (S : Setup) (b : QueryBudget) :
    (evalCompCk 30000 true false (.cons ckStShp (.cons () .nil))
      (prfCk1KeyKindProgH S b).finish).isSome = true := by kernel_rfl

theorem ck_finish_loose_ok (S : Setup) (b : QueryBudget) :
    (evalCompCk 932068 false false (.cons ckStShp (.cons () .nil))
      (prfCk1KeyKindProgH S b).finish).isSome = true := by kernel_rfl

abbrev FhstTy : Ty pqSig :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy
abbrev RSFTy : Ty pqSig :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF
abbrev PrfRoTy : Ty pqAtomicSig :=
  .prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy) roBothAvlTy
abbrev SendInTy : Ty pqSig :=
  .prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy
abbrev RecvInTy : Ty pqSig :=
  .prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy)
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy

@[expose] def optAll {α : Type} (p : α → Bool) : Option α → Bool
  | some x => p x
  | none => false

@[expose] def chkBaseB {arg : Ty pqSig} (sArg : TyCk (embedTy arg))
    (c : Comp pqxdhOps pqPrimIface [.prod FhstTy arg] RSFTy) : Bool :=
  (evalCompCk 30000 true false (.cons (ckStShp.1.1.2.2.2, sArg) .nil) (mapComp tlAuthPrim c)).isSome &&
  optAll (fun o => tyCkStepStB authRT o.1 ckRespShp && tyCkStepStB (embedTy FhstTy) o.2 ckStShp.1.1.2.2.2)
    (evalCompCk 932068 false false (.cons (ckStShp.1.1.2.2.2, sArg) .nil) (mapComp tlAuthPrim c))

theorem cert_b1 (F : AuthKindFuels) :
    chkBaseB (arg := .nat) LN.lit0
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       initPrin1KeyFixedKB F fhst u) = true := by kernel_rfl

theorem cert_b2 (F : AuthKindFuels) :
    chkBaseB (arg := .nat) LN.lit0
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun u =>
       corruptFixedKB F fhst u) = true := by kernel_rfl

theorem cert_b3 (F : AuthKindFuels) :
    chkBaseB (arg := .prod .nat .nat) (LN.lit0, LN.lit0)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genSpkFixedKB F fhst x) = true := by kernel_rfl

theorem cert_b4 (F : AuthKindFuels) :
    chkBaseB (arg := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun x =>
       genOpkFixedKB F fhst x) = true := by kernel_rfl

theorem cert_b12 :
    chkBaseB (arg := _root_.SignalPqxdh.LegacyCosted.B 32) ⟨0, 1, 0, 0, 0, 0⟩
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.var .zero)) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ .zero))) fun sk =>
       registerFixedKB fhst sk) = true := by kernel_rfl

@[expose] def chkSendRecvPostT (F : AuthKindFuels)
    (cT : Option ((TyCk authRT × TyCk (embedTy FhstTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    (evalCompCk 30000 true false (.cons o1.1 (.cons (t := PrfRoTy) ckStShp.1 .nil))
      (syncFixedShadowRespC F.K_cap .v0 (.snd .v1))).isSome) cT

@[expose] def chkSendRecvPostL (F : AuthKindFuels)
    (cL : Option ((TyCk authRT × TyCk (embedTy FhstTy)) × TyCk shA)) : Bool :=
  optAll (fun o1 =>
    optAll (fun o2 =>
      tyCkStepStB authRT o2.1 ckRespShp &&
      tyCkStepStB (embedTy FhstTy) o2.2.1 ckStShp.1.1.2.2.2 &&
      tyCkStepStB roBothAvlTy o2.2.2 ckStShp.1.2 &&
      tyCkStepStB shA o1.2 ckStShp.2)
    (evalCompCk 932068 false false (.cons o1.1 (.cons (t := PrfRoTy) ckStShp.1 .nil))
      (syncFixedShadowRespC F.K_cap .v0 (.snd .v1)))) cL

@[expose] def chkSendRecvPostB (F : AuthKindFuels)
    (cT cL : Option ((TyCk authRT × TyCk (embedTy FhstTy)) × TyCk shA)) : Bool :=
  chkSendRecvPostT F cT && chkSendRecvPostL F cL

abbrev ckSendPreLegC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [SendInTy] (.prod RSFTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
  authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh

abbrev ckRecvPreLegC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [RecvInTy] (.prod RSFTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) :=
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
    (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
  .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r) (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh))

end ReflectiveBounds0

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0
