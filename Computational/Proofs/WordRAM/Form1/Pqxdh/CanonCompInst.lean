/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH

/-!
# Concrete `CanonComp` instantiations, `reSamp`/`RunEqD` bridges, AST/cost bounds, and `modelPrims` SPQR bound

Untrusted, proof-side only (L3, SHA #7).

Supplies everything needed by L5 (`Pqxdh/Link.lean`, `Desc.lean`, `Res1`/`Res2`) to compile
`reSampR f (canon*R tightWidths Rd)` / `reSampR2 f (canonAuthPrimR2 tightWidths Rd)` across all ten
PQXDH `KeyInd` and `Auth` reductions and discharge `SpqrOutBounded` on the concrete binary-link
primitives:

1. **Unconditional `SpqrOutBounded (modelPrims X W) B` (§1):** in `PqxdhModelLink.lean`,
   `(modelPrims X W).spqrInitSend _ _ = some ([], none, [])` and
   `(modelPrims X W).spqrInitRecv _ _ = some ([], none)`, so `SpqrOutBounded (modelPrims X W) B`
   holds unconditionally for every `X : UnreachedPqxdhPrimitives`, `W : PEParams`, and `B : Nat`.
2. **`reSampC`/`reSampR`/`reSampR2` commutation and `RunEqD`/`RunEqD2` equivalences (§2):**
   `(reSampR f (canon*R W R)).eval = (reSampR f R).eval`,
   `(reSampR2 f (canonAuthPrimR2 W R)).eval1 = (reSampR2 f R).eval1`, and
   `(reSampR2 f (canonAuthPrimR2 W R)).eval2 = (reSampR2 f R).eval2` whenever `RedQueriesIn` /
   `RedQueriesIn2` of `*TagInRange W` holds, together with direct `RunEqD` / `RunEqD2` transports.
3. **AST size, node, `.op` wide-bit (`redOpW`/`red2OpW`), `1× totalCost + totalQueries` additive
   cost bounds, and `< 2 ^ 64` `ramDescH` closure up to `s ≤ 2 ^ 29, τ ≤ 63` (§3):**
   * `dslCompSize (canon*C W c) ≤ 12 * dslCompSize c` (and `dslRedSize ≤ 12 * dslRedSize`,
     `dslRed2Size ≤ 12 * dslRed2Size`, `compNodes ≤ 12 * compNodes`, `compSize ≤ 24 * compSize`,
     `.size ≤ 12 * .size` / `40 * .size`);
   * `redOpW pqMFOpWK (canon*R tightWidths R) ≤ redOpW pqMFOpWK R + 2 ^ 21 * dslRedSize R` and
     `red2OpW pqMFOpWK (canonAuthPrimR2 tightWidths R) ≤ red2OpW pqMFOpWK R + 2 ^ 21 * dslRed2Size R`;
   * `(canon*R W R).totalCost q ≤ R.totalCost q + R.totalQueries δ (fun _ => 0) q` (preserving
     `1× R.totalCost q` up to query-count slack);
   * `ramDescH_add_lt_two_pow_64_29`: `ramDescH s τ w + extra < 2 ^ 64` for `s ≤ 2 ^ 29`,
     `τ ≤ 63` (covering `Desc.lean`'s `τ = 2` and `τ = 7`), `w ≤ 192`, `extra ≤ 2 ^ 60`.
4. **Unconditional `RedQueriesIn` / `RedQueriesIn2` at `tightWidths` (and `≤ 32768` width cap)
   for all ten PQXDH reductions, both hoisted (`H`) and unhoisted (§4),** plus ready-to-apply
   unconditional `.eval` / `reSampR` / `reSampR2` equalities.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst

open OracleComp OracleSpec
open _root_.CryptoVerification.E2E (PEParams UnreachedPqxdhPrimitives blockLevelPrims modelPrims)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid AtomicPureOp pqAtomicSig pqAtomicOps PTag PB pqPrimIface
  pqSigAndDdhIface bits)
open _root_.SignalPqxdh (Setup QueryBudget PrimBaseSpec prfHmacSpec prfMsgKeysSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (FirstMsgPTag AuthPTag ChallengerOracle pqAuthChalIface authCodec
  pqAuthPrimIface pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface sigAndDdhOracle msgKeyPrfOracle
  hmacPrfOracle)
open Computational.Proofs.WordRAM.Compile.Interface (exprSize compSize)
open Computational.Proofs.WordRAM.Compile.CodeSize (exprNodes compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ramDescH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslExprSize dslCompSize dslRedSize
  dslRed2Size dslExprSize_pos compSize_le_two_dslCompSize dslCompSize_le_compSize exprOpW compOpW
  redOpW ramDescH_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (red2OpW)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  queriesIn_reSampC)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (SpqrOutBounded)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths PBT castPB pnatSub k_add_pnatSub widenPBE zero32E fit32VarE canonSaltE AuthPTagInRange AuthSigDdhTagInRange PrfMkTagInRange PrfHmacTagInRange widenSigDom widenSpqrRecvDom widenDmkDom widenAeadDom canonAuthPTagQuery canonAuthPTagQuery_prim_eval canonAuthPTagQuery_chal_eval mapQueryComp mapQueryComp_eval mapQueryRed mapQueryRed_eval mapQueryRed2 mapQueryRed2_eval1 mapQueryRed2_eval2 canonAuthPrimC canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhQuery canonAuthSigDdhC canonAuthSigDdhR canonAuthSigDdhR_eval canonPrfMkQuery canonPrfMkC canonPrfMkR canonPrfMkC_eval canonPrfHmacQuery canonPrfHmacC canonPrfHmacR)

/-! ## 1. Unconditional `SpqrOutBounded` for `blockLevelPrims` and `modelPrims` -/

/-- `blockLevelPrims X W` stubs `spqrInitSend` to `some ([], none, [])` and `spqrInitRecv` to
`some ([], none)`, so its SPQR byte outputs have length `0 ≤ B` for every `B : Nat`. -/
theorem blockLevelPrims_spqrOutBounded (X : UnreachedPqxdhPrimitives) (W : PEParams) (B : Nat) :
    SpqrOutBounded (blockLevelPrims X W) B := by
  refine ⟨fun k r stA salt? pqMsg _ _ hs => ?_, fun k m stB salt? _ _ hr => ?_⟩
  · change some ([], none, []) = some (stA, salt?, pqMsg) at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, rfl⟩ := hs
    exact ⟨Nat.zero_le B, Nat.zero_le B⟩
  · change some ([], none) = some (stB, salt?) at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact Nat.zero_le B

/-- **Unconditional `SpqrOutBounded` for the concrete E2E PQXDH primitives `modelPrims X W`:**
holds for all `X : UnreachedPqxdhPrimitives`, `W : PEParams`, and every cap `B : Nat` (`0`, `32`,
`authMaxWireLen`, etc.), discharging `PqAuthAnsBg.SpqrOutBounded` unconditionally at the E2E link. -/
theorem modelPrims_spqrOutBounded (X : UnreachedPqxdhPrimitives) (W : PEParams) (B : Nat) :
    SpqrOutBounded (modelPrims X W) B :=
  blockLevelPrims_spqrOutBounded X W B

/-! ## 2. `reSampC` / `reSampR` / `reSampR2` commutation and `RunEqD` / `RunEqD2` equivalences -/

section ReSampEval

@[reducible] private def NoSample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .sample _ _ => False
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      NoSample c ∧ NoSample k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => NoSample b

private theorem reSampC_eval_of_noSample {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoSample c → ∀ (ρ : Env Γ), (reSampC f c).eval ρ = c.eval ρ
  | _, _, .ret _, _, _ => rfl
  | _, _, .query _ _, _, _ => rfl
  | _, _, .sample _ _, h, _ => False.elim h
  | _, _, .bind c k, h, ρ => by
      simp only [reSampC, Comp.eval, reSampC_eval_of_noSample f c h.1 ρ]
      exact bind_congr fun x => reSampC_eval_of_noSample f k h.2 (.cons x ρ)
  | _, _, .ite _ c d, h, ρ => by
      simp only [reSampC, Comp.eval]
      split <;> [exact reSampC_eval_of_noSample f c h.1 ρ; exact reSampC_eval_of_noSample f d h.2 ρ]
  | _, _, .caseOpt _ n s, h, ρ => by
      simp only [reSampC, Comp.eval]
      split <;> [exact reSampC_eval_of_noSample f n h.1 ρ;
        exact reSampC_eval_of_noSample f s h.2 _]
  | _, _, .caseSum _ l r, h, ρ => by
      simp only [reSampC, Comp.eval]
      split <;> [exact reSampC_eval_of_noSample f l h.1 _;
        exact reSampC_eval_of_noSample f r h.2 _]
  | _, _, .iter _ _ body, hb, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext a; exact reSampC_eval_of_noSample f body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext x; exact reSampC_eval_of_noSample f p hp (.cons x ρ)
  | _, _, .anyM _ _ p, hp, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext x; exact reSampC_eval_of_noSample f p hp (.cons x ρ)
  | _, _, .mapM _ _ g, hg, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext x; exact reSampC_eval_of_noSample f g hg (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hp, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext x; exact reSampC_eval_of_noSample f p hp (.cons x ρ)
  | _, _, .foldM _ _ _ g, hg, ρ => by
      simp only [reSampC, Comp.eval]
      congr 1; funext x acc; exact reSampC_eval_of_noSample f g hg (.cons x (.cons acc ρ))

private theorem reSampC_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      reSampC f (mapQueryComp @fQ c) =
        mapQueryComp (I := reSampI I f) (fun g e => reSampC f (fQ g e)) (reSampC f c)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ c, reSampC_mapQueryComp f fQ k]
  | _, _, .ite _ c d => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ c, reSampC_mapQueryComp f fQ d]
  | _, _, .caseOpt _ n s => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ n, reSampC_mapQueryComp f fQ s]
  | _, _, .caseSum _ l r => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ l, reSampC_mapQueryComp f fQ r]
  | _, _, .iter _ _ body => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ body]
  | _, _, .findM _ _ p => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ p]
  | _, _, .anyM _ _ p => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ p]
  | _, _, .mapM _ _ g => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ g]
  | _, _, .consumeFirstM _ _ p _ => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ p]
  | _, _, .foldM _ _ _ g => by
      simp only [mapQueryComp, reSampC, reSampC_mapQueryComp f fQ g]

private theorem reSampR_mapQueryRed {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    reSampR f (mapQueryRed @fQ R) =
      mapQueryRed (I := reSampI I f) (fun g e => reSampC f (fQ g e)) (reSampR f R) := by
  simp only [reSampR, mapQueryRed, reSampC_mapQueryComp]

private theorem redQueriesIn_reSampR {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I) {U : I.Tag → Prop}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) :
    RedQueriesIn (I := reSampI I f) U (reSampR f R) :=
  ⟨(queriesIn_reSampC f U R.init).mpr h.init,
   (queriesIn_reSampC f U R.handle).mpr h.handle,
   (queriesIn_reSampC f U R.finish).mpr h.finish⟩

private theorem redQueriesIn2_reSampR2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (f : SampFn I) {U : I.Tag → Prop}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    (h : RedQueriesIn2 U R) :
    RedQueriesIn2 (I := reSampI I f) U (reSampR2 f R) :=
  ⟨(queriesIn_reSampC f U R.init).mpr h.init,
   (queriesIn_reSampC f U R.handlePre).mpr h.handlePre,
   (queriesIn_reSampC f U R.chDone).mpr h.chDone,
   (queriesIn_reSampC f U R.resume).mpr h.resume,
   (queriesIn_reSampC f U R.handlePost).mpr h.handlePost,
   (queriesIn_reSampC f U R.finish).mpr h.finish⟩

private theorem noSample_canonAuthPTagQuery {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, NoSample (inj t e)) (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    NoSample (canonAuthPTagQuery W inj t e) := by
  rcases t with t | t
  · cases t <;> exact hinj _ _
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact hinj _ _
    | spqrInitSend p c =>
        by_cases h : p = W.spqrP ∧ c = W.spqrC
        · obtain ⟨rfl, rfl⟩ := h
          simp only [canonAuthPTagQuery, and_self, ↓reduceDIte]; exact hinj _ _
        · simp only [canonAuthPTagQuery, h, ↓reduceDIte]; exact ⟨hinj _ _, trivial⟩
    | spqrInitRecv p c =>
        by_cases hp : p = W.spqrP
        · subst hp; simp only [canonAuthPTagQuery, ↓reduceDIte]; exact hinj _ _
        · simp only [canonAuthPTagQuery, hp, ↓reduceDIte]; exact ⟨hinj _ _, trivial⟩
    | aeadEnc a m c =>
        by_cases hc : c = W.encC
        · subst hc; simp only [canonAuthPTagQuery, ↓reduceDIte]; exact hinj _ _
        · simp only [canonAuthPTagQuery, hc, ↓reduceDIte]; exact ⟨hinj _ _, trivial⟩
    | aeadDec a c m =>
        by_cases hm : m = W.decM
        · subst hm; simp only [canonAuthPTagQuery, ↓reduceDIte]; exact hinj _ _
        · simp only [canonAuthPTagQuery, hm, ↓reduceDIte]; exact ⟨hinj _ _, trivial⟩

/-- `reSampR` evaluation agreement for `canonAuthPrimR`. -/
theorem reSampR_canonAuthPrimR_eval {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonAuthPrimR W R)).eval Adv x = (reSampR f R).eval Adv x := by
  unfold canonAuthPrimR
  rw [reSampR_mapQueryRed]
  exact mapQueryRed_eval (I := reSampI pqAuthPrimIface f) _
    (fun g hg e ρ =>
      (reSampC_eval_of_noSample f _
        (noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
          (fun _ _ => trivial) g e) ρ).trans
        (canonAuthPTagQuery_prim_eval W g hg e ρ))
    (reSampR f R) (redQueriesIn_reSampR f hR) Adv x

/-- Stage-1 `reSampR2` evaluation agreement for `canonAuthPrimR2`. -/
theorem reSampR2_canonAuthPrimR2_eval1 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (reSampR2 f (canonAuthPrimR2 W R)).eval1 Adv x fuel dflt =
      (reSampR2 f R).eval1 Adv x fuel dflt := by
  dsimp only [canonAuthPrimR2, reSampR2, mapQueryRed2]
  rw [reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp,
    reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp]
  exact mapQueryRed2_eval1 (I := reSampI pqAuthPrimIface f) _
    (fun g hg e ρ =>
      (reSampC_eval_of_noSample f _
        (noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
          (fun _ _ => trivial) g e) ρ).trans
        (canonAuthPTagQuery_prim_eval W g hg e ρ))
    (reSampR2 f R) (redQueriesIn2_reSampR2 f hR) Adv x fuel dflt

/-- Stage-2 `reSampR2` evaluation agreement for `canonAuthPrimR2`. -/
theorem reSampR2_canonAuthPrimR2_eval2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : Nat)
    (dflt : aOut.denote) :
    (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel dflt =
      (reSampR2 f R).eval2 m y fuel dflt := by
  dsimp only [canonAuthPrimR2, reSampR2, mapQueryRed2]
  rw [reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp,
    reSampC_mapQueryComp, reSampC_mapQueryComp, reSampC_mapQueryComp]
  exact mapQueryRed2_eval2 (I := reSampI pqAuthPrimIface f) _
    (fun g hg e ρ =>
      (reSampC_eval_of_noSample f _
        (noSample_canonAuthPTagQuery W
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
          (fun _ _ => trivial) g e) ρ).trans
        (canonAuthPTagQuery_prim_eval W g hg e ρ))
    (reSampR2 f R) (redQueriesIn2_reSampR2 f hR) m y fuel dflt

/-- `reSampC` evaluation agreement for `canonAuthSigDdhC`. -/
theorem reSampC_canonAuthSigDdhC_eval (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    (reSampC f (canonAuthSigDdhC W c)).eval ρ = (reSampC f c).eval ρ := by
  unfold canonAuthSigDdhC
  rw [reSampC_mapQueryComp]
  refine mapQueryComp_eval (I := reSampI pqAuthSigAndDdhIface f) _
    (fun g hg e ρ' => ?_) (reSampC f c) ((queriesIn_reSampC f _ c).mpr hR) ρ
  have hns : NoSample (canonAuthSigDdhQuery W g e) := by
    rcases g with t0 | (m | ⟨⟩)
    · exact noSample_canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ => trivial) t0 e
    · trivial
    · trivial
  refine (reSampC_eval_of_noSample f _ hns ρ').trans ?_
  have h1 := CanonComp.canonAuthSigDdhC_eval W
    (Comp.query (I := pqAuthSigAndDdhIface) g e) hg ρ'
  exact h1

/-- `reSampR` evaluation agreement for `canonAuthSigDdhR`. -/
theorem reSampR_canonAuthSigDdhR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonAuthSigDdhR W R)).eval Adv x = (reSampR f R).eval Adv x := by
  unfold canonAuthSigDdhR
  rw [reSampR_mapQueryRed]
  refine mapQueryRed_eval (I := reSampI pqAuthSigAndDdhIface f) _
    (fun g hg e ρ => ?_) (reSampR f R) (redQueriesIn_reSampR f hR) Adv x
  have hns : NoSample (canonAuthSigDdhQuery W g e) := by
    rcases g with t0 | (m | ⟨⟩)
    · exact noSample_canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ => trivial) t0 e
    · trivial
    · trivial
  refine (reSampC_eval_of_noSample f _ hns ρ).trans ?_
  have h1 := CanonComp.canonAuthSigDdhC_eval W
    (Comp.query (I := pqAuthSigAndDdhIface) g e) hg ρ
  exact h1

/-- `reSampR` evaluation agreement for `canonPrfMkR` (`32 ≤ W.prfMk.val`). -/
theorem reSampR_canonPrfMkR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val) (f : SampFn pqPrfMkIface)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (PrfMkTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonPrfMkR W R)).eval Adv x = (reSampR f R).eval Adv x := by
  unfold canonPrfMkR
  rw [reSampR_mapQueryRed]
  refine mapQueryRed_eval (I := reSampI pqPrfMkIface f) _
    (fun g hg e ρ => ?_) (reSampR f R) (redQueriesIn_reSampR f hR) Adv x
  have hns : NoSample (canonPrfMkQuery W g e) := by
    rcases g with t0 | s
    · exact noSample_canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
        (fun _ _ => trivial) t0 e
    · trivial
  refine (reSampC_eval_of_noSample f _ hns ρ).trans ?_
  have h1 := canonPrfMkC_eval W hMk (Comp.query (I := pqPrfMkIface) g e) hg ρ
  exact h1

/-- `reSampR` evaluation agreement for `canonPrfHmacR`. -/
theorem reSampR_canonPrfHmacR_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (f : SampFn pqPrfHmacIface)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (PrfHmacTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (reSampR f (canonPrfHmacR W R)).eval Adv x = (reSampR f R).eval Adv x := by
  unfold canonPrfHmacR
  rw [reSampR_mapQueryRed]
  refine mapQueryRed_eval (I := reSampI pqPrfHmacIface f) _
    (fun g hg e ρ => ?_) (reSampR f R) (redQueriesIn_reSampR f hR) Adv x
  have hns : NoSample (canonPrfHmacQuery W g e) := by
    rcases g with t0 | m
    · exact noSample_canonAuthPTagQuery W
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
        (fun _ _ => trivial) t0 e
    · trivial
  refine (reSampC_eval_of_noSample f _ hns ρ).trans ?_
  have h1 := CanonComp.canonPrfHmacC_eval W
    (Comp.query (I := pqPrfHmacIface) g e) hg ρ
  exact h1

/-! ### `RunEqD` and `RunEqD2` equivalences (plain and `reSampR` / `reSampR2`) -/

theorem reSampR2_canonAuthPrimR2_runEqD2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {Good₁ : QueryImpl PrimBaseSpec ProbComp → Prop} {Good₂ : ImplClass PrimBaseSpec}
    {YOK : rIn2.denote → Prop} (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 (AuthPTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (fuel₁ fuel₂ : Nat) (dflt : aOut.denote) :
    RunEqD2 Good₁ Good₂ YOK
      ((reSampR2 f (canonAuthPrimR2 W R)).eval1 Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel₂ dflt)
      ((reSampR2 f R).eval1 Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f R).eval2 m y fuel₂ dflt) := by
  have h1 := reSampR2_canonAuthPrimR2_eval1 W f R hR Adv x fuel₁ dflt
  have h2 : (fun m y => (reSampR2 f (canonAuthPrimR2 W R)).eval2 m y fuel₂ dflt) =
      (fun m y => (reSampR2 f R).eval2 m y fuel₂ dflt) :=
    funext fun m => funext fun y => reSampR2_canonAuthPrimR2_eval2 W f R hR m y fuel₂ dflt
  dsimp only [reSampR2, canonAuthPrimR2, mapQueryRed2] at h1 h2 ⊢
  rw [h1, h2]
  exact RunEqD2.refl _ _

end ReSampEval

/-! ## 3. AST size, node, `opW`, additive `totalCost`, and `< 2 ^ 64` `ramDescH` bounds -/

section SizeAndCost

/-! ### `reSamp` invariance for `dsl*Size`, `compSize`, `compNodes`, and `*OpW` -/

@[simp] theorem dslCompSize_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    dslCompSize (reSampC f c) = dslCompSize c := by
  induction c <;> simp_all [reSampC, dslCompSize] <;> rfl

@[simp] theorem dslRedSize_reSampR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) :
    dslRedSize (reSampR f R) = dslRedSize R := by
  simp [dslRedSize, reSampR]

@[simp] theorem dslRed2Size_reSampR2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    dslRed2Size (reSampR2 f R) = dslRed2Size R := by
  simp [dslRed2Size, reSampR2]

@[simp] theorem compSize_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSize (reSampC f c) = compSize c := by
  induction c <;> simp_all [reSampC, compSize] <;> rfl

@[simp] theorem compNodes_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by
  induction c <;> simp_all [reSampC, compNodes] <;> rfl

@[simp] theorem compOpW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    compOpW opW (reSampC f c) = compOpW opW c := by
  induction c <;> simp_all [reSampC, compOpW] <;> rfl

@[simp] theorem redOpW_reSampR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → Nat) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    redOpW opW (reSampR f R) = redOpW opW R := by
  simp [redOpW, reSampR]

@[simp] theorem red2OpW_reSampR2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → Nat) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    red2OpW opW (reSampR2 f R) = red2OpW opW R := by
  simp [red2OpW, reSampR2]

/-! ### Generic linear `dslCompSize`, `Comp.size`, and `compNodes` bounds for `mapQueryComp` -/

/-! ### Helper size/node bounds on `widenPBE`, `widen*Dom`, `canonSaltE`, `canonAuthPTagQuery` -/

@[simp] private theorem exprNodes_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : exprNodes (castPB h e) = exprNodes e := by
  cases h; rfl

@[simp] private theorem exprOpW_castPB {opW : AtomicPureOp → Nat} {Γ : List (Ty pqAtomicSig)}
    {a b : ℕ+} (h : a = b) (e : Expr pqAtomicOps Γ (PBT a)) :
    exprOpW opW (castPB h e) = exprOpW opW e := by
  cases h; rfl

@[simp] private theorem widenSigDom_self (m : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    widenSigDom m m e = e := by simp [widenSigDom]

@[simp] private theorem widenSpqrRecvDom_self (c : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    widenSpqrRecvDom c c e = e := by simp [widenSpqrRecvDom]

@[simp] private theorem widenDmkDom_self (s : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    widenDmkDom s s e = e := by simp [widenDmkDom]

@[simp] private theorem widenAeadDom_self (a b : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    widenAeadDom a b a b e = e := by simp [widenAeadDom]

/-! ### Exported AST size & node bounds for all four `canon*` normalizers -/

/-! ### Tag-width upper-bound predicates, `compOpW`/`redOpW`/`red2OpW`, and `1× totalCost` bounds -/

/-- Upper bound `B` on every slot of `W : CanonWidths`. -/
@[expose] def CanonWidthsMax (W : CanonWidths) (B : Nat) : Prop :=
  W.sig.val ≤ B ∧ W.hkdf.val ≤ B ∧ W.spqrP.val ≤ B ∧ W.spqrC.val ≤ B ∧ W.spqrRecvC.val ≤ B ∧
  W.dmk.val ≤ B ∧ W.encA.val ≤ B ∧ W.encM.val ≤ B ∧ W.encC.val ≤ B ∧ W.decA.val ≤ B ∧
  W.decC.val ≤ B ∧ W.decM.val ≤ B ∧ W.prfMk.val ≤ B ∧ W.hmac.val ≤ B

theorem tightWidths_max32768 : CanonWidthsMax tightWidths 32768 := by
  unfold CanonWidthsMax; decide

/-- Upper bound `B` on every `ℕ+` parameter of an `AuthPTag`. -/
@[expose] def AuthPTagMax (B : Nat) : AuthPTag → Prop
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => True
  | .inl (.sigSign m) => m.val ≤ B
  | .inl (.sigVerify m) => m.val ≤ B
  | .inl (.hkdfDerive96 m) => m.val ≤ B
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => True
  | .inr (.spqrInitSend p c) => p.val ≤ B ∧ c.val ≤ B
  | .inr (.spqrInitRecv p c) => p.val ≤ B ∧ c.val ≤ B
  | .inr (.deriveMsgKeys s) => s.val ≤ B
  | .inr (.aeadEnc a m c) => a.val ≤ B ∧ m.val ≤ B ∧ c.val ≤ B
  | .inr (.aeadDec a c m) => a.val ≤ B ∧ c.val ≤ B ∧ m.val ≤ B

@[expose] def AuthSigDdhTagMax (B : Nat) : pqAuthSigAndDdhIface.Tag → Prop
  | .inl t => AuthPTagMax B t
  | .inr (.inl m) => m.val ≤ B
  | .inr (.inr ()) => True

@[expose] def PrfMkTagMax (B : Nat) : pqPrfMkIface.Tag → Prop
  | .inl t => AuthPTagMax B t
  | .inr s => s.val ≤ B

@[expose] def PrfHmacTagMax (B : Nat) : pqPrfHmacIface.Tag → Prop
  | .inl t => AuthPTagMax B t
  | .inr m => m.val ≤ B

/-! ### Exact `1× totalCost + totalQueries` additive cost bounds -/

/-- **Generic additive query-overhead bound (`Comp`):** if each rewritten query node `fQ g e` adds
at most `δ g` over `(Comp.query g e).cost`, then `(mapQueryComp fQ c).cost ≤ c.cost + c.queries δ 0`. -/
theorem mapQueryComp_cost_le_add_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} (δ : I.Tag → Nat)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
        (fQ g e).cost ≤ (Comp.query g e).cost + δ g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c →
      (mapQueryComp (fun g e => fQ g e) c).cost ≤ c.cost + c.queries δ (fun _ => 0)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => by simp only [mapQueryComp, Comp.queries]; omega
  | _, _, .query g e, hg => hfQ g hg e
  | _, _, .bind c k, h => by
      have hc := mapQueryComp_cost_le_add_queries δ fQ hfQ c h.1
      have hk := mapQueryComp_cost_le_add_queries δ fQ hfQ k h.2
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .ite _ c d, h => by
      have hc := mapQueryComp_cost_le_add_queries δ fQ hfQ c h.1
      have hd := mapQueryComp_cost_le_add_queries δ fQ hfQ d h.2
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .caseOpt _ n s, h => by
      have hn := mapQueryComp_cost_le_add_queries δ fQ hfQ n h.1
      have hs := mapQueryComp_cost_le_add_queries δ fQ hfQ s h.2
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .caseSum _ l r, h => by
      have hl := mapQueryComp_cost_le_add_queries δ fQ hfQ l h.1
      have hr := mapQueryComp_cost_le_add_queries δ fQ hfQ r h.2
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .iter m e body, hb => by
      have h1 := mapQueryComp_cost_le_add_queries δ fQ hfQ body hb
      have hm : m * ((mapQueryComp (fun g e => fQ g e) body).cost + 1) ≤
          m * (body.cost + 1) + m * body.queries δ (fun _ => 0) := by
        calc m * ((mapQueryComp (fun g e => fQ g e) body).cost + 1)
            ≤ m * (body.cost + body.queries δ (fun _ => 0) + 1) :=
              Nat.mul_le_mul_left m (by omega)
          _ = m * (body.cost + 1) + m * body.queries δ (fun _ => 0) := by ring
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .findM K l p, hp | _, _, .anyM K l p, hp | _, _, .mapM K l p, hp => by
      have h1 := mapQueryComp_cost_le_add_queries δ fQ hfQ p hp
      have hm : K * ((mapQueryComp (fun g e => fQ g e) p).cost + 1) ≤
          K * (p.cost + 1) + K * p.queries δ (fun _ => 0) := by
        calc K * ((mapQueryComp (fun g e => fQ g e) p).cost + 1)
            ≤ K * (p.cost + p.queries δ (fun _ => 0) + 1) :=
              Nat.mul_le_mul_left K (by omega)
          _ = K * (p.cost + 1) + K * p.queries δ (fun _ => 0) := by ring
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .consumeFirstM K l p mk, hp => by
      have h1 := mapQueryComp_cost_le_add_queries δ fQ hfQ p hp
      have hm : K * ((mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1) ≤
          K * (p.cost + mk.cost + 1) + K * p.queries δ (fun _ => 0) := by
        calc K * ((mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1)
            ≤ K * (p.cost + p.queries δ (fun _ => 0) + mk.cost + 1) :=
              Nat.mul_le_mul_left K (by omega)
          _ = K * (p.cost + mk.cost + 1) + K * p.queries δ (fun _ => 0) := by ring
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega
  | _, _, .foldM K l z f, hf => by
      have h1 := mapQueryComp_cost_le_add_queries δ fQ hfQ f hf
      have hm : K * ((mapQueryComp (fun g e => fQ g e) f).cost + 1) ≤
          K * (f.cost + 1) + K * f.queries δ (fun _ => 0) := by
        calc K * ((mapQueryComp (fun g e => fQ g e) f).cost + 1)
            ≤ K * (f.cost + f.queries δ (fun _ => 0) + 1) :=
              Nat.mul_le_mul_left K (by omega)
          _ = K * (f.cost + 1) + K * f.queries δ (fun _ => 0) := by ring
      simp only [mapQueryComp, Comp.cost, Comp.queries]; omega

/-! ### `< 2 ^ 64` `ramDescH` closure up to `s ≤ 2 ^ 29` and `τ ≤ 63` (covering `τ = 2` and `τ = 7`) -/

private theorem bits_ledger_29_63 : bits (2 ^ 29 + 63 + 1) = 30 := by
  have e29 : (2 : Nat) ^ 29 = 536870912 := by norm_num
  have e30 : (2 : Nat) ^ (29 + 1) = 1073741824 := by norm_num
  unfold bits
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 29) (by rw [e29]; omega) (by rw [e29, e30]; omega)]

/-- **Numeric `< 2 ^ 64` closure for normalized PQXDH reductions (`s ≤ 2 ^ 29`, `τ ≤ 63`,
`w ≤ 192`, `extra ≤ 2 ^ 60`):** since `dslRedSize (canon*R tightWidths R) ≤ 12 * dslRedSize R ≤
12 * 2 ^ 25 ≤ 2 ^ 29`, and `Desc.lean` instantiates `τ = 2` or `τ = 7 ≤ 63`, `ramDescH s τ w +
extra < 2 ^ 64` holds with `> 1.3 × 10 ^ 19` bits of headroom. -/
theorem ramDescH_add_lt_two_pow_64_29 {s τ w extra : Nat} (hs : s ≤ 2 ^ 29) (hτ : τ ≤ 63)
    (hw : w ≤ 192) (hex : extra ≤ 2 ^ 60) :
    ramDescH s τ w + extra < 2 ^ 64 := by
  have h1 := ramDescH_mono hs hτ hw
  have h2 : ramDescH (2 ^ 29) 63 192 + 2 ^ 60 < 2 ^ 64 := by
    unfold ramDescH
    rw [bits_ledger_29_63]
    norm_num
  omega

end SizeAndCost

/-! ## 4. Unconditional `RedQueriesIn` / `RedQueriesIn2` at `tightWidths` for all 10 PQXDH reductions -/

section PqxdhTightQueriesIn

/-- Combined boolean check `AuthPTagInRange tightWidths t ∧ AuthPTagMax 32768 t` (atomic goal for
`qin_tac`'s goal cache, closed by `decide`). -/
def tightAuthPTagB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.sigVerify m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val ∧ m.val ≤ 32768)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ c.val ≤ tightWidths.spqrRecvC.val ∧
        p.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val ∧ s.val ≤ 32768)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val ∧ a.val ≤ 32768 ∧ m.val ≤ 32768 ∧ c.val ≤ 32768)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val ∧ a.val ≤ 32768 ∧ c.val ≤ 32768 ∧ m.val ≤ 32768)

def tightPTagB (t : PTag) : Bool := tightAuthPTagB (.inl t)

def tightSigDdhTagB : pqSigAndDdhIface.Tag → Bool
  | .inl t => tightAuthPTagB (.inl t)
  | .inr (.inl m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inr (.inr ()) => true

def tightAuthSigDdhTagB : pqAuthSigAndDdhIface.Tag → Bool
  | .inl t => tightAuthPTagB t
  | .inr (.inl m) => decide (m.val ≤ tightWidths.sig.val ∧ m.val ≤ 32768)
  | .inr (.inr ()) => true

def tightPrfMkTagB : pqPrfMkIface.Tag → Bool
  | .inl t => tightAuthPTagB t
  | .inr s => decide (s.val ≤ 32768)

def tightPrfHmacTagB : pqPrfHmacIface.Tag → Bool
  | .inl t => tightAuthPTagB t
  | .inr m => decide (m.val ≤ tightWidths.hmac.val ∧ m.val ≤ 32768)

@[expose] def TightAuthPTag (t : AuthPTag) : Prop := tightAuthPTagB t = true
@[expose] def TightPTag (t : PTag) : Prop := tightPTagB t = true
@[expose] def TightSigDdhTag (g : pqSigAndDdhIface.Tag) : Prop := tightSigDdhTagB g = true
@[expose] def TightAuthSigDdhTag (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  tightAuthSigDdhTagB g = true
@[expose] def TightPrfMkTag (g : pqPrfMkIface.Tag) : Prop := tightPrfMkTagB g = true
@[expose] def TightPrfHmacTag (g : pqPrfHmacIface.Tag) : Prop := tightPrfHmacTagB g = true

instance (t : AuthPTag) : Decidable (TightAuthPTag t) :=
  inferInstanceAs (Decidable (tightAuthPTagB t = true))

instance (t : PTag) : Decidable (TightPTag t) :=
  inferInstanceAs (Decidable (tightPTagB t = true))

instance (g : pqSigAndDdhIface.Tag) : Decidable (TightSigDdhTag g) :=
  inferInstanceAs (Decidable (tightSigDdhTagB g = true))

instance (g : pqAuthSigAndDdhIface.Tag) : Decidable (TightAuthSigDdhTag g) :=
  inferInstanceAs (Decidable (tightAuthSigDdhTagB g = true))

instance (g : pqPrfMkIface.Tag) : Decidable (TightPrfMkTag g) :=
  inferInstanceAs (Decidable (tightPrfMkTagB g = true))

instance (g : pqPrfHmacIface.Tag) : Decidable (TightPrfHmacTag g) :=
  inferInstanceAs (Decidable (tightPrfHmacTagB g = true))

theorem TightAuthPTag.inRange {t : AuthPTag} (h : TightAuthPTag t) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagInRange] at h ⊢ <;>
      first | trivial | exact h.1
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagInRange] at h ⊢ <;>
      first | trivial | exact h.1 | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem TightAuthPTag.max32768 {t : AuthPTag} (h : TightAuthPTag t) :
    AuthPTagMax 32768 t := by
  rcases t with t | t
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagMax] at h ⊢ <;>
      first | trivial | exact h.2
  · cases t <;> simp only [TightAuthPTag, tightAuthPTagB, decide_eq_true_eq,
      AuthPTagMax] at h ⊢ <;>
      first | trivial | exact h.2 | exact ⟨h.2.2.1, h.2.2.2⟩ |
        exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem TightAuthSigDdhTag.inRange {g : pqAuthSigAndDdhIface.Tag} (h : TightAuthSigDdhTag g) :
    AuthSigDdhTagInRange tightWidths g := by
  rcases g with t | (m | ⟨⟩)
  · exact TightAuthPTag.inRange h
  · simp only [TightAuthSigDdhTag, tightAuthSigDdhTagB, decide_eq_true_eq] at h
    exact h.1
  · trivial

theorem TightAuthSigDdhTag.max32768 {g : pqAuthSigAndDdhIface.Tag} (h : TightAuthSigDdhTag g) :
    AuthSigDdhTagMax 32768 g := by
  rcases g with t | (m | ⟨⟩)
  · exact TightAuthPTag.max32768 h
  · simp only [TightAuthSigDdhTag, tightAuthSigDdhTagB, decide_eq_true_eq] at h
    exact h.2
  · trivial

theorem TightPrfMkTag.inRange {g : pqPrfMkIface.Tag} (h : TightPrfMkTag g) :
    PrfMkTagInRange tightWidths g := by
  rcases g with t | _
  · exact TightAuthPTag.inRange h
  · trivial

theorem TightPrfMkTag.max32768 {g : pqPrfMkIface.Tag} (h : TightPrfMkTag g) :
    PrfMkTagMax 32768 g := by
  rcases g with t | s
  · exact TightAuthPTag.max32768 h
  · simp only [TightPrfMkTag, tightPrfMkTagB, decide_eq_true_eq] at h
    exact h

theorem TightPrfHmacTag.inRange {g : pqPrfHmacIface.Tag} (h : TightPrfHmacTag g) :
    PrfHmacTagInRange tightWidths g := by
  rcases g with t | m
  · exact TightAuthPTag.inRange h
  · simp only [TightPrfHmacTag, tightPrfHmacTagB, decide_eq_true_eq] at h
    exact h.1

theorem TightPrfHmacTag.max32768 {g : pqPrfHmacIface.Tag} (h : TightPrfHmacTag g) :
    PrfHmacTagMax 32768 g := by
  rcases g with t | m
  · exact TightAuthPTag.max32768 h
  · simp only [TightPrfHmacTag, tightPrfHmacTagB, decide_eq_true_eq] at h
    exact h.2

private theorem redQueriesIn_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : CostedReduction O I G Cd rIn aIn aOut out} (h : RedQueriesIn U R) :
    RedQueriesIn V R :=
  ⟨QueriesIn.mono hUV _ h.init, QueriesIn.mono hUV _ h.handle, QueriesIn.mono hUV _ h.finish⟩

private theorem redQueriesIn2_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out} (h : RedQueriesIn2 U R) :
    RedQueriesIn2 V R :=
  ⟨QueriesIn.mono hUV _ h.init, QueriesIn.mono hUV _ h.handlePre, QueriesIn.mono hUV _ h.chDone,
   QueriesIn.mono hUV _ h.resume, QueriesIn.mono hUV _ h.handlePost, QueriesIn.mono hUV _ h.finish⟩

private theorem queriesIn_pqPrimToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface Γ t} (h : QueriesIn TightPTag c) :
    QueriesIn TightAuthPTag (pqPrimToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem redQueriesIn2_pqPrimToAuthR2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out}
    (h : RedQueriesIn2 TightPTag R) :
    RedQueriesIn2 TightAuthPTag (pqPrimToAuthR2 R) :=
  ⟨queriesIn_pqPrimToAuthC h.init, queriesIn_pqPrimToAuthC h.handlePre,
   queriesIn_pqPrimToAuthC h.chDone, queriesIn_pqPrimToAuthC h.resume,
   queriesIn_pqPrimToAuthC h.handlePost, queriesIn_pqPrimToAuthC h.finish⟩

private theorem queriesIn_pqSigDdhToAuthC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t} (h : QueriesIn TightSigDdhTag c) :
    QueriesIn TightAuthSigDdhTag (pqSigDdhToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with t0 | (m | ⟨⟩) <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem redQueriesIn_pqSigDdhToAuthR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out}
    (h : RedQueriesIn TightSigDdhTag R) :
    RedQueriesIn TightAuthSigDdhTag (pqSigDdhToAuthR R) :=
  ⟨queriesIn_pqSigDdhToAuthC h.init, queriesIn_pqSigDdhToAuthC h.handle,
   queriesIn_pqSigDdhToAuthC h.finish⟩

/-! ### Structural walker tactics for `Tight*Tag` -/

macro "qin_tight" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals decide))

syntax "qin_tight_h" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| qin_tight_h [$ls,*]) => `(tactic| (
    qin_tac [$ls,*, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
      Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
    all_goals decide))

/-! ### 4a. `KeyInd` reductions (`sig`, `gdh`, `shcr` — unhoisted, hoisted `H`, and `ToAuth`) -/

section KeyInd

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (fgKeyInd1KeyGapDhKindAtomicProg gdh1KeyKindFinishC gdh1KeyKindHandleC gdh1KeyKindInitC
   shcrKeyInd1KeyKindAtomicProg sig1KeyKindFinishC sig1KeyKindHandleC sig1KeyKindInitC
   sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH
   shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)

variable (S : Setup) (b : QueryBudget)

private theorem sigK_init_tight : QueriesIn TightSigDdhTag (sig1KeyKindInitC S b) := by qin_tight
private theorem sigK_finish_tight : QueriesIn TightSigDdhTag sig1KeyKindFinishC := by qin_tight
private theorem sigKH_handle_tight : QueriesIn TightSigDdhTag (sig1KeyKindHandleCH S b) := by
  qin_tight

private theorem gdhK_init_tight : QueriesIn TightSigDdhTag (gdh1KeyKindInitC S b) := by qin_tight
private theorem gdhKH_handle_tight : QueriesIn TightSigDdhTag (gdh1KeyKindHandleCH S b) := by
  qin_tight
private theorem gdhKH_finish_tight : QueriesIn TightSigDdhTag (gdh1KeyKindFinishCH S b) := by
  qin_tight

theorem sigKH_tight : RedQueriesIn TightSigDdhTag (sigKeyInd1KeyKindAtomicProgH S b) :=
  ⟨sigK_init_tight S b, sigKH_handle_tight S b, sigK_finish_tight⟩

theorem gdhKH_tight : RedQueriesIn TightSigDdhTag (fgKeyInd1KeyGapDhKindAtomicProgH S b) :=
  ⟨gdhK_init_tight S b, gdhKH_handle_tight S b, gdhKH_finish_tight S b⟩

theorem sigKH_toAuth_tight :
    RedQueriesIn TightAuthSigDdhTag (pqSigDdhToAuthR (sigKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn_pqSigDdhToAuthR (sigKH_tight S b)

theorem gdhKH_toAuth_tight :
    RedQueriesIn TightAuthSigDdhTag (pqSigDdhToAuthR (fgKeyInd1KeyGapDhKindAtomicProgH S b)) :=
  redQueriesIn_pqSigDdhToAuthR (gdhKH_tight S b)

theorem sigKH_toAuth_inRange :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (sigKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn_mono (fun _ => TightAuthSigDdhTag.inRange) (sigKH_toAuth_tight S b)

theorem gdhKH_toAuth_inRange :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (fgKeyInd1KeyGapDhKindAtomicProgH S b)) :=
  redQueriesIn_mono (fun _ => TightAuthSigDdhTag.inRange) (gdhKH_toAuth_tight S b)

private theorem shcrK_init_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).init := by qin_tight
private theorem shcrK_handlePre_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).handlePre := by qin_tight
private theorem shcrK_chDone_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).chDone := by qin_tight
private theorem shcrK_resume_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).resume := by qin_tight
private theorem shcrK_handlePost_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).handlePost := by qin_tight
private theorem shcrK_finish_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProg S b).finish := by qin_tight

private theorem shcrKH_handlePre_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).handlePre := by qin_tight
private theorem shcrKH_resume_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).resume := by qin_tight
private theorem shcrKH_handlePost_tight :
    QueriesIn TightPTag (shcrKeyInd1KeyKindAtomicProgH S b).handlePost := by qin_tight

theorem shcrK_tight : RedQueriesIn2 TightPTag (shcrKeyInd1KeyKindAtomicProg S b) :=
  ⟨shcrK_init_tight S b, shcrK_handlePre_tight S b, shcrK_chDone_tight S b,
   shcrK_resume_tight S b, shcrK_handlePost_tight S b, shcrK_finish_tight S b⟩

theorem shcrKH_tight : RedQueriesIn2 TightPTag (shcrKeyInd1KeyKindAtomicProgH S b) :=
  ⟨shcrK_init_tight S b, shcrKH_handlePre_tight S b, shcrK_chDone_tight S b,
   shcrKH_resume_tight S b, shcrKH_handlePost_tight S b, shcrK_finish_tight S b⟩

theorem shcrK_toAuth_tight :
    RedQueriesIn2 TightAuthPTag (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) :=
  redQueriesIn2_pqPrimToAuthR2 (shcrK_tight S b)

theorem shcrKH_toAuth_tight :
    RedQueriesIn2 TightAuthPTag (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn2_pqPrimToAuthR2 (shcrKH_tight S b)

theorem shcrK_toAuth_inRange :
    RedQueriesIn2 (AuthPTagInRange tightWidths)
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) :=
  redQueriesIn2_mono (fun _ => TightAuthPTag.inRange) (shcrK_toAuth_tight S b)

theorem shcrKH_toAuth_inRange :
    RedQueriesIn2 (AuthPTagInRange tightWidths)
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProgH S b)) :=
  redQueriesIn2_mono (fun _ => TightAuthPTag.inRange) (shcrKH_toAuth_tight S b)

end KeyInd

/-! ### 4b. `Auth` `sig`, `gdh`, `shcr`, and `cpa` reductions (unhoisted and hoisted `H`) -/

section AuthSigGdhShcrCpa

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH shcrAuth1KeyKindProgH)

variable (S : Setup) (b : QueryBudget)

private theorem a1s2_init_tight :
    QueriesIn TightAuthSigDdhTag (a1s2KindProg S b).init := by qin_tight
private theorem a1s2_finish_tight :
    QueriesIn TightAuthSigDdhTag (a1s2KindProg S b).finish := by qin_tight
private theorem a1s2H_handle_tight :
    QueriesIn TightAuthSigDdhTag (a1s2KindHandleH S b) := by qin_tight

private theorem a1g2_init_tight :
    QueriesIn TightAuthSigDdhTag (a1g2KindProg S b).init := by qin_tight
private theorem a1g2_finish_tight :
    QueriesIn TightAuthSigDdhTag (a1g2KindProg S b).finish := by qin_tight
private theorem a1g2H_handle_tight :
    QueriesIn TightAuthSigDdhTag (a1g2KindHandleH S b) := by qin_tight

theorem a1s2H_tight : RedQueriesIn TightAuthSigDdhTag (a1s2KindProgH S b) :=
  ⟨a1s2_init_tight S b, a1s2H_handle_tight S b, a1s2_finish_tight S b⟩

theorem a1g2H_tight : RedQueriesIn TightAuthSigDdhTag (a1g2KindProgH S b) :=
  ⟨a1g2_init_tight S b, a1g2H_handle_tight S b, a1g2_finish_tight S b⟩

theorem a1s2H_inRange : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1s2KindProgH S b) :=
  redQueriesIn_mono (fun _ => TightAuthSigDdhTag.inRange) (a1s2H_tight S b)

theorem a1g2H_inRange : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2KindProgH S b) :=
  redQueriesIn_mono (fun _ => TightAuthSigDdhTag.inRange) (a1g2H_tight S b)

private theorem shcrAH_init_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).init := by qin_tight
private theorem shcrAH_handlePre_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).handlePre := by qin_tight
private theorem shcrAH_chDone_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).chDone := by qin_tight
private theorem shcrAH_resume_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).resume := by qin_tight
private theorem shcrAH_handlePost_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).handlePost := by qin_tight
private theorem shcrAH_finish_tight :
    QueriesIn TightAuthPTag (shcrAuth1KeyKindProgH S b).finish := by qin_tight

theorem shcrAH_tight : RedQueriesIn2 TightAuthPTag (shcrAuth1KeyKindProgH S b) :=
  ⟨shcrAH_init_tight S b, shcrAH_handlePre_tight S b, shcrAH_chDone_tight S b,
   shcrAH_resume_tight S b, shcrAH_handlePost_tight S b, shcrAH_finish_tight S b⟩

theorem shcrAH_inRange : RedQueriesIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => TightAuthPTag.inRange) (shcrAH_tight S b)

theorem shcrAH_max32768 : RedQueriesIn2 (AuthPTagMax 32768) (shcrAuth1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => TightAuthPTag.max32768) (shcrAH_tight S b)

private theorem cpaH_init_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).init := by qin_tight
private theorem cpaH_handlePre_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).handlePre := by qin_tight
private theorem cpaH_chDone_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).chDone := by qin_tight
private theorem cpaH_resume_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).resume := by qin_tight
private theorem cpaH_handlePost_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).handlePost := by qin_tight
private theorem cpaH_finish_tight :
    QueriesIn TightAuthPTag (aeadCpa1KeyKindProgH S b).finish := by qin_tight

theorem cpaH_tight : RedQueriesIn2 TightAuthPTag (aeadCpa1KeyKindProgH S b) :=
  ⟨cpaH_init_tight S b, cpaH_handlePre_tight S b, cpaH_chDone_tight S b,
   cpaH_resume_tight S b, cpaH_handlePost_tight S b, cpaH_finish_tight S b⟩

theorem cpaH_inRange : RedQueriesIn2 (AuthPTagInRange tightWidths) (aeadCpa1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => TightAuthPTag.inRange) (cpaH_tight S b)

end AuthSigGdhShcrCpa

/-! ### 4c. `Auth` PRF reductions (`ck`, `mk`, `int` — unhoisted and hoisted `H`) -/

section AuthPrf

open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext recvQTy authHybridStateTy idealShadowTy recvFinishTagTy recvFinishResTy preKeyMsgTy
   preparedAuthRecvTy drKeyTy prfMkCoreTy authMkSaltCacheTy msgKeysTy prepareAuthHybridRecvC
   prepareAuthHybridRecvHC recvFinishTagRunC finishAuthRecvCkC finishAuthRecvMkC
   finishRecvUnmatchedMkPreC v bindV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)

private abbrev PAuTight : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e,
    QueriesIn TightAuthPTag (tlAuthPrim.mapQuery (Γ := Γ') g e)

private abbrev PMkTight : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag → Prop := fun g =>
  ∀ (Γ' : List (Ty pqAtomicSig)) e,
    QueriesIn TightPrfMkTag
      (tlPrfMk.mapQuery (Γ := Γ') (Sum.inl g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) e)

section RecvTightHelpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

private theorem auH_prep_tight (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PAuTight (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem mkH_prep_tight (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkTight (prepareAuthHybridRecvHC (Δ := Δ) S K opk hst x sh) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem au_rft_tight (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PAuTight (recvFinishTagRunC S K tag res?) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem mk_rft_tight (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    QueriesIn PMkTight (recvFinishTagRunC S K tag res?) := by
  qin_tight_h [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename]

private theorem au_finCk_tight (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PAuTight (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p) := by
  qin_tight_h [au_rft_tight]

private theorem mk_finMk_tight (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    QueriesIn PMkTight (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks) := by
  qin_tight_h [mk_rft_tight]

private theorem mk_finUnm_tight (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy)
    (prep : Var Γ₃ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rSlot rc' : Expr pqxdhOps Δ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    QueriesIn PMkTight
      (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc') := by
  qin_tight_h [mk_rft_tight]

end RecvTightHelpers

section UnhoistedPrf

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (authMkRecvPreKB authMkSendPreKB hmRecvKC hmSendKC prfCk1KeyKindProg prfCkKindHandleC
   prfHmac1KeyKindProg prfHmacKindHandleC prfMkKindHandleC prfMsgKeys1KeyKindProg)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
  (ckRecvArm ckSendArm hmOnlineArm mkOnlineArm)

variable (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

end UnhoistedPrf

section HoistedPrf

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (authMkRecvPreKB authMkSendPreKB hmRecvKC hmSendKC prfCk1KeyKindProgH prfCkKindHandleC
   prfHmac1KeyKindProgH prfHmacKindHandleC prfMkKindHandleC prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
  (ckRecvArm ckSendArm hmOnlineArm mkOnlineArm)

variable (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

private theorem ckH_send_tight (opk : Bool) : QueriesIn TightAuthPTag (ckSendArm S F opk) := by
  qin_tight
private theorem ckH_recv_tight (opk : Bool) : QueriesIn TightAuthPTag (ckRecvArm S F opk) := by
  qin_tight_h [auH_prep_tight, au_rft_tight, au_finCk_tight]
private theorem ckH_handle_tight : QueriesIn TightAuthPTag (prfCkKindHandleC S F) := by
  unfold prfCkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (ckH_send_tight S F true) (ckH_send_tight S F false)
    (ckH_recv_tight S F true) (ckH_recv_tight S F false) ?_ ?_ ?_ ?_ <;> qin_tight
private theorem ckH_init_tight : QueriesIn TightAuthPTag (prfCk1KeyKindProgH S b).init := by
  qin_tight
private theorem ckH_finish_tight : QueriesIn TightAuthPTag (prfCk1KeyKindProgH S b).finish := by
  qin_tight

theorem ckH_tight : RedQueriesIn TightAuthPTag (prfCk1KeyKindProgH S b) :=
  ⟨ckH_init_tight S b, ckH_handle_tight S _, ckH_finish_tight S b⟩

private theorem mkH_sendT_tight :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro true core x sh)) := by
  qin_tight
private theorem mkH_sendF_tight :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro false core x sh)) := by
  qin_tight
private theorem mkH_recvT_tight :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh =>
        bindV (authMkRecvPreKB S F.K_on F.K_ro true core x sh) fun r =>
        .ret (.pair (v r) (v sh)))) := by
  qin_tight_h [mkH_prep_tight, mk_rft_tight, mk_finUnm_tight, mk_finMk_tight]
private theorem mkH_recvF_tight :
    QueriesIn TightPrfMkTag
      (mkOnlineArm S F (fun core x sh =>
        bindV (authMkRecvPreKB S F.K_on F.K_ro false core x sh) fun r =>
        .ret (.pair (v r) (v sh)))) := by
  qin_tight_h [mkH_prep_tight, mk_rft_tight, mk_finUnm_tight, mk_finMk_tight]
private theorem mkH_handle_tight : QueriesIn TightPrfMkTag (prfMkKindHandleC S F) := by
  unfold prfMkKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (mkH_sendT_tight S F) (mkH_sendF_tight S F)
    (mkH_recvT_tight S F) (mkH_recvF_tight S F) ?_ ?_ ?_ ?_ <;> qin_tight
private theorem mkH_init_tight : QueriesIn TightPrfMkTag (prfMsgKeys1KeyKindProgH S b).init := by
  qin_tight
private theorem mkH_finish_tight :
    QueriesIn TightPrfMkTag (prfMsgKeys1KeyKindProgH S b).finish := by
  qin_tight

theorem mkH_tight : RedQueriesIn TightPrfMkTag (prfMsgKeys1KeyKindProgH S b) :=
  ⟨mkH_init_tight S b, mkH_handle_tight S _, mkH_finish_tight S b⟩

private theorem hmH_sendT_tight :
    QueriesIn TightPrfHmacTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_tight
private theorem hmH_sendF_tight :
    QueriesIn TightPrfHmacTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_tight
private theorem hmH_recvT_tight :
    QueriesIn TightPrfHmacTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_tight
private theorem hmH_recvF_tight :
    QueriesIn TightPrfHmacTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_tight
private theorem hmH_handle_tight : QueriesIn TightPrfHmacTag (prfHmacKindHandleC S F) := by
  unfold prfHmacKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hmH_sendT_tight S F) (hmH_sendF_tight S F)
    (hmH_recvT_tight S F) (hmH_recvF_tight S F) ?_ ?_ ?_ ?_ <;> qin_tight
private theorem hmH_init_tight : QueriesIn TightPrfHmacTag (prfHmac1KeyKindProgH S b).init := by
  qin_tight
private theorem hmH_finish_tight :
    QueriesIn TightPrfHmacTag (prfHmac1KeyKindProgH S b).finish := by
  qin_tight

theorem hmH_tight : RedQueriesIn TightPrfHmacTag (prfHmac1KeyKindProgH S b) :=
  ⟨hmH_init_tight S b, hmH_handle_tight S _, hmH_finish_tight S b⟩

theorem ckH_inRange : RedQueriesIn (AuthPTagInRange tightWidths) (prfCk1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => TightAuthPTag.inRange) (ckH_tight S b)

theorem mkH_inRange : RedQueriesIn (PrfMkTagInRange tightWidths) (prfMsgKeys1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => TightPrfMkTag.inRange) (mkH_tight S b)

theorem hmH_inRange : RedQueriesIn (PrfHmacTagInRange tightWidths) (prfHmac1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => TightPrfHmacTag.inRange) (hmH_tight S b)

end HoistedPrf

end AuthPrf

/-! ### 4d. Ready-to-apply unconditional `reSampR` / `reSampR2` `.eval` equalities at `tightWidths` -/

section ReadyEval

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)

variable (S : Setup) (b : QueryBudget)

theorem reSampR2_canon_shcrK_eval1 (f : SampFn pqAuthPrimIface) (Adv x fuel dflt) :
    (reSampR2 f (canonAuthPrimR2 tightWidths
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))).eval1 Adv x fuel dflt =
      (reSampR2 f (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))).eval1 Adv x fuel dflt :=
  reSampR2_canonAuthPrimR2_eval1 tightWidths f
    (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) (shcrK_toAuth_inRange S b) Adv x fuel dflt

theorem reSampR2_canon_shcrK_eval2 (f : SampFn pqAuthPrimIface) (m y fuel dflt) :
    (reSampR2 f (canonAuthPrimR2 tightWidths
      (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))).eval2 m y fuel dflt =
      (reSampR2 f (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b))).eval2 m y fuel dflt :=
  reSampR2_canonAuthPrimR2_eval2 tightWidths f
    (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) (shcrK_toAuth_inRange S b) m y fuel dflt

theorem reSampR2_canon_cpaH_runEqD2 {Good₁ : QueryImpl PrimBaseSpec ProbComp → Prop}
    {Good₂ : ImplClass PrimBaseSpec} {YOK : Option _root_.SignalPqxdh.Bytes → Prop}
    (f : SampFn pqAuthPrimIface)
    (Adv : Unit → OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool) (x : Unit)
    (fuel₁ fuel₂ : Nat) (dflt : Bool) :
    RunEqD2 Good₁ Good₂ YOK
      ((reSampR2 f (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))).eval1
        Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))).eval2
        m y fuel₂ dflt)
      ((reSampR2 f (aeadCpa1KeyKindProgH S b)).eval1 Adv x fuel₁ dflt)
      (fun m y => (reSampR2 f (aeadCpa1KeyKindProgH S b)).eval2 m y fuel₂ dflt) :=
  reSampR2_canonAuthPrimR2_runEqD2 tightWidths f
    (aeadCpa1KeyKindProgH S b) (cpaH_inRange S b) Adv x fuel₁ fuel₂ dflt

theorem reSampR_canon_mkH_eval (f : SampFn pqPrfMkIface) (Adv x) :
    (reSampR f (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))).eval Adv x =
      (reSampR f (prfMsgKeys1KeyKindProgH S b)).eval Adv x :=
  reSampR_canonPrfMkR_eval tightWidths (by decide) f
    (prfMsgKeys1KeyKindProgH S b) (mkH_inRange S b) Adv x

theorem reSampR_canon_hmH_eval (f : SampFn pqPrfHmacIface) (Adv x) :
    (reSampR f (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))).eval Adv x =
      (reSampR f (prfHmac1KeyKindProgH S b)).eval Adv x :=
  reSampR_canonPrfHmacR_eval tightWidths f (prfHmac1KeyKindProgH S b) (hmH_inRange S b) Adv x

end ReadyEval

end PqxdhTightQueriesIn

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
