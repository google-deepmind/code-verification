/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import

/-!
# Concrete `Auth` Transducer Compilation & `AuthCanonKernelSim` Assembly (`AuthKernelSim`, Lane L3)

Untrusted, proofs only (`Computational/Proofs/`). Specializes the generic compiled-transducer
infrastructure of `KernelSimCompile` to the 7-arm `Auth` PQXDH reduction family:

1. **Macro-free expression table `authEMF w := compEMF 0 Empty w` (`CompMFTable`):**
   Covers 100% of `Auth` pure operators — including `spqrParsePreamble`, `spqrAssembleMsg`,
   `parsePreKeyWire`, `wireInnerBytes`, and `wrapPreKeyWire` (`compMFOpB`), which `PqMFTable.pqMFOpB`
   omits — on **`RAMMacros.none`** at every `64 ≤ w`, with `ExtR 7`, `ExtL 1494` (`τ = 11`), and
   `ExtWOp N authOpWK`.
2. **`< 2 ^ 64` `descBits` (`res1_desc_authECNat`, `res2_desc_authECNat`) & `RedGenOK*`
   (`canonAuth*_compEMF_redGenOK*`):**
   Discharges `< 2 ^ 64` description-bit bounds (`τ = 11, C = 1494`, up to `dslRedSize ≤ 2 ^ 29`)
   and closed `RedGenOK1` / `RedGenOK` (`B = 35`, `RAMMacros.none`) at `(authEMF w, pqECNat* w hw nAns)`
   across all 4 `Auth` oracle interfaces (`pqAuthPrimIface` 1-stage & 2-stage, `pqAuthSigAndDdhIface`,
   `pqPrfMkIface`, `pqPrfHmacIface`).
3. **Concrete `authCanonReds`:**
   Compiles all 7 canonicalized hoisted `Auth` reductions (`a1s2KindProgH`, `shcrAuth1KeyKindProgH`,
   `a1g2KindProgH`, `prfCk1KeyKindProgH`, `prfMsgKeys1KeyKindProgH`, `aeadCpa1KeyKindProgH`,
   `prfHmac1KeyKindProgH`) into a concrete `AuthReds` bundle (`authCanonReds`), plus the generic
   compiled-arm → kernel-sim bridges. (The legacy 8192-cap `AuthCompileSimHoles` bundle was removed;
   the headline path uses `PqCanonSimHoles.AuthCompileSimHolesPqMF`.)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TransducerWireSpec TwoStageWireSpec
  stepFuel)
open _root_.ReductionDsl (CostedReduction GameCodec Iface TwoStageCostedReduction Ty pqAtomicOps
  pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (CanonDom1 KernelSim2Q
  RedInitFinHolesRB RedNonStepHoles2NYB kernelSim1_withKindFuels_holes
  kernelSim2_withKindFuels2_holes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)

/-! ## 1. `authEMF` (`compEMF 0 Empty w`) resource & `< 2 ^ 64` `descBits` dischargers -/

section AuthExtBounds

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

end AuthExtBounds

/-! ## 2. Closed `RedGenOK1` / `RedGenOK` (`B = 35`, `RAMMacros.none`) at `authEMF w` + `pqECNat*` -/

section CanonAuthRedGen

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

end CanonAuthRedGen

/-! ## 3. Concrete `AuthReds` bundle (`authCanonReds`) & generic compiled-arm simulation witnesses -/

/-- Boundary codec (`RedCode` / `RedCode2`) and per-kind fuel lists (`ks`, `ksPre`, `ksPost`) for
compiling the 7 canonicalized hoisted `Auth` reductions via `withKindFuels (compileRedB 35 …)` and
`withKindFuels2 (compileRed2B 35 …)`. -/
structure AuthCanonCodes where
  rcSig : RedCode
  ksSig : List Nat
  rcShcr : RedCode2
  ksShcrPre : List Nat
  ksShcrPost : List Nat
  rcGdh : RedCode
  ksGdh : List Nat
  rcCk : RedCode
  ksCk : List Nat
  rcMk : RedCode
  ksMk : List Nat
  rcCpa : RedCode2
  ksCpaPre : List Nat
  ksCpaPost : List Nat
  rcInt : RedCode
  ksInt : List Nat

section GenericCompiledArms

/-- **1-stage compiled-arm simulation witness** (`64 ≤ w ≤ 192`): packages `RedHolesRB` (`Bm = 35`),
per-kind `PhaseOKG` on `handle`, and `CanonDom1` for a generic 1-stage reduction `Rd` without
unfolding `Rd.σ` at specialization sites. -/
structure CompiledSim1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode) (ks : List Nat) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) where
  Q_in : G.Domain → Prop
  InvN : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop
  Reach : Nat → Rd.σ.denote → Prop
  fS : G.Domain → Nat
  holes : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
    RedInitFinHolesRB (I := reSampI I f) 35 w RAMMacros.none sEnc Ans Q_in E EC (reSampR f Rd) rc
      (wire.withBridge (wireBridgeT (reSampI I f))) InvN Reach x qFuel
  hfS : ∀ t : G.Domain, Q_in t →
    fS t ≤ stepFuel w (phaseFuel 35 rc.step (reSampR f Rd).handle) ks wire.game t
  hstep : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
    ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG (I := reSampI I f) w RAMMacros.none sEnc Ans
        (compilePhase w E EC rc.step (reSampR f Rd).handle)
        (fS t) snap (wire.game.encQ t) (reSampR f Rd).handle (.cons s (.cons (Cd.qenc t) .nil))
        id (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
          wire.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2)
  hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel
  hG : AllGameQueries Q_in oa
  dom : CanonDom1 f Ans Q Rd oa x

theorem CompiledSim1.toKernelSim1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} {B_ws : WireSec W T I} {f : SampFn I} {Ans : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out}
    {wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {rc : RedCode} {ks : List Nat} {w qFuel : ℕ} (hw192 : w ≤ 192)
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (h : CompiledSim1 B_ws f Ans Q Rd wire E EC rc ks w qFuel oa x) :
    KernelSim1 B_ws f Ans Rd wire (withKindFuels (compileRedB 35 w E EC (reSampR f Rd) rc) ks) w
      qFuel oa x :=
  kernelSim1_withKindFuels_holes B_ws f Ans Rd wire rc ks h.InvN h.Reach oa x h.holes
    (by decide) (by omega) h.fS h.hfS h.hstep h.hQ h.hG

/-- **2-stage compiled-arm simulation witness** (`64 ≤ w ≤ 192`): packages `RedHoles2NYB` (`Bm = 35`),
per-kind `PhaseOKG` on `handlePre` and `handlePost`, and `GuardedQueriesWithin` along `wireEval1` /
`wireEval2` without unfolding `Rd.σ` or `Rd.π` at specialization sites. -/
structure CompiledSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (rc : RedCode2) (ksPre ksPost : List Nat) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) where
  Q_in : G.Domain → Prop
  Inv1 : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop
  Inv2 : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop
  InvP : RAMSnapshot numRegs → Rd.π.denote → Rd.σ.denote → Prop
  Reach1 : Nat → Rd.σ.denote → Prop
  Reach2 : Nat → Rd.σ.denote → Prop
  ReachP : Rd.π.denote → Rd.σ.denote → Prop
  fP : G.Domain → Nat
  fO : G.Domain → Nat
  holes : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
    RedNonStepHoles2NYB (I := reSampI I f) 35 w RAMMacros.none sEnc Ans Q_in YOK E EC
      (reSampR2 f Rd) rc
      (wire.withBridges (wireBridgeT (reSampI I f)) (wireBridgeT (reSampI I f)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qFuel qFuel x
  hfP : ∀ t : G.Domain, Q_in t →
    fP t ≤ stepFuel w (phaseFuel 35 rc.pre (reSampR2 f Rd).handlePre) ksPre wire.game t
  hfO : ∀ t : G.Domain, Q_in t →
    fO t ≤ stepFuel w (phaseFuel 35 rc.post (reSampR2 f Rd).handlePost) ksPost wire.game t
  hpre : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
    ∀ n t snap s, Q_in t → n < qFuel → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
      PhaseOKG (I := reSampI I f) w RAMMacros.none sEnc Ans
        (compilePhase w E EC rc.pre (reSampR2 f Rd).handlePre) (fP t) snap (wire.game.encQ t)
        (reSampR2 f Rd).handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRel (reSampR2 f Rd) t wire.game wire.cCh (Inv1 n) InvP)
  hpost : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
    ∀ n t snap s, Q_in t → n < qFuel → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG (I := reSampI I f) w RAMMacros.none sEnc Ans
        (compilePhase w E EC rc.post (reSampR2 f Rd).handlePost) (fO t) snap (wire.game.encQ t)
        (reSampR2 f Rd).handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × Rd.σ.denote) =>
          wire.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2)
  hG : AllGameQueries Q_in oa
  qw1 : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
    (wireEval1 (reSampR2 f Rd) (fun _ => oa) x qFuel wire.cAOut.defaultVal)
  qw2 : ∀ m y, YOK y → GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
    (wireEval2 (reSampR2 f Rd) m y qFuel wire.cAOut.defaultVal)

theorem CompiledSim2Q.toKernelSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} {B_ws : WireSec W T I} {f : SampFn I} {Ans : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    {Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out}
    {YOK : rIn2.denote → Prop}
    {wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {rc : RedCode2} {ksPre ksPost : List Nat} {w qFuel : ℕ} (hw192 : w ≤ 192)
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (h : CompiledSim2Q B_ws f Ans Q Rd YOK wire E EC rc ksPre ksPost w qFuel oa x) :
    KernelSim2Q B_ws f Ans Q Rd YOK wire
      (withKindFuels2 (compileRed2B 35 w E EC (reSampR2 f Rd) rc) ksPre ksPost) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  let ⟨RelMid, hK₁, hK₂⟩ :=
    kernelSim2_withKindFuels2_holes B_ws f Ans Rd YOK wire rc ksPre ksPost
      h.Inv1 h.Inv2 h.InvP h.Reach1 h.Reach2 h.ReachP oa x h.holes
      (by decide) (by omega) h.fP h.fO h.hfP h.hfO h.hpre h.hpost h.hG
  ⟨RelMid, hK₁, h.qw1, fun mid m hm y hy => ⟨h.qw2 m y hy, hK₂ mid m hm y hy⟩⟩

end GenericCompiledArms

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim
