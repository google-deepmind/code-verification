/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`lowerKindC`, `lowerKindE`, `compKindIface`, `compKindAnsPred`, `GhostSnapWFW` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KSupp` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`drReceiveC` and its stages in exported signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
-- proof-setup: allow-public-import (`spqrRecvComp` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv
-- proof-setup: allow-public-import (`spqrDslHooks` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSim
-- proof-setup: allow-public-import (`liftE2ECoinComp`, `liftE2EExpr`, `emptyTargetE2EIface` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic

/-!
# Semantic (support) facts for the DR receive (`HaltedKindDrRecvSem`, P3b-3, `#66` Track B)

Untrusted, proofs only.

Track B of `#66`: the generic walker (Track A) handles every size, fits, cost and `qfit`
obligation. This file holds only the *semantic* facts (`GhostSnapWFW` epoch/snapshot invariants,
list-length relations, byte caps derived from answer predicates) for the DR receive path, stated
as guarded-support facts (`KSupp`) on the lowered keyInd program.

`KSupp` is the canonical `HaltedKindKSupp.KSupp` (generic in the answer predicate `A`); `KSuppE`
abbreviates `KSupp` of `.ret e`. All statements are generic in `A`: none of the receive facts
needs an answer bound, because every tabled-op answer only lands in fixed-width slots or in slots
that the program itself clamps.

## Stage decomposition of `drReceiveC`

Each stage lemma mirrors the Session lemma named, at `1fde2357f7` (`SpkDrSimDrRecv` /
`SpkDrSimSpqr`), with `CtxOK` replaced by `KSupp` and costs dropped:
* `DrRecvPreSem`: `drRecvPreE` (`ok_drRecvPreE`). Owner: P3b-3.
* `DrRecvChainSetupSem`: `drRecvChainSetupE` including `drRecvDhStepE` (`ok_drRecvChainSetupE`).
  Helper package H-A.
* `DrRecvConsumeSem`: `drRecvConsumeC` (`ok_drRecvConsumeC`). Helper package H-B.
* `DrSpqrRecvSem`: `spqrRecvComp` (`ok_spqrRecvComp`). Helper package H-C. The output pq state
  is tight (`PqTightK`) by the `spqrStateJoin` clamp; no `e2eOpGuardCap` bound reaches it.

Unlike Session (`GhostSnapTightW`), the input ghost carries only `GhostSnapWFW`: Pre splits to
`ghostSnapPartsShpW`, and Finish joins with the fresh tight pq state.
* `DrRecvFinishSem`: `drRecvFinishE` (`ok_drRecvFinishE`). Owner: P3b-3.
* `DrReceiveSem`: the chained result (`ok_drReceiveC`). Owner: P3b-3.

Tabled ops in these stages (`chainStep`, `deriveMsgKeys`, `sessionRootCreateChain`, …) become
target queries after lowering, so every stage fact must hold for every answer allowed by
the answer predicate `A`; the statements are generic in `A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open _root_.ReductionDsl (Env Expr Comp Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSupp KSuppNF KESuppNF)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostSnapPartsShpW
  ghostJoinPartsShpW ghostJoinEval_wfW_and_fits)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRatchetMidT drChainActiveT
  drRecvPreE drRecvChainSetupE drRecvConsumeC drRecvFinishE drReceiveC)

/-! ## Guarded-support predicate (canonical `HaltedKindKSupp.KSupp`) -/

/-- `KSupp` on an expression: `KSupp` of `.ret e` (`lowerKindC (.ret e) = lowerKindE e`). -/
abbrev KSuppE (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  KSupp S ℓ MP w hw A P (.ret e) R

/-! ## Shapes and invariants (copies of the Session defs at `1fde2357f7`) -/

/-- Copy of `SpkDrSimDrSend.drRcShp`. -/
@[expose, reducible] def drRcShpK (ℓ : ℕ) (Pt : Type) :
    Shp (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

/-- Copy of `SpkDrSimDrRecv.DrMidWF`. -/
@[expose] def DrMidWFK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧
  mid.2.2.2.2.2.1 ≤ epMax1 ∧
  Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

/-! ## Program abbreviations -/

/-- The e2e coin interface `drReceiveC` runs under in the halted DR arms. -/
abbrev drIe (ℓ : ℕ) := stepAIface ℓ (emptyTargetE2EIface ℓ)

/-- `e2eOps` at the model primitives. -/
abbrev drOO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- The SPQR hooks at the model primitives. -/
abbrev drHooks (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  spqrDslHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- Lift an e2e coin computation into the keyInd target interface, as the halted arms do. -/
abbrev liftDrC (S : Setup) (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c

/-- Bit length of an encoded byte blob. -/
abbrev bLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : ℕ :=
  (aEnc ℓ Pt (.bytes 32) x).length

/-- The tight SPQR-state shape (`≤ 11000` blocks), as produced by the `spqrStateJoin` clamp
(`raw.take 352000`) and required by `ghostJoinEval_wfW_and_fits`. -/
@[expose] def PqTightK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.base (.bytes 32 : (atomicSig ℓ Pt).Base)) (11000, 9 * 352000 + 1) x

/-! ## Stage statements -/

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))

/-- **Main** (analogue of `ok_drReceiveC`). With `GhostSnapWFW epMax` on the ghost argument and
`c` of at most `W_c` bits, every `some` result has `GhostSnapWFW (epMax + 1)`, `t ≤ epMax + 1` and
`i ≤ 2^32`. -/
@[expose] def DrReceiveSem : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256))),
    KSuppE S ℓ MP w hw A P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) →
    KSupp S ℓ MP w hw A P
      (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

/-- **Pre** (`ok_drRecvPreE`): the split parts have the join shape at `epMax`, and the two
ciphertext blobs keep the `W_c` cap. Owner: P3b-3. -/
@[expose] def DrRecvPreSem : Prop :=
  ∀ (epMax W_c : ℕ), epMax ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)),
    KSuppE S ℓ MP w hw A P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)

/-- **ChainSetup** (`ok_drRecvChainSetupE`, including `drRecvDhStepE`). Helper package H-A. -/
@[expose] def DrRecvChainSetupSem : Prop :=
  ∀ (epMax : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.BV256),
    KSuppE S ℓ MP w hw A P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr rcCoinsE) (fun _ _ => True) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)

/-- **Consume** (`ok_drRecvConsumeC`, iter loops). Helper package H-B. -/
@[expose] def DrRecvConsumeSem : Prop :=
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)),
    KSuppE S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr msgCtrE) (fun _ _ => True) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt)
        rcs) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr activeE) (fun _ act => act.2.length ≤ 2000) →
    KSupp S ℓ MP w hw A P
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) p.2)

/-- **SpqrRecv** (`ok_spqrRecvComp`). Helper package H-C. Every `some` output pq state is either
a `spqrStateJoin` result (clamped by `raw.take 352000`) or empty, so it has the tight shape
`PqTightK`. That is what `DrRecvFinishSem` needs to join the ghost (`ghostJoinPartsShpW`). -/
@[expose] def DrSpqrRecvSem : Prop :=
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32))),
    KSuppE S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) →
    KSupp S ℓ MP w hw A P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → PqTightK ℓ Pt v.1)

/-- **Finish** (`ok_drRecvFinishE`); post as in `ok_drReceiveC`. The old pq slot of `parts` is
discarded (the join uses the new pq from `pqOutE`), so `parts` only needs the split shape
`ghostSnapPartsShpW`, which plain `GhostSnapWFW` gives. Owner: P3b-3. -/
@[expose] def DrRecvFinishSem : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgCtE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
        (.list CryptoVerification.E2E.Costed.drRecvChainT)))
    (pqOutE : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256))),
    KSuppE S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr consOutE)
      (fun _ co => Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt)
        co.2) →
    KSuppE S ℓ MP w hw A P (liftE2EExpr pqOutE) (fun _ pq => PqTightK ℓ Pt pq.1) →
    KSuppE S ℓ MP w hw A P
      (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

end Stmts

/-! ## Pure semantic cores -/

section Cores

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sat_bv256_anyK (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_bv_length]⟩

theorem sat_u32_anyK (x : BitVec 32) :
    Sat (aEnc ℓ Pt) (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)) (1, 32) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 32; rw [encode_bv_length]⟩

theorem sat_drSc_anyK (sc : (_root_.ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _root_.ReductionDsl.drSenderChainT
      (((2, 256), (1, 256)), ((1, 256), (1, 32))) sc :=
  ⟨⟨⟨le_rfl, by change (BitCodec.encode sc.1.1).length ≤ 256; rw [pk_len]⟩, sat_bv256_anyK _⟩,
    sat_bv256_anyK _, sat_u32_anyK _⟩

/-- **Receive join core** (the `ghostStateJoin` in `drRecvFinishE`): split-shape parts (from
plain `GhostSnapWFW epMax`), a well-formed ratchet mid at `epMax + 1`, the consumed chains and a
tight new pq state give `GhostSnapWFW (epMax + 1)` for the joined ghost. The old pq slot of
`p` is discarded. -/
theorem drRecvJoin_wfW {epMax : ℕ} (hep : epMax + 1 ≤ 2 ^ 144)
    (p : (_root_.ReductionDsl.ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp : Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote)
    (hmid : DrMidWFK ℓ Pt (epMax + 1) mid)
    (rcs : (Ty.list (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrcs : Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (pq : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote)
    (hpq : PqTightK ℓ Pt pq) :
    GhostSnapWFW (epMax + 1) (_root_.ReductionDsl.ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, mid.1, mid.2.1, false, mid.2.2.2.2.1,
        mid.2.2.2.2.2.2, mid.2.2.1, rcs, pq)) := by
  refine (ghostJoinEval_wfW_and_fits (w := 64) le_rfl (by decide) hep ?_).1
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_anyK _, sat_u32_anyK _, trivial,
    hmid.2.1, hmid.2.2.2,
    by cases mid.2.2.1 with | none => exact trivial | some sc => exact sat_drSc_anyK sc,
    hrcs, hpq⟩

end Cores


/-! ## NF stage statements (no `EnvFitsW`) and NF → `KSupp` bridges -/

section StmtsNF

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))

/-- NF form of `DrReceiveSem` (no `EnvFitsW`; implies it via `drReceiveSem_of_nf`). -/
@[expose] def DrReceiveSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) →
    KSuppNF S ℓ MP w hw A P
      (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

/-- NF form of `DrRecvPreSem` (no `EnvFitsW`; implies it via `drRecvPreSem_of_nf`). -/
@[expose] def DrRecvPreSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)

/-- NF form of `DrRecvChainSetupSem` (no `EnvFitsW`; implies it via `drRecvChainSetupSem_of_nf`). -/
@[expose] def DrRecvChainSetupSemNF : Prop :=
  ∀ (epMax : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.BV256),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr rcCoinsE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)

/-- NF form of `DrRecvConsumeSem` (no `EnvFitsW`; implies it via `drRecvConsumeSem_of_nf`). -/
@[expose] def DrRecvConsumeSemNF : Prop :=
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr msgCtrE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt)
        rcs) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr activeE) (fun _ act => act.2.length ≤ 2000) →
    KSuppNF S ℓ MP w hw A P
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) p.2)

/-- NF form of `DrSpqrRecvSem` (no `EnvFitsW`; implies it via `drSpqrRecvSem_of_nf`). -/
@[expose] def DrSpqrRecvSemNF : Prop :=
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) →
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → PqTightK ℓ Pt v.1)

/-- NF form of `DrRecvFinishSem` (no `EnvFitsW`; implies it via `drRecvFinishSem_of_nf`). -/
@[expose] def DrRecvFinishSemNF : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgCtE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
        (.list CryptoVerification.E2E.Costed.drRecvChainT)))
    (pqOutE : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) _root_.ReductionDsl.ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr consOutE)
      (fun _ co => Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt)
        co.2) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr pqOutE) (fun _ pq => PqTightK ℓ Pt pq.1) →
    KESuppNF S ℓ MP w hw A P
      (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)


variable {S ℓ Pt MP w hw A} in
private theorem kESuppNF_of_kSuppE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {R : Env Γ → t.denote → Prop} (h : KSuppE S ℓ MP w hw A P e R) :
    KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ) e R :=
  fun ρ hp y hy => h ρ hp.1 hp.2 y hy

variable {S ℓ Pt MP w hw A} in
private theorem kSupp_of_kSuppNF_fits {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (h : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ) c R) :
    KSupp S ℓ MP w hw A P c R :=
  fun ρ hP hf y hy => h ρ ⟨hP, hf⟩ y hy

theorem drReceiveSem_of_nf (h : DrReceiveSemNF S ℓ Pt MP w hw A) :
    DrReceiveSem S ℓ Pt MP w hw A :=
  fun epMax W_c hep Γ _ e he =>
    kSupp_of_kSuppNF_fits (h epMax W_c hep Γ _ e (kESuppNF_of_kSuppE he))

theorem drRecvPreSem_of_nf (h : DrRecvPreSemNF S ℓ Pt MP w hw A) :
    DrRecvPreSem S ℓ Pt MP w hw A :=
  fun epMax W_c hep Γ _ gE cE hg hc =>
    kSupp_of_kSuppNF_fits
      (h epMax W_c hep Γ _ gE cE (kESuppNF_of_kSuppE hg) (kESuppNF_of_kSuppE hc))

theorem drRecvChainSetupSem_of_nf (h : DrRecvChainSetupSemNF S ℓ Pt MP w hw A) :
    DrRecvChainSetupSem S ℓ Pt MP w hw A :=
  fun epMax hep Γ _ partsE theirE rcCoinsE hp ht hr =>
    kSupp_of_kSuppNF_fits (h epMax hep Γ _ partsE theirE rcCoinsE (kESuppNF_of_kSuppE hp)
      (kESuppNF_of_kSuppE ht) (kESuppNF_of_kSuppE hr))

theorem drRecvConsumeSem_of_nf (h : DrRecvConsumeSemNF S ℓ Pt MP w hw A) :
    DrRecvConsumeSem S ℓ Pt MP w hw A :=
  fun Γ _ theirE msgCtrE rcs1E activeE ht hm hr ha =>
    kSupp_of_kSuppNF_fits (h Γ _ theirE msgCtrE rcs1E activeE (kESuppNF_of_kSuppE ht)
      (kESuppNF_of_kSuppE hm) (kESuppNF_of_kSuppE hr) (kESuppNF_of_kSuppE ha))

theorem drSpqrRecvSem_of_nf (h : DrSpqrRecvSemNF S ℓ Pt MP w hw A) :
    DrSpqrRecvSem S ℓ Pt MP w hw A :=
  fun Γ _ e he => kSupp_of_kSuppNF_fits (h Γ _ e (kESuppNF_of_kSuppE he))

theorem drRecvFinishSem_of_nf (h : DrRecvFinishSemNF S ℓ Pt MP w hw A) :
    DrRecvFinishSem S ℓ Pt MP w hw A :=
  fun epMax W_c hep Γ _ cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE hc hp hct hm hco
      hpq =>
    kSupp_of_kSuppNF_fits (h epMax W_c hep Γ _ cE partsE remIdE msgCtrE msgCtE midE consOutE
      pqOutE (kESuppNF_of_kSuppE hc) (kESuppNF_of_kSuppE hp) (kESuppNF_of_kSuppE hct)
      (kESuppNF_of_kSuppE hm) (kESuppNF_of_kSuppE hco) (kESuppNF_of_kSuppE hpq))

end StmtsNF

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
