/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementSession  -- proof-setup: allow-public-import SessionCostedReductions/sessionAdvantageBound appear in public signatures
public import Computational.Proofs.IntermediateSpecs.Session.BoundsNative  -- proof-setup: allow-public-import SessionMaps/sessionAdvantageBoundG appear in public signatures

/-!
# DSL adversary maps of a `SessionCostedReductions` bundle

`BoundsNative.lean` restates the session bound over plain adversary-map bundles (`SessionMaps`),
term for term. This module defines the maps of a `ReductionDsl` bundle
(`SessionCostedReductions.dslMaps`: every field is `R.X.eval (fun _ => A) x`, the two-stage FS
reductions run with `evalTwoStage1` at the FS query fuel `qR`), and proves that the
`ReductionDsl` bound is the `G` bound at these maps (`sessionAdvantageBound_eq_G`).

The word-RAM Session headline is assembled from this: the RAM maps (`SessionRAMReds.toMaps`) of
the compiled family agree field by field with `dslMaps` of the DSL family, so the RAM bound is the
DSL bound.
-/

public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec


open scoped MeasureTheory ENNReal
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Fig8Maps FsMaps SessionCostedReductionFamily SessionCostedReductions SessionMaps SpkCostedReds SpkMaps evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid sessionAdvantageBound sessionAdvantageBoundG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds FsCostedReds evalTwoStage1)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.DslMaps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}

/-- Plain adversary maps of a `SpkCostedReds` bundle. -/
@[expose] def spkDslMaps {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → CryptoVerification.E2E.Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam) : SpkMaps Pt ℓ where
  spkLeakRed s A := evalSpkLeakRed R.spkLeakRed s A
  spkLeakRedU D := evalSpkLeakRedU R.spkLeakRedU D
  hop2PrgRedK j s A := evalSpkSwapPrgHybrid (R.hop2PrgRedK j) s A
  hop2PrfRedK j s A := evalSpkSwapPrfHybrid (R.hop2PrfRedK j) s A

/-- Plain adversary maps of a `Fig8CostedReds` bundle. -/
@[expose] def fig8DslMaps {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → CryptoVerification.E2E.Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam) : Fig8Maps Pt ℓ where
  challSim A := R.challSim.eval (fun _ => A) ()
  privRedB i A := (R.privRedB i).eval (fun _ => A) ()
  redCKAAuth tL A := (R.redCKAAuth tL).eval (fun _ => A) ()
  redPRNGAuth tL t A := (R.redPRNGAuth tL t).eval (fun _ => A) ()
  redFSAuth stage la j tL t A := (R.redFSAuth stage la j tL t).eval (fun _ => A) ()
  redCKAPriv tL i A := (R.redCKAPriv tL i).eval (fun _ => A) ()
  redCKAPrivU tL i A := (R.redCKAPrivU tL i).eval (fun _ => A) ()
  redPRNGPriv tL i A := (R.redPRNGPriv tL i).eval (fun _ => A) ()
  redFSPriv i A := (R.redFSPriv i).eval (fun _ => A) ()
  redFSPrivCoin i A := (R.redFSPrivCoin i).eval (fun _ => A) ()

/-- Plain adversary maps of an `FsCostedReds` bundle at FS query fuel `qR`. -/
@[expose] def fsDslMaps {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} (qR : ℕ)
    (R : FsCostedReds C protoSignalCodec ℓ encT idOf) : FsMaps Pt ℓ where
  pubRed A := R.pubRed.eval (fun _ => A) ()
  prgRedZero m A := fun mt => evalTwoStage1 (R.prgRedZero m) qR false (fun _ => A) mt
  multiRed la A := evalTwoStage1 (R.multiRed la) qR false (fun _ => A) ()
  slotSaltRed m A := (R.slotSaltRed m).eval (fun _ => A) ()
  lSaltRed A := R.lSaltRed.eval (fun _ => A) ()
  slotWireRed m A := (R.slotWireRed m).eval (fun _ => A) ()
  lWireRed A := R.lWireRed.eval (fun _ => A) ()
  prgRedAuth m A := fun mt => evalTwoStage1 (R.prgRedAuth m) qR false (fun _ => A) mt
  multiRedAuth la A := evalTwoStage1 (R.multiRedAuth la) qR false (fun _ => A) ()

/-- Plain adversary maps of a `SessionCostedReductions` bundle at session query bound `q` (FS
maps at `min (2 q) (q + 2)`). -/
@[expose] def dslMaps {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → CryptoVerification.E2E.Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) :
    SessionMaps Pt ℓ where
  spk := spkDslMaps R.spk
  fig8 := fig8DslMaps R.fig8
  fs := fsDslMaps (min (2 * q) (q + 2)) R.fs
  simFig8 A := R.simFig8.eval (fun _ => A) ()
  simDeliverForge A := R.simDeliverForge.eval (fun _ => A) ()
  epoch0Red A := fun rc => R.epoch0Red.eval (fun _ => A) rc
  uniformStartRed A := fun rc => R.uniformStartRed.eval (fun _ => A) rc
  challSimDF A := R.challSimDF.eval (fun _ => A) ()
  B_cka tL t A := (R.B_cka tL t).eval (fun _ => A) ()
  B_prng tL t A := (R.B_prng tL t).eval (fun _ => A) ()
  B_fs stage la j tL t A := (R.B_fs stage la j tL t).eval (fun _ => A) ()
  B_cka_u tL par A := (R.B_cka_u tL par).eval (fun _ => A) ()
  B_prng_u tL par t A := (R.B_prng_u tL par t).eval (fun _ => A) ()
  B_fs_u stage la j tL par t A := (R.B_fs_u stage la j tL par t).eval (fun _ => A) ()

/-- The `ReductionDsl` session bound is the `G` bound at the DSL maps of the family. -/
theorem sessionAdvantageBound_eq_G {α : Type} (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → CryptoGames.SM.Adversary (GhostState CryptoVerification.E2E.Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512)
      CryptoVerification.E2E.Bytes) :
    sessionAdvantageBound ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A =
      sessionAdvantageBoundG C Dh encPt qep q δ oa s
        (fun o => dslMaps q (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q)) A := by
  rfl

end Computational.Proofs.WordRAM.Session.DslMaps
