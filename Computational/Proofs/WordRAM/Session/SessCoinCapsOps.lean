/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps  -- proof-setup: allow-public-import spkCapOpB / sessSmallHmacOpB / liftSessCoinBaseRed appear in exported RedOps transfers
public import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK  -- proof-setup: allow-public-import sessSpqrOpWK appears in exported RedOps transfers
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import sessLiftOpPred appears in an exported implication lemma
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Coin-reduction operator caps (#22)

**Not trusted.** Proof-side only.

`RedOps` transfers for the coin reductions `reSampR f (liftSessCoinBaseRed … R)` under the
width-capped predicate `spkCapOpB`:

* `sessSpqrOpWK_le_of_sessLiftOpPred`: a pure-op cost bound `≤ B` lifts to
  `sessSpqrOpWK ≤ 6922 + 2 * B`;
* `reSamp_liftSessCoinBaseRed_opWK`: `RedOps spkCapOpB R` gives
  `RedOps (sessSpqrOpWK · ≤ 155922)` on the lifted reduction (`ℓ < 10 ^ 6`);
* `redOps_sessSmallHmacOpB_of_spkCapOpB`: `RedOps spkCapOpB R` gives `RedOps sessSmallHmacOpB R`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp CostedReduction GameCodec Ty atomicPureOps atomicSessionOps
  atomicSig coinOnlyIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SessCoinCapsOps

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessCoinBaseRed
  sessCoinBaseIface)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
  (reSamp_liftSessCoinBaseRed_capOps spkCapOpB_imp_sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB spkPureCapB
  spkPureCapB_cost_le)

/-- A pure-op cost bound `≤ B` under `P₀` lifts to `sessSpqrOpWK ≤ 6922 + 2 * B` on
`sessLiftOpPred P₀`. -/
theorem sessSpqrOpWK_le_of_sessLiftOpPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {P₀ : AtomicPureOp → Prop} {B : ℕ} (hP : ∀ p, P₀ p → (atomicPureOps ℓ Pt).cost p ≤ B)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (ho : sessLiftOpPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) P₀ o) :
    sessSpqrOpWK ℓ Pt o ≤ 6922 + 2 * B := by
  rcases o with ((((p | _) | _) | _) | _)
  · have := hP p ho
    change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 6922 + 2 * B
    omega
  all_goals exact ho.elim

/-- **Coin-lift operator cap**: `RedOps spkCapOpB R` gives `sessSpqrOpWK ≤ 155922`
(`= 6922 + 2 * 74500`) on every phase of `reSampR f (liftSessCoinBaseRed … R)` (`ℓ < 10 ^ 6`). -/
theorem reSamp_liftSessCoinBaseRed_opWK {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  have h' := reSamp_liftSessCoinBaseRed_capOps f h
  have hm : ∀ o, sessLiftOpPred (fun p => spkPureCapB p = true) o →
      sessSpqrOpWK ℓ Pt o ≤ 155922 := fun o ho =>
    sessSpqrOpWK_le_of_sessLiftOpPred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B := 74500)
      (fun _ hp => spkPureCapB_cost_le (Pt := Pt) hℓ hp) o ho
  exact ⟨CompOps.mono hm _ h'.1, CompOps.mono hm _ h'.2.1, CompOps.mono hm _ h'.2.2⟩

/-- `RedOps spkCapOpB R` refines to `RedOps sessSmallHmacOpB R` (hmac widths `< 2 ^ 32`). -/
theorem redOps_sessSmallHmacOpB_of_spkCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (fun o => sessSmallHmacOpB o = true) R :=
  ⟨CompOps.mono spkCapOpB_imp_sessSmallHmacOpB _ h.1,
    CompOps.mono spkCapOpB_imp_sessSmallHmacOpB _ h.2.1,
    CompOps.mono spkCapOpB_imp_sessSmallHmacOpB _ h.2.2⟩

end Computational.Proofs.WordRAM.Session.SessCoinCapsOps
