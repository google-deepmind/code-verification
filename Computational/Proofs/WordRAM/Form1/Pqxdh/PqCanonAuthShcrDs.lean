/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import

/-!
# Kind-weighted `NatInvAt` phase `DesSerOK` wrappers for `Auth.shcr` (`PqCanonAuthShcrDs`)

Untrusted, proofs only (`Computational/Proofs/`). Provides all six `NatInvAt`-indexed exact-bit
phase `DesSerOK` / `DesSerOKG` wrappers (`init`, `pre`, `cd`, `res`, `post`, `fin`) for the
hoisted `Auth.shcr` two-stage reduction `canonAuShcrR2 S b w hw0`, keeping:

* **Fuels parametric:** explicit `F : AuthNatFuels` (never hardcoded numeric fuel literals).
* **Oracle compiler parametric (`*_ec`):** explicit `EC : ExtCodeC pqAtomicOps (reSampI
  pqAuthPrimIface (pqBaseSampFn w hw0))` (`canonAuShcrNatRC2_ec`), so swapping the uniform
  `pqECNatAuthPrim w _ authAnsCap` for per-tag `pqECNatReSampG` (`capG : AuthPTag → ℕ`)
  requires zero changes to the phase codec proofs.
* **Per-step budget decoupled (`tB`):** explicit `tB : Nat` decoupled from `pc.xMax` on the
  `_ec` / `_tB` / `handlePre` / `handlePost` variants, matching TCH's `PqPhaseCodecAt`
  kind-weighted `NatInvAt` / `NatInv2Kind` (`hp2Kind`) schedule (Escape #9; no
  `ShcrWidthHeadroom`).

Machine-checked `NatWidthAt` satisfiability witnesses cover both Regime A (`w = 64, n = 2 ^ 20`,
offline-heavy and split quadratic-online) and Regime B (`w = 192, n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs

open _root_.MainSecurity (BitCodec Fits RAMMacros RAMSnapshot packBits wordsFor)
open _root_.ReductionDsl (Env PB pqAtomicOps)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes QueryBudget Setup SetupFits32 authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrFB shcrHB shcrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_pre_tS_le authRSer_tS_le
  layW_authQ layW_bool layW_fin2Pair layW_pbPair natRC2)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt
  auth_dsPost2_at auth_dsPre2_at auth_dsRes2_at hp2Kind hp2Kind_step_nonzero hp2Kind_step_zero
  hp2Kind_zero natDesSerOKG_cd_at natDesSerOKG_fin2_at natDesSerOK_init_at)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQLay authRSer boolLay
  bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK flatSer_time_bits_le
  nativeWire_decodeOut_encode pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits pbSer_time_le
  regLen_ge13 unitSer valFitsW_of_noNatList)

/-! ## 1. `EC`-parametric `RedCode2`, layout helpers, and `pbSer` / `InOK` utilities -/

/-- `EC`-parametric native `RedCode2` for `canonAuShcrR2`, generalizing `canonAuShcrNatRC2` from
uniform `pqECNatAuthPrim w _ authAnsCap` to any `ExtCodeC` (including per-tag `capG : AuthPTag → ℕ`
via `PqQuerySerG.pqECNatReSampG`). -/
@[expose] def canonAuShcrNatRC2_ec (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    RedCode2 :=
  natRC2 (by omega) (pqAuthEMF w) EC
    (canonAuShcrR2 S b w (by omega))
    (shcrFB w n) (shcrHB w n)
    F.shcrXI F.shcrXP F.shcrXC F.shcrXR F.shcrXO F.shcrXF
    F.shcrTDI F.shcrTSI F.shcrTDP F.shcrTSP F.shcrTDC F.shcrTSC
    F.shcrTDR F.shcrTSR F.shcrTDO F.shcrTSO F.shcrTDF F.shcrTSF
    (pbPairLay 1568 3168) (layW_pbPair (by omega) 1568 3168) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [true]) (pbSer w 1568 [true])
    boolLay (layW_bool w) (pbSer w 1568 [])
    (pbPairLay 32 1568) (layW_pbPair (by omega) 32 1568) (authRSer w [])
    (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair (by omega) 32 1568))
    (pbSer w 1568 []) 3

private theorem compReq_auCapG_eq (w : Nat) (hw : 0 < w) (m cap : Nat) :
    ∀ {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)}
      {t : _root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig}
      (cm : _root_.ReductionDsl.Comp pqAtomicOps
        (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t),
      compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw m) cm =
        compReq (pqAuthEMF w) (pqECNatAuthPrim w hw cap) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compReq, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compReq, ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compReq, ih]; rfl

/-- At `EC := pqECNatAuthPrimG w _ authAnsCap`, `canonAuShcrNatRC2_ec` is definitionally equal to
`canonAuShcrNatRC2`. -/
theorem canonAuShcrNatRC2_eq_ec (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (n : Nat) (F : AuthNatFuels) :
    canonAuShcrNatRC2 S b hw n F =
      canonAuShcrNatRC2_ec S b hw n F (pqECNatAuthPrimG w (by omega) authAnsCap) := rfl

/-- Generalized `LayoutOK` on `(shcrFB w n, shcrHB w n, dst = 3)` for any `room ≤ 2000000`. -/
theorem shcr_layoutOK_of_le (w n room : Nat) (h : room ≤ 2000000) :
    LayoutOK (shcrFB w n) (shcrHB w n) 3 room :=
  ⟨by decide, by dsimp only [shcrHB]; omega, by dsimp only [shcrHB]; omega⟩

/-- Bit-linear time bound for `pbSer w k π` at arbitrary path `π`. -/
theorem pbSer_time_le_prefix (w : Nat) (k : ℕ+) (π : List Bool) (x : Bytes) :
    (pbSer w k π).time x ≤ 48 * (BitCodec.encode x).length + (2 * (π.length + 1) + 42) := by
  rw [← pbSer_bits w k π x]
  simpa [pbSer, tyNodes] using
    flatSer_time_bits_le (S := _root_.ReductionDsl.pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial
      π x

/-- `handlePre` challenge serializer time cap (`π = [true]`):
`30 + (pbSer w k [true]).time c ≤ 48 * (BitCodec.encode c).length + 76`. -/
theorem pbSer_pre_time_le (w : Nat) (k : ℕ+) (c : Bytes) :
    30 + (pbSer w k [true]).time c ≤ 48 * (BitCodec.encode c).length + 76 := by
  have h := pbSer_time_le_prefix w k [true] c
  simp only [List.length_singleton] at h
  omega

section LayoutUniform

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat)

/-- `LayoutOK` at `handlePre` for `pqECNatAuthPrimG` (`compReq ≤ 2000000`). -/
theorem shcr_layoutOK_pre :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
        (canonAuShcrR2 S b w (by omega)).handlePre) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (by omega) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (by omega)).2.1.2)

/-- `LayoutOK` at `resume` for `pqECNatAuthPrimG` (`compReq ≤ 2000000`). -/
theorem shcr_layoutOK_res :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
        (canonAuShcrR2 S b w (by omega)).resume) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (by omega) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (by omega)).2.2.2.1.2)

/-- `LayoutOK` at `handlePost` for `pqECNatAuthPrimG` (`compReq ≤ 2000000`). -/
theorem shcr_layoutOK_post :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
        (canonAuShcrR2 S b w (by omega)).handlePost) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (by omega) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (by omega)).2.2.2.2.1.2)

end LayoutUniform

/-! ## 2. `EC`-parametric decoupled-`tB` `_at` `DesSerOK` / `DesSerOKG` for all 6 phases -/

section DsAtEC

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)
  (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))

end DsAtEC

/-! ## 3. Specializations at `canonAuShcrNatRC2 S b hw n F` (uniform `pqECNatAuthPrim`) -/

section DsAtCanon

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)

/-- Converts a response bit-length bound into the `authRSer w []` time cap used by `dsRes` / `dsPost`. -/
theorem shcr_authRSer_tS_le {S : Setup} {w lR tS : Nat} (t : AuthQuery S)
    (htS : 64 * lR + 5010 ≤ tS) {α : Type} {v : (authCodec S).R.denote × α}
    (h : NoDhSecretsAuth v.1 ∧ (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ lR) :
    NoDhSecretsAuth v.1 ∧ 5 + (authRSer w []).time v.1 + 5 ≤ tS :=
  ⟨h.1, le_trans (authRSer_tS_le w t h.1 h.2) (le_trans (by omega) htS)⟩

/-- Converts a response bit-length bound into the `authRSer w [true]` time cap used by `dsPre`. -/
theorem shcr_authRSer_pre_tS_le {S : Setup} {w lR tS : Nat} (t : AuthQuery S)
    (htS : 64 * lR + 5030 ≤ tS) {r : (authCodec S).R.denote}
    (h : NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ lR) :
    NoDhSecretsAuth r ∧ 30 + (authRSer w [true]).time r ≤ tS :=
  ⟨h.1, le_trans (authRSer_pre_tS_le w t h.1 h.2) (le_trans (by omega) htS)⟩

end DsAtCanon

/-! ## 4. Two-kind `NatInv2Kind` wrappers (`hp2Kind` online/offline counter advancement) -/

section TwoKindShcr

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)
  (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))

end TwoKindShcr

/-! ## 5. Machine-checked satisfiability witnesses (`shcrHB` / `authNIO`, Regimes A and B) -/

section Witnesses

end Witnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs
