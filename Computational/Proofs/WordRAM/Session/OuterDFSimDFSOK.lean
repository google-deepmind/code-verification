/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import OuterSimPkg, RAMWordWindow, SessAdvUnliftSimHoles, outerDFParams, and v1SessionRedsHaltedClamped appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed `SessOK`, `OuterSimPkg`, & `SessAdvUnliftSimHoles` for `simDeliverForge` (`#52` / `SESS-ODF-2`)

**Not trusted.** Proves `dfQuerySuite_opCap` across all 38 tags of `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`,
discharges `WireSnapMkPubDFSessOK`, `ParseRecvDFSpec`, and `KnownSeedDFSpec` from
`OuterDFSimCryptoSOK`, combines `simDeliverForgeInitHaltedC_sessOK` + `dfStepHaltedC_sessOK_succ` +
`simDeliverForgeFinishHaltedC_sessOK` via `OuterSimPkg.of_sessOK`, and exports:

* `simDeliverForge_outerSimPkg`: closed `OuterSimPkg` for `(v1SessionRedsHaltedClamped …).simDeliverForge`
  (`0` residual hypotheses).
* `simDeliverForge_sessAdvSimHoles`: closed `SessAdvUnliftSimHoles` for `#52` (`SESS-ODF-2`, `0`
  residual hypotheses).
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow ramQueryIOK ramTime
  ramTime0 ramTimeK)
open ReductionDsl (B CostedReduction Env SMTagDF Ty atomicSessionOps atomicSig e2eSessionCodec
  fig8SmIfaceDF smQT smRT)
open SessionPrim (SessOp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC
  simDeliverForgeRedProgHalted)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessionClassesAbs sharedWF_df)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simDeliverForge_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (OuterSimPkg Q_sess
  simDeliverForge_sessAdvSimHoles_of_pkg valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  dfCryptoQuerySuite_opCap fits_wire_of_ramWidthOK knownSeedDecryptAtomicFastC_sessOK
  parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp regimeB_ramWidthOK_w192_n2pow130
  wireSnapMkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj
  dfSessQueryCodeAll_tight_XQ_le_of_sat natCap outerPrimCap spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach dfReach_valFitsW
  sessOpAnsCapLocal sessOpOfBaseTagLocal simDeliverForgeClamped_cost_le
  simDeliverForgeClamped_size_le simDeliverForgeFinishHaltedC_sessOK
  simDeliverForgeInitHaltedC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv (KnownSeedDFSpec ParseRecvDFSpec
  dfStepHaltedC_sessOK_succ)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (noGrow_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8DFAnsCap outerDFParams
  outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  df_gsuppFiniteAll_opCap sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK

/-! ## §1. `qep`-Monotonicity of `sessionRAMTimeMax` & `RAMWidthOK` -/

theorem sessionRAMTimeMax_mono_qep {ℓ q n qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂) :
    sessionRAMTimeMax ℓ qep₁ q n ≤ sessionRAMTimeMax ℓ qep₂ q n := by
  have hlog0 : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hle
  have hlog1 : Nat.log 2 (qep₁ + 1) ≤ Nat.log 2 (qep₂ + 1) := Nat.log_mono_right (Nat.add_le_add_right hle 1)
  have hRatch : ratchetCostBudgetN (q + 2) (qep₁ + 1) ≤ ratchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold ratchetCostBudgetN
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)
  have hAdap : CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.ratchetFsAdapterBudgetN
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog1 1)) _
  have hFs : CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.fsRatchetCostBudgetN
    exact min_le_min hRatch
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)) _)
  have hSpk : CryptoVerification.E2E.spkHopBudgetN q qep₁ ℓ ≤ CryptoVerification.E2E.spkHopBudgetN q qep₂ ℓ := by
    unfold CryptoVerification.E2E.spkHopBudgetN
    exact min_le_min (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _) _))
  unfold sessionRAMTimeMax ramTime
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hRatch hAdap) hFs) hSpk) _)) _) _

theorem ramWidthOK_mono_qep {ℓ w n q qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₂ q n) n) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₁ q n) n := by
  unfold RAMWidthOK at hW ⊢
  have hm := sessionRAMTimeMax_mono_qep (ℓ := ℓ) (q := q) (n := n) hle
  have hprod : (2 * sessionRAMTimeMax ℓ qep₁ q n + n + 1) * (w + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep₂ q n + n + 1) * (w + 1) :=
    Nat.mul_le_mul_right (w + 1) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) n) 1)
  have hlog := Nat.log_mono_right (b := 2) hprod
  omega

/-! ## §2. `DFQuerySuite` Inhabitation (`dfQuerySuite_opCap`) -/

private theorem sessOpAnsCapLocal_eq (ℓ : ℕ) (o : SessOp) : sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  all_goals rfl

private theorem sessOpOfBaseTagLocal_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · rfl
  · rfl

/-- Concrete `DFQuerySuite` instance across all 38 tags of `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
private theorem dfQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none =>
          rw [h] at hy
          exact le_trans hy (Nat.zero_le _)
      | some o =>
          rw [h] at hy
          exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hcapEq : (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [sessOpOfBaseTagLocal_eq g]
      cases sessOpOfBaseTag g with
      | none => rfl
      | some o => exact (sessOpAnsCapLocal_eq ℓ o).symm
    have hxqEq : (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag
          fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0
            capTag fig8CapNat)).XQ g x
      rw [hcapEq]
      rfl
    rw [hxqEq]
    exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

/-! ## §3. Crypto Hook Discharges (`wireSnapMkPubDF_sessOK`, `parseRecvDF_sessOK`, `knownSeedDF_sessOK`) -/


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w

private theorem wireSnapMkPubDF_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
 w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc := by
  intro Γ P inpE Be hinp
  exact (wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto inpE
    (hinp.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2⟩) le_rfl)).conseq (fun _ h => h)
    (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩) (by
      have hc1 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
      have hc2 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
      have hc3 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
      linarith)

private theorem parseRecvDF_sessOK {bW : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hbW : Fits w (400 * bW + 2 ^ 31))
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
 w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    ParseRecvDFSpec (hw0 := by omega) A qc idA idB bW (1650 * bW + 2 ^ 40) := by
  intro Γ P qBE pqE wE hqQ hqPq hqW hPost
  have hBc : (2 ^ 32 : ℕ) < 2 ^ 64 := by norm_num
  exact (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto idA idB (2 ^ 32) hBc
    (Pw := fun ρ w0 => w0 = wE.eval ρ) qBE pqE wE
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial)
    (noGrow_sessOK pqE hqPq fun ρ hp _ => pq_len_le_3600000_of_sat_pqShp hℓ _ (hPost ρ hp).1)
    (noGrow_sessOK wE hqW fun ρ hp _ => ⟨(hPost ρ hp).2, rfl⟩)).conseq (fun _ h => h)
    (fun ρ _ _ hy parsed hparsed => by
      obtain ⟨_, hpq, hctrB, hpt, hctr, w0, rfl, hctLen, _⟩ := hy parsed hparsed
      exact ⟨hpq, hctrB, hpt, hctr, by omega⟩)
    (by
      have hc1 : 25007 * 192 + 2 ^ 39 + 2 ^ 38 + 2 ^ 27 ≤ (2 ^ 40 : ℕ) := by norm_num
      have hwM : 25007 * w ≤ 25007 * 192 := Nat.mul_le_mul_left 25007 hw192
      linarith)

private theorem knownSeedDF_sessOK {q j : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
 (hbHon : Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31))
 (idA idB : IdentityKey)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
 w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    KnownSeedDFSpec (hw0 := by omega) A qc idA idB q
      (25001 * q + 25000) (2 ^ 32) q j (2 ^ 40 * (q + 1)) := by
  intro Γ P snapsE qBE tE wE c'E hqSn hqQ hqT hqW hqC' hPost
  have h32 : (2 ^ 32 : ℕ) = 4294967296 := by norm_num
  have h64 : (2 ^ 64 : ℕ) = 18446744073709551616 := by norm_num
  have hLs : q + 1 < 2 ^ 64 := by linarith
  have hKc : 25001 * q + 25000 < 2 ^ 64 := by linarith
  have hBcap : (2 ^ 32 : ℕ) < 2 ^ 64 := by norm_num
  have hbW : Fits w (400 * L_honest ℓ + 2 ^ 31) :=
    fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) hbHon
  have hncLe62 : natCap j ≤ 2 ^ 62 := by
    dsimp only [natCap]
    have h60 : (2 ^ 60 : ℕ) = 1152921504606846976 := by norm_num
    have h62 : (2 ^ 62 : ℕ) = 4611686018427387904 := by norm_num
    have hjm : j * 25010 ≤ 4294967296 * 25010 := Nat.mul_le_mul_right 25010 (by linarith)
    linarith
  refine (knownSeedDecryptAtomicFastC_sessOK (bW := L_honest ℓ) (bC := L_honest ℓ)
    hw64 hw192 hPt hℓ hbW hbHon hLs hKc hBcap A qc hCrypto idA idB
    snapsE qBE tE wE c'E
    (noGrow_sessOK snapsE hqSn fun ρ hp _ e he => by
      have hmem := List.mem_of_mem_take he
      obtain ⟨hsat, hraw, _, _⟩ := hPost ρ hp
      exact ⟨(hsat.2 e hmem).2.1.trans hncLe62, hraw e hmem⟩)
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial) (noGrow_sessOK tE hqT fun _ _ _ => trivial)
    (noGrow_sessOK wE hqW fun ρ hp _ => (hPost ρ hp).2.2.1)
    (noGrow_sessOK c'E hqC' fun ρ hp _ => (hPost ρ hp).2.2.2)).conseq (fun _ h => h)
    (fun _ _ _ hy decOpt out hdec hout => by
      obtain ⟨h1, h2, _, _⟩ := hy decOpt out hdec hout
      exact ⟨h1, h2⟩)
    ?_
  have hLhBnd : 2200 * L_honest ℓ + 300 * L_honest ℓ ≤ 26000000000 := by
    dsimp only [L_honest]
    have hℓLe : 6 * ℓ + 2 ^ 22 ≤ 6 * 10 ^ 6 + 2 ^ 22 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hℓ)) (2 ^ 22)
    have hm1 := Nat.mul_le_mul_left 2200 hℓLe
    have hm2 := Nat.mul_le_mul_left 300 hℓLe
    have hc : 2200 * (6 * 10 ^ 6 + 2 ^ 22) + 300 * (6 * 10 ^ 6 + 2 ^ 22) ≤ 26000000000 := by norm_num
    linarith
  have hqSlope : q * (3 * w + 2 ^ 37) + (25001 * q + 25001) * (w + 2 ^ 20) ≤ 170000000000 * q + 27000000000 := by
    have hw1 : 3 * w + 2 ^ 37 ≤ 137438954048 := by
      have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
      rw [h37]; linarith
    have hw2 : w + 2 ^ 20 ≤ 1048768 := by
      have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
      rw [h20]; linarith
    have hm1 := Nat.mul_le_mul_left q hw1
    have hm2 := Nat.mul_le_mul_left (25001 * q + 25001) hw2
    linarith
  have hc40 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
  have hc37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
  rw [hc40, hc37]
  linarith

/-! ## §4. Full `dfStepHaltedC_opCap_sessOK`, `simDeliverForge_outerSimPkg`, & `simDeliverForge_sessAdvSimHoles` (`#52`) -/

end AutoVars

private theorem dfStepHaltedC_opCap_sessOK {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) :=
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro hw0 A qc
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hSuite := dfQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hw192 (fig8DFAnsCap ℓ q n)
  have hCrypto := dfCryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n)
  have hcapTag : ∀ g₀, Fits w (fig8DFAnsCap ℓ q n g₀) := fits_fig8DFAnsCap hWin hℓ hq32 hW
  have hWire := fits_wire_of_ramWidthOK hℓ hW
  have hbW : Fits w (400 * L_inj ℓ n + 2 ^ 31) :=
    fits_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.le_add_right _ 8)) _) hWire.1
  exact dfStepHaltedC_sessOK_succ (qep₀ := qep) hw64 hw192 hPt hℓ hq32 hk hW hqep
    idA idB (fig8DFAnsCap ℓ q n) hcapTag
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl⟩ le_rfl
    A qc hSuite
    (wireSnapMkPubDF_sessOK hw64 hw192 hPt hℓ A qc hCrypto)
    (parseRecvDF_sessOK hw64 hw192 hPt hℓ hbW idA idB A qc hCrypto)
    (knownSeedDF_sessOK hw64 hw192 hPt hℓ hq32 (Nat.sub_le q (k + 1)) hWire.2 idA idB A qc hCrypto) (by
      have hm : 1650 * L_inj ℓ n ≤ 1800 * L_inj ℓ n := Nat.mul_le_mul_right (L_inj ℓ n) (by norm_num)
      linarith)
    inp hQ

/-- **Closed `OuterSimPkg` for `(v1SessionRedsHaltedClamped … qep q).simDeliverForge` (`0` residual
hypotheses).** -/
noncomputable def simDeliverForge_outerSimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge :=
  let hw0 := pos_of_ramWordWindow hWin
  let hw64 : 64 ≤ w := hWin.1
  let hw192 : w ≤ 192 := hWin.2
  let qep' := min qep (q + 4)
  let R_real : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIfaceDF ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
    { σ := dfHaltedT ℓ Pt, init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam,
      handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep' q
      finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam }
  have hRedEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge = R_real := by
    rw [v1SessionRedsHaltedClamped_simDeliverForge_eq,
      Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted]
    unfold simDeliverForgeRedProgHalted
    simp only [hℓ, ↓reduceDIte]
    rfl
  have hW' : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep' q n) n :=
    ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hqepFit : Fits w (qep' + 1) := by
    have hle : qep' + 1 ≤ q + 5 := Nat.add_le_add_right (Nat.min_le_right qep (q + 4)) 1
    have hlt64 : q + 5 < 2 ^ 64 := by
      have : (2 ^ 32 : ℕ) = 4294967296 := by norm_num
      have : (2 ^ 64 : ℕ) = 18446744073709551616 := by norm_num
      linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hlt64) (Nat.pow_le_pow_right (by decide) hw64)
  let A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) :=
    dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n) fig8CapNat
  have hSz0 := simDeliverForgeClamped_size_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K idA idB Dh encPt encT decT lam
  have hCost0 := simDeliverForgeClamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K idA idB Dh encPt encT decT lam
  let pkgReal : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q A qc
        (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ) R_real :=
    OuterSimPkg.of_sessOK (Ans := A) hw64 hw192
      (fun {_} oa => df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt
        (fun o => (sessOpAnsCap_le_primCap ℓ o).trans
          (by
            dsimp only [outerPrimCap]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ (by decide)) _))
        (fig8DFAnsCap ℓ q n)
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
        oa)
      qc R_real
      (by rwa [hRedEq] at hSz0)
      (by rwa [hRedEq] at hCost0)
      (DFReach ℓ q)
      (valFitsW_smQenc hw64 hℓ hW)
      (fun _ _ hk hR => dfReach_valFitsW hw64 hℓ hq32 hk hR)
      (simDeliverForgeInitHaltedC_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam (fig8DFAnsCap ℓ q n) A qc
        (dfQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam (by omega) hw192 (fig8DFAnsCap ℓ q n)))
      (fun _ hk t ht =>
        dfStepHaltedC_opCap_sessOK hWin hPt hℓ hq32 hk hW' hqepFit
          C K idA idB Dh encPt encT decT lam t ht)
      (fun _ _ => simDeliverForgeFinishHaltedC_sessOK C K Dh encPt encT decT lam A qc)
  hRedEq ▸ pkgReal

/-- **Closed `SessAdvUnliftSimHoles` for `#52` (`SESS-ODF-2`: `simDeliverForge`, `0` residual
hypotheses).** -/
theorem simDeliverForge_sessAdvSimHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SessAdvUnliftSimHoles (sharedWF_df Pt ℓ w n q) (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, h⟩ := hPtF
    exact fun p => (h p).le.trans hk
  exact simDeliverForge_sessAdvSimHoles_of_pkg hWin hLawfulPt hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam
    (simDeliverForge_outerSimPkg hWin hLawfulPt hPt512 hℓ hq32 hW C K idA idB Dh encPt encT decT lam)

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK
