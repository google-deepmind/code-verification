/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.Tactics.RdslBoundTactic
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC1
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.CollisionsA
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhD
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import Computational.Proofs.SignalPqxdh.Security.SigHopB
import Computational.Proofs.SignalPqxdh.Security.SigHopC
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Cost, Query, and Block-Size Bounds for `fgAuth1KeyGapDhProg`

**Checked by Lean.** Syntactic step-cost, query-count, program-size, and output block-size bounds
for `fgAuth1KeyGapDhProg`, together with `CostedReduction.queryBound_eval` soundness bridges.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible] sigAndDdhOracle gapDhDdhOracle
end

theorem a1g_wDdhGdh_eq : KeyIndGapDh.wDdhGdh = gdhChalW := by
  funext g
  rcases g with g | ⟨⟩ <;> rfl
theorem a1g_wPrimGdh_eq : KeyIndGapDh.wPrimGdh = gdhPrimW := by
  funext g
  rcases g with g | ⟨⟩ <;> rfl
theorem a1g_wsZero_eq : KeyIndGapDh.wsZero = gdhWS := rfl
@[simp] theorem a1g_wSig_inl (g : PTag) : KeyInd1KeyGapDh.wSig1Key (.inl g) = 0 := rfl
@[simp] theorem a1g_wSig_inrl (m : ℕ+) : KeyInd1KeyGapDh.wSig1Key (.inr (.inl m)) = 1 := rfl
@[simp] theorem a1g_wSig_inrr (u : Unit) : KeyInd1KeyGapDh.wSig1Key (.inr (.inr u)) = 0 := rfl
@[simp] theorem a1g_wDdh_inl (g : PTag) : KeyInd1KeyGapDh.wDdh1Key (.inl g) = 0 := rfl
@[simp] theorem a1g_wDdh_inrl (m : ℕ+) : KeyInd1KeyGapDh.wDdh1Key (.inr (.inl m)) = 0 := rfl
@[simp] theorem a1g_wDdh_inrr (u : Unit) : KeyInd1KeyGapDh.wDdh1Key (.inr (.inr u)) = 1 := by
  rcases u with ⟨⟩
  rfl
@[simp] theorem a1g_wPrim_inl (g : PTag) : KeyInd1KeyGapDh.wPrim1Key (.inl g) = 1 := rfl
@[simp] theorem a1g_wPrim_inr (t : ℕ+ ⊕ Unit) : KeyInd1KeyGapDh.wPrim1Key (.inr t) = 0 := rfl
@[simp] theorem a1g_wsZero1Key (s : PSamp) : KeyInd1KeyGapDh.wsZero1Key s = 0 := rfl

@[simp] theorem a1g_liftGdhComp_queries_ddh {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (KeyInd1KeyGapDh.liftGdhComp c).queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key =
    c.queries gdhChalW gdhWS := by
  rw [KeyInd1KeyGapDh.liftGdhComp_queries_ddh, a1g_wDdhGdh_eq, a1g_wsZero_eq]

@[simp] theorem a1g_liftGdhComp_queries_prim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (KeyInd1KeyGapDh.liftGdhComp c).queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key =
    c.queries gdhPrimW gdhWS := by
  rw [KeyInd1KeyGapDh.liftGdhComp_queries_prim, a1g_wPrimGdh_eq, a1g_wsZero_eq]

/-! ## Step cost -/

section
set_option linter.unusedSimpArgs false
local macro "a1g_step_cost_simp" : tactic => `(tactic|
  simp only [a1gStepC, a1gPreC, a1gInitPrinC, a1gGenSpkC, a1gStep2C, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C,
    KeyInd1KeyGapDh.liftGdhComp_costUB, KeyInd1KeyGapDh.sigChalQ_dsl_costUB, onBaseF_costUB, fgInitPrinC_costUB,
    fgGenSpkC_costUB, fgSendC_true_costUB, fgSendC_false_costUB, fgRecvB_true_costUB, fgRecvB_false_costUB,
    fgRoC_costUB, fgRoRootC_costUB, fgRegisterC_costUB, corruptB_costUB, genOpkB_costUB, findHonestC_costUB,
    isGameSpkC_costUB, isGameOpkC_costUB, resolveSigPkC_costUB, koskBundleOkPowsC_costUB, lookupSpkSkC_costUB,
    twoSideC_costUB, twoSideOptC_costUB, patchC_costUB, mkSecretPosC_costUB, rootPatchC_costUB, firstMsgADE_costUB,
    sidEq_costUB, optU32Eq_costUB, kyberCheckE_costUB, sendGuardE,
    bindV, letV, caseOptV, caseSumV, findMV, eCaseOpt, eCaseSum, eFind, eAny, eMap, natEq, nat2Eq, nat3Eq, isSomeE,
    optFst, optSnd, bytesEmpty, slice32, q4, stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO,
      stUsedN,
    stKyb, stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd, seMk, peSecIKA0, peIkAPk, peSecIKAsign,
    peIkSignPk, peCorrupted, peMk, peUpd, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, sbMk, buIkB, buSpkId, buSpkB,
      buSpkSig,
    buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk, hdMk, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk,
      fsUpd,
    paU, paV, paDh1, paTI, paTS, pa2U, pa2V, pa2Role, pa2TS, pa2Dh1, aNone, aInitPrin, aBundle, aSendFresh,
      aSendUnfresh,
    Comp.costUB_liftChal, Comp.costUB_letC, costUB_encEC, costUB_encKEM, costUB_bytesTakeK, costUB_bytesDrop,
    costUB_bytesLen, costUB_bytesBeq, costUB_litBytes, costUB_u32OfNat, costUB_u32Beq, costUB_sampleBytes32,
    costUB_sampleBytes32C, costUB_sampleRandom64C, costUB_sampleDrKey96C, costUB_queryPrim, costUB_queryPrimC,
    costUB_queryDdh, Ty.wd, costUB_v, Comp.costUB, Expr.costUB, PNat.val_ofNat, F_X25519_length, List.length_nil,
    bits_0, bits_1, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, ite_true, ite_false, Bool.false_eq_true])

private theorem a1g_caseSumV_v_costUB_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γs Γ : List (Ty pqSig)}
    [Ext Γs Γ] {τ₁ τ₂ τ : Ty pqSig}
    (q : Var Γs (.sum τ₁ τ₂)) (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₂ :: Γ) τ)
    {bl br : Nat} (hl : (kl .vz).costUB ≤ bl) (hr : (kr .vz).costUB ≤ br) :
    (caseSumV (v (Δ := Γ) q) kl kr).costUB ≤ bl + br + 2 := by
  simp only [caseSumV, Comp.caseSumC, Comp.costUB, costUB_v]
  omega

private theorem a1g_fgInitPrin2C_costUB_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) :
    (fgInitPrin2C (Δ := Δ) K pa sim u).costUB ≤ 600 + 20 * K := by
  unfold fgInitPrin2C; a1g_step_cost_simp; omega

private theorem a1g_fgGenSpk2C_costUB_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) :
    (fgGenSpk2C (Δ := Δ) K pa sim x).costUB ≤ 9500 + 30 * K := by
  unfold fgGenSpk2C; a1g_step_cost_simp; omega

private theorem a1g_fgSend2C_costUB_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fgSend2C (Δ := Δ) S K opk pa sim x).costUB ≤ 92000 + 6900 * K + 1200 * min K S.N_dh := by
  cases opk <;> (unfold fgSend2C; a1g_step_cost_simp; simp only [authMaxMsgLen_val, authMaxWireLen_val, bits_4096]; generalize min K S.N_dh = md; omega)

private theorem a1g_fgStepC_costUB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStepC (Δ := Δ) S K pa sim q).costUB ≤ 355000 + 29000 * K + 9500 * S.N_dh := by
  have := bits_le_succ (nRecvEff S)
  have := nRecvEff_le_N_dh S
  have := bits_le_succ (nSendOpkEff S)
  have := nSendOpkEff_le_N_dh S
  have := bits_le_succ (nSendNoOpkEff S)
  have := nSendNoOpkEff_le_N_dh S
  have : bits S.N_send_opk_tot ≤ S.N_dh + 1 := by
    have := bits_le_succ S.N_send_opk_tot
    unfold Setup.N_dh Setup.N_send_tot
    omega
  have := Nat.min_le_right K S.N_dh
  unfold fgStepC
  refine le_trans (a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgInitPrinC_costUB K pa sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (by rw [onBaseF_costUB, corruptB_costUB])) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgGenSpkC_costUB S K pa sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (by rw [onBaseF_costUB, genOpkB_costUB])) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgSendC_true_costUB S K pa sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgSendC_false_costUB S K pa sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRecvB_true_costUB S K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRecvB_false_costUB S K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRoC_costUB K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRoRootC_costUB K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (show ((Comp.ret (.pair aNone (v sim)) : CG _ RSF)).costUB ≤ 20 by a1g_step_cost_simp; omega)
      (le_of_eq (fgRegisterC_costUB sim _))) ?_
  omega

private theorem a1g_fgStep2C_costUB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStep2C (Δ := Δ) S K pa sim q).costUB ≤ 355000 + 29000 * K + 9500 * min K S.N_dh := by
  unfold fgStep2C
  refine le_trans (a1g_caseSumV_v_costUB_le _ _ _ (a1g_fgInitPrin2C_costUB_le K pa sim _) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (by rw [onBaseF_costUB, corruptB_costUB])) <|
    a1g_caseSumV_v_costUB_le _ _ _ (a1g_fgGenSpk2C_costUB_le K pa sim _) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (by rw [onBaseF_costUB, genOpkB_costUB])) <|
    a1g_caseSumV_v_costUB_le _ _ _ (a1g_fgSend2C_costUB_le S K true pa sim _) <|
    a1g_caseSumV_v_costUB_le _ _ _ (a1g_fgSend2C_costUB_le S K false pa sim _) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRecvB_true_costUB S K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRecvB_false_costUB S K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRoC_costUB K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (le_of_eq (fgRoRootC_costUB K sim _)) <|
    a1g_caseSumV_v_costUB_le _ _ _ (show ((Comp.ret (.pair aNone (v sim)) : CG _ RSF)).costUB ≤ 20 by a1g_step_cost_simp; omega)
      (le_of_eq (fgRegisterC_costUB sim _))) ?_
  generalize min K S.N_dh = md
  omega

private theorem a1g_a1gPreC_costUB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (sigB : Var Γ₃ .nat) (q : Var Γ₄ authQueryTy) :
    (a1gPreC (Δ := Δ) S K pa sim sigB q).costUB ≤ 9500 + 80 * K + 30 * S.N_dh := by
  have := bits_le_succ (nRecvEff S)
  have := nRecvEff_le_N_dh S
  unfold a1gPreC
  a1g_step_cost_simp
  omega

private theorem a1g_a1gPre2C_costUB_le (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (sigB : Var Γ₃ .nat) (q : Var Γ₄ authQueryTy) :
    (a1gPre2C (Δ := Δ) K pa sim sigB q).costUB ≤ 9500 + 80 * K := by
  unfold a1gPre2C
  a1g_step_cost_simp
  omega

theorem a1gStepC_costUB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1gStTy) (q : Var Γ₂ authQueryTy) :
    (a1gStepC S K (Δ := Δ) st q).costUB ≤ 365000 + 30000 * K + 10000 * S.N_dh := by
  unfold a1gStepC
  simp only [letV, bindV, caseSumV, Comp.letC, Comp.iteC, Comp.caseSumC, Comp.costUB,
    KeyInd1KeyGapDh.liftGdhComp_costUB, aNone, stPrin, fsBase, paDh1, paTI, peCorrupted,
    eCaseOpt, eFind, natEq, costUB_v, Expr.costUB, Ty.wd, PNat.val_ofNat, bits_0, bits_1]
  have hPre := a1g_a1gPreC_costUB_le S K
    (Δ := .nat :: fgSimTy :: paramsTy :: Δ) (.vz : Var (paramsTy :: Δ) _) (.vz : Var (fgSimTy :: paramsTy :: Δ) _)
    (.vz : Var (.nat :: fgSimTy :: paramsTy :: Δ) _) q
  have hStep := a1g_fgStepC_costUB_le S K
    (Δ := .unit :: (.sum RSB .unit) :: .nat :: fgSimTy :: paramsTy :: Δ)
    (.vz : Var (paramsTy :: Δ) _) (.vz : Var (fgSimTy :: paramsTy :: Δ) _) q
  clear * - hPre hStep
  omega

theorem a1gStep2C_costUB_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1g2StTy) (q : Var Γ₂ authQueryTy) :
    (a1gStep2C S K (Δ := Δ) st q).costUB ≤ 365000 + 30000 * K + 10000 * min K S.N_dh := by
  unfold a1gStep2C
  simp only [letV, bindV, caseSumV, Comp.letC, Comp.iteC, Comp.caseSumC, Comp.costUB,
    KeyInd1KeyGapDh.liftGdhComp_costUB, aNone, stPrin, fsBase, pa2Role, peCorrupted,
    eCaseSum, eCaseOpt, eFind, natEq, costUB_v, Expr.costUB, Ty.wd, PNat.val_ofNat, bits_0, bits_1]
  have hPre := a1g_a1gPre2C_costUB_le K
    (Δ := .nat :: fgSimTy :: a1gParams2Ty :: Δ) (.vz : Var (a1gParams2Ty :: Δ) _) (.vz : Var (fgSimTy :: a1gParams2Ty :: Δ) _)
    (.vz : Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) _) q
  have hStep := a1g_fgStep2C_costUB_le S K
    (Δ := .unit :: (.sum RSB .unit) :: .nat :: fgSimTy :: a1gParams2Ty :: Δ)
    (.vz : Var (a1gParams2Ty :: Δ) _) (.vz : Var (fgSimTy :: a1gParams2Ty :: Δ) _) q
  clear * - hPre hStep
  generalize min K S.N_dh = md at hStep ⊢
  omega

theorem a1g_handle_cost_le_v2 (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).handle.cost ≤ 365000 + 30000 * K + 10000 * min K S.N_dh :=
  Nat.le_trans (Comp.cost_le_costUB _) (a1gStep2C_costUB_le S K (Γ₁ := [a1g2StTy, authQueryTy]) (Γ₂ := [a1g2StTy,
    authQueryTy]) (Δ := [a1g2StTy, authQueryTy]) .vz (.vs .vz))

theorem a1g_handle_cost_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).handle.cost ≤ 365000 + 30000 * K + 10000 * S.N_dh := by
  have := a1g_handle_cost_le_v2 S K
  have := Nat.min_le_right K S.N_dh
  omega

theorem a1g_finish_cost_le_v2 (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).finish.cost ≤ 1100 + 1100 * K + 1000 * min K S.N_dh + 1000 * min K S.N_sess_tot +
        200 * (K * min K S.N_dh) + 200 * (min K S.N_dh * min K S.N_dh) + 50 *
    (min K S.N_dh * min K S.N_sess_tot) := by
  dsimp only [fgAuth1KeyGapDhProg, a1g2FinishDsl, letV, Comp.letC, Comp.cost, Expr.cost]
  rw [KeyInd1KeyGapDh.renameComp_cost]
  have hUB : (KeyInd1KeyGapDh.liftGdhComp (fgFinish2Dsl S K)).cost ≤
    1080 + 1100 * K + 1000 * min K S.N_dh + 1000 * min K S.N_sess_tot +
        200 * (K * min K S.N_dh) + 200 * (min K S.N_dh * min K S.N_dh) + 50 * (min K S.N_dh * min K S.N_sess_tot) :=
          by
    refine Nat.le_trans (Comp.cost_le_costUB _) ?_
    rw [KeyInd1KeyGapDh.liftGdhComp_costUB]
    simp only [fgFinish2Dsl, fgExtract2C, findMap2C, logScan2C, respCand2C, initDh1Cand2C, bindV, letV, caseOptV,
      findMV,
      mapMV, foldMV, eCaseOpt, eCaseSum, eFind, eMap, natEq, nat2Eq, bytesEmpty, slice32, zero32, stPrin, stSpks,
        stSess,
      seSid, sePeerSpk, seEkASk, peIkAPk, sbSpkSk, sbSpkPk, fsBase, fsLog, fsResp, fsPows, pa2U, pa2V, pa2Dh1,
        Comp.letC,
      costUB_bytesTakeK, costUB_bytesDrop, costUB_bytesBeq, costUB_litBytes, costUB_queryPrimC, costUB_queryDdh,
      Ty.wd, v, Comp.costUB, Expr.costUB, PNat.val_ofNat, List.length_nil, List.length_replicate, bits_32, bits_96]
    generalize min K S.N_dh = md
    generalize min K S.N_sess_tot = ms
    ring_nf
    omega
  omega

theorem a1g_finish_cost_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).finish.cost ≤ 1100 + 1100 * K + 1000 * S.N_dh + 1000 * S.N_sess_tot +
        200 * (K * S.N_dh) + 200 * (S.N_dh * S.N_dh) + 200 * (S.N_dh * S.N_sess_tot) := by
  have := a1g_finish_cost_le_v2 S K
  have hd := Nat.min_le_right K S.N_dh
  have hs := Nat.min_le_right K S.N_sess_tot
  have := Nat.mul_le_mul_left K hd
  have := Nat.mul_le_mul hd hd
  have := Nat.mul_le_mul hd hs
  omega

private theorem two_mul_log2_le (n : ℕ) : 2 * Nat.log 2 n ≤ n := by
  have hpow : ∀ k, 1 ≤ k → 2 * k ≤ 2 ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · decide
      · have := ih (by omega)
        have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
        omega
  by_cases hn : n < 2
  · interval_cases n <;> simp
  · have := hpow _ (Nat.log_pos (show 1 < 2 by omega) (show 2 ≤ n by omega))
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega

private theorem bits_le_log2_add_one {n D : ℕ} (h : n ≤ D) : bits n ≤ Nat.log 2 D + 1 :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem sampleSpkPair2C_costUB_le (S : Setup) {Δ : List (Ty pqSig)} :
    (sampleSpkPair2C S (Δ := Δ)).costUB ≤ 20 + 2 * Nat.log 2 S.N_dh := by
  unfold sampleSpkPair2C
  split_ifs with h0
  · simp [Comp.costUB, Expr.costUB]
    omega
  · have hSpkPos : 0 < S.N_id * S.N_recv := by
      unfold Setup.N_spk_tot at h0
      omega
    have hIdPos : 1 ≤ S.N_id := by rcases Nat.eq_zero_or_pos S.N_id with hZ | hP <;> [simp [hZ] at hSpkPos; omega]
    have hbId := bits_le_log2_add_one (n := S.N_id) (D := S.N_dh) (by unfold Setup.N_dh; omega)
    have hbRecv := bits_le_log2_add_one (n := S.N_recv) (D := S.N_dh) (by
      have := Nat.mul_le_mul_right S.N_recv hIdPos
      unfold Setup.N_dh Setup.N_spk_tot
      omega)
    simp only [bindV, v, Comp.sampleIndexC, pqGapDhIface, pqChalIface, pqSamplers, PSamp.cost, Comp.costUB,
      Expr.costUB, bits] at hbId hbRecv ⊢
    omega

private theorem bernoulliRatioC_costUB_le {Δ : List (Ty pqSig)} (A B D : Nat) (hAB : A + B ≤ D) :
    (bernoulliRatioC (Δ := Δ) A B).costUB ≤ 45 + 3 * Nat.log 2 D := by
  have hb1 := bits_le_log2_add_one hAB
  have hbA := bits_le_log2_add_one (n := A) (D := D) (by omega)
  have hbB := bits_le_log2_add_one (n := B) (D := D) (by omega)
  unfold bernoulliRatioC
  split_ifs <;>
    (simp only [bindV, v, Comp.sampleIndexC, pqGapDhIface, pqChalIface, pqSamplers, PSamp.cost, Comp.costUB,
      Expr.costUB, bits_1]
     simp only [bits] at hb1 hbA hbB ⊢; omega)

private theorem sampleRole2C_costUB_le (S : Setup) {Δ : List (Ty pqSig)} :
    (sampleRole2C S (Δ := Δ)).costUB ≤ 120 + 7 * Nat.log 2 S.N_dh := by
  unfold sampleRole2C
  by_cases h0 : S.N_id = 0
  · simp [h0, Comp.costUB, Expr.costUB]
    omega
  · simp only [h0, ↓reduceIte]
    have hIdPos : 1 ≤ S.N_id := by omega
    have hbId := bits_le_log2_add_one (n := S.N_id) (D := S.N_dh) (by unfold Setup.N_dh; omega)
    have hTot : 1 + S.N_send_opk + S.N_send_no_opk ≤ S.N_dh := by
      unfold Setup.N_dh Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
      nlinarith
    have hbTot := bits_le_log2_add_one hTot
    have hbO := bits_le_log2_add_one (n := S.N_send_opk) (D := S.N_dh) (by omega)
    have hbN := bits_le_log2_add_one (n := S.N_send_no_opk) (D := S.N_dh) (by omega)
    have hBern := bernoulliRatioC_costUB_le (Δ := .nat :: .nat :: Δ) S.N_send_opk S.N_send_no_opk S.N_dh (by omega)
    simp only [pqGapDhIface, pqChalIface, pqSamplers] at hBern
    split_ifs <;>
      simp only [bindV, natEq, v, Comp.iteC, Comp.sampleIndexC, pqGapDhIface, pqChalIface, pqSamplers, PSamp.cost,
        Comp.costUB, Expr.costUB, bits_0] <;>
      (simp only [bits] at hbId hbTot hbO hbN ⊢; omega)

theorem a1g_init_cost_le_v2 (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).init.cost ≤ 280 + 10 * Nat.log 2 S.N_dh := by
  dsimp only [fgAuth1KeyGapDhProg]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  have := sampleRole2C_costUB_le S (Δ := [.prod (B 32) (B 32)])
  have := sampleSpkPair2C_costUB_le S (Δ := [a1gRole2Ty, .prod (B 32) (B 32)])
  have hbB : bits (min K (min S.N_spk_tot S.N_recv)) ≤ Nat.log 2 S.N_dh + 1 :=
    bits_le_log2_add_one (by
      have := le_trans (Nat.min_le_right K _) (Nat.min_le_left S.N_spk_tot S.N_recv)
      unfold Setup.N_dh
      omega)
  simp only [a1g2InitDsl, KeyInd1KeyGapDh.liftGdhComp_costUB, fgInit2Dsl, emptySimE, emptyAuthStE, fsMk, stMk, bindV,
    v, costUB_sampleBoolC, Comp.costUB, Expr.costUB]
  omega

theorem a1g_init_cost_le (S : Setup) (K : Nat) : (fgAuth1KeyGapDhProg S K).init.cost ≤ 300 + 5 * S.N_dh := by
  have := a1g_init_cost_le_v2 S K
  have := two_mul_log2_le S.N_dh
  omega

end

theorem fgAuth1KeyGapDhProg_totalCost_le (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).totalCost b.q_total ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b := by
  have hH := a1g_handle_cost_le S b.q_total
  have hF := a1g_finish_cost_le S b.q_total
  have hI := a1g_init_cost_le S b.q_total
  change (fgAuth1KeyGapDhProg S b.q_total).init.cost + b.q_total *
    max 1 ((fgAuth1KeyGapDhProg S b.q_total).handle.cost + 32) + (fgAuth1KeyGapDhProg S b.q_total).finish.cost ≤ _
  generalize (fgAuth1KeyGapDhProg S b.q_total).init.cost = cI at hI ⊢
  generalize (fgAuth1KeyGapDhProg S b.q_total).handle.cost = cH at hH ⊢
  generalize (fgAuth1KeyGapDhProg S b.q_total).finish.cost = cF at hF ⊢
  rw [show max 1 (cH + 32) = cH + 32 by omega]
  refine le_trans ?_
    (SignalPqxdh.LegacyCosted.legacy_le_stepCostBudget_of_lead_le _root_.SignalPqxdh.Security.stepCostLead_floor_le S
    b)
  generalize b.q_total = q at *
  have := Nat.mul_le_mul_left q (show cH + 32 ≤ 365032 + 30000 * q + 10000 * S.N_dh by omega)
  nlinarith [Nat.zero_le (q * S.N_dh), Nat.zero_le (q * S.N_sess_tot), Nat.zero_le (S.N_dh * S.N_sess_tot)]

theorem fgAuth1KeyGapDhProg_totalCost_le_security (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).totalCost b.q_total ≤ _root_.SignalPqxdh.Security.stepCostBudget S b := by
  have hH := a1g_handle_cost_le_v2 S b.q_total
  have hF := a1g_finish_cost_le_v2 S b.q_total
  have hI := a1g_init_cost_le_v2 S b.q_total
  change (fgAuth1KeyGapDhProg S b.q_total).init.cost + b.q_total *
    max 1 ((fgAuth1KeyGapDhProg S b.q_total).handle.cost + 32) + (fgAuth1KeyGapDhProg S b.q_total).finish.cost ≤ _
  generalize (fgAuth1KeyGapDhProg S b.q_total).init.cost = cI at hI ⊢
  generalize (fgAuth1KeyGapDhProg S b.q_total).handle.cost = cH at hH ⊢
  generalize (fgAuth1KeyGapDhProg S b.q_total).finish.cost = cF at hF ⊢
  rw [show max 1 (cH + 32) = cH + 32 by omega]
  refine le_trans ?_
    (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  generalize min b.q_total S.N_dh = md at hH hF ⊢
  generalize min b.q_total S.N_sess_tot = ms at hF ⊢
  generalize Nat.log 2 S.N_dh = ld at hI ⊢
  generalize Nat.log 2 S.N_sess_tot = ls at ⊢
  generalize b.q_total = q at *
  have := Nat.mul_le_mul_left q (show cH + 32 ≤ 365032 + 30000 * q + 10000 * md by omega)
  nlinarith [Nat.zero_le (q * md), Nat.zero_le (q * ms), Nat.zero_le (md * ms), Nat.zero_le (q * ld),
    Nat.zero_le (q * ls)]

/-! ## Query counts -/

section
set_option linter.unusedSimpArgs false
local macro "a1g_sig_q_simp" : tactic => `(tactic|
  simp only [a1gStepC, a1gPreC, a1gInitPrinC, a1gGenSpkC, a1gStep2C, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C, Comp.letC,
    Comp.iteC,
    KeyInd1KeyGapDh.liftGdhComp_queries_sig, KeyInd1KeyGapDh.sigChalQ_dsl_queries_sig, bindV, letV, caseOptV,
      caseSumV,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.queryPrimC, a1g_wSig_inl, a1g_wsZero1Key, Comp.queries,
    Nat.zero_max, Nat.max_zero, max_self, Nat.add_zero, Nat.zero_add])

local macro "a1g_ddh_q_simp" : tactic => `(tactic|
  simp only [a1gStepC, a1gPreC, a1gInitPrinC, a1gGenSpkC, a1gStep2C, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C,
    Comp.queries_letC, Comp.iteC,
    a1g_liftGdhComp_queries_ddh, KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh, queries_liftChal_gdhChalW,
      queries_queryDdh_chal,
    onBaseF_chal, fgInitPrinC_chal, fgGenSpkC_chal, fgSendC_chal, fgRecvB_chal, fgRoC_chal, fgRoRootC_chal,
      fgRegisterC_chal,
    twoSideC_chal, twoSideOptC_chal, patchC_chal, mkSecretPosC_chal, rootPatchC_chal, fgStepC, fgStep2C, fgInitPrin2C,
      fgGenSpk2C,
    fgSend2C, Comp.sampleDrKey96C, gdhChalW, gdhWS, bindV, letV, caseOptV, caseSumV, Comp.sampleBytes32C,
      Comp.sampleRandom64C,
    Comp.queryPrimC, a1g_wDdh_inl, a1g_wsZero1Key, Comp.queries, ite_true, ite_false, Bool.false_eq_true,
    Nat.zero_max, Nat.max_zero, max_self, Nat.add_zero, Nat.zero_add, Nat.mul_one])

local macro "a1g_prim_q_simp" : tactic => `(tactic|
  simp only [a1gStepC, a1gPreC, a1gInitPrinC, a1gGenSpkC, a1gStep2C, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C,
    Comp.queries_letC, Comp.iteC,
    a1g_liftGdhComp_queries_prim, KeyInd1KeyGapDh.sigChalQ_dsl_queries_prim, findHonestC_queries, isGameSpkC_queries,
      isGameOpkC_queries,
    resolveSigPkC_queries, queries_liftChal_gdhPrimW, queries_queryDdh_prim, onBaseF_prim, fgInitPrinC_prim,
      fgGenSpkC_prim, fgSendC_prim,
    fgRecvB_prim, fgRoC_prim, fgRoRootC_prim, fgRegisterC_prim, corruptB_queries, genOpkB_queries, twoSideC_prim,
      twoSideOptC_prim,
    patchC_prim, mkSecretPosC_prim, rootPatchC_prim, koskBundleOkPowsC_prim, lookupSpkSkC_prim, fgStepC, fgStep2C,
      fgInitPrin2C, fgGenSpk2C,
    fgSend2C, Comp.sampleBytes32, Comp.sampleDrKey96C, Comp.queryPrim, primW, primWS, gdhPrimW, gdhWS, bindV, letV,
      caseOptV, caseSumV,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.queryPrimC, a1g_wPrim_inl, a1g_wsZero1Key, Comp.queries, ite_true,
      ite_false,
    Bool.false_eq_true, Nat.zero_max, Nat.max_zero, max_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one])

private theorem a1g_caseSumV_v_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γs Γ : List (Ty pqSig)}
    [Ext Γs Γ] {τ₁ τ₂ τ : Ty pqSig} {w : I.Tag → Nat} {ws : I.smp.Samp → Nat}
    (q : Var Γs (.sum τ₁ τ₂)) (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₂ :: Γ) τ)
    {b : Nat} (hl : (kl .vz).queries w ws ≤ b) (hr : (kr .vz).queries w ws ≤ b) :
    (caseSumV (v (Δ := Γ) q) kl kr).queries w ws ≤ b :=
  Nat.max_le.2 ⟨hl, hr⟩

private theorem fgStepC_queries_ddh_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStepC (Δ := Δ) S K pa sim q).queries gdhChalW gdhWS ≤ 5 * K := by
  unfold fgStepC
  refine a1g_caseSumV_v_queries_le _ _ _ (by rw [fgInitPrinC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgGenSpkC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgSendC_chal S K true pa sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgSendC_chal S K false pa sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgRecvB_chal S K true sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgRecvB_chal S K false sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoRootC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (Nat.zero_le _) (by rw [fgRegisterC_chal]; omega)

private theorem fgSend2C_queries_ddh_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fgSend2C (Δ := Δ) S K opk pa sim x).queries gdhChalW gdhWS ≤ 5 * K := by
  unfold fgSend2C
  simp only [Comp.queries_letC, Comp.iteC, queries_liftChal_gdhChalW, twoSideC_chal, twoSideOptC_chal,
    patchC_chal, mkSecretPosC_chal, rootPatchC_chal, bindV, letV, caseOptV, Comp.sampleBytes32C,
    Comp.queryPrimC, gdhChalW, gdhWS, Comp.queries, Nat.zero_max, Nat.max_zero, max_self,
    Nat.add_zero, Nat.zero_add, Nat.mul_one]
  clear * -; omega

private theorem fgStep2C_queries_ddh_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStep2C (Δ := Δ) S K pa sim q).queries gdhChalW gdhWS ≤ 5 * K := by
  unfold fgStep2C
  refine a1g_caseSumV_v_queries_le _ _ _ (by unfold fgInitPrin2C; a1g_ddh_q_simp; clear * -; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by unfold fgGenSpk2C; a1g_ddh_q_simp; clear * -; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (fgSend2C_queries_ddh_le S K true pa sim _) <|
    a1g_caseSumV_v_queries_le _ _ _ (fgSend2C_queries_ddh_le S K false pa sim _) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgRecvB_chal S K true sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (le_of_eq (fgRecvB_chal S K false sim _)) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoRootC_chal]; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (Nat.zero_le _) (by rw [fgRegisterC_chal]; omega)

private theorem fgStepC_queries_prim_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStepC (Δ := Δ) S K pa sim q).queries gdhPrimW gdhWS ≤ 100 + S.N_dh * 24 := by
  have hm := Nat.min_le_right K S.N_dh
  unfold fgStepC
  refine a1g_caseSumV_v_queries_le _ _ _ (by rw [fgInitPrinC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_prim, corruptB_queries]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgGenSpkC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_prim, genOpkB_queries]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgSendC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgSendC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRecvB_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRecvB_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoRootC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (Nat.zero_le _) (by rw [fgRegisterC_prim]; clear * -; omega)

private theorem fgSend2C_queries_prim_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fgSend2C (Δ := Δ) S K opk pa sim x).queries gdhPrimW gdhWS ≤ 100 + S.N_dh * 24 := by
  have hm := Nat.min_le_right K S.N_dh
  unfold fgSend2C
  simp only [Comp.queries_letC, Comp.iteC, findHonestC_queries, resolveSigPkC_queries,
    queries_liftChal_gdhPrimW, twoSideC_prim, twoSideOptC_prim, patchC_prim, mkSecretPosC_prim,
    rootPatchC_prim, koskBundleOkPowsC_prim, lookupSpkSkC_prim, bindV, letV, caseOptV,
    Comp.sampleBytes32C, Comp.queryPrimC, gdhPrimW, gdhWS, Comp.queries,
    Nat.zero_max, Nat.max_zero, max_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
  clear * - hm; omega

private theorem fgStep2C_queries_prim_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) :
    (fgStep2C (Δ := Δ) S K pa sim q).queries gdhPrimW gdhWS ≤ 100 + S.N_dh * 24 := by
  have hm := Nat.min_le_right K S.N_dh
  unfold fgStep2C
  refine a1g_caseSumV_v_queries_le _ _ _ (by unfold fgInitPrin2C; a1g_prim_q_simp; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_prim, corruptB_queries]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by unfold fgGenSpk2C; a1g_prim_q_simp; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [onBaseF_prim, genOpkB_queries]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (fgSend2C_queries_prim_le S K true pa sim _) <|
    a1g_caseSumV_v_queries_le _ _ _ (fgSend2C_queries_prim_le S K false pa sim _) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRecvB_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRecvB_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (by rw [fgRoRootC_prim]; clear * - hm; omega) <|
    a1g_caseSumV_v_queries_le _ _ _ (Nat.zero_le _) (by rw [fgRegisterC_prim]; clear * -; omega)

theorem a1gStepC_queries_sig_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1gStTy) (q : Var Γ₂ authQueryTy) :
    (a1gStepC S K (Δ := Δ) st q).queries KeyInd1KeyGapDh.wSig1Key KeyInd1KeyGapDh.wsZero1Key ≤ 2 := by
  a1g_sig_q_simp
  clear * -; omega
theorem a1g_handle_sig_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).handle.queries KeyInd1KeyGapDh.wSig1Key KeyInd1KeyGapDh.wsZero1Key ≤ 2 := by
  dsimp only [fgAuth1KeyGapDhProg, a1g2HandleDsl, authCodec]
  a1g_sig_q_simp
  clear * -; omega
theorem a1gStepC_queries_ddh_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1gStTy) (q : Var Γ₂ authQueryTy) :
    (a1gStepC S K (Δ := Δ) st q).queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key ≤ 5 * K := by
  unfold a1gStepC
  simp only [a1gPreC, a1gInitPrinC, a1gGenSpkC, Comp.queries_letC, Comp.iteC, a1g_liftGdhComp_queries_ddh,
    KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh, queries_liftChal_gdhChalW, queries_queryDdh_chal,
    bindV, letV, caseOptV, caseSumV, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrimC, gdhChalW, gdhWS, a1g_wDdh_inl, a1g_wsZero1Key, Comp.queries,
    ite_true, ite_false, Bool.false_eq_true, Nat.zero_max, Nat.max_zero, max_self,
    Nat.add_zero, Nat.zero_add, Nat.mul_one]
  exact fgStepC_queries_ddh_le S K _ _ _
theorem a1g_handle_ddh_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).handle.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key ≤ 5 * K := by
  dsimp only [fgAuth1KeyGapDhProg, a1g2HandleDsl, authCodec]
  unfold a1gStep2C
  simp only [a1gPre2C, a1gInitPrin2C, a1gGenSpk2C, Comp.queries_letC, Comp.iteC, a1g_liftGdhComp_queries_ddh,
    KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh, queries_liftChal_gdhChalW, queries_queryDdh_chal,
    bindV, letV, caseOptV, caseSumV, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrimC, gdhChalW, gdhWS, a1g_wDdh_inl, a1g_wsZero1Key, Comp.queries,
    ite_true, ite_false, Bool.false_eq_true, Nat.zero_max, Nat.max_zero, max_self,
    Nat.add_zero, Nat.zero_add, Nat.mul_one]
  exact fgStep2C_queries_ddh_le S K _ _ _
theorem a1gStepC_queries_prim_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1gStTy) (q : Var Γ₂ authQueryTy) :
    (a1gStepC S K (Δ := Δ) st q).queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key ≤ 174 + S.N_dh * 30 := by
  have hm := Nat.min_le_right K S.N_dh
  unfold a1gStepC
  simp only [a1gPreC, a1gInitPrinC, a1gGenSpkC, Comp.queries_letC, Comp.iteC, a1g_liftGdhComp_queries_prim,
    KeyInd1KeyGapDh.sigChalQ_dsl_queries_prim, findHonestC_queries, isGameSpkC_queries, isGameOpkC_queries,
    resolveSigPkC_queries, queries_liftChal_gdhPrimW, queries_queryDdh_prim, bindV, letV, caseOptV, caseSumV,
    Comp.sampleBytes32, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrim,
    Comp.queryPrimC, primW, primWS, gdhPrimW, gdhWS, a1g_wPrim_inl, a1g_wsZero1Key, Comp.queries,
    ite_true, ite_false, Bool.false_eq_true, Nat.zero_max, Nat.max_zero, max_self,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
  refine Nat.le_trans (Nat.add_le_add_left (fgStepC_queries_prim_le S K _ _ _) _) ?_
  clear * - hm; omega
theorem a1g_handle_prim_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).handle.queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key ≤
    174 + S.N_dh * 30 := by
  have hm := Nat.min_le_right K S.N_dh
  dsimp only [fgAuth1KeyGapDhProg, a1g2HandleDsl, authCodec]
  unfold a1gStep2C
  simp only [a1gPre2C, a1gInitPrin2C, a1gGenSpk2C, Comp.queries_letC, Comp.iteC, a1g_liftGdhComp_queries_prim,
    KeyInd1KeyGapDh.sigChalQ_dsl_queries_prim, findHonestC_queries, isGameSpkC_queries, isGameOpkC_queries,
    resolveSigPkC_queries, queries_liftChal_gdhPrimW, queries_queryDdh_prim, bindV, letV, caseOptV, caseSumV,
    Comp.sampleBytes32, Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrim,
    Comp.queryPrimC, primW, primWS, gdhPrimW, gdhWS, a1g_wPrim_inl, a1g_wsZero1Key, Comp.queries,
    ite_true, ite_false, Bool.false_eq_true, Nat.zero_max, Nat.max_zero, max_self,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one]
  refine Nat.le_trans (Nat.add_le_add_left (fgStep2C_queries_prim_le S K _ _ _) _) ?_
  omega
end

theorem a1g_finish_sig (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).finish.queries KeyInd1KeyGapDh.wSig1Key KeyInd1KeyGapDh.wsZero1Key = 0 := by
  simp [fgAuth1KeyGapDhProg, a1g2FinishDsl, letV, Comp.letC, Comp.queries, KeyInd1KeyGapDh.renameComp_queries,
    KeyInd1KeyGapDh.liftGdhComp_queries_sig]

theorem a1g_finish_ddh_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).finish.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key ≤
    K + S.N_dh + S.N_sess_tot := by
  dsimp only [fgAuth1KeyGapDhProg, a1g2FinishDsl, letV, Comp.letC, Comp.queries]
  rw [KeyInd1KeyGapDh.renameComp_queries, a1g_liftGdhComp_queries_ddh]
  simp only [queries_queryDdh_chal, fgFinish2Dsl, fgExtract2C, findMap2C, logScan2C, respCand2C, initDh1Cand2C,
    bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.iteC, Comp.letC, Comp.queryPrimC, gdhChalW, Comp.queries]
  (repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left])
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

theorem a1g_finish_prim_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).finish.queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key ≤
    S.N_dh * 4 + S.N_sess_tot * 2 := by
  dsimp only [fgAuth1KeyGapDhProg, a1g2FinishDsl, letV, Comp.letC, Comp.queries]
  rw [KeyInd1KeyGapDh.renameComp_queries, a1g_liftGdhComp_queries_prim]
  simp only [queries_queryDdh_prim, fgFinish2Dsl, fgExtract2C, findMap2C, logScan2C, respCand2C, initDh1Cand2C,
    bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.iteC, Comp.letC, Comp.queryPrimC, gdhPrimW, Comp.queries]
  (repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left])
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

private theorem bernoulliRatioC_queries_zero {Δ : List (Ty pqSig)} (A B : Nat) (w : pqGapDhIface.Tag → Nat) :
    (bernoulliRatioC (Δ := Δ) A B).queries w gdhWS = 0 := by
  unfold bernoulliRatioC
  split_ifs <;> simp [bindV, Comp.sampleIndexC, gdhWS, Comp.queries]
private theorem sampleRole2C_queries_zero (S : Setup) {Δ : List (Ty pqSig)} (w : pqGapDhIface.Tag → Nat) :
    (sampleRole2C S (Δ := Δ)).queries w gdhWS = 0 := by
  unfold sampleRole2C
  split_ifs <;> simp [bindV, Comp.iteC, Comp.sampleIndexC, bernoulliRatioC_queries_zero, gdhWS, Comp.queries]
private theorem sampleSpkPair2C_queries_zero (S : Setup) {Δ : List (Ty pqSig)} (w : pqGapDhIface.Tag → Nat) :
    (sampleSpkPair2C S (Δ := Δ)).queries w gdhWS = 0 := by
  unfold sampleSpkPair2C
  split_ifs <;> simp [bindV, Comp.sampleIndexC, gdhWS, Comp.queries]

theorem a1g_init_sig (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).init.queries KeyInd1KeyGapDh.wSig1Key KeyInd1KeyGapDh.wsZero1Key = 0 := by
  simp [fgAuth1KeyGapDhProg, a1g2InitDsl, bindV, Comp.queries, KeyInd1KeyGapDh.liftGdhComp_queries_sig]
theorem a1g_init_ddh (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).init.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key = 0 := by
  simp only [fgAuth1KeyGapDhProg, a1g2InitDsl, fgInit2Dsl, bindV, Comp.sampleBoolC, a1g_liftGdhComp_queries_ddh,
    sampleRole2C_queries_zero, sampleSpkPair2C_queries_zero, gdhWS, Comp.queries, Nat.add_zero]
theorem a1g_init_prim (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).init.queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key = 0 := by
  simp only [fgAuth1KeyGapDhProg, a1g2InitDsl, fgInit2Dsl, bindV, Comp.sampleBoolC, a1g_liftGdhComp_queries_prim,
    sampleRole2C_queries_zero, sampleSpkPair2C_queries_zero, gdhWS, Comp.queries, Nat.add_zero]

theorem fgAuth1KeyGapDhProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total := by
  change (fgAuth1KeyGapDhProg S b.q_total).totalQueries KeyInd1KeyGapDh.wSig1Key KeyInd1KeyGapDh.wsZero1Key
    b.q_total ≤ _
  dsimp only [CostedReduction.totalQueries]
  rw [a1g_init_sig, a1g_finish_sig]
  have := Nat.mul_le_mul_left b.q_total (a1g_handle_sig_le S b.q_total)
  omega

theorem fgAuth1KeyGapDhProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  change (fgAuth1KeyGapDhProg S b.q_total).totalQueries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key
    b.q_total ≤ _
  dsimp only [CostedReduction.totalQueries]
  rw [a1g_init_ddh, Nat.zero_add]
  have := Nat.mul_le_mul_left b.q_total (a1g_handle_ddh_le S b.q_total)
  have := a1g_finish_ddh_le S b.q_total
  rw [pow_two]
  nlinarith

theorem fgAuth1KeyGapDhProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  change (fgAuth1KeyGapDhProg S b.q_total).totalQueries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key
    b.q_total ≤ _
  dsimp only [CostedReduction.totalQueries]
  rw [a1g_init_prim, Nat.zero_add]
  unfold primQueryBudget
  have := Nat.mul_le_mul_left b.q_total (a1g_handle_prim_le S b.q_total)
  have := a1g_finish_prim_le S b.q_total
  nlinarith

/-! ## Output block-size bound -/

private theorem a1g_valFits_iff_fits {S : Sig} (B : ℕ) : ∀ (t : Ty S) (x : t.denote), ValFits B t x ↔ t.Fits B x
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ | .opt _, none => Iff.rfl
  | .opt t, some a | .sum t _, .inl a | .sum _ t, .inr a => a1g_valFits_iff_fits B t a
  | .prod t u, x => and_congr (a1g_valFits_iff_fits B t x.1) (a1g_valFits_iff_fits B u x.2)
  | .list t, _ => and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ => a1g_valFits_iff_fits B t x)
  | .tbl t, m => forall_congr' fun i => a1g_valFits_iff_fits B t (m i)

private theorem a1g_comp_nq_le_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (hq : ∀ g, 1 ≤ I.qCost g) (hs : ∀ s, 1 ≤ I.smp.sCost s) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps I Γ t) :
    c.nq ≤ c.cost := by
  induction c with
  | ret _ => simp [Comp.nq, Comp.queries, Comp.cost]
  | sample s _ =>
    have := hs s
    dsimp only [Comp.nq, Comp.queries, Comp.cost]
    omega
  | query g _ =>
    have := hq g
    dsimp only [Comp.nq, Comp.queries, Comp.cost]
    omega
  | iter n _ p ih | findM n _ p ih | anyM n _ p ih | mapM n _ p ih | foldM n _ _ p ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left n (show Comp.queries (fun _ => 1) (fun _ => 1) p ≤ p.cost + 1 by omega)
    omega
  | consumeFirstM K _ p mk ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left K (show Comp.queries (fun _ => 1) (fun _ => 1) p ≤ p.cost + mk.cost + 1 by omega)
    omega
  | _ =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at *
    omega

private theorem a1g_fits_to_outputBudget (S : Setup) (b : QueryBudget) (ℓ B0 : Nat) (y : Bytes)
    (hEval : (B 32).Fits B0 y)
    (hB0 : B0 ≤ ℓ + b.q_total * ℓ + (fgAuth1KeyGapDhProg S b.q_total).totalCost b.q_total +
      (fgAuth1KeyGapDhProg S b.q_total).nq b.q_total * ℓ) :
    ValFits (SignalPqxdh.LegacyCosted.outputSizeBudget S b ℓ) (B 32) y := by
  rw [a1g_valFits_iff_fits]
  have hCost := fgAuth1KeyGapDhProg_totalCost_le S b
  have hq : ∀ g, 1 ≤ pqSigAndDdhIface.qCost g := fun g => by
    cases g <;> simp only [pqSigAndDdhIface, pqChalIface, ChallengerOracle.qCost] <;> omega
  have hs : ∀ s, 1 ≤ pqSamplers.sCost s := fun s => by cases s <;> simp [pqSamplers, PSamp.cost]
  have hNq : (fgAuth1KeyGapDhProg S b.q_total).nq b.q_total ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b := by
    refine le_trans ?_ hCost
    set R := fgAuth1KeyGapDhProg S b.q_total
    have hI := a1g_comp_nq_le_cost hq hs R.init
    have hH := a1g_comp_nq_le_cost hq hs R.handle
    have hF := a1g_comp_nq_le_cost hq hs R.finish
    have hMax : R.handle.nq ≤ max pqSigAndDdhIface.uCost (R.handle.cost + (authCodec S).codecCost) :=
      le_trans hH (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
    have := Nat.mul_le_mul_left b.q_total hMax
    dsimp only [CostedReduction.nq, CostedReduction.totalQueries, CostedReduction.totalCost, Comp.nq] at *
    omega
  refine Ty.fits_mono ?_ (B 32) y hEval
  unfold SignalPqxdh.LegacyCosted.outputSizeBudget SignalPqxdh.LegacyCosted.stepCostBudget at *
  have := Nat.mul_le_mul_right ℓ hNq
  nlinarith

theorem fgAuth1KeyGapDhProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    SignalPqxdh.LegacyCosted.GRedBlockBounded S b ℓ (fgAuth1KeyGapDhProg S b.q_total) := fun hq henc A hA x hx y hy =>
  a1g_fits_to_outputBudget S b ℓ _ y
    ((fgAuth1KeyGapDhProg S b.q_total).fits_eval pqO_sizeHonest SignalPqxdh.LegacyCosted.pqSamplers_sizeHonest ℓ
      (fun g x u => (a1g_valFits_iff_fits ℓ _ _).1 (hq g x u)) ℓ (fun t =>
        (a1g_valFits_iff_fits ℓ _ _).1 (henc t)) 0 (fun _ => trivial)
      A b.q_total ℓ (fun u => by
        convert hA u using 1
        funext q
        cases q <;> simp [ReductionDsl.isGameQuery, SignalPqxdh.isGameQuery])
      x ((a1g_valFits_iff_fits ℓ _ _).1 hx) y hy) (by omega)

/-! ## Query-bound soundness bridges -/

private theorem a1g_queryBound_bridge (S : Setup) (K q : Nat)
    (P : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Bool)
    (w : pqSigAndDdhIface.Tag → ℕ) (hw : ∀ g x, P (pqSigAndDdhIface.enc g x) = true → 1 ≤ w g)
    (hU : ∀ n, P (Sum.inl (Sum.inl n)) = false) (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := authSpec S)) q) (U V : Bytes) :
    ((fgAuth1KeyGapDhProg S K).eval A (U, V)).IsQueryBoundP (fun q => P q = true)
      ((fgAuth1KeyGapDhProg S K).totalQueries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight q) :=
  CostedReduction.queryBound_eval (fgAuth1KeyGapDhProg S K) (fun q =>
    P q = true) w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight hw
    (fun n => by
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl n)))) (fun q =>
        P q = true) 0
      rw [isQueryBoundP_query_iff]
      simp [hU])
    A q hA (U, V)

theorem fgAuth1KeyGapDhProg_ddhBounded (S : Setup) (K q : Nat) (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := authSpec S)) q) (U V : Bytes) :
    ((fgAuth1KeyGapDhProg S K).eval A (U, V)).IsQueryBoundP (fun q => isDdhChalQuery q = true)
      ((fgAuth1KeyGapDhProg S K).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
        SignalPqxdh.LegacyCosted.samplerZeroQueryWeight q) :=
  a1g_queryBound_bridge S K q isDdhChalQuery _ (fun g _ hx => by
    rcases g with t | m | ⟨⟩ <;> simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isDdhChalQuery,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight] at hx ⊢) (fun _ => rfl) A hA U V

theorem fgAuth1KeyGapDhProg_sigBounded_syntactic (S : Setup) (K q : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := authSpec S)) q) (U V : Bytes) :
    ((fgAuth1KeyGapDhProg S K).eval A (U, V)).IsQueryBoundP (fun q => isSigChalQuery q = true)
      ((fgAuth1KeyGapDhProg S K).totalQueries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
        SignalPqxdh.LegacyCosted.samplerZeroQueryWeight q) :=
  a1g_queryBound_bridge S K q isSigChalQuery _ (fun g _ hx => by
    rcases g with t | m | ⟨⟩ <;> simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isSigChalQuery,
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight] at hx ⊢) (fun _ => rfl) A hA U V

theorem fgAuth1KeyGapDhProg_primBounded (S : Setup) (K q : Nat) (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := authSpec S)) q) (U V : Bytes) :
    ((fgAuth1KeyGapDhProg S K).eval A (U, V)).IsQueryBoundP (fun q => isPrimQuery q = true)
      ((fgAuth1KeyGapDhProg S K).totalQueries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
        SignalPqxdh.LegacyCosted.samplerZeroQueryWeight q) :=
  a1g_queryBound_bridge S K q isPrimQuery _ (fun g _ hx => by
    rcases g with t | t <;> simp [pqSigAndDdhIface, pqChalIface, isPrimQuery,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight] at hx ⊢) (fun _ => rfl) A hA U V

/-! ## Program-size and run-local block-size bounds -/

section Auth1KeySizeAndWhen
set_option linter.unusedSimpArgs false

@[simp] private theorem a1g_pqxdhOps_opSize (o : pqxdhOps.Op) : pqxdhOps.opSize o = 0 := by
  cases o <;> rfl
@[simp] private theorem a1g_ops_sum_opSize_inl {S : Sig} (O₁ O₂ : Ops S) (o : O₁.Op) :
    (Ops.sum O₁ O₂).opSize (.inl o) = O₁.opSize o :=
  rfl
@[simp] private theorem a1g_ops_sum_opSize_inr {S : Sig} (O₁ O₂ : Ops S) (o : O₂.Op) :
    (Ops.sum O₁ O₂).opSize (.inr o) = O₂.opSize o :=
  rfl
@[simp] private theorem a1g_pqBytesOps_opSize (o : pqBytesOps.Op) : pqBytesOps.opSize o = 0 := rfl
@[simp] private theorem a1g_pqU32Ops_opSize (o : pqU32Ops.Op) : pqU32Ops.opSize o = 0 := rfl
@[simp] private theorem a1g_liftChal_size {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    c.liftChal.size (I := pqChalIface C) = c.size := by
  induction c <;> simp_all [Comp.liftChal, Comp.size, pqChalIface, pqPrimIface]
private theorem a1g_renameExpr_size_aux {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    ∀ {Δ : List (Ty pqSig)} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ), (KeyInd1KeyGapDh.renameExpr ρ e).size = e.size := by
  induction e <;> intro Δ ρ <;> simp [KeyInd1KeyGapDh.renameExpr, Expr.size, *]
@[simp] private theorem a1g_renameExpr_size {Γ Δ : List (Ty pqSig)} {t : Ty pqSig} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ)
    (e : Expr pqxdhOps Γ t) :
    (KeyInd1KeyGapDh.renameExpr ρ e).size = e.size :=
  a1g_renameExpr_size_aux e ρ
private theorem a1g_renameComp_size_aux {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List (Ty pqSig)}
    {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    ∀ {Δ : List (Ty pqSig)} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ), (KeyInd1KeyGapDh.renameComp ρ c).size = c.size := by
  induction c <;> intro Δ ρ <;> simp [KeyInd1KeyGapDh.renameComp, Comp.size, *]
@[simp] private theorem a1g_renameComp_size {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ Δ : List (Ty pqSig)}
    {t : Ty pqSig} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ) (c : Comp pqxdhOps I Γ t) :
    (KeyInd1KeyGapDh.renameComp ρ c).size = c.size :=
  a1g_renameComp_size_aux c ρ
@[simp] private theorem a1g_liftGdhComp_size {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (KeyInd1KeyGapDh.liftGdhComp c).size = c.size := by
  induction c with
  | query g _ => rcases g with g
  | ⟨⟩ <;> rfl | _ => simp [KeyInd1KeyGapDh.liftGdhComp, Comp.size, *]
@[simp] private theorem a1g_sigChalQ_dsl_size (m : ℕ+) {Γ : List (Ty pqSig)} (msg : Expr pqxdhOps Γ (B m)) :
    (KeyInd1KeyGapDh.sigChalQ_dsl m msg).size = msg.size + 1 :=
  rfl

section A1gAtomicSizeSimp
variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {C : ChallengerOracle} {Γ Δ : List (Ty pqSig)} {τ τ₁ τ₂ : Ty pqSig}
@[simp] private theorem a1g_v_size [Ext Γ Δ] (x : Var Γ τ) : (v (Δ := Δ) x).size = 1 := rfl
@[simp] private theorem a1g_bindV_size (m : Comp pqxdhOps I Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    (bindV m k).size = m.size + (k .vz).size + 1 :=
  rfl
@[simp] private theorem a1g_letV_size (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    (letV (I := I) e k).size = e.size + 1 + (k .vz).size + 1 :=
  rfl
@[simp] private theorem a1g_caseSumV_size (s : Expr pqxdhOps Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ) (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₂ :: Γ) τ) :
    (caseSumV s kl kr).size = s.size + (kl .vz).size + (kr .vz).size + 1 :=
  rfl
@[simp] private theorem a1g_sampleBoolC_size : (Comp.sampleBoolC (C := C) (Γ := Γ)).size = 2 := rfl
@[simp] private theorem a1g_sampleIndexC_size (N : ℕ) : (Comp.sampleIndexC (C := C) N (Γ := Γ)).size = 2 := rfl
end A1gAtomicSizeSimp

private theorem fg2InitDsl_size_le (S : Setup) : (fg2InitDsl S).size ≤ 200 := by
  have hT : ∀ {Γ : List (Ty pqSig)}, (fgSampleTargetC S (Γ := Γ)).size ≤ 90 := fun {Γ} => by
    unfold fgSampleTargetC
    dsimp only
    have hb2 : bits 2 = 2 := by decide
    split_ifs <;> simp only [natEq, Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot,
      Expr.boolAnd, Comp.iteC, a1g_v_size, a1g_bindV_size, a1g_sampleIndexC_size, Comp.size, Expr.size,
      a1g_pqxdhOps_opSize, bits_0, bits_1, hb2] <;> omega
  have hS : ∀ {Γ : List (Ty pqSig)}, (fgSampleSpkC S (Γ := Γ)).size ≤ 20 := fun {Γ} => by
    unfold fgSampleSpkC
    split_ifs <;> simp only [Expr.noneE, Expr.someE, a1g_v_size, a1g_bindV_size, a1g_sampleIndexC_size, Comp.size,
      Expr.size, a1g_pqxdhOps_opSize] <;> omega
  have := hT (Γ := [.prod (B 32) (B 32)])
  have := hS (Γ := [targetChoiceTy, .prod (B 32) (B 32)])
  simp only [fg2InitDsl, emptySimE, emptyAuthStE, fsMk, stMk, Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE,
    Expr.listNil, a1g_v_size, a1g_bindV_size, a1g_sampleBoolC_size, Comp.size, Expr.size, a1g_pqxdhOps_opSize, bits_0]
  omega

private theorem fgInit2Dsl_size_le (S : Setup) : (fgInit2Dsl S).size ≤ 200 := by
  have hB : ∀ {Δ : List (Ty pqSig)} (A B : Nat), (bernoulliRatioC (Δ := Δ) A B).size ≤ 30 := fun {Δ} A B => by
    unfold bernoulliRatioC
    split_ifs <;> simp only [Expr.litBool, Expr.litNat, Expr.boolNot, a1g_v_size, a1g_bindV_size,
      a1g_sampleIndexC_size, Comp.size, Expr.size, a1g_pqxdhOps_opSize, bits_1] <;> omega
  have hR : ∀ {Δ : List (Ty pqSig)}, (sampleRole2C S (Δ := Δ)).size ≤ 90 := fun {Δ} => by
    unfold sampleRole2C
    by_cases h0 : S.N_id = 0
    · simp [h0, Expr.litNat, Comp.size, Expr.size, a1g_pqxdhOps_opSize, bits_0]
    · simp only [h0, ↓reduceIte]
      have := hB (Δ := [.nat, .nat] ++ Δ) S.N_send_opk S.N_send_no_opk
      split_ifs <;> simp only [natEq, Expr.litBool, Expr.litNat, Comp.iteC, a1g_v_size, a1g_bindV_size,
        a1g_sampleIndexC_size, Comp.size, Expr.size, a1g_pqxdhOps_opSize, bits_0] <;> omega
  have hS : ∀ {Δ : List (Ty pqSig)}, (sampleSpkPair2C S (Δ := Δ)).size ≤ 20 := fun {Δ} => by
    unfold sampleSpkPair2C
    split_ifs <;> simp only [Expr.noneE, Expr.someE, a1g_v_size, a1g_bindV_size, a1g_sampleIndexC_size, Comp.size,
      Expr.size, a1g_pqxdhOps_opSize] <;> omega
  have := hR (Δ := [.prod (B 32) (B 32)])
  have := hS (Δ := [a1gRole2Ty, .prod (B 32) (B 32)])
  simp only [fgInit2Dsl, emptySimE, emptyAuthStE, fsMk, stMk, Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE,
    Expr.listNil, a1g_v_size, a1g_bindV_size, a1g_sampleBoolC_size, Comp.size, Expr.size, a1g_pqxdhOps_opSize, bits_0]
  omega

private theorem a1g_sum_elim_zero {α β : Type} (x : α ⊕ β) :
    Sum.elim (fun _ => 0) (fun _ => 0) x = 0 := by
  cases x <;> rfl

private theorem fg2FinishDsl_size_le (S : Setup) (K : Nat) :
    (fg2FinishDsl S K).size ≤ 10 * bits K + 10 * bits (min K S.N_dh) + 4 * bits (min K S.N_sess_tot) + 800 := by
  rdsl_ub! using [a1g_sum_elim_zero]

private theorem fgFinish2Dsl_size_le (S : Setup) (K : Nat) :
    (fgFinish2Dsl S K).size ≤ 10 * bits K + 10 * bits (min K S.N_dh) + 4 * bits (min K S.N_sess_tot) + 800 := by
  rdsl_ub! using [a1g_sum_elim_zero]

private theorem a1g_firstMsgADE_size {Γ : List (Ty pqSig)} (ikA ikB eph : Expr pqxdhOps Γ (B 32))
    (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size = ikA.size + ikB.size + eph.size + 3 * pq.size + 36 := by
  have hb0 : bits 0 = 1 := rfl
  simp only [firstMsgADE, pbBytesField, encEC, Expr.bytesAppend, Expr.bytesCons, Expr.litBytes, Expr.bytesVarint,
    Expr.bytesLen, Expr.litNat, Expr.size, a1g_ops_sum_opSize_inl, a1g_ops_sum_opSize_inr, a1g_pqBytesOps_opSize,
    a1g_pqU32Ops_opSize, a1g_pqxdhOps_opSize, hb0]
  dsimp only [pqxdhOps, Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]
  omega

private theorem a1g_firstMsgADE_size_le {Γ : List (Ty pqSig)} (ikA ikB eph : Expr pqxdhOps Γ (B 32))
    (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size ≤ ikA.size + ikB.size + eph.size + 3 * pq.size + 36 :=
  le_of_eq (a1g_firstMsgADE_size ikA ikB eph pq)

private theorem entryMatchesC_size_le {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (k : Var Γ₁ patchKeyTy) (e : Var Γ₂ fgPatchEntryTy) :
    (entryMatchesC (Δ := Δ) k e).size ≤ 800 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]

private theorem findHonestC_size_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC (Δ := Δ) S K st ik).size ≤ ik.size + bits (min K S.N_dh) + 40 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]

private theorem resolveSigPkC_size_le (S : Setup) (K : Nat) {Γ Δ : List (Ty pqSig)} [Ext Γ Δ]
    (st : Var Γ authStateTy) (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkC (Δ := Δ) S K st ik).size ≤ ik.size + bits (min K S.N_dh) + 60 := by
  rdsl_ub! keeping [findHonestC] using [a1g_liftChal_size, a1g_sum_elim_zero, findHonestC_size_le]

private theorem lookupSpkSkC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (pk : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkC (Δ := Δ) S K st pows pk).size ≤ pk.size + bits K + bits (min K S.N_dh) + 80 := by
  have hpk : @Expr.size pqSig pqxdhOps Δ (pqPrimIface.dom .pow8) pk = pk.size := rfl
  simp only [lookupSpkSkC, bindV, findMV, eCaseOpt, eFind, stSpks, sbSpkPk, sbSpkSk,
    Comp.queryPrim, Comp.findBoundedM, Expr.findBounded, Expr.bytesBeq, Expr.litBytes,
    Comp.size, Expr.size, v, hpk]
  rw [show pqxdhOps.opSize (Sum.inl (.eq 32 32)) = 0 from rfl,
      show pqxdhOps.opSize (Sum.inl (.lit 32 [])) = 0 from rfl]
  clear * -; omega

private theorem mkSecretPosC_size_le {Δ : List (Ty pqSig)} (z : Expr pqxdhOps Δ (B 32)) :
    (mkSecretPosC z).size ≤ z.size + 25 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]

private theorem twoSideC_size_le {Δ : List (Ty pqSig)} (a : Expr pqxdhOps Δ quadTy) :
    (twoSideC a).size ≤ a.size + 120 := by
  rdsl_ub! keeping [mkSecretPosC] using [a1g_liftChal_size, a1g_sum_elim_zero, mkSecretPosC_size_le]

private theorem twoSideOptC_size_le {Δ : List (Ty pqSig)} (o : Expr pqxdhOps Δ (.opt quadTy)) :
    (twoSideOptC o).size ≤ o.size + 140 := by
  rdsl_ub! keeping [twoSideC] using [a1g_liftChal_size, a1g_sum_elim_zero, twoSideC_size_le]

private theorem patchC_size_le (maxLen : Nat) {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    (k : Var Γ₁ patchKeyTy) (L : Expr pqxdhOps Δ (.list fgPatchEntryTy)) :
    (patchC (Δ := Δ) maxLen k L).size ≤ L.size + bits maxLen + 860 := by
  rdsl_ub! keeping [entryMatchesC] using [a1g_liftChal_size, a1g_sum_elim_zero, entryMatchesC_size_le]

private theorem rootPatchC_size_le (maxLen : Nat) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ fgPosTy) (L : Expr pqxdhOps Δ (.list rootEntryTy)) :
    (rootPatchC maxLen rk pos L).size ≤ rk.size + pos.size + L.size + bits maxLen + 260 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]

private theorem sendGuardE_size_le {Γ : List (Ty pqSig)} (opk : Bool) (x : Expr pqxdhOps Γ sendQTy) :
    (sendGuardE opk x).size ≤ x.size + 20 := by
  cases opk <;> rdsl_ub! using [a1g_sum_elim_zero]

private theorem koskSenderOkPowsC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkPowsC (Δ := Δ) S K st pows ik).size ≤ ik.size + bits K + bits (min K S.N_dh) + 80 := by
  rdsl_ub! keeping [findHonestC] using [a1g_liftChal_size, a1g_sum_elim_zero, findHonestC_size_le]

private theorem koskBundleOkPowsC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) :
    (koskBundleOkPowsC (Δ := Δ) S K st pows bu).size ≤ 3 * bits K + 3 * bits (min K S.N_dh) + 200 := by
  rdsl_ub! keeping [findHonestC] using [a1g_liftChal_size, a1g_sum_elim_zero, findHonestC_size_le]

private theorem a1g_caseSumV_v_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γs Γ : List (Ty pqSig)}
    [Ext Γs Γ] {τ₁ τ₂ τ : Ty pqSig}
    (q : Var Γs (.sum τ₁ τ₂)) (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ) (kr : Var (τ₂ :: Γ) τ₂ →
      Comp pqxdhOps I (τ₂ :: Γ) τ)
    {bl br : Nat} (hl : (kl .vz).size ≤ bl) (hr : (kr .vz).size ≤ br) :
    (caseSumV (v (Δ := Γ) q) kl kr).size ≤ bl + br + 2 := by
  simp only [a1g_caseSumV_size, a1g_v_size]
  omega
private theorem a1g_onBaseF_size_le {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] (sim : Var Γ₁ fgSimTy)
    (br : Var (authStateTy :: Δ) authStateTy →
      Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) {b : Nat} (hbr : (br .vz).size ≤ b) :
    (onBaseF (Δ := Δ) sim br).size ≤ b + 80 := by
  simp only [onBaseF, fsBase, fsUpd, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, a1g_bindV_size,
    a1g_liftChal_size, a1g_letV_size, a1g_v_size, Comp.size, Expr.size, a1g_pqxdhOps_opSize]
  omega
private theorem a1g_ret_aNone_size_le {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] (sim : Var Γ₁ fgSimTy) :
    ((Comp.ret (.pair aNone (v sim)) : CG Δ RSF)).size ≤ 50 := by
  rdsl_ub! using [a1g_sum_elim_zero]

private theorem fgInitPrinC_size_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) :
    (fgInitPrinC (Δ := Δ) K pa sim u).size ≤ bits K + 300 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fgGenSpkC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    [Ext Γ₃ Δ] (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) :
    (fgGenSpkC (Δ := Δ) S K pa sim x).size ≤ 2 * bits K + bits (nRecvEff S) + 400 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fg2InitPrinC_size_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ fg2ParamsTy) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) :
    (fg2InitPrinC (Δ := Δ) K pa sim u).size ≤ bits K + 300 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fg2GenSpkC_size_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ fg2ParamsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) :
    (fg2GenSpkC (Δ := Δ) K pa sim x).size ≤ 2 * bits K + 400 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fgInitPrin2C_size_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) :
    (fgInitPrin2C (Δ := Δ) K pa sim u).size ≤ bits K + 300 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fgGenSpk2C_size_le (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) :
    (fgGenSpk2C (Δ := Δ) K pa sim x).size ≤ 2 * bits K + 400 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem corruptB_size_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ authStateTy)
    (u : Var Γ₂ .nat) :
    (corruptB (Δ := Δ) K st u).size ≤ 2 * bits K + 350 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem genOpkB_size_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ authStateTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) :
    (genOpkB (Δ := Δ) K st x).size ≤ bits K + 350 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fgRoC_size_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sim : Var Γ₁ fgSimTy)
    (sec : Var Γ₂ (B 192)) :
    (fgRoC (Δ := Δ) K sim sec).size ≤ 2 * bits K + 1300 := by
  rdsl_ub! keeping [patchC, mkSecretPosC] using [a1g_liftChal_size, a1g_sum_elim_zero, patchC_size_le, mkSecretPosC_size_le]
private theorem fgRoRootC_size_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sim : Var Γ₁ fgSimTy)
    (x : Var Γ₂ (.prod (B 32) (B 32))) :
    (fgRoRootC (Δ := Δ) K sim x).size ≤ bits K + 450 := by
  rdsl_ub! keeping [rootPatchC, mkSecretPosC] using [a1g_liftChal_size, a1g_sum_elim_zero, rootPatchC_size_le, mkSecretPosC_size_le]
private theorem fgRegisterC_size_le {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sim : Var Γ₁ fgSimTy)
    (sk : Var Γ₂ (B 32)) :
    (fgRegisterC (Δ := Δ) sim sk).size ≤ 300 := by
  rdsl_ub! using [a1g_liftChal_size, a1g_sum_elim_zero]
private theorem fgRecvB_size_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) :
    (fgRecvB (Δ := Δ) S K opk sim x).size ≤ 10 * bits K + 2 * bits (min K S.N_dh) + 3100 := by
  cases opk <;> rdsl_ub! keeping [koskSenderOkPowsC, findHonestC, twoSideC, twoSideOptC, patchC, mkSecretPosC, rootPatchC, firstMsgADE]
    using [a1g_liftChal_size, a1g_sum_elim_zero, koskSenderOkPowsC_size_le, findHonestC_size_le,
      twoSideC_size_le, twoSideOptC_size_le, patchC_size_le, mkSecretPosC_size_le, rootPatchC_size_le, a1g_firstMsgADE_size_le]
private theorem fgSendC_size_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fgSendC (Δ := Δ) S K opk pa sim x).size ≤ 10 * bits K + 6 * bits (min K S.N_dh) + bits (nSendOpkEff S) + bits
    (nSendNoOpkEff S) + bits S.N_send_opk_tot + 3600 := by
  cases opk <;> rdsl_ub! keeping [sendGuardE, findHonestC, koskBundleOkPowsC, resolveSigPkC, lookupSpkSkC,
      twoSideC, twoSideOptC, patchC, mkSecretPosC, rootPatchC, firstMsgADE]
    using [a1g_liftChal_size, a1g_sum_elim_zero, sendGuardE_size_le, findHonestC_size_le, koskBundleOkPowsC_size_le,
      resolveSigPkC_size_le, lookupSpkSkC_size_le, twoSideC_size_le, twoSideOptC_size_le, patchC_size_le,
      mkSecretPosC_size_le, rootPatchC_size_le, a1g_firstMsgADE_size_le]
private theorem fg2SendC_size_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ fg2ParamsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fg2SendC (Δ := Δ) S K opk pa sim x).size ≤ 10 * bits K + 6 * bits (min K S.N_dh) + 3600 := by
  cases opk <;> rdsl_ub! keeping [sendGuardE, findHonestC, koskBundleOkPowsC, resolveSigPkC, lookupSpkSkC,
      twoSideC, twoSideOptC, patchC, mkSecretPosC, rootPatchC, firstMsgADE]
    using [a1g_liftChal_size, a1g_sum_elim_zero, sendGuardE_size_le, findHonestC_size_le, koskBundleOkPowsC_size_le,
      resolveSigPkC_size_le, lookupSpkSkC_size_le, twoSideC_size_le, twoSideOptC_size_le, patchC_size_le,
      mkSecretPosC_size_le, rootPatchC_size_le, a1g_firstMsgADE_size_le]
private theorem fgSend2C_size_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    (fgSend2C (Δ := Δ) S K opk pa sim x).size ≤ 10 * bits K + 6 * bits (min K S.N_dh) + 3600 := by
  cases opk <;> rdsl_ub! keeping [sendGuardE, findHonestC, koskBundleOkPowsC, resolveSigPkC, lookupSpkSkC,
      twoSideC, twoSideOptC, patchC, mkSecretPosC, rootPatchC, firstMsgADE]
    using [a1g_liftChal_size, a1g_sum_elim_zero, sendGuardE_size_le, findHonestC_size_le, koskBundleOkPowsC_size_le,
      resolveSigPkC_size_le, lookupSpkSkC_size_le, twoSideC_size_le, twoSideOptC_size_le, patchC_size_le,
      mkSecretPosC_size_le, rootPatchC_size_le, a1g_firstMsgADE_size_le]

local macro "a1g_step11_chain" S:ident "," K:ident "," hI:term "," hG:term "," hST:term "," hSF:term : tactic =>
  `(tactic|
  refine le_trans (a1g_caseSumV_v_size_le _ _ _ $hI <| a1g_caseSumV_v_size_le _ _ _
    (a1g_onBaseF_size_le _ _ (corruptB_size_le $K _ _)) <|
    a1g_caseSumV_v_size_le _ _ _ $hG <| a1g_caseSumV_v_size_le _ _ _
      (a1g_onBaseF_size_le _ _ (genOpkB_size_le $K _ _)) <|
    a1g_caseSumV_v_size_le _ _ _ $hST <| a1g_caseSumV_v_size_le _ _ _ $hSF <|
    a1g_caseSumV_v_size_le _ _ _ (fgRecvB_size_le $S $K true _ _) <| a1g_caseSumV_v_size_le _ _ _
      (fgRecvB_size_le $S $K false _ _) <|
    a1g_caseSumV_v_size_le _ _ _ (fgRoC_size_le $K _ _) <| a1g_caseSumV_v_size_le _ _ _ (fgRoRootC_size_le $K _ _) <|
    a1g_caseSumV_v_size_le _ _ _ (a1g_ret_aNone_size_le _) (fgRegisterC_size_le _ _)) ?_)

private theorem fgStepC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (pa : Var Γ₁ paramsTy)
    (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgStepC (Δ := Δ) S K pa sim q).size ≤ 105 * bits K + 45 * bits S.N_dh + 15 * bits S.N_sess_tot + 18500 := by
  unfold fgStepC
  a1g_step11_chain S, K, fgInitPrinC_size_le K pa sim _, fgGenSpkC_size_le S K pa sim _,
    fgSendC_size_le S K true pa sim _, fgSendC_size_le S K false pa sim _
  have := bits_mono (nRecvEff_le_N_dh S)
  have := bits_mono (nSendOpkEff_le_N_dh S)
  have := bits_mono (nSendNoOpkEff_le_N_dh S)
  have : bits S.N_send_opk_tot ≤ bits S.N_dh := bits_mono (by unfold Setup.N_dh Setup.N_send_tot; omega)
  have := bits_mono (Nat.min_le_right K S.N_dh)
  omega

private theorem fg2StepC_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (pa : Var Γ₁ fg2ParamsTy)
    (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fg2StepC (Δ := Δ) S K pa sim q).size ≤ 105 * bits K + 45 * bits (min K S.N_dh) + 18500 := by
  unfold fg2StepC
  a1g_step11_chain S, K, fg2InitPrinC_size_le K pa sim _, fg2GenSpkC_size_le K pa sim _,
    fg2SendC_size_le S K true pa sim _, fg2SendC_size_le S K false pa sim _
  omega

private theorem fgStep2C_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (pa : Var Γ₁ a1gParams2Ty)
    (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgStep2C (Δ := Δ) S K pa sim q).size ≤ 105 * bits K + 45 * bits (min K S.N_dh) + 18500 := by
  unfold fgStep2C
  a1g_step11_chain S, K, fgInitPrin2C_size_le K pa sim _, fgGenSpk2C_size_le K pa sim _,
    fgSend2C_size_le S K true pa sim _, fgSend2C_size_le S K false pa sim _
  omega

theorem a1gStepC_size_le (S : Setup) (K : Nat) {Γs Γq Δ : List (Ty pqSig)} [Ext Γs Δ] [Ext Γq Δ] (st : Var Γs a1gStTy)
    (q : Var Γq authQueryTy) :
    (a1gStepC S K (Δ := Δ) st q).size ≤ 115 * bits K + 50 * bits S.N_dh + 15 * bits S.N_sess_tot + 20000 := by
  have := bits_mono (nRecvEff_le_N_dh S)
  rdsl_ub! keeping [fgStepC] using [a1g_liftGdhComp_size, a1g_sigChalQ_dsl_size, a1g_sum_elim_zero, fgStepC_size_le]

private theorem a1gStep2C_size_le (S : Setup) (K : Nat) {Γs Γq Δ : List (Ty pqSig)} [Ext Γs Δ] [Ext Γq Δ]
    (st : Var Γs a1g2StTy) (q : Var Γq authQueryTy) :
    (a1gStep2C S K (Δ := Δ) st q).size ≤ 115 * bits K + 45 * bits (min K S.N_dh) + 20000 := by
  rdsl_ub! keeping [fgStep2C] using [a1g_liftGdhComp_size, a1g_sigChalQ_dsl_size, a1g_sum_elim_zero, fgStep2C_size_le]

private theorem a1g_fgAuthGapDhProg_size_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).size ≤ 120 * bits K + 60 * bits (min K S.N_dh) + 20 * bits
    (min K S.N_sess_tot) + 20000 := by
  have hI := fg2InitDsl_size_le S
  have hF := fg2FinishDsl_size_le S K
  have hH : (fg2HandleDsl S K).size ≤ 106 * bits K + 45 * bits (min K S.N_dh) + 18800 := by
    rdsl_ub! keeping [fg2StepC] using [fg2StepC_size_le, a1g_sum_elim_zero]
  change (fg2InitDsl S).size + (fg2HandleDsl S K).size + (fg2FinishDsl S K).size ≤ _
  omega

theorem fgAuthGapDhProg_size_le_v2 (S : Setup) (K : Nat) : (fgAuthGapDhProg S K).size ≤ 200 * bits K + 20000 := by
  have := a1g_fgAuthGapDhProg_size_le_clamped S K
  have := bits_mono (Nat.min_le_left K S.N_dh)
  have := bits_mono (Nat.min_le_left K S.N_sess_tot)
  omega
theorem fgAuthGapDhProg_size_le (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).size ≤ 120 * bits K + 60 * bits S.N_dh + 20 * bits S.N_sess_tot + 20000 := by
  have := a1g_fgAuthGapDhProg_size_le_clamped S K
  have := bits_mono (Nat.min_le_right K S.N_dh)
  have := bits_mono (Nat.min_le_right K S.N_sess_tot)
  omega

private theorem fgAuth1KeyGapDhProg_size_le_clamped (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).size ≤ 125 * bits K + 55 * bits (min K S.N_dh) + 4 * bits (min K S.N_sess_tot) + bits
    (min K (min S.N_spk_tot S.N_recv)) + 21500 := by
  have := fgInit2Dsl_size_le S
  have := fgFinish2Dsl_size_le S K
  have := a1gStep2C_size_le S K (Γs := [a1g2StTy, authQueryTy]) (Γq := [a1g2StTy, authQueryTy]) (Δ := [a1g2StTy,
    authQueryTy]) .vz (.vs .vz)
  simp only [CostedReduction.size, fgAuth1KeyGapDhProg, a1g2InitDsl, a1g2HandleDsl, a1g2FinishDsl, authCodec,
    a1g_liftGdhComp_size, a1g_renameComp_size, Expr.litNat, a1g_v_size, a1g_bindV_size, a1g_letV_size, Comp.size,
    Expr.size, a1g_pqxdhOps_opSize]
  omega

theorem fgAuth1KeyGapDhProg_size_le_v2 (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).size ≤ 209 * bits K + 21500 := by
  have := fgAuth1KeyGapDhProg_size_le_clamped S K
  have := bits_mono (Nat.min_le_left K S.N_dh)
  have := bits_mono (Nat.min_le_left K S.N_sess_tot)
  have := bits_mono (Nat.min_le_left K (min S.N_spk_tot S.N_recv))
  omega

theorem fgAuth1KeyGapDhProg_size_le (S : Setup) (K : Nat) :
    (fgAuth1KeyGapDhProg S K).size ≤ 125 * bits K + 65 * bits S.N_dh + 19 * bits S.N_sess_tot + 21500 := by
  have := fgAuth1KeyGapDhProg_size_le_clamped S K
  have := bits_mono (Nat.min_le_right K S.N_dh)
  have := bits_mono (Nat.min_le_right K S.N_sess_tot)
  have : bits (min K (min S.N_spk_tot S.N_recv)) ≤ bits S.N_dh := bits_mono (by
    have := le_trans (Nat.min_le_right K _) (Nat.min_le_left S.N_spk_tot S.N_recv)
    unfold Setup.N_dh
    omega)
  omega

private theorem bits_q_total_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    bits b.q_total ≤ bits (_root_.SignalPqxdh.Security.stepCostBudget S b) :=
  bits_mono <| le_trans (by
    have := Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (show 0 < b.q_total + 1 by omega)
    omega)
    (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _
      _)

theorem fgAuthGapDhProg_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (fgAuthGapDhProg S b.q_total).size ≤ 20000 + 200 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  have := fgAuthGapDhProg_size_le_v2 S b.q_total
  have := bits_q_total_le_stepCostBudget S b
  omega
theorem fgAuth1KeyGapDhProg_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (fgAuth1KeyGapDhProg S b.q_total).size ≤ 21500 + 209 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  have := fgAuth1KeyGapDhProg_size_le_v2 S b.q_total
  have := bits_q_total_le_stepCostBudget S b
  omega

/-- Run-local output block-size bound for `fgAuth1KeyGapDhProg`. -/
theorem fgAuth1KeyGapDhProg_blockBounded_when (S : Setup) (b : QueryBudget) (ℓ : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ u, (A u).IsQueryBoundP (fun q => SignalPqxdh.isGameQuery q = true) b.q_total)
    (hfit : ∀ u, AllGameQueriesFit ℓ (authCodec S) (A u))
    (x : (Ty.prod (B 32) (B 32)).denote) (hx : ValFits ℓ (Ty.prod (B 32) (B 32)) x)
    (y : Bytes) (hy : y ∈ supportWhen (pqSigAndDdhIface.AnswerFits ℓ) ((fgAuth1KeyGapDhProg S b.q_total).eval A x)) :
    ValFits (SignalPqxdh.LegacyCosted.outputSizeBudget S b ℓ) (B 32) y :=
  a1g_fits_to_outputBudget S b ℓ _ y
    ((fgAuth1KeyGapDhProg S b.q_total).fits_eval_when pqO_sizeHonest SignalPqxdh.LegacyCosted.pqSamplers_sizeHonest ℓ
      ℓ 0 (fun _ => trivial)
      A b.q_total ℓ (fun u => by
        convert hA u using 1
        funext q
        cases q <;> simp [ReductionDsl.isGameQuery, SignalPqxdh.isGameQuery]) hfit
      x ((a1g_valFits_iff_fits ℓ _ _).1 hx) y hy) (by omega)

end Auth1KeySizeAndWhen

end SignalPqxdh.Security.ReductionDsl.AuthHs
