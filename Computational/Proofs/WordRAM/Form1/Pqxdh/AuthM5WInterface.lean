/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.PqxdhLinksClosed

/-!
# Per-Arm Word-RAM Certificate Interface for the 10 Audit-M5 `Auth` Arms (`AuthM5WInterface`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Decouples the 10 Audit-M5 `Auth` Word-RAM reductions (`sig`, `shcr`, `gdhSend`, `gdhRecv`,
`ckSend`, `ckRecv`, `mkSend`, `mkRecv`, `cpa`, `int`) into 10 independent per-arm certificate
structures (`AuthM5SigCert`, `AuthM5ShcrCert`, `AuthM5GdhSendCert`, `AuthM5GdhRecvCert`,
`AuthM5CkSendCert`, `AuthM5CkRecvCert`, `AuthM5MkSendCert`, `AuthM5MkRecvCert`, `AuthM5CpaCert`,
`AuthM5IntCert`), enabling parallel zero-overlap closing of every arm and assembling:
1. `pqxdhAuth1KeyAbstractδAt_30_of_10arms : PqxdhAuth1KeyAbstractδAt (2 ^ 30) S` (`128 MiB`, tight);
2. `auth1KeyUnboundedRAMHyps_38_of_10arms` & `form1Auth1KeyForAbstract_38_of_10arms` (`2 ^ 38`);
3. `pqxdhAuth1KeyAbstractδAt_38_of_10arms : PqxdhAuth1KeyAbstractδAt (2 ^ 38) S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec natFieldBits)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv CryptoWellFormedPrimitivesδ
  GapDhWithSign GapSigEufCma KemShCr PrfChainKey PrfHmac PrfMsgKeys Primitives QueryBudget Setup
  gdhPrimQueryBudget primQueryBudget primSpec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf gdhWire
  intAdvOf intWire mkAdvOf mkWire shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAuth1KeyAbstractδAt)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1 TightCert2 auth_ck_link_tight
  auth_cpa_link_tight auth_int_link_tight auth_mk_link_tight gdh_link_tight mkAuthCtx
  shcr_link_tight sig_link_tight)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 RawStats2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (allGameQueriesFit_of_extGameAdvRAM
  le_inSecAeadCpa le_inSecGapDh le_inSecGapSig le_inSecKemShCr le_inSecPrfCk le_inSecPrfHmac
  le_inSecPrfMsgKeys pqxdhAuth1KeyAbstractδ_of_kindHyps_38 pqxdhAuthAdvantageBoundδ_mono
  spqrOutBoundedLinear_of_abstract unboundedAuthSide_of_abstract)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthM5Reds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind (auth1KeyKind_boundδ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK CanonArm2PhaseOK
  res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Auth1KeyUnboundedRAMHyps
  AuthAdvOK CkInHonest CpaIn₂Honest Form1Auth1KeyForAbstract GdhInHonest IntAnsHonest MkAnsHonest
  PrimAnsHonest Res1ForAbstract Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest
  SigInHonest SpqrOutBoundedLinear UnboundedAuthSide UnitInHonest authNIO cpaChOK gdhChalPreds
  intChalPreds mkChalPreds pqChalAnsBudget pqPrimAnsBudget pqxdhAuth1KeyForAbstract_of_kindHyps
  primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (link2ExecSound)
open Computational.Proofs.WordRAM.Link.PqxdhLinksClosed (authTransducerLinks_at)

/-! ## §1. RawStats → `256 * descBits ≤ 2 ^ 38` & `Res{1,2}ForAbstract` Convenience Helpers -/

theorem rawStats1_desc_38_and_r_le {L1 L2 L3 W Q H : ℕ} {R : OracleRAMTransducer}
    (hs : RawStats1 (2 ^ 22) L1 L2 L3 W Q H 0 R)
    (hL1 : L1 ≤ 2 ^ 22 := by decide) (hL2 : L2 ≤ 2 ^ 22 := by decide)
    (hL3 : L3 ≤ 2 ^ 22 := by decide)
    (hDesc : 256 * (3 * (12 + 48) + (L1 + L2 + L3) * 73 + W) ≤ 2 ^ 38 := by decide) :
    256 * R.descBits ≤ 2 ^ 38 ∧ R.r ≤ 256 := by
  have hd := hs.descBits_le (by decide) hL1 hL2 hL3
  have hnfb : natFieldBits (2 ^ 22) ≤ 48 := natFieldBits_two_pow_22_le
  have hmax : max 44 (25 + natFieldBits (2 ^ 22)) ≤ 73 := by omega
  have hmul : (L1 + L2 + L3) * max 44 (25 + natFieldBits (2 ^ 22)) ≤ (L1 + L2 + L3) * 73 :=
    Nat.mul_le_mul_left _ hmax
  refine ⟨by omega, by rw [hs.r_eq]; decide⟩

theorem rawStats2_desc_38_and_r_le {L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 : ℕ}
    {R : TwoStageRAMTransducer}
    (hs : RawStats2 (2 ^ 22) L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 0 R)
    (hL1 : L1 ≤ 2 ^ 22 := by decide) (hL2 : L2 ≤ 2 ^ 22 := by decide)
    (hL3 : L3 ≤ 2 ^ 22 := by decide) (hL4 : L4 ≤ 2 ^ 22 := by decide)
    (hL5 : L5 ≤ 2 ^ 22 := by decide) (hL6 : L6 ≤ 2 ^ 22 := by decide)
    (hDesc : 256 * (6 * (12 + 48) + (L1 + L2 + L3 + L4 + L5 + L6) * 73 + W) ≤ 2 ^ 38 :=
      by decide) :
    256 * R.descBits ≤ 2 ^ 38 ∧ R.r ≤ 256 := by
  have hd := hs.descBits_le (by decide) hL1 hL2 hL3 hL4 hL5 hL6
  have hnfb : natFieldBits (2 ^ 22) ≤ 48 := natFieldBits_two_pow_22_le
  have hmax : max 44 (25 + natFieldBits (2 ^ 22)) ≤ 73 := by omega
  have hmul : (L1 + L2 + L3 + L4 + L5 + L6) * max 44 (25 + natFieldBits (2 ^ 22)) ≤
      (L1 + L2 + L3 + L4 + L5 + L6) * 73 := Nat.mul_le_mul_left _ hmax
  refine ⟨by omega, by rw [hs.r_eq]; decide⟩

theorem authM5_res1_of_raw {ιW ιT In Out : Type} {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {S : Setup} {b : QueryBudget} {w n : ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool} {caps : Fin numClasses → ℕ}
    {wire : TransducerWireSpec (_root_.SignalPqxdh.authSpec S) W T In Unit Bool Out}
    {R : OracleRAMTransducer} {L1 L2 L3 W_sum Q H : ℕ}
    (hRaw : RawStats1 (2 ^ 22) L1 L2 L3 W_sum Q H 0 R)
    (hArm : CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      ansW honestIn honestW ps caps wire R (AuthAdvOK S b))
    (hL1 : L1 ≤ 2 ^ 22 := by decide) (hL2 : L2 ≤ 2 ^ 22 := by decide)
    (hL3 : L3 ≤ 2 ^ 22 := by decide)
    (hDesc : 256 * (3 * (12 + 48) + (L1 + L2 + L3) * 73 + W_sum) ≤ 2 ^ 38 := by decide) :
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      ansW honestIn honestW ps caps wire R (AuthAdvOK S b) := by
  obtain ⟨hD, hR⟩ := rawStats1_desc_38_and_r_le hRaw hL1 hL2 hL3 hDesc
  exact res1ForAbstract_of_canonArm1 hD hR (two_pow_18_le_authNIO n) le_rfl le_rfl hArm

theorem authM5_res2_of_raw {ιT In₁ Ch In₂ Out : Type} {T : OracleSpec ιT}
    {S : Setup} {b : QueryBudget} {w n : ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop} {q_prim : ℕ}
    {wire : TwoStageWireSpec (_root_.SignalPqxdh.authSpec S) primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 : ℕ}
    (hRaw : RawStats2 (2 ^ 22) L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R)
    (hArm : CanonArm2PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      honestIn₁ honestIn₂ q_prim wire R chOK (AuthAdvOK S b))
    (hL1 : L1 ≤ 2 ^ 22 := by decide) (hL2 : L2 ≤ 2 ^ 22 := by decide)
    (hL3 : L3 ≤ 2 ^ 22 := by decide) (hL4 : L4 ≤ 2 ^ 22 := by decide)
    (hL5 : L5 ≤ 2 ^ 22 := by decide) (hL6 : L6 ≤ 2 ^ 22 := by decide)
    (hDesc : 256 * (6 * (12 + 48) + (L1 + L2 + L3 + L4 + L5 + L6) * 73 + W_sum) ≤ 2 ^ 38 :=
      by decide) :
    Res2ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      honestIn₁ honestIn₂ q_prim wire R chOK (AuthAdvOK S b) := by
  obtain ⟨hD, hR⟩ := rawStats2_desc_38_and_r_le hRaw hL1 hL2 hL3 hL4 hL5 hL6 hDesc
  exact res2ForAbstract_of_canonArm2 hD hR (two_pow_18_le_authNIO n) le_rfl le_rfl hArm

/-! ## §2. The 10 Independent Audit-M5 Per-Arm Word-RAM Certificate Structures -/

/-- **Arm 1 (`sig`)**: `a1s2KindProg` Word-RAM certificate. -/
structure AuthM5SigCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      GapSigEufCma P P.isValidDhTriple
        (sigAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)) =
        GapSigEufCma P P.isValidDhTriple ((auth1KeyKindDslFamily S).R.eval.sig b A)

/-- **Arm 2 (`shcr`)**: `shcrAuth1KeyKindProg` Word-RAM certificate. -/
structure AuthM5ShcrCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → TwoStageRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert2 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res2ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S)) (red b w n)
      (fun _ => True) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      KemShCr P (shcrAdvOf w (red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
        KemShCr P ((auth1KeyKindDslFamily S).R.eval.shcr b A)

/-- **Arm 3 (`gdhSend`)**: `a1g2SendKindProg` Word-RAM certificate. -/
structure AuthM5GdhSendCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      GapDhWithSign P P.isValidDhTriple P.pow8
        (gdhAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)) =
        GapDhWithSign P P.isValidDhTriple P.pow8 ((auth1KeyKindDslFamily S).R.eval.gdhSend b A)

/-- **Arm 4 (`gdhRecv`)**: `a1g2RecvKindProg` Word-RAM certificate. -/
structure AuthM5GdhRecvCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      GapDhWithSign P P.isValidDhTriple P.pow8
        (gdhAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)) =
        GapDhWithSign P P.isValidDhTriple P.pow8 ((auth1KeyKindDslFamily S).R.eval.gdhRecv b A)

/-- **Arm 5 (`ckSend`)**: `prfCkSend1KeyKindProg` Word-RAM certificate. -/
structure AuthM5CkSendCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      PrfChainKey P (ckAdvOf w (red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
        PrfChainKey P ((auth1KeyKindDslFamily S).R.eval.ckSend b A)

/-- **Arm 6 (`ckRecv`)**: `prfCkRecv1KeyKindProg` Word-RAM certificate. -/
structure AuthM5CkRecvCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      PrfChainKey P (ckAdvOf w (red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
        PrfChainKey P ((auth1KeyKindDslFamily S).R.eval.ckRecv b A)

/-- **Arm 7 (`mkSend`)**: `prfMkSend1KeyKindProg` Word-RAM certificate. -/
structure AuthM5MkSendCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      PrfMsgKeys P (mkAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (S.N_recv_tot + 1) (primQueryBudget S b)) =
        PrfMsgKeys P ((auth1KeyKindDslFamily S).R.eval.mkSend b A)

/-- **Arm 8 (`mkRecv`)**: `prfMkRecv1KeyKindProg` Word-RAM certificate. -/
structure AuthM5MkRecvCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      PrfMsgKeys P (mkAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (S.N_recv_tot + 1) (primQueryBudget S b)) =
        PrfMsgKeys P ((auth1KeyKindDslFamily S).R.eval.mkRecv b A)

/-- **Arm 9 (`cpa`)**: `aeadCpaM5_1KeyKindProg` Word-RAM certificate. -/
structure AuthM5CpaCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → TwoStageRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert2 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res2ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) (red b w n)
      (cpaChOK n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      AeadIndCpa P (cpaAdvOf w (red b w n) (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
        AeadIndCpa P ((auth1KeyKindDslFamily S).R.eval.cpa b A)

/-- **Arm 10 (`int`)**: `prfHmacM5_1KeyKindProg` Word-RAM certificate. -/
structure AuthM5IntCert (S : Setup) where
  red : QueryBudget → ℕ → ℕ → OracleRAMTransducer
  tight : ∀ b w n, UnboundedAuthSide S b w n → TightCert1 (2 ^ 30) (red b w n)
  res : ∀ b w n, UnboundedAuthSide S b w n →
    Res1ForAbstract (2 ^ 38) S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
      ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) (red b w n) (AuthAdvOK S b)
  adv_eq : ∀ b w n, UnboundedAuthSide S b w n →
    ∀ (A : BoundedAdv (AuthAdversary S) b), AllGameQueriesFit n A.1.run →
    ∀ P : Primitives, CryptoWellFormedPrimitivesδ P → SpqrOutBoundedLinear P →
      PrfHmac P (intAdvOf w (red b w n) (authGame S) A.1.run b.q_total
          (S.N_recv_tot + 1) (primQueryBudget S b)) =
        PrfHmac P ((auth1KeyKindDslFamily S).R.eval.int b A)

/-! ## §3. 10-Arm Assembly into Tight `2 ^ 30` & Legacy `2 ^ 38` Abstract Lemma 1b Headlines -/

/-- **Tightened Lemma 1b (`PqxdhAuth1KeyAbstractδAt (2 ^ 30) S`, 128 MiB)** directly from the
10 independent Audit-M5 per-arm certificates. -/
theorem pqxdhAuth1KeyAbstractδAt_30_of_10arms {S : Setup}
    (cSig : AuthM5SigCert S) (cShcr : AuthM5ShcrCert S)
    (cGdhSend : AuthM5GdhSendCert S) (cGdhRecv : AuthM5GdhRecvCert S)
    (cCkSend : AuthM5CkSendCert S) (cCkRecv : AuthM5CkRecvCert S)
    (cMkSend : AuthM5MkSendCert S) (cMkRecv : AuthM5MkRecvCert S)
    (cCpa : AuthM5CpaCert S) (cInt : AuthM5IntCert S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 30) S := by
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA _T_H _D_H
  have hUnb := unboundedAuthSide_of_abstract hS hw hn hnMax hOK
  have hFit := allGameQueriesFit_of_extGameAdvRAM hA
  have hSpqrL := spqrOutBoundedLinear_of_abstract hSpqr
  have ctx := mkAuthCtx hP hSpqr hw hn hnMax hOK hDA A hA
  obtain ⟨_, hSigB, hSigR, hSigLe⟩ := sig_link_tight ctx
    (cSig.tight b w n hUnb) ((cSig.res b w n hUnb).ok_sig _)
  obtain ⟨_, hShcrB, hShcrR, hShcrLe⟩ := shcr_link_tight (link2ExecSound S) ctx
    (cShcr.tight b w n hUnb) (cShcr.res b w n hUnb).ok
  obtain ⟨_, hGdhSB, hGdhSR, hGdhSLe⟩ := gdh_link_tight ctx
    (cGdhSend.tight b w n hUnb) ((cGdhSend.res b w n hUnb).ok_gdh _)
  obtain ⟨_, hGdhRB, hGdhRR, hGdhRLe⟩ := gdh_link_tight ctx
    (cGdhRecv.tight b w n hUnb) ((cGdhRecv.res b w n hUnb).ok_gdh _)
  obtain ⟨_, hCkSB, hCkSR, hCkSLe⟩ := auth_ck_link_tight ctx
    (cCkSend.tight b w n hUnb) ((cCkSend.res b w n hUnb).ok_ck _)
  obtain ⟨_, hCkRB, hCkRR, hCkRLe⟩ := auth_ck_link_tight ctx
    (cCkRecv.tight b w n hUnb) ((cCkRecv.res b w n hUnb).ok_ck _)
  obtain ⟨_, hMkSB, hMkSR, hMkSLe⟩ := auth_mk_link_tight ctx
    (cMkSend.tight b w n hUnb) ((cMkSend.res b w n hUnb).ok_mk _)
  obtain ⟨_, hMkRB, hMkRR, hMkRLe⟩ := auth_mk_link_tight ctx
    (cMkRecv.tight b w n hUnb) ((cMkRecv.res b w n hUnb).ok_mk _)
  obtain ⟨_, hCpaB, hCpaR, hCpaLe⟩ := auth_cpa_link_tight (link2ExecSound S) hn ctx
    (cCpa.tight b w n hUnb) (cCpa.res b w n hUnb).ok
  obtain ⟨_, hIntB, hIntR, hIntLe⟩ := auth_int_link_tight ctx
    (cInt.tight b w n hUnb) ((cInt.res b w n hUnb).ok_int _)
  have hBound := (auth1KeyKind_boundδ S P hP δ hδ b A).trans_eq (by
    rw [← cSig.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cShcr.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cGdhSend.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cGdhRecv.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cCkSend.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cCkRecv.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cMkSend.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cMkRecv.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cCpa.adv_eq b w n hUnb A hFit P hP hSpqrL,
        ← cInt.adv_eq b w n hUnb A hFit P hP hSpqrL])
  refine hBound.trans ?_
  exact pqxdhAuthAdvantageBoundδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (max_le (hGdhSLe.trans (le_inSecGapDh hGdhSB hGdhSR))
            (hGdhRLe.trans (le_inSecGapDh hGdhRB hGdhRR)))
    (max_le (hCkSLe.trans (le_inSecPrfCk hCkSB hCkSR))
            (hCkRLe.trans (le_inSecPrfCk hCkRB hCkRR)))
    (max_le (hMkSLe.trans (le_inSecPrfMsgKeys hMkSB hMkSR))
            (hMkRLe.trans (le_inSecPrfMsgKeys hMkRB hMkRR)))
    (hCpaLe.trans (le_inSecAeadCpa hCpaB hCpaR))
    (hIntLe.trans (le_inSecPrfHmac hIntB hIntR))

/-- Bundles all 10 Audit-M5 per-arm certificates into `Auth1KeyUnboundedRAMHyps (2 ^ 38)`. -/
def auth1KeyUnboundedRAMHyps_38_of_10arms {S : Setup}
    (cSig : AuthM5SigCert S) (cShcr : AuthM5ShcrCert S)
    (cGdhSend : AuthM5GdhSendCert S) (cGdhRecv : AuthM5GdhRecvCert S)
    (cCkSend : AuthM5CkSendCert S) (cCkRecv : AuthM5CkRecvCert S)
    (cMkSend : AuthM5MkSendCert S) (cMkRecv : AuthM5MkRecvCert S)
    (cCpa : AuthM5CpaCert S) (cInt : AuthM5IntCert S) :
    Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval (AuthAdvOK S) where
  reds b w n :=
    { sig := cSig.red b w n
      gdhSend := cGdhSend.red b w n
      gdhRecv := cGdhRecv.red b w n
      ckSend := cCkSend.red b w n
      ckRecv := cCkRecv.red b w n
      mkSend := cMkSend.red b w n
      mkRecv := cMkRecv.red b w n
      int := cInt.red b w n
      shcr := cShcr.red b w n
      cpa := cCpa.red b w n }
  sigRes := cSig.res
  gdhSendRes := cGdhSend.res
  gdhRecvRes := cGdhRecv.res
  shcrRes := cShcr.res
  ckSendRes := cCkSend.res
  ckRecvRes := cCkRecv.res
  mkSendRes := cMkSend.res
  mkRecvRes := cMkRecv.res
  cpaRes := cCpa.res
  intRes := cInt.res
  link b w n hs A hFit P hP hSpqr :=
    ⟨cSig.adv_eq b w n hs A hFit P hP hSpqr,
     cShcr.adv_eq b w n hs A hFit P hP hSpqr,
     cGdhSend.adv_eq b w n hs A hFit P hP hSpqr,
     cGdhRecv.adv_eq b w n hs A hFit P hP hSpqr,
     cCkSend.adv_eq b w n hs A hFit P hP hSpqr,
     cCkRecv.adv_eq b w n hs A hFit P hP hSpqr,
     cMkSend.adv_eq b w n hs A hFit P hP hSpqr,
     cMkRecv.adv_eq b w n hs A hFit P hP hSpqr,
     cCpa.adv_eq b w n hs A hFit P hP hSpqr,
     cInt.adv_eq b w n hs A hFit P hP hSpqr⟩

/-- Assembles `Form1Auth1KeyForAbstract (2 ^ 38) S` from the 10 Audit-M5 per-arm certificates. -/
theorem form1Auth1KeyForAbstract_38_of_10arms {S : Setup}
    (cSig : AuthM5SigCert S) (cShcr : AuthM5ShcrCert S)
    (cGdhSend : AuthM5GdhSendCert S) (cGdhRecv : AuthM5GdhRecvCert S)
    (cCkSend : AuthM5CkSendCert S) (cCkRecv : AuthM5CkRecvCert S)
    (cMkSend : AuthM5MkSendCert S) (cMkRecv : AuthM5MkRecvCert S)
    (cCpa : AuthM5CpaCert S) (cInt : AuthM5IntCert S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  pqxdhAuth1KeyForAbstract_of_kindHyps (2 ^ 38) S
    (auth1KeyUnboundedRAMHyps_38_of_10arms cSig cShcr cGdhSend cGdhRecv cCkSend cCkRecv
      cMkSend cMkRecv cCpa cInt)

/-- Assembles `PqxdhAuth1KeyAbstractδAt (2 ^ 38) S` from the 10 Audit-M5 per-arm certificates. -/
theorem pqxdhAuth1KeyAbstractδAt_38_of_10arms {S : Setup}
    (cSig : AuthM5SigCert S) (cShcr : AuthM5ShcrCert S)
    (cGdhSend : AuthM5GdhSendCert S) (cGdhRecv : AuthM5GdhRecvCert S)
    (cCkSend : AuthM5CkSendCert S) (cCkRecv : AuthM5CkRecvCert S)
    (cMkSend : AuthM5MkSendCert S) (cMkRecv : AuthM5MkRecvCert S)
    (cCpa : AuthM5CpaCert S) (cInt : AuthM5IntCert S) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_kindHyps_38
    (auth1KeyUnboundedRAMHyps_38_of_10arms cSig cShcr cGdhSend cGdhRecv cCkSend cCkRecv
      cMkSend cMkRecv cCpa cInt)
    (authTransducerLinks_at S (by decide))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface
