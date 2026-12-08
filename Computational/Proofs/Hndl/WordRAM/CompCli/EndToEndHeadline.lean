/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.HndlAssumptions
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import CliPqxdhHndlAdvantage, CliKemFailProbHndl, CliPqxdhHndlFlagProb appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import pqxdhHndlKeyIndMPrimBoundδ appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses -- proof-setup: allow-public-import evalSessHndlMPrimInSecs, sessionHndlScalarBoundMW appear in public signatures
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

import Computational.Proofs.Hndl.WordRAM.CompCli.HeadlineClosed
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.BankedChainExec

/-!
# Unconditional End-to-End Word-RAM Post-Quantum HNDL Binary Security Headlines (`EndToEndHeadline`)

**Untrusted, proofs only** (`0` `sorry`, strictly `std3` axioms `[propext, Classical.choice,
Quot.sound]`, strictly disjoint from `CliElfLib` per `scripts/check_lib_roots.py` L4 — takes
unmodified `CliPqxdhBinaryCorrect bytes`, instantiable at `cliElfBytes` in one line via
`libsignal_cli_pq_binary_correct_proof`).

Closes the final composition step between **HNDL-B1** (`Computational/Proofs/Hndl/WordRAM/Pqxdh/`)
and **HNDL-B2** (`Computational/Proofs/Hndl/WordRAM/CompCli/HeadlineClosed.lean`) unconditionally:

1. **`cliPqxdhHndlSecureAnyKem_wordRAM_endToEnd_of_elfCorrect`:** KEM-generic ELF-direct
   end-to-end Word-RAM-to-Word-RAM post-quantum HNDL headline (ZERO open handshake-class or
   session-class hypotheses!) plugging `HndlMode3MPrimLink.keyInd1KeyHndlMPrim_le_bound` directly
   into `HeadlineClosed.cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect`.
2. **`cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect`:** Round-3 CRYSTALS-Kyber-1024
   ELF-direct binary headline taking unmodified `CliPqxdhBinaryCorrect bytes` and any `(w, T_A, D_A)`
   Word-RAM CLI adversary `A`, with **ZERO** open handshake-class or session-class hypotheses,
   bounding `CliPqxdhHndlAdvantage` directly by:
   * `2 * pqxdhHndlKeyIndMPrimBoundδ` (Kyber-1024 `InSecKemIndCcaMPrim` + standard-model
     `InSecHkdfPrfMPrim` + collision + `δ_kem`; **zero** Gap-DH / X25519 / XEdDSA / ROM /
     `KemShCr` terms),
   * the `qStart`-session zero-DDH `evalSessHndlMPrimInSecs` sum (7 symmetric/KDF/multi-wire-AEAD
     Word-RAM `InSec*MPrim` suprema, real Forward-Secrecy `SM.corr` preservation via
     `guardPostCorrCli`),
   * Kyber-1024 decapsulation-failure (`kemDecapsFailureTerm` + `2 * CliKemFailProbHndl`), and
   * `2 * CliPqxdhHndlFlagProb ... CliPqxdhExcusedAbort` (`SampleNTT` excused abort).
3. **`hndlCliWordRamE2E_witness_regimeA_w64` & `hndlCliWordRamE2E_witness_regimeB_w192`:** Ground
   `0`-binder non-vacuity witnesses confirming that every side condition of
   `cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect` AND `Fits w` on the resulting primitive
   time (`cliHndlPrimTime`) and description (`cliHndlPrimDesc`) budgets hold simultaneously at both
   `w = 64` (Regime A) and `w = 192` (Regime B).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.EndToEndHeadline

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.MainSecurity (Fits GameAdvRAMWithinAns RAMWidthOK RAMWordWindow ramLinkFactor
  ramQueryIOK ramTime ramTime0)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck cliRun realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort cliGameAdversaryReassoc keyIndReductionBudget modelPrims realUnreachedPrims)
open CryptoVerification.E2E.Abstract (BhCliGA cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap
  cliModelPrimsA cliSessMPrimCap cliTimeAdapted cliTimeKi cliTimeSess cliWireMin
  modelAddrBudget modelAdvKMPrimCap sessionGameAnsBound sessionIOBound)
open Computational.Proofs.Hndl.CompCli.Defs (CliKemFailProbHndl CliPqxdhHndlAdvantage
  CliPqxdhHndlFlagProb KeyInd1KeyHndlAdvantage)
open Computational.Proofs.Hndl.WordRAM.CompCli.HeadlineClosed
  (cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect
   cliPqxdhHndlSecure_sessRamLifted_inSecHndlMPrim_of_binaryCorrect
   hndlCliRam_witness_regimeA_w64 hndlCliRam_witness_regimeB_w192)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (pqxdhHndlKeyIndMPrimBoundδ)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink
  (inSecKeyInd1KeyHndlMPrim_le_bound keyInd1KeyHndlMPrim_le_bound)
open Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses (evalSessHndlMPrimInSecs
  sessionHndlScalarBoundMW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (ramWidthOK_two_ramTimeMin_of_addr)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
  (ramWidthOK_pqxdh_of_modelAddrBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (pqxdhRAMTimeMin_le_addrBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)

/-! ## §1. End-to-End Handshake Primitive Time & Description Budgets -/

/-- Native Word-RAM time budget for the Mode-3 HNDL handshake primitive reductions
(`InSecKemIndCcaMPrim` and `InSecHkdfPrfMPrim`) produced by plugging HNDL-B1 into HNDL-B2:
`2 * pqxdhTimeH S bK bK.q_ro (cliTimeKi ... n_h) (n_h + 2 ^ 18) + 512 * cliAdvKMPrimCap ...`. -/
@[expose] def cliHndlPrimTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (T_A n : ℕ) : ℕ :=
  let n_h := hndlCliWireBound S b qStart n
  let bK := keyIndReductionBudget S qStart b
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
  let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
  2 * pqxdhTimeH S bK bK.q_ro T_ki (n_h + 2 ^ 18) + 512 * cAdvK

/-- Native Word-RAM description-bit budget for the Mode-3 HNDL handshake primitive reductions
(`pqxdhDescH (2 ^ 27) (ramLinkFactor * D_A + 2 ^ 29)`). -/
@[expose] def cliHndlPrimDesc (D_A : ℕ) : ℕ :=
  pqxdhDescH (2 ^ 27) (ramLinkFactor * D_A + 2 ^ 29)

/-! ## §2. Zero-Extra-Hypothesis Budget Arithmetic (`RAMWidthOK → HndlMode3MPrimLink` Side Conditions) -/

section BudgetArithmetic

private theorem mul65_lt_bankSz_of_ramWidthOK16 {w A N : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (16 * A) N) :
    65 * A < bankSz w := by
  have hw64 : 64 ≤ w := hWin.1
  have hLt : (16 * A + N + 1) * (w + 1) <
      2 ^ (Nat.log 2 ((16 * A + N + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hPow : 2 ^ (Nat.log 2 ((16 * A + N + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) hW
  have h2w : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by omega]
  have hMul : (16 * A + N + 1) * 65 ≤ (16 * A + N + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem cliAdvKMPrimCap_le_cliAddrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    cliAdvKMPrimCap S ℓ qep b qStart qs ≤ cliAddrBudget S ℓ qep b qStart qs T_A n := by
  unfold cliAdvKMPrimCap cliAddrBudget modelAddrBudget cliTimeAdapted modelAdvKMPrimCap
  dsimp only
  omega

private theorem pqxdhIO_le_addrBudget (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhAddrBudget S b T_A nIO := by
  unfold pqxdhAddrBudget pqxdhTimeH ramTime ramQueryIOK ramTime0
  dsimp only
  omega

private theorem hndlMode3SideConditions_of_cliWidth
    (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w
      (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let bK := keyIndReductionBudget S qStart b
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let nIO := n_h + 2 ^ 18
    ramWireMin ≤ n_h ∧
    n_h ≤ nIO ∧
    hndlKeyIndAnsBound S bK 0 + 2 ^ 18 ≤ nIO ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S bK bK.q_ro nIO) nIO ∧
    8 * nIO + 1024 < bankSz w ∧
    16 * (min (pqxdhRAMTime S bK nIO) (pqxdhRAMTimeSplit S bK bK.q_ro nIO) + nIO + 2) <
      bankSz w ∧
    cAdvK < bankSz w ∧
    Fits w bK.q_total := by
  intro n_h bK cAdvK nIO
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
  have hW_pq : RAMWidthOK w (16 * pqxdhAddrBudget S bK T_ki nIO) nIO :=
    ramWidthOK_pqxdh_of_modelAddrBudget (T_A := cliTimeAdapted S ℓ qep b qStart qs T_A n_h) hW
  have hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S bK bK.q_ro nIO) nIO :=
    ramWidthOK_two_ramTimeMin_of_addr (q_off := bK.q_ro) (Nat.le_add_right _ _) hW_pq
  have hCli65 : 65 * cliAddrBudget S ℓ qep b qStart qs T_A n_h < bankSz w :=
    mul65_lt_bankSz_of_ramWidthOK16 hWin hW
  have hPq65 : 65 * pqxdhAddrBudget S bK T_ki nIO < bankSz w :=
    mul65_lt_bankSz_of_ramWidthOK16 hWin hW_pq
  have hIOAddr := pqxdhIO_le_addrBudget S bK T_ki nIO
  have hMinAddr : min (pqxdhRAMTime S bK nIO) (pqxdhRAMTimeSplit S bK bK.q_ro nIO) ≤
      pqxdhAddrBudget S bK T_ki nIO :=
    pqxdhRAMTimeMin_le_addrBudget S bK (Nat.le_add_right _ _) T_ki nIO
  have hProdGeN : nIO + 1 ≤ (bK.q_total + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hProdGeQ : bK.q_total + 1 ≤ (bK.q_total + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hAdvLe := cliAdvKMPrimCap_le_cliAddrBudget S ℓ qep b qStart qs T_A n_h
  have h2w : 2 ^ w = 16 * bankSz w := by
    have hw64 : 64 ≤ w := hWin.1
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by omega]
  refine ⟨?_, ?_, ?_, hOK, ?_, ?_, ?_, ?_⟩
  · unfold ramWireMin cliWireMin at *; dsimp only [n_h]; unfold hndlCliWireBound; dsimp only; omega
  · dsimp only [nIO]; omega
  · dsimp only [nIO, n_h, bK]; unfold hndlKeyIndAnsBound hndlCliWireBound cliWireMin at *
    dsimp only; omega
  · omega
  · omega
  · omega
  · unfold Fits; omega

end BudgetArithmetic

/-! ## §3. Unconditional End-to-End Word-RAM Post-Quantum HNDL ELF & Binary Headlines -/

section EndToEndHeadlines

/-- **Unconditional KEM-Generic End-to-End Word-RAM Post-Quantum HNDL ELF Security Headline:**
Plugs HNDL-B1's Mode-3 `MPrim` handshake reduction (`keyInd1KeyHndlMPrim_le_bound`) directly into
HNDL-B2's Seam-2-closed ELF headline (`cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect`).
Takes any `CliPqxdhElfCorrect elf` ELF and any `(w, T_A, D_A)`-bounded Word-RAM CLI adversary `A`,
with **ZERO** open handshake-class or session-class hypotheses, bounding `CliPqxdhHndlAdvantage`
directly by `2 * pqxdhHndlKeyIndMPrimBoundδ` (`InSecKemIndCcaMPrim` + `InSecHkdfPrfMPrim` +
collision + `δ_kem`, **zero** Gap-DH / X25519 / XEdDSA / ROM / `KemShCr` terms) plus the
`qStart`-session zero-DDH `evalSessHndlMPrimInSecs` sum, decapsulation failure, and `SampleNTT`
excused-abort terms. -/
theorem cliPqxdhHndlSecureAnyKem_wordRAM_endToEnd_of_elfCorrect
    (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (kemKeyGen : List UInt8 → List UInt8 × List UInt8)
    (hKemValid : ∀ seed, (kemKeyGen seed).1.length = SignalPqxdh.kyberPkLen ∧
      (kemKeyGen seed).2.length = 3168)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
             (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
           pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (δ_kem : ℝ≥0∞)
    (hKemBin : SignalPqxdh.KemDeltaCorrect
      (modelPrims (realUnreachedPrims kemKeyGen) realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w
      (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
      (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let n_h := hndlCliWireBound S b qStart n
    let bK := keyIndReductionBudget S qStart b
    let T_prim := cliHndlPrimTime S ℓ qep b qStart qs T_A n
    let D_prim := cliHndlPrimDesc D_A
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
    let D_sessH := ramLinkFactor * D_A + 2 ^ 33
    let cSess := cliSessMPrimCap S ℓ qep b qStart qs
    CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      2 * pqxdhHndlKeyIndMPrimBoundδ ℓ X25519Pt S MP bK δ_kem w T_prim D_prim cAdvK +
        (∑ k ∈ Finset.range qStart,
          sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
            (min qep (qs k + 4)) (qs k) x25519Delta
            (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  intro X P MP n_h bK T_prim D_prim cAdvK T_sess D_sessH cSess
  obtain ⟨_, _, _, advK_ram, _, _, _, hMPrim, hBase⟩ :=
    cliPqxdhHndlSecureAnyKem_sessRamLifted_of_elfCorrect elf hElf S ℓ hS kemKeyGen
      hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin hW
      hFitsD A hA_inst hA_ram
  obtain ⟨hnKiMin, hnKiIO, hnAnsIO, hOK, hIOLt, hBank16, hcAdvK, hFuelFit⟩ :=
    hndlMode3SideConditions_of_cliWidth S ℓ qep b qStart qs w n T_A hWin hnMin hW
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hKi : KeyInd1KeyHndlAdvantage S P advK_ram.1 ≤
      pqxdhHndlKeyIndMPrimBoundδ ℓ X25519Pt S MP bK δ_kem w T_prim D_prim cAdvK :=
    keyInd1KeyHndlMPrim_le_bound (MP := MP) (nIO := n_h + 2 ^ 18)
      hS x25519Pt_encode_le_512 hP hSpqr hKemBin hWin hFitsD
      hnKiMin hnKiIO hnAnsIO hOK hIOLt hBank16 hcAdvK hFuelFit advK_ram hMPrim
  refine hBase.trans ?_
  gcongr

/-- **100% Unconditional End-to-End Word-RAM-to-Word-RAM Post-Quantum HNDL Binary Headline
(Round-3 CRYSTALS-Kyber-1024, Zero Open Hypotheses):**
For any ELF binary `bytes` satisfying unmodified `CliPqxdhBinaryCorrect bytes` (instantiable at
`cliElfBytes` in one line via `libsignal_cli_pq_binary_correct_proof`) and any `(w, T_A, D_A)`
native Word-RAM CLI adversary `A`, unconditionally bounds `CliPqxdhHndlAdvantage` directly by:
* `2 * pqxdhHndlKeyIndMPrimBoundδ` (`InSecKemIndCcaMPrim` + standard-model `InSecHkdfPrfMPrim` +
  collision + Kyber-1024 `ε + 1 / 2 ^ 112`; **zero** Gap-DH / X25519 / XEdDSA / ROM / `KemShCr`),
* the `qStart`-session zero-DDH `evalSessHndlMPrimInSecs` sum (7 symmetric/KDF/multi-wire-AEAD
  native Word-RAM `InSec*MPrim` suprema, real Forward-Secrecy `SM.corr` preservation),
* Kyber-1024 decapsulation-failure (`kemDecapsFailureTerm` + `2 * CliKemFailProbHndl`), and
* `2 * CliPqxdhHndlFlagProb ... CliPqxdhExcusedAbort` (`SampleNTT` excused abort). -/
theorem cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect
    (bytes : List (BitVec 8)) (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf : ElfImage,
      ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (_hS : SetupFits32 S)
        (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen
                 (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams)
               pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
        (ε : ℝ≥0∞) (_hGap : SignalPqxdh.KyberNoiseGap ε)
        (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
        (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
        (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
        (w n T_A D_A : ℕ) (_hWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
        (_hW : RAMWidthOK w
          (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
          (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
        (_hFitsD : Fits w (ramLinkFactor * D_A + 2 ^ 29))
        (A : CliGameAdversary S ℓ (BitVec 512))
        (_hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
        (_hA_ram : GameAdvRAMWithinAns (BhCliGA S ℓ) w (hndlCliWireBound S b qStart n)
          (sessionGameAnsBound ℓ qep (hndlCliWireBound S b qStart n)) T_A
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
          (cliGameAdversaryReassoc A)),
        let X := realUnreachedPrims kyber1024KemKeyGen
        let P := modelPrims X realPEParams
        let MP := cliModelPrimsA ℓ P
        let n_h := hndlCliWireBound S b qStart n
        let bK := keyIndReductionBudget S qStart b
        let T_prim := cliHndlPrimTime S ℓ qep b qStart qs T_A n
        let D_prim := cliHndlPrimDesc D_A
        let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
        let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n_h
        let D_sessH := ramLinkFactor * D_A + 2 ^ 33
        let cSess := cliSessMPrimCap S ℓ qep b qStart qs
        CliPqxdhHndlAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
          2 * pqxdhHndlKeyIndMPrimBoundδ ℓ X25519Pt S MP bK (ε + 1 / 2 ^ 112) w
                T_prim D_prim cAdvK +
            (∑ k ∈ Finset.range qStart,
              sessionHndlScalarBoundMW realPEParams.C x25519Dh x25519EncPt
                (min qep (qs k + 4)) (qs k) x25519Delta
                (evalSessHndlMPrimInSecs ℓ X25519Pt MP (qs k) w T_sess D_sessH cSess)) +
            SignalPqxdh.Security.kemDecapsFailureTerm S (ε + 1 / 2 ^ 112) +
            2 * CliKemFailProbHndl S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A +
            2 * CliPqxdhHndlFlagProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
              (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) realPEParams) := by
  obtain ⟨elf, hParse, hElf, hInSec⟩ :=
    cliPqxdhHndlSecure_sessRamLifted_inSecHndlMPrim_of_binaryCorrect bytes hL4
  obtain ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  refine ⟨elf, hParse, hElf, ?_⟩
  intro S ℓ hS hKemColl ε hGap qep hℓ b qStart qs hq32 w n T_A D_A hWin hnMin hW hFitsD
    A hA_inst hA_ram
  have hBase := hInSec S ℓ hS hKemColl ε hGap qep hℓ b qStart qs hq32 w n T_A D_A
    hWin hnMin hW hFitsD A hA_inst hA_ram
  obtain ⟨hnKiMin, hnKiIO, hnAnsIO, hOK, hIOLt, hBank16, hcAdvK, hFuelFit⟩ :=
    hndlMode3SideConditions_of_cliWidth S ℓ qep b qStart qs w n T_A hWin hnMin hW
  have hP := cryptoWellFormedPrimitivesδ_realUnreachedPrims kyber1024KemKeyGen hKemValid hKemColl
  have hSpqr := modelPrims_spqrOutBounded (realUnreachedPrims kyber1024KemKeyGen) realPEParams
  have hKi := inSecKeyInd1KeyHndlMPrim_le_bound
    (MP := cliModelPrimsA ℓ (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams))
    (nIO := hndlCliWireBound S b qStart n + 2 ^ 18)
    (T_B := cliTimeKi S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
    hS x25519Pt_encode_le_512 hP hSpqr (hKemDelta ε hGap) hWin hFitsD
    hnKiMin hnKiIO hnAnsIO hOK hIOLt hBank16 hcAdvK hFuelFit
  refine hBase.trans ?_
  gcongr
  exact hKi

end EndToEndHeadlines

/-! ## §4. Ground `0`-Binder Non-Vacuity Witnesses (`w = 64` Regime A & `w = 192` Regime B) -/

section NonVacuityWitnesses

/-- **Ground `0`-binder Regime A (`w = 64, n = 2 ^ 20, D_A = 1024, qStart = 4, ℓ = 32`) witness**
confirming simultaneous non-vacuity of every side condition of
`cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect` PLUS `Fits 64` on the resulting end-to-end
post-quantum primitive time (`cliHndlPrimTime`) and description (`cliHndlPrimDesc`) budgets. -/
theorem hndlCliWordRamE2E_witness_regimeA_w64 :
    let S0 : Setup :=
      { N_id := 4, N_recv := 2, N_opk := 2, N_no_opk := 2, N_send_opk := 2, N_send_no_opk := 2 }
    let b0 : QueryBudget := { q_ro := 8, q_roRoot := 0, q_total := 16, q_on := 16 }
    let qs0 : ℕ → ℕ := fun _ => 4
    let n_h := hndlCliWireBound S0 b0 4 (2 ^ 20)
    SetupFits32 S0 ∧
    (32 : ℕ) < 10 ^ 6 ∧
    (∀ k < 4, 2 * (qs0 k + 1) + 25002 < 2 ^ 32) ∧
    RAMWordWindow 64 ∧
    cliWireMin ≤ 2 ^ 20 ∧
    RAMWidthOK 64 (16 * cliAddrBudget S0 32 10 b0 4 qs0 1000 n_h) (sessionIOBound 32 10 n_h) ∧
    Fits 64 (ramLinkFactor * 1024 + 2 ^ 29) ∧
    Fits 64 (cliHndlPrimTime S0 32 10 b0 4 qs0 1000 (2 ^ 20)) ∧
    Fits 64 (cliHndlPrimDesc 1024) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hndlCliRam_witness_regimeA_w64
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · unfold Fits cliHndlPrimTime; decide
  · unfold Fits cliHndlPrimDesc pqxdhDescH ramLinkFactor; decide

/-- **Ground `0`-binder Regime B (`w = 192, n = 2 ^ 100, D_A = 2 ^ 100, qStart = 8, ℓ = 32`)
witness** confirming simultaneous non-vacuity of every side condition of
`cliPqxdhHndlSecure_wordRAM_endToEnd_of_binaryCorrect` PLUS `Fits 192` on the resulting end-to-end
post-quantum primitive time (`cliHndlPrimTime`) and description (`cliHndlPrimDesc`) budgets. -/
theorem hndlCliWordRamE2E_witness_regimeB_w192 :
    let S0 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b0 : QueryBudget := { q_ro := 64, q_roRoot := 0, q_total := 256, q_on := 256 }
    let qs0 : ℕ → ℕ := fun _ => 16
    let n_h := hndlCliWireBound S0 b0 8 (2 ^ 100)
    SetupFits32 S0 ∧
    (32 : ℕ) < 10 ^ 6 ∧
    (∀ k < 8, 2 * (qs0 k + 1) + 25002 < 2 ^ 32) ∧
    RAMWordWindow 192 ∧
    cliWireMin ≤ 2 ^ 100 ∧
    RAMWidthOK 192 (16 * cliAddrBudget S0 32 10 b0 8 qs0 1000 n_h) (sessionIOBound 32 10 n_h) ∧
    Fits 192 (ramLinkFactor * 2 ^ 100 + 2 ^ 29) ∧
    Fits 192 (cliHndlPrimTime S0 32 10 b0 8 qs0 1000 (2 ^ 100)) ∧
    Fits 192 (cliHndlPrimDesc (2 ^ 100)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hndlCliRam_witness_regimeB_w192
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · unfold Fits cliHndlPrimTime; decide
  · unfold Fits cliHndlPrimDesc pqxdhDescH ramLinkFactor; decide

end NonVacuityWitnesses

end Computational.Proofs.Hndl.WordRAM.CompCli.EndToEndHeadline
