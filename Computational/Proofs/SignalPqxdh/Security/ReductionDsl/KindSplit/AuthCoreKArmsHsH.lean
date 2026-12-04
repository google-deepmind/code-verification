/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCr -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyShCr
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrHoist -- proof-setup: allow-public-import

/-!
# Hoisted Two-Fuel ShCR Send Branch (E8 lane A2)

`shcrSendKC` of `AuthCoreKArmsHs` over the hoisted helpers `preCheckHC`/`checkSigsHC`
(`AuthHandshakeShCrHoist`). The other `AuthCoreKArmsHs` branches are reused unchanged.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH

open _root_.ReductionDsl (Ty Var Expr Comp)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy principalEntryTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV eAny eFind eMap eCaseOpt
  natEq nat2Eq nat3Eq sidEq optU32Eq optFst optSnd getDBytes
  sendQTy recvQTy shcrStTy pauseTy RS SCS FinTy
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stSecb stUpd
  rs aNone aSendUnfresh aSendFresh aRecvUnfresh aRecvHonest
  peSecIKA0 peIkAPk peCorrupted
  buIkB buSpkB buSpkId buSpkSig buPqspkB buPqspkId buPqspkSig buOpkB
  sbSpkPk sbSpkSk sbPqspkPk sbPqspkSk oeConsumed oeOpkSk oeUpd
  pmHdr pmEphAPk pmPqMsg pmAeadCt
  hdMk hdSpkId hdPqspkId hdOpkId hdIkAPk hdEkAPk hdKemCt seMk
  encEC encKEM buildSecretsE firstMsgADE kyberCheckE
  findHonestC koskBundleOkC koskSenderOkC resolveSigPkC hkdfOrRoC rootRoC
  pdSid pdBu pdM0 pdM1 pdUI scBase scCnt scRR scUpd onBase
  preCheckHC checkSigsHC shcrFinC sendGuardE
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs (shcrFinishSendKC)
/-- `AuthCoreKArmsHs.shcrSendKC` over `preCheckHC`/`checkSigsHC`. -/
@[expose] def shcrSendKC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ SCS :=
  .iteC (sendGuardE opk (v x)) (.ret (.pair aNone (v s))) <|
  letV (scBase (v s)) fun st =>
  bindV (preCheckHC S K_on opk st x) fun pc =>
  caseOptV (v pc) (.ret (.pair aNone (v s))) fun d =>
  bindV .sampleBytes32 fun ekSk =>
  bindV .sampleBytes32 fun coins =>
  bindV .sampleBytes32 fun ephSk =>
  bindV .sampleBytes32 fun spqrCoins =>
  letV (pdBu (v d)) fun bu =>
  bindV (checkSigsHC S K_on st bu) fun ok =>
  .iteC (.boolNot (v ok)) (.ret (.pair aNone (v s))) <|
  bindV (.queryPrim .kemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc)
    (.ret (.pair aNone (scUpd (v s) (cnt := .add (scCnt (v s)) (.litNat 1))))) fun sc =>
  letV (.pair (v ekSk) (.pair (v ephSk) (v spqrCoins))) fun ks =>
  bindV (shcrFinishSendKC K_on K_ro st d ks sc) fun out =>
  shcrFinC s (pdSid (v d)) (buPqspkB (v bu)) sc out

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH
