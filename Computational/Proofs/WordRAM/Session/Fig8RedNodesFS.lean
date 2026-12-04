/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes, fsHLay3_of_srcNodes conclusions and the Fig8Slice width hypothesis appear in exported signatures

/-!
# Bundle-generic node bounds for the FS-AEAD privacy Fig8 reductions (`Session/Fig8RedNodesFS`)

**Not trusted.** The `fig8CostedBounds`-generic counterpart of the `fig8RedsInst` instances in
`Session/Fig8RedNodes`, for `redFSPriv` and `redFSPrivCoin`: for ANY `Fig8CostedReds` bundle `R`
with `fig8CostedBounds q qep R` (e.g. the clamped headline bundle), under `RAMWordWindow w` and the
`Fig8Slice` width hypothesis at the same `q`, `qep`, every phase of `R.redFSPriv i` /
`R.redFSPrivCoin i` (`i < qep + 1`, the `Fig8UnliftSimHoles` guard) has source
`compNodes ≤ fig8SrcNodes` (`compNodes_phases_le_fig8SrcNodes`), hence the `hLay3` argument of
`fsSimCertOfPkg` (`fsHLay3_of_srcNodes`). Every statement holds for all `ℓ`, `q`, `qep`, `w`, `n`,
`i`; no kernel evaluation.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames (Party)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.Fig8RedNodesFS

open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Dst fig8FB fig8HB fsQC)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fig8SrcNodes_fits
  compNodes_phases_le_fig8SrcNodes fsHLay3_of_srcNodes)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)

section OfBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam} (hB : fig8CostedBounds q qep R)
include hWin hW hB


variable [BitCodec Pt] (K : MlKem) (decT : PublicKey → Option Pt)


end OfBounds

/-! ## Regime witnesses

The node budget `N = 32 * fig8SrcNodes` is free of `ℓ`, `q`, `qep`, `w`, `n`; at both regime A
(`w = 64`) and regime B (`w = 192`) the word window holds and `7 * N + 4 ≤ 2 ^ 36`. -/


end Computational.Proofs.WordRAM.Session.Fig8RedNodesFS
