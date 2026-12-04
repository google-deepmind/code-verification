/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.TwoKeyAndAuthStatements -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline

/-!
# PQXDH Table-Level I/O Facts

One named fact per PQXDH table family used by the `KeyInd` and `Auth` reductions: the shared
signature's I/O cap soundness, the operator table's `.tbl`-freeness, and `IoHonest pqAtomicOps I C`
for each target interface `I` paired with its game codec `C` (`pqKeyIndCodec S` for `KeyInd`,
`authCodec S` for `Auth`). Every `GRed(2)BlockBounded` time conjunct and every
`sig_ioCapSound`/`ops_noTbl` field in the PQXDH bounds is discharged from exactly these facts.

All `IoHonest` facts go through `ReductionDsl.IoHonest.of_poly` with the atomic polynomial profile
(`atomicIoCoef`, `atomicIoDeg`) at the canonical coefficient `682`.
-/

public section

namespace Computational.Proofs.SignalPqxdh.PqxdhIoFacts

open _root_.ReductionDsl (IoHonest pqAtomicSig pqAtomicOps pqSigAndDdhIface pqPrimIface
  pqKeyIndCodec IfaceIoPoly CodecIoPoly CodecIoPolyMax atomicIoCoef atomicIoDeg Ty.ioCoef Ty.ioCoefMax Ty.ioDeg)
open scoped _root_.ReductionDsl
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (pqChalIface pqAuthChalIface pqAuthPrimIface authCodec
  eufCmaSignOracle gapDhDdhOracle sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle ChallengerOracle
  AuthPTag)

/-! ## Shared signature and operator table -/

theorem pqAtomicSig_ioCapSound : _root_.ReductionDsl.SigIoCapSound pqAtomicSig :=
  _root_.ReductionDsl.pqAtomicSig_ioCapSound

theorem pqAtomicOps_noTbl : _root_.ReductionDsl.OpsNoTbl pqAtomicOps :=
  _root_.ReductionDsl.pqAtomicOps_noTbl

/-! ## Interface certificates -/

/-- Polynomial certificate for a challenger oracle's tags (degree `≤ 4`, coefficient sum at most
`682 * (qCost + 2)`). -/
def ChalIoPoly (C : ChallengerOracle) : Prop :=
  ∀ t, (C.dom t).ioDeg atomicIoDeg ≤ 4 ∧ (C.cod t).ioDeg atomicIoDeg ≤ 4 ∧
    (C.dom t).ioCoef atomicIoCoef + (C.cod t).ioCoef atomicIoCoef ≤ 682 * (C.qCost t + 2)

theorem pqChalIface_ioPoly {C : ChallengerOracle} (hC : ChalIoPoly C) :
    IfaceIoPoly (pqChalIface C) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => _root_.ReductionDsl.atomicBaseSamplers_ioPoly 0 Empty s⟩
  rcases g with g | g
  · cases g <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg,
      _root_.ReductionDsl.PTag.qCost, PNat.val_ofNat] <;> pnat_pos <;> omega
  · exact hC g

set_option linter.unusedSimpArgs false in
theorem authPTag_ioPoly (g : AuthPTag) :
    (AuthPTag.dom g).ioDeg atomicIoDeg ≤ 4 ∧ (AuthPTag.cod g).ioDeg atomicIoDeg ≤ 4 ∧
      (AuthPTag.dom g).ioCoef atomicIoCoef + (AuthPTag.cod g).ioCoef atomicIoCoef ≤
        682 * (AuthPTag.qCost g + 2) := by
  rcases g with g | g <;> cases g <;>
    simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, AuthPTag.dom, AuthPTag.cod,
      AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost, SignalPqxdh.Costed.FirstMsgPTag.dom,
      SignalPqxdh.Costed.FirstMsgPTag.cod, SignalPqxdh.Costed.FirstMsgPTag.qCost, PNat.val_ofNat,
      PNat.add_coe] <;> pnat_pos <;> omega

theorem pqAuthPrimIface_ioPoly : IfaceIoPoly pqAuthPrimIface atomicIoCoef atomicIoDeg 682 :=
  ⟨authPTag_ioPoly, fun s => _root_.ReductionDsl.atomicBaseSamplers_ioPoly 0 Empty s⟩

theorem pqAuthChalIface_ioPoly {C : ChallengerOracle} (hC : ChalIoPoly C) :
    IfaceIoPoly (pqAuthChalIface C) atomicIoCoef atomicIoDeg 682 := by
  refine ⟨fun g => ?_, fun s => _root_.ReductionDsl.atomicBaseSamplers_ioPoly 0 Empty s⟩
  rcases g with g | g
  · exact authPTag_ioPoly g
  · exact hC g

set_option linter.unusedSimpArgs false in
theorem sigAndDdhOracle_ioPoly : ChalIoPoly sigAndDdhOracle := by
  dsimp only [ChalIoPoly, sigAndDdhOracle]
  rintro (m | ⟨⟩) <;> simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat] <;>
    pnat_pos <;> omega

set_option linter.unusedSimpArgs false in
theorem eufCmaSignOracle_ioPoly : ChalIoPoly eufCmaSignOracle := by
  dsimp only [ChalIoPoly, eufCmaSignOracle]
  intro m
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  pnat_pos
  omega

set_option linter.unusedSimpArgs false in
theorem gapDhDdhOracle_ioPoly : ChalIoPoly gapDhDdhOracle := by
  dsimp only [ChalIoPoly, gapDhDdhOracle]
  intro t
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  pnat_pos
  omega

set_option linter.unusedSimpArgs false in
theorem msgKeyPrfOracle_ioPoly : ChalIoPoly msgKeyPrfOracle := by
  dsimp only [ChalIoPoly, msgKeyPrfOracle]
  intro s
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  pnat_pos
  omega

set_option linter.unusedSimpArgs false in
theorem hmacPrfOracle_ioPoly : ChalIoPoly hmacPrfOracle := by
  dsimp only [ChalIoPoly, hmacPrfOracle]
  intro m
  simp only [Ty.ioCoef, Ty.ioDeg, atomicIoCoef, atomicIoDeg, PNat.val_ofNat]
  pnat_pos
  omega

theorem authCodec_ioPoly (S : Setup) : CodecIoPolyMax (authCodec S) atomicIoCoef atomicIoDeg 682 := by
  dsimp only [CodecIoPolyMax, authCodec]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## `KeyInd` interfaces with `pqKeyIndCodec S` -/

theorem ioHonest_keyInd_sigAndDdh (S : Setup) :
    IoHonest pqAtomicOps pqSigAndDdhIface (pqKeyIndCodec S) :=
  _root_.ReductionDsl.pqSigAndDdh_ioHonest S

theorem ioHonest_keyInd_prim (S : Setup) :
    IoHonest pqAtomicOps pqPrimIface (pqKeyIndCodec S) :=
  _root_.ReductionDsl.pqPrim_ioHonest S

theorem ioHonest_keyInd_eufCma (S : Setup) :
    IoHonest pqAtomicOps (pqChalIface eufCmaSignOracle) (pqKeyIndCodec S) :=
  _root_.ReductionDsl.IoHonest.of_poly (_root_.ReductionDsl.atomicSig_ioPoly 0 Empty)
    (_root_.ReductionDsl.atomicPureOps_ioPoly 0 Empty)
    (pqChalIface_ioPoly eufCmaSignOracle_ioPoly) (_root_.ReductionDsl.pqKeyIndCodec_ioPoly S)

theorem ioHonest_keyInd_gapDh (S : Setup) :
    IoHonest pqAtomicOps (pqChalIface gapDhDdhOracle) (pqKeyIndCodec S) :=
  _root_.ReductionDsl.IoHonest.of_poly (_root_.ReductionDsl.atomicSig_ioPoly 0 Empty)
    (_root_.ReductionDsl.atomicPureOps_ioPoly 0 Empty)
    (pqChalIface_ioPoly gapDhDdhOracle_ioPoly) (_root_.ReductionDsl.pqKeyIndCodec_ioPoly S)

/-! ## `Auth` interfaces with `authCodec S` -/

private theorem auth_of {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (hI : IfaceIoPoly I atomicIoCoef atomicIoDeg 682) (S : Setup) :
    IoHonest pqAtomicOps I (authCodec S) :=
  _root_.ReductionDsl.IoHonest.of_polyMax (_root_.ReductionDsl.atomicSig_ioPoly 0 Empty)
    (_root_.ReductionDsl.atomicPureOps_ioPoly 0 Empty) hI (authCodec_ioPoly S)

theorem ioHonest_auth_prim (S : Setup) :
    IoHonest pqAtomicOps pqAuthPrimIface (authCodec S) :=
  auth_of pqAuthPrimIface_ioPoly S

theorem ioHonest_auth_sigAndDdh (S : Setup) :
    IoHonest pqAtomicOps (pqAuthChalIface sigAndDdhOracle) (authCodec S) :=
  auth_of (pqAuthChalIface_ioPoly sigAndDdhOracle_ioPoly) S

theorem ioHonest_auth_eufCma (S : Setup) :
    IoHonest pqAtomicOps (pqAuthChalIface eufCmaSignOracle) (authCodec S) :=
  auth_of (pqAuthChalIface_ioPoly eufCmaSignOracle_ioPoly) S

theorem ioHonest_auth_gapDh (S : Setup) :
    IoHonest pqAtomicOps (pqAuthChalIface gapDhDdhOracle) (authCodec S) :=
  auth_of (pqAuthChalIface_ioPoly gapDhDdhOracle_ioPoly) S

theorem ioHonest_auth_msgKeyPrf (S : Setup) :
    IoHonest pqAtomicOps (pqAuthChalIface msgKeyPrfOracle) (authCodec S) :=
  auth_of (pqAuthChalIface_ioPoly msgKeyPrfOracle_ioPoly) S

theorem ioHonest_auth_hmacPrf (S : Setup) :
    IoHonest pqAtomicOps (pqAuthChalIface hmacPrfOracle) (authCodec S) :=
  auth_of (pqAuthChalIface_ioPoly hmacPrfOracle_ioPoly) S

end Computational.Proofs.SignalPqxdh.PqxdhIoFacts
