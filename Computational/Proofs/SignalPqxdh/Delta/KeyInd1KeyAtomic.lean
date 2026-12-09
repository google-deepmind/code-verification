/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyShcr -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds

/-!
# Atomic-signature one-key PQXDH `KeyInd` reductions and bounds

Lifts the three one-key `KeyInd` `ReductionDsl` programs (`sigKeyInd1KeyDslProg`,
`shcrKeyInd1KeyDslProg`, and `fgKeyInd1KeyGapDhDslProg`) from `pqxdhOps` onto the shared
`pqAtomicOps` and `pqAtomicSamplers` tables via `AtomicLift`, proving their unsupported-query
vanishing and game-advantage transfer theorems.
-/

public section

set_option autoImplicit false

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-! ## Unsupported-query vanishing -/

section OneKeyUnsupported

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT
    hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex
        sidT sidV
open _root_.SignalPqxdh
open _root_.SignalPqxdh.LegacyCosted
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
open _root_.Proofs.SignalPqxdh.Security
open Computational.Proofs.SignalPqxdh.AtomicLift

private abbrev zPrimWS : pqPrimIface.smp.Samp → ℕ := fun _ => 0
private abbrev zGapDhW : pqGapDhIface.Tag → ℕ := tlGapDhKeyInd.unsupportedW
private abbrev zGapDhWS : pqGapDhIface.smp.Samp → ℕ := fun _ => 0
private abbrev zSigDdhW : pqSigAndDdhIface.Tag → ℕ := tlSigDdhKeyInd.unsupportedW
private abbrev zSigDdhWS : pqSigAndDdhIface.smp.Samp → ℕ := fun _ => 0

section LeafUnsup
variable {Γ Δ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ : List (Ty pqSig)}
@[simp] private theorem sBool_unsup : (sBool (Γ := Γ)).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem sBytes32_unsup : (sBytes32 (Γ := Γ)).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem sRandom64_unsup : (sRandom64 (Γ := Γ)).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem sDrKey96_unsup : (sDrKey96 (Γ := Γ)).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem sIndex_unsup (N : ℕ) : (sIndex N (Γ := Γ)).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qX25519_unsup (e) : (qX25519 (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem qX25519Base_unsup (e) : (qX25519Base (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qPow8_unsup (e) : (qPow8 (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem qIsCanonical_unsup (e) : (qIsCanonical (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS =
    0 := rfl
@[simp] private theorem qSigPkGen_unsup (e) : (qSigPkGen (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qSigSign_unsup (m e) : (qSigSign (Γ := Γ) m e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qSigVerify_unsup (m e) : (qSigVerify (Γ := Γ) m e).queries keyIndUnsupportedPrimW zPrimWS =
    0 := rfl
@[simp] private theorem qKemKeyGen_unsup (e) : (qKemKeyGen (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qKemEncaps_unsup (e) : (qKemEncaps (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qKemDecaps_unsup (e) : (qKemDecaps (Γ := Γ) e).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
    rfl
@[simp] private theorem qHkdfDerive96_unsup (w e) : (qHkdfDerive96 (Γ := Γ) w e).queries keyIndUnsupportedPrimW
    zPrimWS = 0 := rfl
@[simp] private theorem ddhQ_unsup (x y z) : (ddhQ (Γ := Γ) x y z).queries zGapDhW zGapDhWS = 0 := rfl
@[simp] private theorem qSigDdhSign_unsup (m msg) : (qSigDdhSign (Γ := Γ) m msg).queries zSigDdhW zSigDdhWS = 0 :=
    rfl
@[simp] private theorem sigChalQ_dsl_unsup (m msg) : (sigChalQ_dsl (Γ := Γ) m msg).queries zSigDdhW zSigDdhWS = 0 :=
    rfl

@[simp] private theorem gPrim_unsup {t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (gPrim c).queries zGapDhW zGapDhWS = c.queries keyIndUnsupportedPrimW zPrimWS := by
  unfold gPrim
  induction c with | query _ _ | sample _ _ => rfl | _ => simp_all [liftBase, Comp.queries]

@[simp] private theorem s1Prim_unsup {t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (s1Prim c).queries zSigDdhW zSigDdhWS = c.queries keyIndUnsupportedPrimW zPrimWS := by
  unfold s1Prim
  induction c with | query _ _ | sample _ _ => rfl | _ => simp_all [liftBase, Comp.queries]

@[simp] private theorem liftGdhToSigDdh_unsup {t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries zSigDdhW zSigDdhWS = c.queries zGapDhW zGapDhWS := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ =>
      simp_all [liftGdhToSigDdh, Comp.queries]

@[simp] private theorem liftGdhComp_unsup {t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).queries zSigDdhW zSigDdhWS = c.queries zGapDhW zGapDhWS := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ =>
      simp_all [liftGdhComp, Comp.queries]

@[simp] private theorem findHonestC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ik) :
    (findHonestC (Δ := Δ) S K st ik).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [findHonestC, letV,
                                                                                      findMV, bindV, Comp.queries]
@[simp] private theorem isAdvRegC_unsup (K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (pk) :
    (isAdvRegC (Δ := Δ) K st pk).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [isAdvRegC, bindV, Comp.queries]
@[simp] private theorem isGameSpkC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (pk) :
    (isGameSpkC (Δ := Δ) S K st pk).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [isGameSpkC, letV,
                                                                                     anyMV, bindV, Comp.queries]
@[simp] private theorem isGameOpkC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (pk) :
    (isGameOpkC (Δ := Δ) S K st pk).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [isGameOpkC, letV,
                                                                                     anyMV, bindV, Comp.queries]
@[simp] private theorem koskBundleOkC_unsup (S K) (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext
    Γ₂ Δ] :
    (koskBundleOkC (Δ := Δ) S K st bu).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [koskBundleOkC,
                                                                                        bindV, caseOptV,
                                                                                        Comp.queries]
@[simp] private theorem koskSenderOkC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ik) :
    (koskSenderOkC (Δ := Δ) S K st ik).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [koskSenderOkC, letV,
                                                                                        bindV, Comp.queries]
@[simp] private theorem resolveSigPkC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ik) :
    (resolveSigPkC (Δ := Δ) S K st ik).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [resolveSigPkC, letV,
                                                                                        bindV, Comp.queries]
@[simp] private theorem honestPeerC_unsup (S K) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ik) :
    (honestPeerC (Δ := Δ) S K st ik).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [honestPeerC, bindV, Comp.queries]
@[simp] private theorem checkProvC_unsup (S K) (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂
    Δ] :
    (checkProvC (Δ := Δ) S K st bu).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [checkProvC, bindV,
                                                                                     letV, caseOptV, anyMV,
                                                                                     Comp.queries]
@[simp] private theorem partnerC_unsup (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (partnerC (Δ := Δ) s r).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem recordRespC_unsup (S K) (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    (recordRespC S K p).queries keyIndUnsupportedPrimW zPrimWS = 0 := by simp [recordRespC, letV, bindV, caseOptV,
                                                                         findMV, Comp.queries]
@[simp] private theorem hkdfOrRoC_unsup (K useRo) (st : Var Γ keyIndStateTy) [Ext Γ Δ] (sec) :
    (hkdfOrRoC (Δ := Δ) K useRo st sec).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by cases useRo <;> simp [hkdfOrRoC, letV, caseOptV, bindV, Comp.queries]
@[simp] private theorem acceptKeysC_unsup (inp : Expr pqxdhOps Δ accInpTy) :
    (acceptKeysC inp).queries keyIndUnsupportedPrimW zPrimWS = 0 := rfl
@[simp] private theorem initFinishC_unsup (useRo S K) (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT)
    (bu : Var Γ₃ bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy)) (ekSk : Var Γ₅ (B 32))
    (sc : Var Γ₆ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (initFinishC (Δ := Δ) useRo S K st sid bu uE ekSk sc).queries keyIndUnsupportedPrimW zPrimWS = 0 := by
  cases useRo <;> simp [initFinishC, bindV, letV, caseOptV, findMV, Comp.queries]
@[simp] private theorem preCheckC_unsup (S K) (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (u : Var Γ₃ .nat)
    (bu : Var Γ₄ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (preCheckC (Δ := Δ) S K st sid u bu).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [preCheckC, caseOptV, bindV, Comp.queries]
@[simp] private theorem checkSigsC_unsup (S K) (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂
    Δ] :
    (checkSigsC (Δ := Δ) S K st bu).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [checkSigsC, bindV, Comp.queries]
@[simp] private theorem onBase_unsup (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : Var (keyIndStateTy :: Δ) keyIndStateTy → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS) :
    (onBase (Δ := Δ) s br).queries keyIndUnsupportedPrimW zPrimWS =
        (br .zero).queries keyIndUnsupportedPrimW zPrimWS := by
  simp [onBase, bindV, letV, Comp.queries]
@[simp] private theorem koskSenderOkPowsC_unsup (S K) [Ext Γ Δ] (st : Var Γ keyIndStateTy) (pows ik) :
    (koskSenderOkPowsC (Δ := Δ) S K st pows ik).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [koskSenderOkPowsC, letV, bindV, Comp.queries]
@[simp] private theorem koskBundleOkPowsC_unsup (S K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ keyIndStateTy) (pows) (bu
    : Var Γ₂ preKeyBundleTy) :
    (koskBundleOkPowsC (Δ := Δ) S K st pows bu).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [koskBundleOkPowsC, letV, bindV, caseOptV, Comp.queries]
@[simp] private theorem lookupSpkSkC_unsup (S K) [Ext Γ Δ] (st : Var Γ keyIndStateTy) (pows spkPk) :
    (lookupSpkSkC (Δ := Δ) S K st pows spkPk).queries keyIndUnsupportedPrimW zPrimWS = 0 :=
        by simp [lookupSpkSkC, letV, bindV, findMV, Comp.queries]
@[simp] private theorem chooseRespRandC_unsup (S K) [Ext Γ Δ] (st : Var Γ keyIndStateTy) (r : Var Δ
    keyIndRespEntryTy) :
    (chooseRespRandC (Δ := Δ) S K st r).queries zGapDhW zGapDhWS = 0 := by simp [chooseRespRandC, bindV, caseOptV,
                                                                           findMV, Comp.queries]
@[simp] private theorem chooseInitRandC_unsup (S K) [Ext Γ Δ] (st : Var Γ keyIndStateTy) (s : Var Δ
    keyIndSessionEntryTy) :
    (chooseInitRandC (Δ := Δ) S K st s).queries zGapDhW zGapDhWS = 0 := by simp [chooseInitRandC, bindV, caseOptV,
                                                                           findMV, Comp.queries]
@[simp] private theorem mkSecretPosC_unsup (z) : (mkSecretPosC (Γ := Γ) z).queries zGapDhW zGapDhWS = 0 :=
    by simp [mkSecretPosC, letV, bindV, Comp.queries]
@[simp] private theorem mkPairPosC_unsup (pk1 pk2) : (mkPairPosC (Γ := Γ) pk1 pk2).queries zGapDhW zGapDhWS = 0 :=
    by simp [mkPairPosC, letV, bindV, Comp.queries]
@[simp] private theorem computePosC_unsup (sk1 sk2 pk1 pk2) : (computePosC (Γ := Γ) sk1 sk2 pk1 pk2).queries
    zGapDhW zGapDhWS = 0 := by simp [computePosC, bindV, Comp.queries]
@[simp] private theorem computeOptPosInitC_unsup (sk1 pk1 opkB?) : (computeOptPosInitC (Γ := Γ) sk1 pk1
    opkB?).queries zGapDhW zGapDhWS = 0 := by simp [computeOptPosInitC, letV, caseOptV, bindV, Comp.queries]
@[simp] private theorem ddhEqC_unsup (p1 p2) : (ddhEqC (Γ := Γ) p1 p2).queries zGapDhW zGapDhWS = 0 :=
    by simp [ddhEqC, letV, caseSumV, Comp.queries]
@[simp] private theorem ddhEqOptC_unsup (p1? p2?) : (ddhEqOptC (Γ := Γ) p1? p2?).queries zGapDhW zGapDhWS = 0 :=
    by simp [ddhEqOptC, letV, caseOptV, Comp.queries]
@[simp] private theorem entryMatchesC_unsup [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy) (pos4? : Var Γ₄ (.opt fgPosTy))
    (ss : Var Γ₅ (B 32)) (e : Var Δ fgPatchEntryTy) :
    (entryMatchesC pos1 pos2 pos3 pos4? ss e).queries zGapDhW zGapDhWS = 0 :=
        by simp [entryMatchesC, bindV, Comp.queries]
@[simp] private theorem fgPatchC_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy) (pos4? : Var Γ₄ (.opt fgPosTy))
    (ss : Var Γ₅ (B 32)) (fgL) :
    (fgPatchC (Δ := Δ) K pos1 pos2 pos3 pos4? ss fgL).queries zGapDhW zGapDhWS = 0 :=
        by simp [fgPatchC, findMV, caseOptV, Comp.queries]
@[simp] private theorem wrapBase2_unsup [Ext Γ₁ Δ] [Ext Γ₂ Δ] (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c) :
    (wrapBase2 (Δ := Δ) pa sm c).queries zGapDhW zGapDhWS = c.queries keyIndUnsupportedPrimW zPrimWS :=
        by simp [wrapBase2, bindV, Comp.queries]
@[simp] private theorem wrapSim2_unsup [Ext Γ₁ Δ] (pa : Var Γ₁ params2Ty) (c) :
    (wrapSim2 (Δ := Δ) pa c).queries zGapDhW zGapDhWS = c.queries zGapDhW zGapDhWS :=
        by simp [wrapSim2, bindV, Comp.queries]
@[simp] private theorem roRawFallbackC_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sm : Var Γ₁ simTy) (sec : Var Γ₂ (B 192)) :
    (roRawFallbackC (Δ := Δ) K sm sec).queries zGapDhW zGapDhWS = 0 := by simp [roRawFallbackC, bindV, caseOptV,
                                                                          Comp.queries]
@[simp] private theorem roParsedC_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (sm : Var Γ₁ simTy) (sec : Var Γ₂ (B 192)) :
    (roParsedC (Δ := Δ) K sm sec).queries zGapDhW zGapDhWS = 0 := by simp [roParsedC, letV, bindV, Comp.queries]
@[simp] private theorem initPrinGdh2B_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (u : Var Γ₄ .nat) :
    (initPrinGdh2B (Δ := Δ) K pa sm bSt u).queries zGapDhW zGapDhWS = 0 := by simp [initPrinGdh2B, letV, bindV,
                                                                              Comp.queries]
@[simp] private theorem genSpkGdh2B_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat .nat)) :
    (genSpkGdh2B (Δ := Δ) K pa sm bSt x).queries zGapDhW zGapDhWS = 0 := by simp [genSpkGdh2B, letV, bindV,
                                                                            caseOptV, Comp.queries]
@[simp] private theorem genOpkGdh2B_unsup (K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat
        (.prod .nat .nat))) :
    (genOpkGdh2B (Δ := Δ) K pa sm bSt x).queries zGapDhW zGapDhWS = 0 := by simp [genOpkGdh2B, letV, bindV,
                                                                            Comp.queries]
@[simp] private theorem initiateGdh2B_unsup (S K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk) (x : Var Γ₄ initQTy) :
    (initiateGdh2B (Δ := Δ) S K pa sm bSt hasOpk x).queries zGapDhW zGapDhWS = 0 := by simp [initiateGdh2B, letV,
                                                                                       bindV, caseOptV,
                                                                                       Comp.queries]
@[simp] private theorem finishAcceptGdhC_unsup (S K) [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇
    Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy)) (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt opks' usedO' usedN' kyb') (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) :
    (finishAcceptGdhC (Δ := Δ) S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR).queries zGapDhW
        zGapDhWS = 0 := by
  simp [finishAcceptGdhC, letV, bindV, Comp.queries]
@[simp] private theorem acceptOpkGdh2B_unsup (S K) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ accQTy) :
    (acceptOpkGdh2B (Δ := Δ) S K pa sm bSt x).queries zGapDhW zGapDhWS = 0 := by simp [acceptOpkGdh2B, letV,
                                                                                 bindV, caseOptV, Comp.queries]
@[simp] private theorem acceptNoOpkGdhB_unsup (S K) [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ accQTy) :
    (acceptNoOpkGdhB (Δ := Δ) S K sm bSt x).queries zGapDhW zGapDhWS = 0 := by simp [acceptNoOpkGdhB, letV, bindV,
                                                                               caseOptV, Comp.queries]
@[simp] private theorem registerGdhB_unsup [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) :
    (registerGdhB (Δ := Δ) sm bSt sk).queries zGapDhW zGapDhWS = 0 := by simp [registerGdhB, bindV, Comp.queries]
end LeafUnsup

private theorem shcrPostC_unsup (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPostC (Δ := Δ) S K s q).queries keyIndUnsupportedPrimW zPrimWS = 0 := by
  simp [shcrPostC, shcrGenSpkB, shcrInitiateC, shcrAcceptB, initPrinB, corruptB, genSpkB, genOpkB,
    acceptOpkB, acceptNoOpkB, testB, revealB, roB, revealDhB, registerB, revealSpkB, bindV, letV, caseOptV,
        caseSumV, Comp.queries]

private theorem gdhHandle2_unsup (S : Setup) (K : Nat) : (gdhHandle2 S K).queries zGapDhW zGapDhWS = 0 := by
  simp [gdhHandle2, corruptB, testB, revealB, revealSpkB, letV, caseOptV, caseSumV, Comp.queries]

private theorem initParams1Key2C_unsup (S : Setup) {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32)))
    :
    (initParams1Key2C S (Δ := Δ) uv).queries zGapDhW zGapDhWS = 0 := by
  have hB : ∀ {Δ' : List PT} (A B : Nat), (bernoulliRatioGdhC (Δ := Δ') A B).queries zGapDhW zGapDhWS = 0 :=
      fun A B => by
    unfold bernoulliRatioGdhC; split_ifs <;> simp [bindV, Comp.queries]
  have hArm : ∀ {Γ' Δ' : List PT} [Ext Γ' Δ'] {τ : PT} (A B : Nat)
      (c1 c2 : ∀ {Δ'' : List PT} [Ext Γ' Δ''], Comp pqxdhOps pqGapDhIface Δ'' τ),
      (∀ {Δ'' : List PT} [Ext Γ' Δ''], (c1 (Δ'' := Δ'')).queries zGapDhW zGapDhWS = 0) →
      (∀ {Δ'' : List PT} [Ext Γ' Δ''], (c2 (Δ'' := Δ'')).queries zGapDhW zGapDhWS = 0) →
      (chooseArm2C (Γ₁ := Γ') (Δ := Δ') A B c1 c2).queries zGapDhW zGapDhWS = 0 := fun A B _ _ h1 h2 => by
    unfold chooseArm2C; split_ifs <;> simp [bindV, Comp.queries, hB, h1, h2]
  have hp : ∀ {Δ' : List PT}, (samplePrin2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 :=
      by intro _; unfold samplePrin2C; split_ifs <;> simp [bindV, Comp.queries]
  have hs : ∀ {Δ' : List PT}, (sampleSpkPair2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 :=
      by intro _; unfold sampleSpkPair2C; split_ifs <;> simp [bindV, Comp.queries]
  have ho : ∀ {Δ' : List PT}, (sampleOpkTriple2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 :=
      by intro _; unfold sampleOpkTriple2C; split_ifs <;> simp [bindV, Comp.queries]
  have hso : ∀ {Δ' : List PT}, (sampleSendOpkTarget2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 :=
      by intro _; unfold sampleSendOpkTarget2C; split_ifs <;> simp [bindV, Comp.queries]
  have hsno : ∀ {Δ' : List PT}, (sampleSendNoOpkTarget2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 :=
      by intro _; unfold sampleSendNoOpkTarget2C; split_ifs <;> simp [bindV, Comp.queries]
  have hst : ∀ {Δ' : List PT}, (sampleSendTarget2C S (Δ := Δ')).queries zGapDhW zGapDhWS = 0 := by
    intro Δ'
    unfold sampleSendTarget2C
    split_ifs
    · rfl
    · exact hArm (Γ' := Δ') _ _ _ _ (fun {_} [_] => hso) (fun {_} [_] => hsno)
  unfold initParams1Key2C
  split_ifs
  · rfl
  · refine hArm _ _ _ _ ?_ ?_ <;> (intro _ _; refine hArm _ _ _ _ ?_ ?_ <;> (intro _ _; simp
      [bindV, Comp.queries, hp, hs, hst, hso, ho]))

theorem sigKeyInd1KeyProg_init_unsupported (S : Setup) (K : Nat) :
    (sigKeyInd1KeyProg S K).init.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (sigKeyInd1KeyProg S K).init.queries zSigDdhW zSigDdhWS = 0
  simp [sigKeyInd1KeyProg, bindV, Comp.queries]

theorem sigKeyInd1KeyProg_finish_unsupported (S : Setup) (K : Nat) :
    (sigKeyInd1KeyProg S K).finish.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

theorem shcrKeyInd1KeyProg_init_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).init.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrKeyIndProg S Q K).init.queries keyIndUnsupportedPrimW zPrimWS = 0
  by_cases h : S.N_spk_tot = 0 ∨ S.N_send_tot = 0 <;> simp [shcrKeyIndProg, h, bindV, Comp.queries]

theorem shcrKeyInd1KeyProg_chDone_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).chDone.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

theorem shcrKeyInd1KeyProg_resume_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).resume.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrKeyIndProg S Q K).resume.queries keyIndUnsupportedPrimW zPrimWS = 0
  simp [shcrKeyIndProg, shcrResumeC, bindV, letV, Comp.queries]

theorem shcrKeyInd1KeyProg_finish_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).finish.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (shcrKeyIndProg S Q K).finish.queries keyIndUnsupportedPrimW zPrimWS = 0
  simp [shcrKeyIndProg, shcrExtractC, bindV, findMV, Comp.queries]

private theorem initPrin1KeyB_prim_unsup (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initPrin1KeyB (Δ := Δ) K st u).queries keyIndUnsupportedPrimW
        zPrimWS = 0 := by
  simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initPrin1KeyB, bindV, Comp.queries]

theorem shcrKeyInd1KeyProg_handlePost_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).handlePost.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  have h2 := shcrPostC_unsup S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
      keyIndQueryTy]) .zero .zero
  rw [shcrPostC_eq_tail] at h2
  change (shcr1KeyPostC S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ :=
      [shcrStTy, keyIndQueryTy]) .zero .zero).queries
    keyIndUnsupportedPrimW zPrimWS = 0
  unfold shcr1KeyPostC
  simp only [caseSumV, onBase, letV, bindV, initPrin1KeyB_prim_unsup, Comp.queries] at h2 ⊢
  omega

theorem shcrKeyInd1KeyProg_handlePre_unsupported (S : Setup) (Q K : Nat) :
    (shcrKeyInd1KeyProg S Q K).handlePre.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := by
  have h2 : (shcrPreC S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ :=
      [shcrStTy, keyIndQueryTy]) .zero .zero).queries
      keyIndUnsupportedPrimW zPrimWS = 0 := by
    have hP := shcrPostC_unsup S K (Γ₁ := [shcrStTy,
        keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := (.opt pauseTy) :: [shcrStTy, keyIndQueryTy]) .zero .zero
    simp [shcrPreC, pauseCheckC, tryPauseC, hP, bindV, letV, caseOptV, caseSumV, Comp.queries]
  change (shcr1KeyPreC S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ :=
      [shcrStTy, keyIndQueryTy]) .zero .zero).queries
    keyIndUnsupportedPrimW zPrimWS = 0
  unfold shcrPreC at h2
  unfold shcr1KeyPreC
  rw [shcrPostC_eq_tail] at h2
  unfold shcr1KeyPostC
  simp only [letV, bindV, caseOptV, caseSumV, onBase, initPrin1KeyB_prim_unsup, Comp.queries] at h2 ⊢
  omega

theorem sigKeyInd1KeyProg_handle_unsupported (S : Setup) (K : Nat) :
    (sigKeyInd1KeyProg S K).handle.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (sig1KeyHandleC S K).queries zSigDdhW zSigDdhWS = 0
  have hGdh := gdhHandle2_unsup S K
  simp [sig1KeyHandleC, sig1KeyPreDispatchC, sig1KeyInitPrinB, sig1KeyTargetGenSpkB,
    sig1KeyInitiateCheckC, extract1KeyC, delegateFgC, hGdh, letV, bindV, caseOptV, caseSumV, Comp.queries]

private theorem fgKeyInd1KeyGapDh2Prog_init_unsupported (S : Setup) (K : Nat) :
    (fgKeyInd1KeyGapDh2Prog S K).init.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (fgKeyInd1KeyGapDh2Prog S K).init.queries zSigDdhW zSigDdhWS = 0
  simp [fgKeyInd1KeyGapDh2Prog, initAdv4_1Key2, initAdv4_1Key2Base, initParams1Key2C_unsup, letV, bindV,
      Comp.queries]

private theorem fgKeyInd1KeyGapDh2Prog_handle_unsupported (S : Setup) (K : Nat) :
    (fgKeyInd1KeyGapDh2Prog S K).handle.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (gdh1KeyHandle2 S K).queries zSigDdhW zSigDdhWS = 0
  have hGdh := gdhHandle2_unsup S K
  simp [gdh1KeyHandle2, initPrin1Key2B, genSpk1Key2B, callGdhHandle2, hGdh, letV, bindV, caseOptV, caseSumV,
      Comp.queries]

private theorem fgKeyInd1KeyGapDh2Prog_finish_unsupported (S : Setup) (K : Nat) :
    (fgKeyInd1KeyGapDh2Prog S K).finish.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  change (gdh1KeyFinish2 S K).queries zSigDdhW zSigDdhWS = 0
  have hGdh : (gdhFinish2 S K).queries zGapDhW zGapDhWS = 0 := by
    simp [gdhFinish2, extractMode0_2C, logFind2C, spkPowsC, findMapStep2C, initDh1CandC, respDh1CandC,
      letV, bindV, caseOptV, findMV, mapMV, foldMV, Comp.queries]
  simp [gdh1KeyFinish2, hGdh, letV, Comp.queries]

end OneKeyUnsupported

/-! ## Atomic programs and advantage equalities -/

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT
    hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex
        sidT sidV
open _root_.SignalPqxdh
open _root_.SignalPqxdh.Costed (pqSigAndDdhIface pqPrimIface)
open _root_.SignalPqxdh.Security
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
open _root_.Proofs.SignalPqxdh.Security
open Computational.Proofs.SignalPqxdh.AtomicLift
open OracleSpec OracleComp

@[expose] def sigKeyInd1KeyAtomicProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      (PB 32) .unit .bool (.prod (PB 1569) (PB 64)) :=
  liftKeyInd1Stage tlSigDdhKeyInd S (sigKeyInd1KeyDslProg S b)

@[expose] def shcrKeyInd1KeyAtomicProg (S : Setup) (b : QueryBudget) :
    TwoStageCostedReduction pqAtomicOps pqPrimIface (keyIndSpec S) (pqKeyIndCodec S)
      (.prod (PB 1568) (PB 3168)) .unit .bool (PB 1568) (.prod (PB 32) (PB 1568)) (PB 1568) :=
  liftKeyInd2Stage tlPrimKeyInd S (shcrKeyInd1KeyDslProg S b)

@[expose] def fgKeyInd1KeyGapDhAtomicProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
  liftKeyInd1Stage tlSigDdhKeyInd S (fgKeyInd1KeyGapDhDslProg S b)

theorem sigKeyInd1KeyAtomicProg_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    (sigKeyInd1KeyAtomicProg S b).eval adv pk = (sigKeyInd1KeyDslProg S b).eval adv pk := by
  have h := liftKeyInd1Stage_eval tlSigDdhKeyInd S (sigKeyInd1KeyDslProg S b)
    (sigKeyInd1KeyProg_init_unsupported S b.q_total)
    (sigKeyInd1KeyProg_handle_unsupported S b.q_total)
    (sigKeyInd1KeyProg_finish_unsupported S b.q_total) adv pk
  rw [
      show embedVal (.prod (SignalPqxdh.LegacyCosted.B 1569) (SignalPqxdh.LegacyCosted.B 64)) =
          id from funext fun ⟨_, _⟩ => rfl,
      id_map] at h
  exact h

theorem fgKeyInd1KeyGapDhAtomicProg_eval_eq (S : Setup) (b : QueryBudget)
    (adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyInd1KeyGapDhAtomicProg S b).eval adv (U, V) = (fgKeyInd1KeyGapDhDslProg S b).eval adv (U, V) := by
  have h := liftKeyInd1Stage_eval tlSigDdhKeyInd S (fgKeyInd1KeyGapDhDslProg S b)
    (fgKeyInd1KeyGapDh2Prog_init_unsupported S b.q_total)
    (fgKeyInd1KeyGapDh2Prog_handle_unsupported S b.q_total)
    (fgKeyInd1KeyGapDh2Prog_finish_unsupported S b.q_total) adv (U, V)
  rw [show embedVal (SignalPqxdh.LegacyCosted.B 32) = id from rfl, id_map] at h
  exact h

/-- Evaluated atomic `GapSigEufCmaAdv` matching `(KeyIndCostedReductionFamily.eval R).sig b A`. -/
@[expose] def sigKeyInd1KeyAtomicAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : GapSigEufCmaAdv where
  run pk := (sigKeyInd1KeyAtomicProg S b).eval (fun _ => A.1.run) pk
  q_sig := 2 * min S.N_spk_tot S.N_recv
  q_ddh := gdhQueryBudget S b
  q_prim := gdhPrimQueryBudget S b

/-- Evaluated atomic `KemShCrAdv` matching `(KeyIndCostedReductionFamily.eval R).shcr b A`. -/
@[expose] def shcrKeyInd1KeyAtomicAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : KemShCrAdv where
  State := Mid (keyIndSpec S) Bool (shcrKeyInd1KeyAtomicProg S b).π.denote
    (shcrKeyInd1KeyAtomicProg S b).σ.denote (PB 1568).denote
  choosePk pk sk := (shcrKeyInd1KeyAtomicProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false
  findCollision st ss ct := (shcrKeyInd1KeyAtomicProg S b).eval2 st (ss, ct) b.q_total false
  q_prim := primQueryBudget S b

/-- Evaluated atomic `GapDhWithSignAdv` matching `(KeyIndCostedReductionFamily.eval R).gdh b A`. -/
@[expose] def fgKeyInd1KeyGapDhAtomicAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : GapDhWithSignAdv where
  run U V := (fgKeyInd1KeyGapDhAtomicProg S b).eval (fun _ => A.1.run) (U, V)
  q_ddh := gdhQueryBudget S b
  q_sig := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

theorem sigKeyInd1KeyAtomicAdv_eq_dsl (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    sigKeyInd1KeyAtomicAdv S b A = sigKeyInd1KeyDslAdv S b A :=
  congrArg (fun r =>
      GapSigEufCmaAdv.mk r (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b))
    (funext fun pk => sigKeyInd1KeyAtomicProg_eval_eq S b (fun _ => A.1.run) pk)

theorem fgKeyInd1KeyGapDhAtomicAdv_eq_dsl (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    fgKeyInd1KeyGapDhAtomicAdv S b A = fgKeyInd1KeyGapDhDslAdv S b A :=
  congrArg (fun r =>
      GapDhWithSignAdv.mk r (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b))
    (funext fun U => funext fun V => fgKeyInd1KeyGapDhAtomicProg_eval_eq S b (fun _ => A.1.run) U V)

theorem GapSigEufCma_sigKeyInd1KeyAtomicAdv (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigKeyInd1KeyAtomicAdv S b A) =
      GapSigEufCma P isValidDhTriple (sigReductionKeyInd1Key S b A) := by
  rw [sigKeyInd1KeyAtomicAdv_eq_dsl]
  exact GapSigEufCma_sigKeyInd1KeyDslAdv P isValidDhTriple S b A

theorem KemShCr_shcrKeyInd1KeyAtomicAdv (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KemShCr P (shcrKeyInd1KeyAtomicAdv S b A) = KemShCr P (shcrReductionKeyInd1Key S b A) := by
  refine Eq.trans (kemShCr_eq_of_state_map P (shcrKeyInd1KeyDslAdv S b A) (shcrKeyInd1KeyAtomicAdv S b A)
    (embedMid (π := (shcrKeyInd1KeyDslProg S b).π) (σ := (shcrKeyInd1KeyDslProg S b).σ) (ch :=
        SignalPqxdh.LegacyCosted.B 1568))
    (fun pk sk => liftKeyInd2Stage_eval1 tlPrimKeyInd S (shcrKeyInd1KeyDslProg S b)
      (shcrKeyInd1KeyProg_init_unsupported S b.q_total (keyIndLoopBound b))
      (shcrKeyInd1KeyProg_handlePre_unsupported S b.q_total (keyIndLoopBound b))
      (shcrKeyInd1KeyProg_chDone_unsupported S b.q_total (keyIndLoopBound b)) (fun _ =>
          A.1.run) (pk, sk) b.q_total false)
    (fun st ss ct => by
      have h := liftKeyInd2Stage_eval2 tlPrimKeyInd S (shcrKeyInd1KeyDslProg S b)
        (shcrKeyInd1KeyProg_resume_unsupported S b.q_total (keyIndLoopBound b))
        (shcrKeyInd1KeyProg_handlePost_unsupported S b.q_total (keyIndLoopBound b))
        (shcrKeyInd1KeyProg_finish_unsupported S b.q_total (keyIndLoopBound b)) st (ss, ct) b.q_total false
      rw [show embedVal (SignalPqxdh.LegacyCosted.B 1568) = id from rfl, id_map] at h
      exact h))
    (KemShCr_shcrKeyInd1KeyDslAdv P S b A)

theorem keyIndAdvG3_1Key_le_gapDhWithSignδ_atomic
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (δ : ℝ) (hδ : KemDeltaCorrectReal P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    Proofs.SignalPqxdh.Security.keyIndAdvG3_1Key S P A.1 ≤
      2 * (((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
            (S.N_id : ℝ) * (S.N_send_tot : ℝ) +
            (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) *
            GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAtomicAdv S b A)) +
      kemDecapsFailureTermReal S δ := by
  rw [fgKeyInd1KeyGapDhAtomicAdv_eq_dsl]
  exact keyIndAdvG3_1Key_le_gapDhWithSignδ_dsl S P hP δ hδ b A

end Proofs.SignalPqxdh.Security.PqxdhDelta
