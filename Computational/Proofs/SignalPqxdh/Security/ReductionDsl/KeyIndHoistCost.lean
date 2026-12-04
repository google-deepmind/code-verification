/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase -- proof-setup: allow-public-import

/-!
# Syntactic Cost Upper Bounds for the Hoisted `KeyInd` Helpers (E8 lane A1)

Closed-form `costUB` equalities for the helpers of `KeyIndHoist`, in the same form as their
`KeyIndGapDhProofsBase` counterparts. Per loop iteration a hoisted helper costs 139 (one honest
`pow8` plus a 32-byte compare) instead of 206; the wire-side `pow8` values are charged once per leg
via `bundleP8C_costUB`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh
open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyIndGapDh

open SignalPqxdh.Security.ReductionDsl.KeyInd

@[simp] theorem findHonestHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ikP8).costUB = ikP8.costUB + 139 * (min K S.N_dh) + 6 := by
  simp only [findHonestHC, stPrin, peIkAPk, letV_costUB, findMV_costUB,
    bindV_costUB, qPow8_costUB, eqB_costUB, v_costUB, Comp.costUB, Expr.costUB,
    PNat.val_ofNat]
  ring

@[simp] theorem isGameSpkHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkHC S K st pkP8).costUB = pkP8.costUB + 139 * (min K S.N_dh) + 7 := by
  simp only [isGameSpkHC, stSpks, sbSpkPk, letV_costUB, anyMV_costUB,
    bindV_costUB, qPow8_costUB, eqB_costUB, v_costUB, Comp.costUB, Expr.costUB,
    PNat.val_ofNat]
  ring

@[simp] theorem isGameOpkHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkHC S K st pkP8).costUB = pkP8.costUB + 139 * (min K S.N_dh) + 8 := by
  simp only [isGameOpkHC, stOpks, oeOpkPk, letV_costUB, anyMV_costUB,
    bindV_costUB, qPow8_costUB, eqB_costUB, v_costUB, Comp.costUB, Expr.costUB,
    PNat.val_ofNat]
  ring

@[simp] theorem bundleP8C_costUB {Γ : List PT} (bu : Expr pqxdhOps Γ bundleT) :
    (bundleP8C bu).costUB = bu.costUB + 227 := by
  simp only [bundleP8C, buIkB, buSpkB, buOpkB, letV_costUB, bindV_costUB, caseOptV_costUB,
    qPow8_costUB, v_costUB, Comp.costUB, Expr.costUB]

@[simp] theorem initDh1CandHC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (B 32) (B 32))))
    (advPows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (s : Var Δ keyIndSessionEntryTy) :
    (initDh1CandHC S K spkPows advPows s).costUB = 69 * (min K S.N_dh) + 69 * K + 164 := by
  simp only [initDh1CandHC, letV_costUB, gPrim_costUB, qX25519_costUB,
    lookupFromPowsE_costUB, v_costUB, Expr.costUB]
  ring

@[simp] theorem lookupSpkSkHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkHC S K st pows spkP8).costUB =
      pows.costUB + spkP8.costUB + 139 * (min K S.N_dh) + 69 * K + 58 := by
  simp only [lookupSpkSkHC, stSpks, sbSpkPk, sbSpkSk, letV_costUB, bindV_costUB,
    findMV_costUB, eCaseOpt_costUB, eFind_costUB, qPow8_costUB, eqB_costUB, litB_costUB,
    v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]
  ring

@[simp] theorem partnerHC_costUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    (partnerHC (Δ := Δ) s r).costUB = 7125 := by
  simp only [partnerHC, seHdr, reHdr, sePeerIk, reRespIk, sePeerSpk, reSpk,
    sePeerOpk, reOpk, sePeerPqspk, rePqspk, hdIkAPk, hdEkAPk, hdKemCt,
    getDBytes, optBytesEq, eLet2, bindV_costUB, eCaseOpt_costUB, eLet_costUB,
    qPow8_costUB, eqB_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
    List.length_nil, PNat.val_ofNat]

@[simp] theorem resolveSigPkHC_costUB (S : Setup) (K : Nat) {Γ Γ₁ Δ : List PT} [Ext Γ Δ]
    [Ext Γ₁ Δ] (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkHC S K st ikP8 ik).costUB = ik.costUB + 139 * (min K S.N_dh) + 20 := by
  simp only [resolveSigPkHC, peIkSignPk, letV_costUB, bindV_costUB,
    findHonestHC_costUB, eCaseOpt_costUB, v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem honestPeerHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (honestPeerHC S K st ikP8).costUB = ikP8.costUB + 139 * (min K S.N_dh) + 23 := by
  simp only [honestPeerHC, peCorrupted, bindV_costUB, findHonestHC_costUB,
    eCaseOpt_costUB, v_costUB, Comp.costUB, Expr.costUB]

@[simp] theorem checkProvHC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT)
    (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ (.opt (B 32))) :
    (checkProvHC S K st bu ikP8 spkP8 opkP8).costUB =
      opkP8.costUB + 431 * (min K S.N_dh) + 3160 * K + 48 := by
  simp only [checkProvHC, buPqspkB, stSpks, stOpks,
    sbSpkPk, sbPqspkPk, oeOpkPk, natEq,
    bindV_costUB, letV_costUB, caseOptV_costUB, anyMV_costUB, eAny_costUB,
    findHonestHC_costUB, qPow8_costUB, eqB_costUB,
    v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat]
  ring

@[simp] theorem koskBundleOkPowsHC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32))) :
    (koskBundleOkPowsHC S K st pows ikP8 spkP8 opkP8).costUB =
      pows.costUB + 417 * (min K S.N_dh) + 210 * K + 72 := by
  simp only [koskBundleOkPowsHC, orE, isSomeE,
    letV_costUB, bindV_costUB, caseOptV_costUB,
    findHonestHC_costUB, isGameSpkHC_costUB, isGameOpkHC_costUB,
    isAdvPowsE_costUB, v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem koskSenderOkPowsHC_costUB (S : Setup) (K : Nat) {Γ Γ₁ Δ : List PT}
    [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₁ (B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).costUB =
      pows.costUB + 139 * (min K S.N_dh) + 70 * K + 24 := by
  simp only [koskSenderOkPowsHC, orE, isSomeE, letV_costUB, bindV_costUB,
    findHonestHC_costUB, isAdvPowsE_costUB,
    v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem chooseRespRandHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) :
    (chooseRespRandHC S K st r).costUB = 7126 * (min K S.N_dh) + 123 := by
  simp only [chooseRespRandHC, stSess, seDrRand, bindV_costUB, caseOptV_costUB,
    gPrim_costUB, findMV_costUB, partnerHC_costUB, sDrKey96_costUB,
    v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem chooseInitRandHC_costUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    (chooseInitRandHC S K st s).costUB = 7126 * (min K S.N_sess_tot) + 120 := by
  simp only [chooseInitRandHC, stResps, reDrRand, bindV_costUB, caseOptV_costUB,
    gPrim_costUB, findMV_costUB, partnerHC_costUB, sDrKey96_costUB,
    v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem recordRespHC_costUB (S : Setup) (K : Nat) {Δ : List PT}
    (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    (recordRespHC S K p).costUB = p.costUB + 7126 * (min K S.N_dh) + 307 := by
  simp only [recordRespHC, stSess, stResps, seDrRand, stUpd, stMk, reUpd, reMk, letV_costUB,
    bindV_costUB, caseOptV_costUB, findMV_costUB, partnerHC_costUB, sDrKey96_costUB,
    v_costUB, Comp.costUB, Expr.costUB]
  ring

@[simp] theorem finishAcceptGdhHC_costUB (S : Setup) (K : Nat)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) :
    (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR
        ikP8).costUB = opkPkOpt.costUB + opks'.costUB + usedO'.costUB + usedN'.costUB
          + kyb'.costUB + 7265 * min K S.N_dh + 397 := by
  cases hasOpk <;> (
    simp only [finishAcceptGdhHC, stUpd, stMk, reUpd, reMk, smUpd, smMk, qKJO, isSomeE,
      letV_costUB, bindV_costUB, eCaseOpt_costUB, gPrim_costUB,
      findHonestHC_costUB, chooseRespRandHC_costUB,
      smRaw_costUB, smLog_costUB, smPows_costUB,
      qK_costUB, qJ_costUB, qO_costUB, qHdr_costUB,
      rDrKey_costUB, rAccFresh_costUB, v_costUB, Comp.costUB, Expr.costUB,
      ↓reduceIte, Bool.false_eq_true]
    ring)

end SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
