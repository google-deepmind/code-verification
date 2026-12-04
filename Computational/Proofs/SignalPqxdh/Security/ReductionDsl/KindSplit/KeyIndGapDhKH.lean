/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigProg

/-!
# Hoisted Shadow-Indexed `KeyInd` Gap-DH Session Legs (E8 lane A1)

Copies of the `KeyIndGapDhK` session legs and the stage-1 extractor in which every `pow8` on a
wire-supplied bundle key is computed once per leg (`bundleP8C`) and passed to the hoisted helpers of
`KeyIndHoist`. Session entries store `pow8` of the peer keys in their `sePeer*` slots, read by
`partnerHC`/`initDh1CandHC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH

open OracleSpec
open _root_.SignalPqxdh (Setup Bytes F_X25519 QueryBudget)
open _root_.ReductionDsl (
  Sig Ty Var Expr Comp Env Ops Iface
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqKeyIndCodec
  AtomicPureOp PB drKeyT bundleT hdrT sidT bits
)
open _root_.SignalPqxdh.LegacyCosted (
  B pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV caseSumV findMV foldMV eFind eAny eMap eCaseOpt
  sBytes32 sRandom64 sDrKey96 u32OfNat
  fgPosTy fgPatchEntryTy drKeyTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  keyIndStateTy keyIndQueryTy keyIndRespTy sessionIdTy initQTy accQTy
  wrapBase wrapSim wrapBase2 wrapSim2
  feDk feMk gPrim eqB eqU32 optU32Eq optFst optSnd natEq nat2Eq nat3Eq nonZero32
  litB takeKB lenB slice32 isSomeE encEC encKEM
  entryMatchesC mkSecretPosC computePosC computeOptPosInitC
  smBase smFgL smRaw smLog smPows smUpd emptySimE
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stUpd
  peIkAPk peSecIKA0 peSecIKAsign sbMk sbSpkSk sbSpkPk sbPqspkSk
  oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seMk seSid seUpd qK qJ qO qKJO qHdr initSidE sidEq
  rNone rBundle rHdr rInitUnfresh rDrKey
  paMode paU paV paSpkIdx paDhFlag paEphIdx paOpkMode
  pa2Mode pa2U pa2V pa2DhFlag pa2EphTarget pa2OpkMode ephSidMatchesE initSlotIdxE
  qX25519 qX25519Base qIsCanonical qSigSign qSigVerify qKemKeyGen qKemEncaps qKemDecaps ddhQ qPow8
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC resolveSigPkC honestPeerC checkProvC
  chooseInitRandC findHonestC kyberCheckE finishAcceptGdhC
  corruptB testB revealB revealSpkB registerGdhB
  initPrinGdhB initPrinGdh2B genSpkGdhB genSpkGdh2B genOpkGdhB genOpkGdh2B
  logFindC logFind2C spkPowsC initDh1CandC respDh1CandC findMapStepC findMapStep2C
  bundleP8C koskBundleOkPowsHC lookupSpkSkHC resolveSigPkHC honestPeerHC checkProvHC
  chooseInitRandHC findHonestHC finishAcceptGdhHC initDh1CandHC koskSenderOkPowsHC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy fgPatchShadowC
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface aiGapDh aiSigDdh aiOfIface embedTy embedCtx mapExpr mapComp
  exprRename compRename finSidToNatExpr
  keyIndUnsupportedPrimW mapKeyIndPrimTag mapExpr_eval
  tlPrimKeyInd tlGapDhKeyInd tlSigDdhKeyInd
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlTy avlPathItemTy avlSearchResTy avlEmptyE dfltB192E dfltDrKeyE
  avlSearchB192C avlInsertAtPathC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndCoreFuels emptyVarRen atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
  dispatchKeyIndQ ren2 ren3 ren4 runAt2 runAt3 runAt4
)

@[expose] def extractMode0KCH (S : Setup) (f : KeyIndKFuels) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) : Comp pqxdhOps pqGapDhIface Δ (B 32) :=
  let cands := eMap f.kOff (smLog (v sm)) fun sec => slice32 32 (v sec)
  bindV (findMV f.kOff cands fun z => ddhQ (paU (v pa)) (paV (v pa)) (v z)) fun f1 =>
  caseOptV (v f1)
    (bindV (spkPowsC S f.kOn (stSpks (smBase (v sm)))) fun spkPows =>
     letV (smPows (v sm)) fun advPows =>
     bindV (foldMV (min f.kOn S.N_dh) (stSess (smBase (v sm))) .none fun s acc =>
       findMapStepC pa acc (initDh1CandHC S f.kOn spkPows advPows s)) fun f2 =>
     caseOptV (v f2)
       (letV (stSpks (smBase (v sm))) fun spks =>
        bindV (foldMV (min f.kOn S.N_sess_tot) (stResps (smBase (v sm))) .none fun r acc =>
          findMapStepC pa acc (respDh1CandC S f.kOn spks r)) fun f3 =>
        .ret (eCaseOpt (v f3) (litB 32 (List.replicate 32 0)) fun z => v z))
       fun z => .ret (v z))
    fun z => .ret (v z)

@[expose] def gdhFinishKH (S : Setup) (f : KeyIndKFuels) :
    Comp pqxdhOps pqGapDhIface [gdhStateTy, .bool] (B 32) :=
  let st : Var [gdhStateTy, .bool] gdhStateTy := .zero
  letV (.fst (v st)) fun pa =>
  letV (.snd (v st)) fun sm =>
  .ite (natEq (paMode (v pa)) (.nat 0)) (extractMode0KCH S f pa sm)
    (.ite (natEq (paMode (v pa)) (.nat 1))
      (logFindC f.kOff 96 pa sm)
      (.ite (natEq (paMode (v pa)) (.nat 2))
        (logFindC f.kOff 64 pa sm)
        (logFindC f.kOff 128 pa sm)))

@[expose] def initiateGdh2ShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy (.prod simTy fgSessCtrTy)) :=
  let K := f.kOn
  letV (.snd (.snd (v x))) fun bu =>
  let opkOk := if hasOpk then
      eCaseOpt (buOpkB (v bu)) (.bool false) fun p => natEq (lenB (.snd (v p))) (.nat 32)
    else .not (isSomeE (buOpkB (v bu)))
  let guardOk := Expr.and
    (.and (.and (.and (.and opkOk
        (natEq (lenB (buIkB (v bu))) (.nat 32)))
        (natEq (lenB (buSpkB (v bu))) (.nat 32)))
        (natEq (lenB (buPqspkB (v bu))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v bu))) (.nat 64)))
    (natEq (lenB (buPqspkSig (v bu))) (.nat 64))
  .ite (.not guardOk) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
    (letV (initSidE hasOpk (v x)) fun sid =>
     .ite (eAny K (stSess (v bSt)) fun s => sidEq (seSid (v s)) (v sid))
       (.ret (.pair rNone (.pair (v sm) (v fgSh))))
       (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x)))
         (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         fun ue =>
           bindV (gPrim (bundleP8C (v bu))) fun bp8 =>
           letV (.fst (v bp8)) fun ikP8 =>
           letV (.fst (.snd (v bp8))) fun spkP8 =>
           letV (.snd (.snd (v bp8))) fun opkP8 =>
           bindV (gPrim (koskBundleOkPowsHC S K bSt (smPows (v sm)) ikP8 spkP8 opkP8)) fun ok =>
           .ite (.not (v ok)) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
             (letV (.and (.not (pa2DhFlag (v pa)))
               (ephSidMatchesE sid (pa2EphTarget (v pa)))) fun isTE =>
              bindV (gPrim sBytes32) fun ekSkRaw =>
              bindV (gPrim sBytes32) fun coins =>
              bindV (gPrim (resolveSigPkHC S K bSt ikP8 (buIkB (v bu)))) fun sigPk =>
              bindV (gPrim (qSigVerify 33 (.pair (v sigPk)
                (.pair (encEC (takeKB 32 32 (buSpkB (v bu)))) (buSpkSig (v bu)))))) fun v1 =>
              bindV (gPrim (qSigVerify 1569 (.pair (v sigPk)
                (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v bu)))) (buPqspkSig (v bu)))))) fun v2 =>
              .ite (.not (.and (v v1) (v v2))) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                (bindV (gPrim (qKemEncaps (.pair (buPqspkB (v bu)) (v coins)))) fun krOpt =>
                 caseOptV (v krOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun kr =>
                   bindV (gPrim (qX25519Base (v ekSkRaw))) fun ekPkRaw =>
                   letV (.ite (v isTE) (litB 32 []) (v ekSkRaw)) fun ekSk =>
                   letV (.ite (v isTE) (pa2U (v pa)) (v ekPkRaw)) fun ekPk =>
                   bindV (gPrim (lookupSpkSkHC S K bSt (smPows (v sm)) (v spkP8)))
                     fun spkSk =>
                   bindV (computePosC (peSecIKA0 (.snd (v ue))) (v spkSk)
                     (peIkAPk (.snd (v ue))) (buSpkB (v bu))) fun p1 =>
                   bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buIkB (v bu))) fun p2 =>
                   bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buSpkB (v bu))) fun p3 =>
                   bindV (computeOptPosInitC (v ekSk) (v ekPk) (buOpkB (v bu))) fun p4 =>
                   letV (.fst (v kr)) fun ss =>
                   bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
                     (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchR =>
                   letV (.fst (v patchR)) fun dkReal =>
                   letV (.fst (.snd (v patchR))) fun fgL' =>
                   letV (.snd (.snd (v patchR))) fun fgSh' =>
                   letV (hdMk (peIkAPk (.snd (v ue))) (v ekPk) (buSpkId (v bu))
                     (optFst (buOpkB (v bu))) (buPqspkId (v bu)) (.snd (v kr))) fun hdr =>
                   bindV (gPrim (honestPeerHC S K bSt (v ikP8))) fun hp =>
                   bindV (gPrim (checkProvHC S K bSt bu ikP8 spkP8 (v opkP8))) fun prov =>
                   letV (seMk (v sid) (v hp) (v ikP8) (v spkP8) (v opkP8) (buPqspkB (v bu)) (.fst (v prov))
                     (.fst (.snd (v prov))) (.snd (.snd (v prov))) (v ekSk)
                     (isSomeE (v hp)) (v dkReal) (v dkReal) (v hdr)
                     (.bool false) (.bool false)) fun sInit =>
                   bindV (chooseInitRandHC S K bSt sInit) fun dkRand =>
                   let sFinal := seUpd (v sInit) (drRand := v dkRand)
                   let bSt' := stUpd (v bSt) (sess := .cons sFinal (stSess (v bSt)))
                   letV (smUpd (v sm) (base := bSt') (fgL := v fgL')) fun smV =>
                   bindV (gPrim (findHonestHC S K bSt (v ikP8))) fun fh =>
                   .ret (eCaseOpt (v fh)
                     (.pair (rInitUnfresh (v dkReal) (v hdr)) (.pair (v smV) (v fgSh')))
                     fun _ => .pair (rHdr (v hdr)) (.pair (v smV) (v fgSh')))))))

@[expose] def initiateGdhActiveShadowInnerBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    Comp pqxdhOps pqGapDhIface Δ
      (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)) :=
  let K := f.kOn
  letV (.snd (.snd (v x))) fun bu =>
  let opkOk := if hasOpk then
      eCaseOpt (buOpkB (v bu)) (.bool false) fun p => natEq (lenB (.snd (v p))) (.nat 32)
    else .not (isSomeE (buOpkB (v bu)))
  let guardOk := Expr.and
    (.and (.and (.and (.and opkOk
        (natEq (lenB (buIkB (v bu))) (.nat 32)))
        (natEq (lenB (buSpkB (v bu))) (.nat 32)))
        (natEq (lenB (buPqspkB (v bu))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v bu))) (.nat 64)))
    (natEq (lenB (buPqspkSig (v bu))) (.nat 64))
  .ite (.not guardOk) (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
    (letV (initSidE hasOpk (v x)) fun sid =>
     .ite (eAny K (stSess (v bSt)) fun s => sidEq (seSid (v s)) (v sid))
       (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
       (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x)))
         (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
         fun ue =>
           bindV (gPrim (bundleP8C (v bu))) fun bp8 =>
           letV (.fst (v bp8)) fun ikP8 =>
           letV (.fst (.snd (v bp8))) fun spkP8 =>
           letV (.snd (.snd (v bp8))) fun opkP8 =>
           bindV (gPrim (koskBundleOkPowsHC S K bSt (smPows (v sm)) ikP8 spkP8 opkP8)) fun ok =>
           .ite (.not (v ok)) (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
             (let ephMatchE : Expr pqxdhOps _ .bool :=
                if hasOpk then
                  .and (.not (paDhFlag (v pa)))
                    (natEq (.ite (paOpkMode (v pa)) (v sendOpkCnt) (.len (stSess (v bSt))))
                      (paEphIdx (v pa)))
                else
                  .and (.not (paDhFlag (v pa)))
                    (.and (.not (paOpkMode (v pa)))
                      (natEq (.len (stSess (v bSt))) (paEphIdx (v pa))))
              letV ephMatchE fun isTE =>
              bindV (gPrim sBytes32) fun ekSkRaw =>
              bindV (gPrim sBytes32) fun coins =>
              bindV (gPrim (resolveSigPkHC S K bSt ikP8 (buIkB (v bu)))) fun sigPk =>
              bindV (gPrim (qSigVerify 33 (.pair (v sigPk)
                (.pair (encEC (takeKB 32 32 (buSpkB (v bu)))) (buSpkSig (v bu)))))) fun v1 =>
              bindV (gPrim (qSigVerify 1569 (.pair (v sigPk)
                (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v bu)))) (buPqspkSig (v bu)))))) fun v2 =>
              .ite (.not (.and (v v1) (v v2)))
                (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
                (bindV (gPrim (qKemEncaps (.pair (buPqspkB (v bu)) (v coins)))) fun krOpt =>
                 caseOptV (v krOpt)
                   (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt)))) fun kr =>
                   bindV (gPrim (qX25519Base (v ekSkRaw))) fun ekPkRaw =>
                   letV (.ite (v isTE) (litB 32 []) (v ekSkRaw)) fun ekSk =>
                   letV (.ite (v isTE) (paU (v pa)) (v ekPkRaw)) fun ekPk =>
                   bindV (gPrim (lookupSpkSkHC S K bSt (smPows (v sm)) (v spkP8)))
                     fun spkSk =>
                   bindV (computePosC (peSecIKA0 (.snd (v ue))) (v spkSk)
                     (peIkAPk (.snd (v ue))) (buSpkB (v bu))) fun p1 =>
                   bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buIkB (v bu))) fun p2 =>
                   bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buSpkB (v bu))) fun p3 =>
                   bindV (computeOptPosInitC (v ekSk) (v ekPk) (buOpkB (v bu))) fun p4 =>
                   letV (.fst (v kr)) fun ss =>
                   bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
                     (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchR =>
                   letV (.fst (v patchR)) fun dkReal =>
                   letV (.fst (.snd (v patchR))) fun fgL' =>
                   letV (.snd (.snd (v patchR))) fun fgSh' =>
                   letV (hdMk (peIkAPk (.snd (v ue))) (v ekPk) (buSpkId (v bu))
                     (optFst (buOpkB (v bu))) (buPqspkId (v bu)) (.snd (v kr))) fun hdr =>
                   bindV (gPrim (honestPeerHC S K bSt (v ikP8))) fun hp =>
                   bindV (gPrim (checkProvHC S K bSt bu ikP8 spkP8 (v opkP8))) fun prov =>
                   letV (seMk (v sid) (v hp) (v ikP8) (v spkP8) (v opkP8) (buPqspkB (v bu)) (.fst (v prov))
                     (.fst (.snd (v prov))) (.snd (.snd (v prov))) (v ekSk)
                     (isSomeE (v hp)) (v dkReal) (v dkReal) (v hdr)
                     (.bool false) (.bool false)) fun sInit =>
                   bindV (chooseInitRandHC S K bSt sInit) fun dkRand =>
                   let sFinal := seUpd (v sInit) (drRand := v dkRand)
                   let bSt' := stUpd (v bSt) (sess := .cons sFinal (stSess (v bSt)))
                   letV (smUpd (v sm) (base := bSt') (fgL := v fgL')) fun smV =>
                   letV (if hasOpk then .add (v sendOpkCnt) (.nat 1) else v sendOpkCnt) fun cntV =>
                   bindV (gPrim (findHonestHC S K bSt (v ikP8))) fun fh =>
                   .ret (eCaseOpt (v fh)
                     (.pair (rInitUnfresh (v dkReal) (v hdr))
                       (.pair (.pair (v smV) (v fgSh')) (v cntV)))
                     fun _ => .pair (rHdr (v hdr))
                       (.pair (.pair (v smV) (v fgSh')) (v cntV)))))))

@[expose] def acceptOpkGdhCoreShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy (.prod simTy fgSessCtrTy)) :=
  let K := f.kOn
  let hdr := qHdr (v x)
  let guardOk := Expr.and
    (.and (.and (.and (eqU32 (hdSpkId hdr) (u32OfNat (qJ (v x))))
                      (eqU32 (hdPqspkId hdr) (u32OfNat (qJ (v x)))))
                (optU32Eq (hdOpkId hdr) (.some (u32OfNat (qO (v x))))))
          (natEq (lenB (hdIkAPk hdr)) (.nat 32)))
    (natEq (lenB (hdEkAPk hdr)) (.nat 32))
  .ite (.not guardOk) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
    (.ite (eAny K (stUsedO (v bSt)) fun u => nat3Eq (v u) (qKJO (v x)))
      (.ret (.pair rNone (.pair (v sm) (v fgSh))))
      (bindV (gPrim (qPow8 (hdIkAPk (qHdr (v x))))) fun ikP8 =>
       bindV (gPrim (koskSenderOkPowsHC S K bSt (smPows (v sm)) ikP8)) fun sOk =>
       .ite (.not (v sOk)) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (qK (v x)))
           (.ret (.pair rNone (.pair (v sm) (v fgSh))))
           fun ke =>
             caseOptV (eFind K (stSpks (v bSt)) fun p =>
               nat2Eq (.fst (v p)) (.pair (qK (v x)) (qJ (v x))))
               (.ret (.pair rNone (.pair (v sm) (v fgSh))))
               fun be =>
                 caseOptV (eFind K (stOpks (v bSt)) fun p => nat3Eq (.fst (v p)) (qKJO (v x)))
                   (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                   fun oe =>
                     .ite (oeConsumed (.snd (v oe))) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                       (letV (kyberCheckE K (stKyb (v bSt)) (.pair (qK (v x))
                         (.pair (hdPqspkId (qHdr (v x)))
                           (.pair (hdSpkId (qHdr (v x))) (hdEkAPk (qHdr (v x))))))) fun kybR =>
                        bindV (gPrim (qIsCanonical (hdEkAPk (qHdr (v x))))) fun canon =>
                        bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
                          (hdIkAPk (qHdr (v x)))))) fun dh1Z =>
                        bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
                          (hdEkAPk (qHdr (v x)))))) fun dh2Z =>
                        .ite (v opkModeB)
                          (bindV (gPrim (qKemDecaps (.pair (sbPqspkSk (.snd (v be)))
                            (hdKemCt (qHdr (v x)))))) fun ssOpt =>
                           .ite (.not (.and (.and (.and (.fst (v kybR)) (v canon))
                             (nonZero32 (v dh1Z))) (nonZero32 (v dh2Z))))
                             (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                             (caseOptV (v ssOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun ss =>
                               bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                                 (hdIkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p1 =>
                               bindV (computePosC (litB 32 []) (peSecIKA0 (.snd (v ke)))
                                 (hdEkAPk (qHdr (v x))) (peIkAPk (.snd (v ke)))) fun p2 =>
                               bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                                 (hdEkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p3 =>
                               bindV (computePosC (litB 32 []) (oeOpkSk (.snd (v oe)))
                                 (hdEkAPk (qHdr (v x))) (oeOpkPk (.snd (v oe)))) fun p4Raw =>
                               letV (.some (v p4Raw)) fun p4 =>
                               bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
                                 (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchFull =>
                               letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull))))
                                 fun patchR =>
                               let opks' := eMap K (stOpks (v bSt)) fun p =>
                                 .ite (nat3Eq (.fst (v p)) (qKJO (v x)))
                                   (.pair (.fst (v p))
                                     (oeUpd (.snd (v p)) (consumed := .bool true)))
                                   (v p)
                               bindV (finishAcceptGdhHC S K sm bSt true x ke be
                                 (.some (oeOpkPk (.snd (v oe)))) opks'
                                 (.cons (qKJO (v x)) (stUsedO (v bSt)))
                                 (stUsedN (v bSt)) (.snd (v kybR)) patchR ikP8) fun accRes =>
                               .ret (.pair (.fst (v accRes))
                                 (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))))
                          (bindV (gPrim (qX25519 (.pair (oeOpkSk (.snd (v oe)))
                            (hdEkAPk (qHdr (v x)))))) fun dh4 =>
                           bindV (gPrim (qKemDecaps (.pair (sbPqspkSk (.snd (v be)))
                             (hdKemCt (qHdr (v x)))))) fun ssOpt =>
                           .ite (.not (.and (.and (.and (.and (.fst (v kybR)) (v canon))
                             (nonZero32 (v dh1Z))) (nonZero32 (v dh2Z))) (nonZero32 (v dh4))))
                             (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                             (caseOptV (v ssOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun ss =>
                               bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                                 (hdIkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p1 =>
                               bindV (computePosC (litB 32 []) (peSecIKA0 (.snd (v ke)))
                                 (hdEkAPk (qHdr (v x))) (peIkAPk (.snd (v ke)))) fun p2 =>
                               bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                                 (hdEkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p3 =>
                               bindV (mkSecretPosC (v dh4)) fun p4Raw =>
                               letV (.some (v p4Raw)) fun p4 =>
                               bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
                                 (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchFull =>
                               letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull))))
                                 fun patchR =>
                               let opks' := eMap K (stOpks (v bSt)) fun p =>
                                 .ite (nat3Eq (.fst (v p)) (qKJO (v x)))
                                   (.pair (.fst (v p))
                                     (oeUpd (.snd (v p)) (consumed := .bool true)))
                                   (v p)
                               bindV (finishAcceptGdhHC S K sm bSt true x ke be
                                 (.some (oeOpkPk (.snd (v oe)))) opks'
                                 (.cons (qKJO (v x)) (stUsedO (v bSt)))
                                 (stUsedN (v bSt)) (.snd (v kybR)) patchR ikP8) fun accRes =>
                               .ret (.pair (.fst (v accRes))
                                 (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))))))))

@[expose] def acceptOpkGdh2ShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy (.prod simTy fgSessCtrTy)) :=
  letV (pa2OpkMode (v pa)) fun opkM =>
  acceptOpkGdhCoreShadowBH S f opkM sm bSt fgSh x

@[expose] def acceptNoOpkGdhShadowBH (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy (.prod simTy fgSessCtrTy)) :=
  let K := f.kOn
  let hdr := qHdr (v x)
  let guardOk := Expr.and
    (.and (.and (.and (eqU32 (hdSpkId hdr) (u32OfNat (qJ (v x))))
                      (eqU32 (hdPqspkId hdr) (u32OfNat (qJ (v x)))))
                (optU32Eq (hdOpkId hdr) .none))
          (natEq (lenB (hdIkAPk hdr)) (.nat 32)))
    (natEq (lenB (hdEkAPk hdr)) (.nat 32))
  .ite (.not guardOk) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
    (.ite (eAny K (stUsedN (v bSt)) fun u => nat3Eq (v u) (qKJO (v x)))
      (.ret (.pair rNone (.pair (v sm) (v fgSh))))
      (bindV (gPrim (qPow8 (hdIkAPk (qHdr (v x))))) fun ikP8 =>
       bindV (gPrim (koskSenderOkPowsHC S K bSt (smPows (v sm)) ikP8)) fun sOk =>
       .ite (.not (v sOk)) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (qK (v x)))
           (.ret (.pair rNone (.pair (v sm) (v fgSh))))
           fun ke =>
             caseOptV (eFind K (stSpks (v bSt)) fun p =>
               nat2Eq (.fst (v p)) (.pair (qK (v x)) (qJ (v x))))
               (.ret (.pair rNone (.pair (v sm) (v fgSh))))
               fun be =>
                 letV (kyberCheckE K (stKyb (v bSt)) (.pair (qK (v x))
                   (.pair (hdPqspkId (qHdr (v x)))
                     (.pair (hdSpkId (qHdr (v x))) (hdEkAPk (qHdr (v x))))))) fun kybR =>
                 bindV (gPrim (qIsCanonical (hdEkAPk (qHdr (v x))))) fun canon =>
                 bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
                   (hdIkAPk (qHdr (v x)))))) fun dh1Z =>
                 bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
                   (hdEkAPk (qHdr (v x)))))) fun dh2Z =>
                 bindV (gPrim (qKemDecaps (.pair (sbPqspkSk (.snd (v be)))
                   (hdKemCt (qHdr (v x)))))) fun ssOpt =>
                 .ite (.not (.and (.and (.and (.fst (v kybR)) (v canon))
                   (nonZero32 (v dh1Z))) (nonZero32 (v dh2Z))))
                   (.ret (.pair rNone (.pair (v sm) (v fgSh))))
                   (caseOptV (v ssOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun ss =>
                     bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                       (hdIkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p1 =>
                     bindV (computePosC (litB 32 []) (peSecIKA0 (.snd (v ke)))
                       (hdEkAPk (qHdr (v x))) (peIkAPk (.snd (v ke)))) fun p2 =>
                     bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
                       (hdEkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p3 =>
                     letV (.none (t := fgPosTy)) fun p4 =>
                     bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
                       (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchFull =>
                     letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
                     bindV (finishAcceptGdhHC S K sm bSt false x ke be
                       .none (stOpks (v bSt)) (stUsedO (v bSt))
                       (.cons (qKJO (v x)) (stUsedN (v bSt))) (.snd (v kybR)) patchR ikP8) fun accRes =>
                     .ret (.pair (.fst (v accRes))
                       (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))))))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
