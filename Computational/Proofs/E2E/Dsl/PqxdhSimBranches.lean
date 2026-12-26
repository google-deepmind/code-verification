/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.GameHop.ReductionDsl.CostUB

/-!
# Per-Branch `ReductionDsl` Simulators for One-Key Real PQXDH

Defines the 14 per-constructor `ReductionDsl` handler arms over `E2EPqxdhHooks` for
`SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P`, and proves `Comp.eval` equivalence and
zero-target-query bounds for each arm.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.PqxdhSimBranches

open _root_.Computational.Proofs.E2E.Dsl.ClampsLossless
  (e2eCryptoOps_eval_hkdfDerive96_lossless e2eCryptoOps_eval_kemEncaps_lossless
   e2eCryptoOps_eval_sigSign_lossless e2eCryptoOps_eval_x25519Base_lossless
   e2eCryptoOps_eval_x25519_lossless)
open _root_.Computational.Proofs.E2E.Dsl.PqxdhSimTypes
  (E2EPqxdhHooks Ext HooksNoTargetQueries KeyIndSetupBounded acceptKeysC acceptKeys_some_matched
   bePqPk bePqSig bePqSk beSetRevE beSpkPk beSpkSig beSpkSk bindV bndIkB bndOpkB bndPqB bndPqId
   bndPqSig bndSpkB bndSpkId bndSpkSig buildSecretsE caseOptV checkProvC checkProvCFuel checkSeenE
   checkSeenEFuel e2eInitiatorEntryToVal e2eInitiatorEntryTy e2eKeyIndStateToVal e2eKeyIndStateTy
   e2eOpkEntryToVal e2eOpkEntryTy e2ePrincipalEntryToVal e2ePrincipalEntryTy e2eRespEntryToVal e2eRespEntryTy
   e2eSpkBundleEntryToVal e2eSpkBundleEntryTy eAny eCaseOpt eFind eLet eMap encECWideE encKEME
   env_get_succ env_get_zero eval_acceptKeysC eval_checkProvCFuel
   eval_checkSeenEFuel eval_findHonestCFuel eval_honestPeerCFuel
   eval_isNoneE eval_isSomeE eval_isTestableEFuel eval_koskBundleOkC eval_koskBundleOkCFuel
   eval_koskSenderOkC eval_koskSenderOkCFuel eval_nat2EqE eval_nat3EqE eval_optMapE
   eval_optPu32EqE eval_partnerRandKeyCFuel eval_recordRespCFuel eval_resolveSigPkCFuel
   eval_sBytes32C eval_sDrKey96C eval_sKemKeyGenC eval_sRandom64C eval_sidEqE eval_v_cons
   eval_v_refl ext_refl_wk ext_step_wk finValE findHonestC findHonestCFuel hdrEkA hdrIkA hdrOpkId
   hdrPqId hdrSpkId honestPeerC honestPeerCFuel ieEkSk ieFresh ieHdr ieHonPeer ieOpkHon iePeerIk
   iePeerOpk iePeerPq iePeerSpk iePqHon ieRand ieReal ieRev ieSetRandE ieSetRevE ieSetTestedE ieSid
   ieSpkHon ieTested isNoneE isSomeE isTestableE isTestableEFuel koskBundleOkC koskBundleOkCFuel
   koskSenderOkC koskSenderOkCFuel letV liftP_bind liftP_map liftP_pure maxFuel_mins
   mkStepAPqxdhHooks nat2EqE
   nat3EqE oeCons oePk oeSetConsE oeSk optMapE optPu32EqE partnerRandKeyC partnerRandKeyCFuel peIkPk
   peSec0 peSecSign peSetCorrE peSignPk queriesUB_acceptKeysC queriesUB_checkProvC
   queriesUB_checkProvCFuel queriesUB_findHonestC queriesUB_findHonestCFuel queriesUB_honestPeerC
   queriesUB_honestPeerCFuel queriesUB_koskBundleOkC queriesUB_koskBundleOkCFuel
   queriesUB_koskSenderOkC queriesUB_koskSenderOkCFuel queriesUB_partnerRandKeyC
   queriesUB_partnerRandKeyCFuel queriesUB_recordRespC queriesUB_recordRespCFuel
   queriesUB_resolveSigPkC queriesUB_resolveSigPkCFuel queriesUB_sBytes32C queriesUB_sDrKey96C
   queriesUB_sKemKeyGenC queriesUB_sRandom64C rAcceptFreshE rBundleE rCorrE rDrKeyE rHdrE
   rInitPrinE rInitUnfreshE rNoneE rPkE rSpkSkE reHdr reIk reOpk rePq reRand reReal reRev reSendHon
   reSetRevE reSetTestedE reSid reSpk reTested recordRespC recordRespCFuel resolveSigPkC
   resolveSigPkCFuel rsE sBytes32C sDrKey96C sKemKeyGenC sRandom64C setAcceptNoOpkE setAcceptOpkE
   setAdvE setOpkE setPrinE setRespE setSessE setSpkE sidEqE stAdv stListBounded stOpk stPrin
   stResp stRo stSecb stSeen stSess stSpk stUsedNoOpk stUsedOpk st_run_bind st_run_get_bind
   st_run_ite st_run_lift_bind st_run_pure st_run_set_bind stepAIface take_map_le v)
open _root_.Computational.Proofs.E2E.Dsl.TablesHonest
  (bundleOfV_bundleV bundleV_bundleOfV e2eCryptoOp e2ePureOp eval_e2eCryptoOp eval_e2ePureOp
   hdrOfV_hdrV hdrV_hdrOfV sidOfV_sidV sidV_sidOfV)
open _root_.Computational.Proofs.GameHop.ReductionDsl.CostUB (compQueriesUB)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.E2E.Costed
  (E2ECryptoOp E2EPureOp FinT PB PU32 bundleOfV bundleT bundleV drKeyT drKeyV e2eCryptoOps e2eOps
   e2ePureOps e2eSig hdrOfV hdrT hdrV keyIndRT keyIndRenc sidOfV sidT sidV)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Ty Var)
open _root_.SignalPqxdh
  (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry KeyIndResponse KeyIndState
   Primitives PrincipalEntry SessionId Setup SpkBundleEntry WellFormedPrimitivesδ buildSecrets
   checkAndMarkKyberBaseKeySeen checkBundleProvenance encodeEC encodeKEM evalHkdfOrRo
   findHonestPrincipal isHonestUncorruptedPeer isKeyIndSessionTestable keyIndPartnerRandKey?
   koskBundleOk koskSenderOk pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp
   registerAdvKey resolveSigPk runKeyIndInitiate sampleCoins32 sampleDRKey96 sampleScalar32)
open _root_.SignalPqxdh.Model (acceptKeys)

/-! ## Branch programs -/

section BranchDefs

variable {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
  {I : Iface (e2eSig ℓ) T}

/-- Non-reducible wrapper around `Expr.eqN` preventing `simp` from unfolding `@decide`. -/
@[expose] def natEqE {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (a b : Expr O Γ .nat) : Expr O Γ .bool :=
  .eqN a b

@[expose] def initPrin1KeyBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (finValE H u) fun uNat =>
    .ite (eAny (min nFuel S.N_id) (stPrin (v st)) fun p => natEqE (.fst (v p)) (v uNat))
      (.ret (rsE rNoneE (v st)))
      (bindV (sBytes32C H) fun sec =>
        bindV (H.callPrim .x25519Base (v sec)) fun pk =>
          let entry := .pair (v sec) (.pair (v pk) (.pair (v sec) (.pair (v pk) (.bool false))))
          .ret (rsE (rInitPrinE (v pk) (v pk))
            (setPrinE (v st) (.cons (.pair (v uNat) entry) (stPrin (v st))))))

@[expose] def initPrin1KeyB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (finValE H u) fun uNat =>
    .ite (eAny S.N_id (stPrin (v st)) fun p => natEqE (.fst (v p)) (v uNat))
      (.ret (rsE rNoneE (v st)))
      (bindV (sBytes32C H) fun sec =>
        bindV (H.callPrim .x25519Base (v sec)) fun pk =>
          let entry := .pair (v sec) (.pair (v pk) (.pair (v sec) (.pair (v pk) (.bool false))))
          .ret (rsE (rInitPrinE (v pk) (v pk))
            (setPrinE (v st) (.cons (.pair (v uNat) entry) (stPrin (v st))))))

@[expose] def corruptBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (finValE H u) fun uNat =>
    caseOptV (eFind (min nFuel S.N_id) (stPrin (v st)) fun p => natEqE (.fst (v p)) (v uNat))
      (.ret (rsE rNoneE (v st)))
      (fun found =>
        let ps' := eMap (min nFuel S.N_id) (stPrin (v st)) fun p =>
          .ite (natEqE (.fst (v p)) (v uNat))
            (.pair (.fst (v p)) (peSetCorrE (.snd (v p))))
            (v p)
        .ret (rsE (rCorrE (peSec0 (.snd (v found))) (peSecSign (.snd (v found))))
          (setPrinE (v st) ps')))

@[expose] def corruptB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (finValE H u) fun uNat =>
    caseOptV (eFind S.N_id (stPrin (v st)) fun p => natEqE (.fst (v p)) (v uNat))
      (.ret (rsE rNoneE (v st)))
      (fun found =>
        let ps' := eMap S.N_id (stPrin (v st)) fun p =>
          .ite (natEqE (.fst (v p)) (v uNat))
            (.pair (.fst (v p)) (peSetCorrE (.snd (v p))))
            (v p)
        .ret (rsE (rCorrE (peSec0 (.snd (v found))) (peSecSign (.snd (v found))))
          (setPrinE (v st) ps')))

@[expose] def genSpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (finValE H j)) fun uj =>
    .ite (eAny (min nFuel S.N_spk_tot) (stSpk (v st)) fun b => nat2EqE (.fst (v b)) (v uj))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind (min nFuel S.N_id) (stPrin (v st)) fun p => natEqE (.fst (v p)) (.fst (v uj)))
        (.ret (rsE rNoneE (v st)))
        (fun uFound =>
          bindV (sBytes32C H) fun spkSk =>
          bindV (H.callPrim .x25519Base (v spkSk)) fun spkPk =>
          bindV (sRandom64C H) fun rSpk =>
          bindV (H.callPrim .sigSign
            (.pair (peSecSign (.snd (v uFound)))
                   (.pair (encECWideE H (v spkPk)) (v rSpk)))) fun spkSig =>
          bindV (sKemKeyGenC H) fun pqKp =>
          bindV (sRandom64C H) fun rPq =>
          bindV (H.callPrim .sigSign
            (.pair (peSecSign (.snd (v uFound)))
                   (.pair (encKEME H (.fst (v pqKp))) (v rPq)))) fun pqSig =>
            let bEntry := .pair (v spkSk) (.pair (v spkPk) (.pair (v spkSig)
              (.pair (.snd (v pqKp)) (.pair (.fst (v pqKp)) (.pair (v pqSig) (.bool false))))))
            let jId := H.pureOp .pu32OfNat (.snd (v uj))
            let bOut := .pair (peIkPk (.snd (v uFound))) (.pair jId (.pair (v spkPk)
              (.pair (v spkSig) (.pair .none (.pair jId (.pair (.fst (v pqKp)) (v pqSig)))))))
            .ret (rsE (rBundleE bOut)
              (setSpkE (v st) (.cons (.pair (v uj) bEntry) (stSpk (v st)))))))

@[expose] def genSpkB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (finValE H j)) fun uj =>
    .ite (eAny S.N_spk_tot (stSpk (v st)) fun b => nat2EqE (.fst (v b)) (v uj))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind S.N_id (stPrin (v st)) fun p => natEqE (.fst (v p)) (.fst (v uj)))
        (.ret (rsE rNoneE (v st)))
        (fun uFound =>
          bindV (sBytes32C H) fun spkSk =>
          bindV (H.callPrim .x25519Base (v spkSk)) fun spkPk =>
          bindV (sRandom64C H) fun rSpk =>
          bindV (H.callPrim .sigSign
            (.pair (peSecSign (.snd (v uFound)))
                   (.pair (encECWideE H (v spkPk)) (v rSpk)))) fun spkSig =>
          bindV (sKemKeyGenC H) fun pqKp =>
          bindV (sRandom64C H) fun rPq =>
          bindV (H.callPrim .sigSign
            (.pair (peSecSign (.snd (v uFound)))
                   (.pair (encKEME H (.fst (v pqKp))) (v rPq)))) fun pqSig =>
            let bEntry := .pair (v spkSk) (.pair (v spkPk) (.pair (v spkSig)
              (.pair (.snd (v pqKp)) (.pair (.fst (v pqKp)) (.pair (v pqSig) (.bool false))))))
            let jId := H.pureOp .pu32OfNat (.snd (v uj))
            let bOut := .pair (peIkPk (.snd (v uFound))) (.pair jId (.pair (v spkPk)
              (.pair (v spkSig) (.pair .none (.pair jId (.pair (.fst (v pqKp)) (v pqSig)))))))
            .ret (rsE (rBundleE bOut)
              (setSpkE (v st) (.cons (.pair (v uj) bEntry) (stSpk (v st)))))))

@[expose] def genOpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (.pair (finValE H j) (finValE H o))) fun ujo =>
    .ite (eAny (min nFuel S.N_opk_tot) (stOpk (v st)) fun x => nat3EqE (.fst (v x)) (v ujo))
      (.ret (rsE rNoneE (v st)))
      (bindV (sBytes32C H) fun opkSk =>
        bindV (H.callPrim .x25519Base (v opkSk)) fun opkPk =>
          let oEntry := .pair (v opkSk) (.pair (v opkPk) (.bool false))
          .ret (rsE (rPkE (v opkPk))
            (setOpkE (v st) (.cons (.pair (v ujo) oEntry) (stOpk (v st))))))

@[expose] def genOpkB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (.pair (finValE H j) (finValE H o))) fun ujo =>
    .ite (eAny S.N_opk_tot (stOpk (v st)) fun x => nat3EqE (.fst (v x)) (v ujo))
      (.ret (rsE rNoneE (v st)))
      (bindV (sBytes32C H) fun opkSk =>
        bindV (H.callPrim .x25519Base (v opkSk)) fun opkPk =>
          let oEntry := .pair (v opkSk) (.pair (v opkPk) (.bool false))
          .ret (rsE (rPkE (v opkPk))
            (setOpkE (v st) (.cons (.pair (v ujo) oEntry) (stOpk (v st))))))

@[expose] def initiateCFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (sid : Expr O Γ (sidT S)) (u : Expr O Γ (FinT S.N_id)) (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair sid (.pair (finValE H u) bundle)) fun sub =>
    .ite (eAny (min nFuel S.N_send_tot) (stSess (v st)) fun e =>
          sidEqE H (ieSid (v e)) (.fst (v sub)))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind (min nFuel S.N_id) (stPrin (v st)) fun p =>
            natEqE (.fst (v p)) (.fst (.snd (v sub))))
        (.ret (rsE rNoneE (v st)))
        (fun uFound =>
          bindV (koskBundleOkCFuel H nFuel (v st) (.snd (.snd (v sub)))) fun koskOk =>
            .ite (.not (v koskOk))
              (.ret (rsE rNoneE (v st)))
              (bindV (sBytes32C H) fun ekASk =>
              bindV (sBytes32C H) fun kemCoins =>
              bindV (resolveSigPkCFuel (S := S) H nFuel (stPrin (v st))
                (bndIkB (.snd (.snd (v sub))))) fun sigPkB =>
              bindV (H.callPrim .sigVerify
                (.pair (v sigPkB)
                  (.pair (encECWideE H (bndSpkB (.snd (.snd (v sub)))))
                         (bndSpkSig (.snd (.snd (v sub))))))) fun ok1 =>
              bindV (H.callPrim .sigVerify
                (.pair (v sigPkB)
                  (.pair (encKEME H (bndPqB (.snd (.snd (v sub)))))
                         (bndPqSig (.snd (.snd (v sub))))))) fun ok2 =>
                .ite (.not (.and (v ok1) (v ok2)))
                  (.ret (rsE rNoneE (v st)))
                  (bindV (H.callPrim .kemEncaps
                    (.pair (bndPqB (.snd (.snd (v sub)))) (v kemCoins))) fun enc? =>
                    caseOptV (v enc?)
                      (.ret (rsE rNoneE (v st)))
                      (fun sc =>
                        bindV (H.callPrim .x25519Base (v ekASk)) fun ekAPk =>
                        bindV (H.callPrim .x25519
                          (.pair (peSec0 (.snd (v uFound)))
                                 (bndSpkB (.snd (.snd (v sub)))))) fun dh1 =>
                        bindV (H.callPrim .x25519
                          (.pair (v ekASk) (bndIkB (.snd (.snd (v sub)))))) fun dh2 =>
                        bindV (H.callPrim .x25519
                          (.pair (v ekASk) (bndSpkB (.snd (.snd (v sub)))))) fun dh3 =>
                        bindV
                          (caseOptV (bndOpkB (.snd (.snd (v sub))))
                            (.ret .none)
                            (fun opk =>
                              bindV (H.callPrim .x25519 (.pair (v ekASk) (.snd (v opk)))) fun d =>
                                .ret (.some (v d))))
                          fun dh4? =>
                        bindV (H.callPrim .hkdfDerive96
                          (buildSecretsE H (v dh1) (v dh2) (v dh3) (v dh4?) (.fst (v sc))))
                          fun drKeyReal =>
                        bindV (honestPeerCFuel (S := S) H nFuel (stPrin (v st))
                          (bndIkB (.snd (.snd (v sub))))) fun honPeer =>
                        bindV (checkProvCFuel H nFuel (v st) (.snd (.snd (v sub)))) fun prov =>
                        letV (τ := hdrT)
                          (.pair (peIkPk (.snd (v uFound)))
                            (.pair (v ekAPk) (.pair (bndSpkId (.snd (.snd (v sub))))
                              (.pair (optMapE (bndOpkB (.snd (.snd (v sub))))
                                fun opk => .fst (v opk))
                                (.pair (bndPqId (.snd (.snd (v sub)))) (.snd (v sc)))))))
                          fun hdrOut =>
                        letV (τ := e2eInitiatorEntryTy ℓ S)
                          (.pair (.fst (v sub)) (.pair (v honPeer)
                            (.pair (bndIkB (.snd (.snd (v sub))))
                              (.pair (bndSpkB (.snd (.snd (v sub))))
                                (.pair (optMapE (bndOpkB (.snd (.snd (v sub))))
                                  fun opk => .snd (v opk))
                                  (.pair (bndPqB (.snd (.snd (v sub))))
                                    (.pair (.fst (v prov))
                                      (.pair (.fst (.snd (v prov)))
                                        (.pair (.snd (.snd (v prov)))
                                          (.pair (v ekASk)
                                            (.pair (isSomeE (v honPeer))
                                              (.pair (v drKeyReal)
                                                (.pair (v drKeyReal)
                                                  (.pair (v hdrOut)
                                                    (.pair (.bool false)
                                                      (.bool false))))))))))))))))
                          fun sessV =>
                          bindV (partnerRandKeyCFuel H nFuel (stResp (v st)) (v sessV)) fun prk? =>
                          bindV (caseOptV (v prk?) (sDrKey96C H) fun rk => .ret (v rk))
                            fun drKeyRand =>
                          bindV (findHonestCFuel (S := S) H nFuel (stPrin (v st))
                            (bndIkB (.snd (.snd (v sub))))) fun fh =>
                            .ret (rsE
                              (eCaseOpt (v fh)
                                (rInitUnfreshE (v drKeyReal) (v hdrOut))
                                (fun _ => rHdrE (v hdrOut)))
                              (setSessE (v st)
                                (.cons (ieSetRandE (v sessV) (v drKeyRand)) (stSess (v st))))))))))

/-- Shared one-key real initiator handshake body for `.initiateOPK` and `.initiateNoOPK`. -/
@[expose] def initiateC (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (sid : Expr O Γ (sidT S)) (u : Expr O Γ (FinT S.N_id)) (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair sid (.pair (finValE H u) bundle)) fun sub =>
    .ite (eAny S.N_send_tot (stSess (v st)) fun e =>
          sidEqE H (ieSid (v e)) (.fst (v sub)))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind S.N_id (stPrin (v st)) fun p =>
            natEqE (.fst (v p)) (.fst (.snd (v sub))))
        (.ret (rsE rNoneE (v st)))
        (fun uFound =>
          bindV (koskBundleOkC H nAdv (v st) (.snd (.snd (v sub)))) fun koskOk =>
            .ite (.not (v koskOk))
              (.ret (rsE rNoneE (v st)))
              (bindV (sBytes32C H) fun ekASk =>
              bindV (sBytes32C H) fun kemCoins =>
              bindV (resolveSigPkC (S := S) H (stPrin (v st))
                (bndIkB (.snd (.snd (v sub))))) fun sigPkB =>
              bindV (H.callPrim .sigVerify
                (.pair (v sigPkB)
                  (.pair (encECWideE H (bndSpkB (.snd (.snd (v sub)))))
                         (bndSpkSig (.snd (.snd (v sub))))))) fun ok1 =>
              bindV (H.callPrim .sigVerify
                (.pair (v sigPkB)
                  (.pair (encKEME H (bndPqB (.snd (.snd (v sub)))))
                         (bndPqSig (.snd (.snd (v sub))))))) fun ok2 =>
                .ite (.not (.and (v ok1) (v ok2)))
                  (.ret (rsE rNoneE (v st)))
                  (bindV (H.callPrim .kemEncaps
                    (.pair (bndPqB (.snd (.snd (v sub)))) (v kemCoins))) fun enc? =>
                    caseOptV (v enc?)
                      (.ret (rsE rNoneE (v st)))
                      (fun sc =>
                        bindV (H.callPrim .x25519Base (v ekASk)) fun ekAPk =>
                        bindV (H.callPrim .x25519
                          (.pair (peSec0 (.snd (v uFound)))
                                 (bndSpkB (.snd (.snd (v sub)))))) fun dh1 =>
                        bindV (H.callPrim .x25519
                          (.pair (v ekASk) (bndIkB (.snd (.snd (v sub)))))) fun dh2 =>
                        bindV (H.callPrim .x25519
                          (.pair (v ekASk) (bndSpkB (.snd (.snd (v sub)))))) fun dh3 =>
                        bindV
                          (caseOptV (bndOpkB (.snd (.snd (v sub))))
                            (.ret .none)
                            (fun opk =>
                              bindV (H.callPrim .x25519 (.pair (v ekASk) (.snd (v opk)))) fun d =>
                                .ret (.some (v d))))
                          fun dh4? =>
                        bindV (H.callPrim .hkdfDerive96
                          (buildSecretsE H (v dh1) (v dh2) (v dh3) (v dh4?) (.fst (v sc))))
                          fun drKeyReal =>
                        bindV (honestPeerC (S := S) H (stPrin (v st))
                          (bndIkB (.snd (.snd (v sub))))) fun honPeer =>
                        bindV (checkProvC H (v st) (.snd (.snd (v sub)))) fun prov =>
                        letV (τ := hdrT)
                          (.pair (peIkPk (.snd (v uFound)))
                            (.pair (v ekAPk) (.pair (bndSpkId (.snd (.snd (v sub))))
                              (.pair (optMapE (bndOpkB (.snd (.snd (v sub))))
                                fun opk => .fst (v opk))
                                (.pair (bndPqId (.snd (.snd (v sub)))) (.snd (v sc)))))))
                          fun hdrOut =>
                        letV (τ := e2eInitiatorEntryTy ℓ S)
                          (.pair (.fst (v sub)) (.pair (v honPeer)
                            (.pair (bndIkB (.snd (.snd (v sub))))
                              (.pair (bndSpkB (.snd (.snd (v sub))))
                                (.pair (optMapE (bndOpkB (.snd (.snd (v sub))))
                                  fun opk => .snd (v opk))
                                  (.pair (bndPqB (.snd (.snd (v sub))))
                                    (.pair (.fst (v prov))
                                      (.pair (.fst (.snd (v prov)))
                                        (.pair (.snd (.snd (v prov)))
                                          (.pair (v ekASk)
                                            (.pair (isSomeE (v honPeer))
                                              (.pair (v drKeyReal)
                                                (.pair (v drKeyReal)
                                                  (.pair (v hdrOut)
                                                    (.pair (.bool false)
                                                      (.bool false))))))))))))))))
                          fun sessV =>
                          bindV (partnerRandKeyC H (stResp (v st)) (v sessV)) fun prk? =>
                          bindV (caseOptV (v prk?) (sDrKey96C H) fun rk => .ret (v rk))
                            fun drKeyRand =>
                          bindV (findHonestC (S := S) H (stPrin (v st))
                            (bndIkB (.snd (.snd (v sub))))) fun fh =>
                            .ret (rsE
                              (eCaseOpt (v fh)
                                (rInitUnfreshE (v drKeyReal) (v hdrOut))
                                (fun _ => rHdrE (v hdrOut)))
                              (setSessE (v st)
                                (.cons (ieSetRandE (v sessV) (v drKeyRand)) (stSess (v st))))))))))

@[expose] def initiateOpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (i : Expr O Γ (FinT S.N_send_opk))
    (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .ite (isNoneE (bndOpkB bundle))
    (.ret (rsE rNoneE (v st)))
    (initiateCFuel H nFuel st (.inl (.pair u i)) u bundle)

@[expose] def initiateOpkB (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (i : Expr O Γ (FinT S.N_send_opk))
    (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .ite (isNoneE (bndOpkB bundle))
    (.ret (rsE rNoneE (v st)))
    (initiateC H nAdv st (.inl (.pair u i)) u bundle)

@[expose] def initiateNoOpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (i : Expr O Γ (FinT S.N_send_no_opk))
    (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .ite (isSomeE (bndOpkB bundle))
    (.ret (rsE rNoneE (v st)))
    (initiateCFuel H nFuel st (.inr (.inl (.pair u i))) u bundle)

@[expose] def initiateNoOpkB (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (i : Expr O Γ (FinT S.N_send_no_opk))
    (bundle : Expr O Γ bundleT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .ite (isSomeE (bndOpkB bundle))
    (.ret (rsE rNoneE (v st)))
    (initiateC H nAdv st (.inr (.inl (.pair u i))) u bundle)

@[expose] def acceptOpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (k : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk))
    (hdr : Expr O Γ hdrT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (.pair k (.pair j o)) hdr) fun args =>
    .ite (.not
      (.and (H.pureOp .pu32Eq (.pair (hdrSpkId (.snd (v args)))
              (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
        (.and (H.pureOp .pu32Eq (.pair (hdrPqId (.snd (v args)))
                (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
          (.and (optPu32EqE H (hdrOpkId (.snd (v args)))
                  (.some (H.pureOp .pu32OfNat (finValE H (.snd (.snd (.fst (v args))))))))
            (.and (natEqE (H.pureOp (.pbytesLen 32) (hdrIkA (.snd (v args)))) (.nat 32))
                  (natEqE (H.pureOp (.pbytesLen 32) (hdrEkA (.snd (v args)))) (.nat 32)))))))
      (.ret (rsE rNoneE (v st)))
      (.ite (eAny (min nFuel S.N_opk_tot) (stUsedOpk (v st)) fun x =>
            nat3EqE (v x) (.pair (finValE H (.fst (.fst (v args))))
              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                     (finValE H (.snd (.snd (.fst (v args))))))))
        (.ret (rsE rNoneE (v st)))
        (bindV (koskSenderOkCFuel H nFuel (v st) (hdrIkA (.snd (v args)))) fun ksOk =>
          .ite (.not (v ksOk))
            (.ret (rsE rNoneE (v st)))
            (caseOptV (eFind (min nFuel S.N_id) (stPrin (v st)) fun p =>
                  natEqE (.fst (v p)) (finValE H (.fst (.fst (v args)))))
              (.ret (rsE rNoneE (v st)))
              (fun kFound =>
                caseOptV (eFind (min nFuel S.N_spk_tot) (stSpk (v st)) fun b =>
                      nat2EqE (.fst (v b))
                        (.pair (finValE H (.fst (.fst (v args))))
                               (finValE H (.fst (.snd (.fst (v args)))))))
                  (.ret (rsE rNoneE (v st)))
                  (fun bFound =>
                    caseOptV (eFind (min nFuel S.N_opk_tot) (stOpk (v st)) fun x =>
                          nat3EqE (.fst (v x))
                            (.pair (finValE H (.fst (.fst (v args))))
                              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                     (finValE H (.snd (.snd (.fst (v args))))))))
                      (.ret (rsE rNoneE (v st)))
                      (fun oFound =>
                        .ite (oeCons (.snd (v oFound)))
                          (.ret (rsE rNoneE (v st)))
                          (letV (checkSeenEFuel (S := S) H nFuel (stSeen (v st))
                              (finValE H (.fst (.fst (v args))))
                              (hdrPqId (.snd (v args)))
                              (hdrSpkId (.snd (v args)))
                              (hdrEkA (.snd (v args)))) fun seenRes =>
                            bindV (acceptKeysC H
                              (peSec0 (.snd (v kFound)))
                              (beSpkSk (.snd (v bFound)))
                              (.some (oeSk (.snd (v oFound))))
                              (bePqSk (.snd (v bFound)))
                              (.bool true)
                              (.fst (v seenRes))
                              (.snd (v args))) fun acc? =>
                              caseOptV (v acc?)
                                (.ret (rsE rNoneE (v st)))
                                (fun drKey =>
                                  bindV (findHonestCFuel (S := S) H nFuel (stPrin (v st))
                                    (hdrIkA (.snd (v args)))) fun fh =>
                                  bindV (recordRespCFuel H nFuel
                                    (setAcceptOpkE (v st)
                                      (eMap (min nFuel S.N_opk_tot) (stOpk (v st)) fun x =>
                                        .ite (nat3EqE (.fst (v x))
                                              (.pair (finValE H (.fst (.fst (v args))))
                                                (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                                       (finValE H (.snd (.snd (.fst (v args))))))))
                                          (.pair (.fst (v x)) (oeSetConsE (.snd (v x))))
                                          (v x))
                                      (.cons
                                        (.pair (finValE H (.fst (.fst (v args))))
                                          (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                                 (finValE H (.snd (.snd (.fst (v args)))))))
                                        (stUsedOpk (v st)))
                                      (.snd (v seenRes)))
                                    (.pair (.inr (.inr (.inl (.fst (v args)))))
                                      (.pair (peIkPk (.snd (v kFound)))
                                        (.pair (beSpkPk (.snd (v bFound)))
                                          (.pair (.some (oePk (.snd (v oFound))))
                                            (.pair (bePqPk (.snd (v bFound)))
                                              (.pair (.snd (v args))
                                                (.pair (isSomeE (v fh))
                                                  (.pair (v drKey)
                                                    (.pair (v drKey)
                                                      (.pair (.bool false)
                                                        (.bool false)))))))))))) fun st2 =>
                                    .ret (rsE
                                      (eCaseOpt (v fh) (rDrKeyE (v drKey))
                                        (fun _ => rAcceptFreshE))
                                      (v st2))))))))))

@[expose] def acceptOpkB (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (k : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk))
    (hdr : Expr O Γ hdrT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (.pair k (.pair j o)) hdr) fun args =>
    .ite (.not
      (.and (H.pureOp .pu32Eq (.pair (hdrSpkId (.snd (v args)))
              (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
        (.and (H.pureOp .pu32Eq (.pair (hdrPqId (.snd (v args)))
                (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
          (.and (optPu32EqE H (hdrOpkId (.snd (v args)))
                  (.some (H.pureOp .pu32OfNat (finValE H (.snd (.snd (.fst (v args))))))))
            (.and (natEqE (H.pureOp (.pbytesLen 32) (hdrIkA (.snd (v args)))) (.nat 32))
                  (natEqE (H.pureOp (.pbytesLen 32) (hdrEkA (.snd (v args)))) (.nat 32)))))))
      (.ret (rsE rNoneE (v st)))
      (.ite (eAny S.N_opk_tot (stUsedOpk (v st)) fun x =>
            nat3EqE (v x) (.pair (finValE H (.fst (.fst (v args))))
              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                     (finValE H (.snd (.snd (.fst (v args))))))))
        (.ret (rsE rNoneE (v st)))
        (bindV (koskSenderOkC H nAdv (v st) (hdrIkA (.snd (v args)))) fun ksOk =>
          .ite (.not (v ksOk))
            (.ret (rsE rNoneE (v st)))
            (caseOptV (eFind S.N_id (stPrin (v st)) fun p =>
                  natEqE (.fst (v p)) (finValE H (.fst (.fst (v args)))))
              (.ret (rsE rNoneE (v st)))
              (fun kFound =>
                caseOptV (eFind S.N_spk_tot (stSpk (v st)) fun b =>
                      nat2EqE (.fst (v b))
                        (.pair (finValE H (.fst (.fst (v args))))
                               (finValE H (.fst (.snd (.fst (v args)))))))
                  (.ret (rsE rNoneE (v st)))
                  (fun bFound =>
                    caseOptV (eFind S.N_opk_tot (stOpk (v st)) fun x =>
                          nat3EqE (.fst (v x))
                            (.pair (finValE H (.fst (.fst (v args))))
                              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                     (finValE H (.snd (.snd (.fst (v args))))))))
                      (.ret (rsE rNoneE (v st)))
                      (fun oFound =>
                        .ite (oeCons (.snd (v oFound)))
                          (.ret (rsE rNoneE (v st)))
                          (letV (checkSeenE (S := S) H (stSeen (v st))
                              (finValE H (.fst (.fst (v args))))
                              (hdrPqId (.snd (v args)))
                              (hdrSpkId (.snd (v args)))
                              (hdrEkA (.snd (v args)))) fun seenRes =>
                            bindV (acceptKeysC H
                              (peSec0 (.snd (v kFound)))
                              (beSpkSk (.snd (v bFound)))
                              (.some (oeSk (.snd (v oFound))))
                              (bePqSk (.snd (v bFound)))
                              (.bool true)
                              (.fst (v seenRes))
                              (.snd (v args))) fun acc? =>
                              caseOptV (v acc?)
                                (.ret (rsE rNoneE (v st)))
                                (fun drKey =>
                                  bindV (findHonestC (S := S) H (stPrin (v st))
                                    (hdrIkA (.snd (v args)))) fun fh =>
                                  bindV (recordRespC H
                                    (setAcceptOpkE (v st)
                                      (eMap S.N_opk_tot (stOpk (v st)) fun x =>
                                        .ite (nat3EqE (.fst (v x))
                                              (.pair (finValE H (.fst (.fst (v args))))
                                                (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                                       (finValE H (.snd (.snd (.fst (v args))))))))
                                          (.pair (.fst (v x)) (oeSetConsE (.snd (v x))))
                                          (v x))
                                      (.cons
                                        (.pair (finValE H (.fst (.fst (v args))))
                                          (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                                 (finValE H (.snd (.snd (.fst (v args)))))))
                                        (stUsedOpk (v st)))
                                      (.snd (v seenRes)))
                                    (.pair (.inr (.inr (.inl (.fst (v args)))))
                                      (.pair (peIkPk (.snd (v kFound)))
                                        (.pair (beSpkPk (.snd (v bFound)))
                                          (.pair (.some (oePk (.snd (v oFound))))
                                            (.pair (bePqPk (.snd (v bFound)))
                                              (.pair (.snd (v args))
                                                (.pair (isSomeE (v fh))
                                                  (.pair (v drKey)
                                                    (.pair (v drKey)
                                                      (.pair (.bool false)
                                                        (.bool false)))))))))))) fun st2 =>
                                    .ret (rsE
                                      (eCaseOpt (v fh) (rDrKeyE (v drKey))
                                        (fun _ => rAcceptFreshE))
                                      (v st2))))))))))

@[expose] def acceptNoOpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (k : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (l : Expr O Γ (FinT S.N_no_opk))
    (hdr : Expr O Γ hdrT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (.pair k (.pair j l)) hdr) fun args =>
    .ite (.not
      (.and (H.pureOp .pu32Eq (.pair (hdrSpkId (.snd (v args)))
              (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
        (.and (H.pureOp .pu32Eq (.pair (hdrPqId (.snd (v args)))
                (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
          (.and (isNoneE (hdrOpkId (.snd (v args))))
            (.and (natEqE (H.pureOp (.pbytesLen 32) (hdrIkA (.snd (v args)))) (.nat 32))
                  (natEqE (H.pureOp (.pbytesLen 32) (hdrEkA (.snd (v args)))) (.nat 32)))))))
      (.ret (rsE rNoneE (v st)))
      (.ite (eAny (min nFuel S.N_no_opk_tot) (stUsedNoOpk (v st)) fun x =>
            nat3EqE (v x) (.pair (finValE H (.fst (.fst (v args))))
              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                     (finValE H (.snd (.snd (.fst (v args))))))))
        (.ret (rsE rNoneE (v st)))
        (bindV (koskSenderOkCFuel H nFuel (v st) (hdrIkA (.snd (v args)))) fun ksOk =>
          .ite (.not (v ksOk))
            (.ret (rsE rNoneE (v st)))
            (caseOptV (eFind (min nFuel S.N_id) (stPrin (v st)) fun p =>
                  natEqE (.fst (v p)) (finValE H (.fst (.fst (v args)))))
              (.ret (rsE rNoneE (v st)))
              (fun kFound =>
                caseOptV (eFind (min nFuel S.N_spk_tot) (stSpk (v st)) fun b =>
                      nat2EqE (.fst (v b))
                        (.pair (finValE H (.fst (.fst (v args))))
                               (finValE H (.fst (.snd (.fst (v args)))))))
                  (.ret (rsE rNoneE (v st)))
                  (fun bFound =>
                    letV (checkSeenEFuel (S := S) H nFuel (stSeen (v st))
                        (finValE H (.fst (.fst (v args))))
                        (hdrPqId (.snd (v args)))
                        (hdrSpkId (.snd (v args)))
                        (hdrEkA (.snd (v args)))) fun seenRes =>
                      bindV (acceptKeysC H
                        (peSec0 (.snd (v kFound)))
                        (beSpkSk (.snd (v bFound)))
                        .none
                        (bePqSk (.snd (v bFound)))
                        (.bool true)
                        (.fst (v seenRes))
                        (.snd (v args))) fun acc? =>
                        caseOptV (v acc?)
                          (.ret (rsE rNoneE (v st)))
                          (fun drKey =>
                            bindV (findHonestCFuel (S := S) H nFuel (stPrin (v st))
                              (hdrIkA (.snd (v args)))) fun fh =>
                            bindV (recordRespCFuel H nFuel
                              (setAcceptNoOpkE (v st)
                                (.cons
                                  (.pair (finValE H (.fst (.fst (v args))))
                                    (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                           (finValE H (.snd (.snd (.fst (v args)))))))
                                  (stUsedNoOpk (v st)))
                                (.snd (v seenRes)))
                              (.pair (.inr (.inr (.inr (.fst (v args)))))
                                (.pair (peIkPk (.snd (v kFound)))
                                  (.pair (beSpkPk (.snd (v bFound)))
                                    (.pair .none
                                      (.pair (bePqPk (.snd (v bFound)))
                                        (.pair (.snd (v args))
                                          (.pair (isSomeE (v fh))
                                            (.pair (v drKey)
                                              (.pair (v drKey)
                                                (.pair (.bool false)
                                                  (.bool false)))))))))))) fun st2 =>
                              .ret (rsE
                                (eCaseOpt (v fh) (rDrKeyE (v drKey))
                                  (fun _ => rAcceptFreshE))
                                (v st2))))))))

@[expose] def acceptNoOpkB (H : E2EPqxdhHooks ℓ O I) (nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (k : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) (l : Expr O Γ (FinT S.N_no_opk))
    (hdr : Expr O Γ hdrT) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (.pair k (.pair j l)) hdr) fun args =>
    .ite (.not
      (.and (H.pureOp .pu32Eq (.pair (hdrSpkId (.snd (v args)))
              (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
        (.and (H.pureOp .pu32Eq (.pair (hdrPqId (.snd (v args)))
                (H.pureOp .pu32OfNat (finValE H (.fst (.snd (.fst (v args))))))))
          (.and (isNoneE (hdrOpkId (.snd (v args))))
            (.and (natEqE (H.pureOp (.pbytesLen 32) (hdrIkA (.snd (v args)))) (.nat 32))
                  (natEqE (H.pureOp (.pbytesLen 32) (hdrEkA (.snd (v args)))) (.nat 32)))))))
      (.ret (rsE rNoneE (v st)))
      (.ite (eAny S.N_no_opk_tot (stUsedNoOpk (v st)) fun x =>
            nat3EqE (v x) (.pair (finValE H (.fst (.fst (v args))))
              (.pair (finValE H (.fst (.snd (.fst (v args)))))
                     (finValE H (.snd (.snd (.fst (v args))))))))
        (.ret (rsE rNoneE (v st)))
        (bindV (koskSenderOkC H nAdv (v st) (hdrIkA (.snd (v args)))) fun ksOk =>
          .ite (.not (v ksOk))
            (.ret (rsE rNoneE (v st)))
            (caseOptV (eFind S.N_id (stPrin (v st)) fun p =>
                  natEqE (.fst (v p)) (finValE H (.fst (.fst (v args)))))
              (.ret (rsE rNoneE (v st)))
              (fun kFound =>
                caseOptV (eFind S.N_spk_tot (stSpk (v st)) fun b =>
                      nat2EqE (.fst (v b))
                        (.pair (finValE H (.fst (.fst (v args))))
                               (finValE H (.fst (.snd (.fst (v args)))))))
                  (.ret (rsE rNoneE (v st)))
                  (fun bFound =>
                    letV (checkSeenE (S := S) H (stSeen (v st))
                        (finValE H (.fst (.fst (v args))))
                        (hdrPqId (.snd (v args)))
                        (hdrSpkId (.snd (v args)))
                        (hdrEkA (.snd (v args)))) fun seenRes =>
                      bindV (acceptKeysC H
                        (peSec0 (.snd (v kFound)))
                        (beSpkSk (.snd (v bFound)))
                        .none
                        (bePqSk (.snd (v bFound)))
                        (.bool true)
                        (.fst (v seenRes))
                        (.snd (v args))) fun acc? =>
                        caseOptV (v acc?)
                          (.ret (rsE rNoneE (v st)))
                          (fun drKey =>
                            bindV (findHonestC (S := S) H (stPrin (v st))
                              (hdrIkA (.snd (v args)))) fun fh =>
                            bindV (recordRespC H
                              (setAcceptNoOpkE (v st)
                                (.cons
                                  (.pair (finValE H (.fst (.fst (v args))))
                                    (.pair (finValE H (.fst (.snd (.fst (v args)))))
                                           (finValE H (.snd (.snd (.fst (v args)))))))
                                  (stUsedNoOpk (v st)))
                                (.snd (v seenRes)))
                              (.pair (.inr (.inr (.inr (.fst (v args)))))
                                (.pair (peIkPk (.snd (v kFound)))
                                  (.pair (beSpkPk (.snd (v bFound)))
                                    (.pair .none
                                      (.pair (bePqPk (.snd (v bFound)))
                                        (.pair (.snd (v args))
                                          (.pair (isSomeE (v fh))
                                            (.pair (v drKey)
                                              (.pair (v drKey)
                                                (.pair (.bool false)
                                                  (.bool false)))))))))))) fun st2 =>
                              .ret (rsE
                                (eCaseOpt (v fh) (rDrKeyE (v drKey))
                                  (fun _ => rAcceptFreshE))
                                (v st2))))))))

@[expose] def testBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV sid fun sidV =>
    .ite (.not (isTestableEFuel H nFuel (v st) (v sidV)))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind (min nFuel S.N_send_tot) (stSess (v st)) fun e => sidEqE H (ieSid (v e)) (v sidV))
        (caseOptV (eFind (min nFuel S.N_recv_tot) (stResp (v st)) fun r => sidEqE H (reSid (v r)) (v sidV))
          (.ret (rsE rNoneE (v st)))
          (fun r =>
            let rs' := eMap (min nFuel S.N_recv_tot) (stResp (v st)) fun x =>
              .ite (sidEqE H (reSid (v x)) (v sidV)) (reSetTestedE (v x)) (v x)
            .ret (rsE (rDrKeyE (.ite (stSecb (v st)) (reReal (v r)) (reRand (v r))))
              (setRespE (v st) rs'))))
        (fun e =>
          let ss' := eMap (min nFuel S.N_send_tot) (stSess (v st)) fun x =>
            .ite (sidEqE H (ieSid (v x)) (v sidV)) (ieSetTestedE (v x)) (v x)
          .ret (rsE (rDrKeyE (.ite (stSecb (v st)) (ieReal (v e)) (ieRand (v e))))
            (setSessE (v st) ss'))))

@[expose] def testB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV sid fun sidV =>
    .ite (.not (isTestableE H (v st) (v sidV)))
      (.ret (rsE rNoneE (v st)))
      (caseOptV (eFind S.N_send_tot (stSess (v st)) fun e => sidEqE H (ieSid (v e)) (v sidV))
        (caseOptV (eFind S.N_recv_tot (stResp (v st)) fun r => sidEqE H (reSid (v r)) (v sidV))
          (.ret (rsE rNoneE (v st)))
          (fun r =>
            let rs' := eMap S.N_recv_tot (stResp (v st)) fun x =>
              .ite (sidEqE H (reSid (v x)) (v sidV)) (reSetTestedE (v x)) (v x)
            .ret (rsE (rDrKeyE (.ite (stSecb (v st)) (reReal (v r)) (reRand (v r))))
              (setRespE (v st) rs'))))
        (fun e =>
          let ss' := eMap S.N_send_tot (stSess (v st)) fun x =>
            .ite (sidEqE H (ieSid (v x)) (v sidV)) (ieSetTestedE (v x)) (v x)
          .ret (rsE (rDrKeyE (.ite (stSecb (v st)) (ieReal (v e)) (ieRand (v e))))
            (setSessE (v st) ss'))))

@[expose] def ro1KeyRealB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (secrets : Expr O Γ (PB 192)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  bindV (H.callPrim .hkdfDerive96 secrets) fun dk =>
    .ret (rsE (rDrKeyE (v dk)) (v st))

@[expose] def revealDh1KeyRealB {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  .ret (rsE rNoneE (v st))

@[expose] def revealBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV sid fun sidV =>
    caseOptV (eFind (min nFuel S.N_send_tot) (stSess (v st)) fun e => sidEqE H (ieSid (v e)) (v sidV))
      (caseOptV (eFind (min nFuel S.N_recv_tot) (stResp (v st)) fun r => sidEqE H (reSid (v r)) (v sidV))
        (.ret (rsE rNoneE (v st)))
        (fun r =>
          .ite (reTested (v r))
            (.ret (rsE rNoneE (v st)))
            (let rs' := eMap (min nFuel S.N_recv_tot) (stResp (v st)) fun x =>
               .ite (sidEqE H (reSid (v x)) (v sidV)) (reSetRevE (v x)) (v x)
             .ret (rsE (rDrKeyE (reReal (v r))) (setRespE (v st) rs')))))
      (fun e =>
        .ite (ieTested (v e))
          (.ret (rsE rNoneE (v st)))
          (let ss' := eMap (min nFuel S.N_send_tot) (stSess (v st)) fun x =>
             .ite (sidEqE H (ieSid (v x)) (v sidV)) (ieSetRevE (v x)) (v x)
           .ret (rsE (rDrKeyE (ieReal (v e))) (setSessE (v st) ss'))))

@[expose] def revealB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV sid fun sidV =>
    caseOptV (eFind S.N_send_tot (stSess (v st)) fun e => sidEqE H (ieSid (v e)) (v sidV))
      (caseOptV (eFind S.N_recv_tot (stResp (v st)) fun r => sidEqE H (reSid (v r)) (v sidV))
        (.ret (rsE rNoneE (v st)))
        (fun r =>
          .ite (reTested (v r))
            (.ret (rsE rNoneE (v st)))
            (let rs' := eMap S.N_recv_tot (stResp (v st)) fun x =>
               .ite (sidEqE H (reSid (v x)) (v sidV)) (reSetRevE (v x)) (v x)
             .ret (rsE (rDrKeyE (reReal (v r))) (setRespE (v st) rs')))))
      (fun e =>
        .ite (ieTested (v e))
          (.ret (rsE rNoneE (v st)))
          (let ss' := eMap S.N_send_tot (stSess (v st)) fun x =>
             .ite (sidEqE H (ieSid (v x)) (v sidV)) (ieSetRevE (v x)) (v x)
           .ret (rsE (rDrKeyE (ieReal (v e))) (setSessE (v st) ss'))))

@[expose] def registerB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sk : Expr O Γ (PB 32)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV sk fun skV =>
    .ite (.not (natEqE (H.pureOp (.pbytesLen 32) (v skV)) (.nat 32)))
      (.ret (rsE rNoneE (v st)))
      (bindV (H.callPrim .x25519Base (v skV)) fun pk =>
        .ret (rsE (rPkE (v pk))
          (setAdvE (v st) (.cons (.pair (v skV) (v pk)) (stAdv (v st))))))

@[expose] def revealSpkBFuel (H : E2EPqxdhHooks ℓ O I) (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (finValE H j)) fun uj =>
    caseOptV (eFind (min nFuel S.N_spk_tot) (stSpk (v st)) fun b => nat2EqE (.fst (v b)) (v uj))
      (.ret (rsE rNoneE (v st)))
      (fun bFound =>
        let bs' := eMap (min nFuel S.N_spk_tot) (stSpk (v st)) fun b =>
          .ite (nat2EqE (.fst (v b)) (v uj))
            (.pair (.fst (v b)) (beSetRevE (.snd (v b))))
            (v b)
        .ret (rsE (rSpkSkE (beSpkSk (.snd (v bFound)))) (setSpkE (v st) bs')))

@[expose] def revealSpkB (H : E2EPqxdhHooks ℓ O I) {Γ : List (Ty (e2eSig ℓ))}
    (st : Var Γ (e2eKeyIndStateTy ℓ S))
    (u : Expr O Γ (FinT S.N_id)) (j : Expr O Γ (FinT S.N_recv)) :
    Comp O I Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)) :=
  letV (.pair (finValE H u) (finValE H j)) fun uj =>
    caseOptV (eFind S.N_spk_tot (stSpk (v st)) fun b => nat2EqE (.fst (v b)) (v uj))
      (.ret (rsE rNoneE (v st)))
      (fun bFound =>
        let bs' := eMap S.N_spk_tot (stSpk (v st)) fun b =>
          .ite (nat2EqE (.fst (v b)) (v uj))
            (.pair (.fst (v b)) (beSetRevE (.snd (v b))))
            (v b)
        .ret (rsE (rSpkSkE (beSpkSk (.snd (v bFound)))) (setSpkE (v st) bs')))

end BranchDefs

/-! ## Evaluation equivalence -/

section BranchProofs

variable {ℓ : ℕ} {S : Setup} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)
local notation "H_A" => mkStepAPqxdhHooks ℓ P C K decT encT I₀

@[expose, reducible] def encKiStepOut (out : KeyIndResponse × KeyIndState S) :
    (Ty.prod (keyIndRT (ℓ := ℓ)) (e2eKeyIndStateTy ℓ S)).denote :=
  (keyIndRenc out.1, e2eKeyIndStateToVal out.2)

@[simp] theorem eval_natEqE {O : Ops (e2eSig ℓ)} {Γ} (a b : Expr O Γ .nat) (ρ : Env Γ) :
    (natEqE a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  unfold natEqE; change decide (a.eval ρ = b.eval ρ) = (a.eval ρ == b.eval ρ)
  by_cases h : a.eval ρ = b.eval ρ <;> simp [h]

@[simp] theorem mkStepAPqxdhHooks_pureOp (o : E2EPureOp) {Γ}
    (e : E2EExpr Γ ((e2ePureOps ℓ).dom o)) : (H_A).pureOp o e = e2ePureOp o e := rfl

@[simp] theorem mkStepAPqxdhHooks_callPrim (o : E2ECryptoOp) {Γ}
    (e : E2EExpr Γ ((e2eCryptoOps ℓ P C K).dom o)) :
    (H_A).callPrim o e = .ret (e2eCryptoOp o e) := rfl

theorem eval_iteC {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ : Ty (e2eSig ℓ)}
    (c : Expr O Γ .bool) (t e : Comp O I Γ τ) (ρ : Env Γ) :
    (Comp.ite c t e).eval ρ = if c.eval ρ then t.eval ρ else e.eval ρ := rfl

theorem eval_iteC_eq {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {t e : Comp O I Γ τ} {ρ : Env Γ} {b : Bool} (hc : c.eval ρ = b) :
    (Comp.ite c t e).eval ρ = if b then t.eval ρ else e.eval ρ := by rw [eval_iteC, hc]

theorem eval_retC {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ : Ty (e2eSig ℓ)}
    (e : Expr O Γ τ) (ρ : Env Γ) : (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

theorem eval_letV {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    (e : Expr O Γ τ) (k : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  simp only [letV, Comp.eval, pure_bind]

theorem eval_letV_eq {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    {e : Expr O Γ τ} {k : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ} {ρ : Env Γ} {val : τ.denote}
    (he : e.eval ρ = val) : (letV e k).eval ρ = (k .zero).eval (.cons val ρ) := by
  rw [eval_letV, he]

theorem eval_bindV {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    (c : Comp O I Γ τ) (k : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ) (ρ : Env Γ) :
    (bindV c k).eval ρ = c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ) := rfl

theorem eval_bindV_eq {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    {c : Comp O I Γ τ} {k : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ} {ρ : Env Γ}
    {m : OracleComp T τ.denote} (hc : c.eval ρ = m) :
    (bindV c k).eval ρ = m >>= fun x => (k .zero).eval (.cons x ρ) := by rw [eval_bindV, hc]

theorem eval_caseOptV {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    (e : Expr O Γ (.opt τ)) (n : Comp O I Γ υ) (s : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ)
    (ρ : Env Γ) :
    (caseOptV e n s).eval ρ =
      match e.eval ρ with | none => n.eval ρ | some x => (s .zero).eval (.cons x ρ) := by
  simp only [caseOptV, Comp.eval]; cases e.eval ρ <;> rfl

theorem eval_caseOptV_eq {O : Ops (e2eSig ℓ)} {I : Iface (e2eSig ℓ) T} {Γ} {τ υ : Ty (e2eSig ℓ)}
    {e : Expr O Γ (.opt τ)} {n : Comp O I Γ υ} {s : Var (τ :: Γ) τ → Comp O I (τ :: Γ) υ}
    {ρ : Env Γ} {v? : Option τ.denote} (he : e.eval ρ = v?) :
    (caseOptV e n s).eval ρ = Option.casesOn v? (n.eval ρ) (fun x => (s .zero).eval (.cons x ρ)) := by
  rw [eval_caseOptV, he]; cases v? <;> rfl

attribute [local simp]
  v ext_refl_wk ext_step_wk env_get_zero env_get_succ eval_v_cons eval_v_refl
  eLet rsE rNoneE rInitPrinE rCorrE rBundleE rPkE rHdrE rInitUnfreshE rDrKeyE rAcceptFreshE rSpkSkE
  setPrinE setSpkE setOpkE setSessE setRespE setAdvE setAcceptOpkE setAcceptNoOpkE
  stSecb stPrin stSpk stOpk stSess stResp stUsedOpk stUsedNoOpk stSeen stRo stAdv
  peSec0 peIkPk peSecSign peSignPk
  beSpkSk beSpkPk beSpkSig bePqSk bePqPk bePqSig
  oeSk oePk oeCons
  ieSid ieHonPeer iePeerIk iePeerSpk iePeerOpk iePeerPq ieSpkHon ieOpkHon iePqHon
  ieEkSk ieFresh ieReal ieRand ieHdr ieTested ieRev
  reSid reIk reSpk reOpk rePq reHdr reSendHon reReal reRand reTested reRev
  bndIkB bndSpkId bndSpkB bndSpkSig bndOpkB bndPqId bndPqB bndPqSig
  hdrIkA hdrEkA hdrSpkId hdrOpkId hdrPqId
  eval_natEqE eval_nat2EqE eval_nat3EqE eval_optPu32EqE
  eval_isSomeE eval_isNoneE eval_optMapE
  encKiStepOut keyIndRenc st_run_pure map_pure liftP_pure

private theorem fmap_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (f : α → β) (x : m α) (g : β → m γ) : (f <$> x) >>= g = x >>= fun a => g (f a) := by
  rw [map_eq_bind_pure_comp, LawfulMonad.bind_assoc]
  simp only [Function.comp_def, pure_bind]

private theorem eval_bindV_pure {Γ} {τ υ : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ τ)
    (k : Var (τ :: Γ) τ → Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) (τ :: Γ) υ)
    (ρ : Env Γ) {val : τ.denote} (hc : c.eval ρ = pure val) :
    (bindV c k).eval ρ = (k .zero).eval (.cons val ρ) := by
  rw [eval_bindV, hc, pure_bind]

private theorem eval_bindV_samp {Γ} {τ υ : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ τ)
    (k : Var (τ :: Γ) τ → Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) (τ :: Γ) υ)
    (ρ : Env Γ) (m : ProbComp τ.denote) (g : τ.denote → ProbComp υ.denote)
    (hc : c.eval ρ = (stepAIface ℓ I₀).liftP m)
    (hk : ∀ a, (k .zero).eval (.cons a ρ) = (stepAIface ℓ I₀).liftP (g a)) :
    (bindV c k).eval ρ = (stepAIface ℓ I₀).liftP (m >>= g) := by
  rw [eval_bindV, hc, liftP_bind]
  congr 1
  funext a
  exact hk a

private theorem eval_bindV_callPrim {Γ} {o : E2ECryptoOp} {υ : Ty (e2eSig ℓ)}
    (argE : E2EExpr Γ ((e2eCryptoOps ℓ P C K).dom o))
    (k : Var ((e2eCryptoOps ℓ P C K).cod o :: Γ) ((e2eCryptoOps ℓ P C K).cod o) →
      Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) ((e2eCryptoOps ℓ P C K).cod o :: Γ) υ)
    (ρ : Env Γ) {a : ((e2eCryptoOps ℓ P C K).dom o).denote}
    {val : ((e2eCryptoOps ℓ P C K).cod o).denote}
    (ha : argE.eval ρ = a) (hv : (e2eCryptoOps ℓ P C K).eval o a = val) :
    (bindV ((H_A).callPrim o argE) k).eval ρ = (k .zero).eval (.cons val ρ) := by
  dsimp only [e2eCryptoOps] at hv
  simp only [eval_bindV, eval_retC, eval_e2eCryptoOp, ha, hv, pure_bind]

private theorem eval_ret_rNoneE {Δ : List (Ty (e2eSig ℓ))}
    {stExpr : E2EExpr Δ (e2eKeyIndStateTy ℓ S)} {ρ : Env Δ} {st : KeyIndState S}
    (hst_eq : stExpr.eval ρ = e2eKeyIndStateToVal st) :
    (pure ((rsE (O := e2eOps ℓ P C K decT encT) rNoneE stExpr).eval ρ) :
      OracleComp T (Ty.prod (keyIndRT (ℓ := ℓ)) (e2eKeyIndStateTy ℓ S)).denote) =
      (stepAIface ℓ I₀).liftP
        (encKiStepOut <$> (pure .noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  simp only [rsE, rNoneE, Expr.eval, hst_eq, st_run_pure, map_pure, liftP_pure,
    encKiStepOut, keyIndRenc]

private theorem assoc_any_eq {κ α β : Type} [BEq κ] (f : α → β) (l : List (κ × α)) (k : κ) :
    (l.map (Prod.map id f)).any (fun p => p.1 == k) = l.any (fun (idx, _) => idx == k) := by
  rw [List.any_map]
  exact List.any_congr rfl fun ⟨_, _⟩ => rfl

private theorem assoc_find_eq {κ α β : Type} [BEq κ] (f : α → β) (l : List (κ × α)) (k : κ) :
    (l.map (Prod.map id f)).find? (fun p => p.1 == k) =
      (l.find? (fun (idx, _) => idx == k)).map (Prod.map id f) := by
  rw [List.find?_map]
  congr 1

private theorem list_any_eq_contains {α : Type} [BEq α] [LawfulBEq α] (l : List α) (k : α) :
    l.any (fun x => x == k) = l.contains k := by
  rw [List.contains_eq_any_beq]
  exact List.any_congr rfl fun x => by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact eq_comm

private theorem assoc_map_upd {κ α β : Type} [BEq κ] [LawfulBEq κ]
    (toV : α → β) (l : List (κ × α)) (k : κ) (upd : α → α) (g : κ × β → κ × β)
    (hg : ∀ idx a, g (idx, toV a) = if idx == k then (idx, toV (upd a)) else (idx, toV a)) :
    (l.map (Prod.map id toV)).map g =
      (l.map fun (idx, a) => if idx == k then (idx, upd a) else (idx, a)).map (Prod.map id toV) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro ⟨idx, a⟩ _
  dsimp only [Function.comp_def, Prod.map, id]
  rw [hg]
  by_cases h : idx = k
  all_goals simp [h]

private theorem e2ePureOp_eval_finVal (n : ℕ) (k : Fin n) :
    E2EPureOp.eval ℓ (.finVal n) k = k.val := rfl

private theorem e2ePureOp_eval_pu32OfNat (n : ℕ) :
    E2EPureOp.eval ℓ .pu32OfNat n = UInt32.ofNat n := rfl

private theorem e2ePureOp_eval_pu32Eq (x : UInt32 × UInt32) :
    E2EPureOp.eval ℓ .pu32Eq x = (x.1 == x.2) := rfl

private theorem e2ePureOp_eval_pbytesLen (w : ℕ+) (x : SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ (.pbytesLen w) x = x.length := rfl

private theorem list_find_sid_eq {α : Type} {τ : Ty (e2eSig ℓ)} {Γ}
    (toV : α → τ.denote) (proj : E2EExpr (τ :: sidT S :: Γ) (sidT S)) (getSid : α → SessionId S)
    (hproj : ∀ a sid ρ, proj.eval (.cons (toV a) (.cons (sidV sid) ρ)) = sidV (getSid a))
    (l : List α) (sid : SessionId S) (ρ : Env Γ) :
    (l.map toV).find? (fun e => (sidEqE H_A proj (Expr.var Var.zero.succ)).eval
        (.cons e (.cons (sidV sid) ρ))) =
      (l.find? (fun e => getSid e == sid)).map toV := by
  rw [List.find?_map]
  apply congrArg (Option.map _)
  apply List.find?_congr rfl
  intro a _
  dsimp only [Function.comp_def]
  rw [eval_sidEqE, hproj]
  simp [Expr.eval, sidOfV_sidV]

private theorem sid_map_upd {α : Type} {τ : Ty (e2eSig ℓ)} {Δ}
    (toV : α → τ.denote) (proj : E2EExpr (τ :: Δ) (sidT S)) (getSid : α → SessionId S)
    (sidE : E2EExpr (τ :: Δ) (sidT S)) (sid : SessionId S) (ρ : Env Δ)
    (hproj : ∀ a, proj.eval (.cons (toV a) ρ) = sidV (getSid a))
    (hsid : ∀ x, sidE.eval (.cons x ρ) = sidV sid)
    (upd : α → α) (updVal : τ.denote → τ.denote) (hupd : ∀ a, updVal (toV a) = toV (upd a))
    (l : List α) :
    (l.map toV).map (fun x =>
      if (sidEqE H_A proj sidE).eval (.cons x ρ) = true
      then updVal x else x) =
      (l.map (fun x => if getSid x == sid then upd x else x)).map toV := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro a _
  dsimp only [Function.comp_def]
  rw [eval_sidEqE, hproj, hsid]
  simp only [sidOfV_sidV]
  split_ifs
  · exact hupd a
  · rfl

private theorem eval_ieSetRandE {O : Ops (e2eSig ℓ)} {Γ}
    (sE : Expr O Γ (e2eInitiatorEntryTy ℓ S)) (rE : Expr O Γ drKeyT) (ρ : Env Γ)
    (s : KeyIndInitiatorEntry S) (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (r : DRKey) (hr : rE.eval ρ = drKeyV r) :
    (ieSetRandE sE rE).eval ρ = e2eInitiatorEntryToVal { s with drKeyRand := r } := by
  simp [ieSetRandE, hs, hr, Expr.eval, e2eInitiatorEntryToVal]

theorem eval_initPrin1KeyBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (initPrin1KeyBFuel (I := stepAIface ℓ I₀) H_A nFuel stV uE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.initPrin (uE.eval ρ))).run st)) := by
  simp only [initPrin1KeyBFuel, letV, eAny, finValE, Comp.eval, v, ext_refl_wk, ext_step_wk,
    Expr.eval, eval_natEqE, eval_e2ePureOp, e2ePureOp_eval_finVal, env_get_zero, env_get_succ, pure_bind,
    hst_eq, stPrin, e2eKeyIndStateToVal, take_map_le _ hst.principals_le]
  set u := uE.eval ρ
  rw [assoc_any_eq]
  unfold pqxdhKeyIndImpl1KeyReal sampleScalar32
  simp only [st_run_get_bind, st_run_ite]
  split_ifs with hdup
  · exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · simp only [st_run_lift_bind, st_run_set_bind, st_run_pure, map_bind, map_pure]
    refine eval_bindV_samp _ _ _ _ _ (eval_sBytes32C _) fun sec => ?_
    rw [eval_bindV_callPrim _ _ _ rfl (e2eCryptoOps_eval_x25519Base_lossless ℓ hP C K sec), eval_retC]
    cases st
    simp [Expr.eval, hst_eq, e2eKeyIndStateToVal, e2ePrincipalEntryToVal]

theorem eval_corruptBFuel (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (corruptBFuel (I := stepAIface ℓ I₀) H_A nFuel stV uE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.corruptIK (uE.eval ρ))).run st)) := by
  simp only [corruptBFuel, letV, caseOptV, eFind, eMap, finValE, Comp.eval, v, ext_refl_wk,
    ext_step_wk, Expr.eval, eval_natEqE, eval_e2ePureOp, e2ePureOp_eval_finVal, env_get_zero, env_get_succ,
    pure_bind, hst_eq, stPrin, e2eKeyIndStateToVal, take_map_le _ hst.principals_le]
  set u := uE.eval ρ
  rw [assoc_find_eq]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind]
  rcases hfind : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨_, entry⟩
  · simp only [hfind, Option.map]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · simp only [hfind, Option.map, Prod.map, id, Expr.eval, v, ext_refl_wk, env_get_zero,
      env_get_succ, hst_eq, take_map_le _ hst.principals_le, st_run_set_bind, st_run_pure,
      map_pure, liftP_pure, encKiStepOut, keyIndRenc, rsE, rCorrE, setPrinE, eLet, stSecb,
      peSec0, peSecSign, e2eKeyIndStateToVal, e2ePrincipalEntryToVal]
    rw [assoc_map_upd (e2ePrincipalEntryToVal (ℓ := ℓ)) st.principals u.val
      (fun e => { e with corrupted := true })]
    intro idx e
    by_cases h : idx = u.val
    all_goals simp [h, peSetCorrE, Expr.eval, e2ePrincipalEntryToVal]

theorem eval_genSpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (genSpkBFuel (I := stepAIface ℓ I₀) H_A nFuel stV uE jE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.genSPK (uE.eval ρ) (jE.eval ρ))).run st)) := by
  simp only [genSpkBFuel, letV, caseOptV, eAny, eFind, finValE, Comp.eval, v, ext_refl_wk,
    ext_step_wk, Expr.eval, eval_natEqE, eval_e2ePureOp, e2ePureOp_eval_finVal, eval_nat2EqE,
    env_get_zero, env_get_succ, pure_bind, hst_eq, stSpk, stPrin, e2eKeyIndStateToVal,
    take_map_le _ hst.spkBundles_le, take_map_le _ hst.principals_le]
  set u := uE.eval ρ
  set j := jE.eval ρ
  rw [assoc_any_eq, assoc_find_eq]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl sampleScalar32
  simp only [st_run_get_bind, st_run_ite]
  split_ifs with hdup
  · exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · rcases hfind : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨_, uEntry⟩
    · simp only [hfind, Option.map]
      exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
    · simp only [hfind, Option.map, Prod.map, id, st_run_lift_bind, st_run_set_bind, st_run_pure,
        map_bind, map_pure]
      refine eval_bindV_samp _ _ _ _ _ (eval_sBytes32C _) fun spkSk => ?_
      rw [eval_bindV_callPrim _ _ _ rfl (e2eCryptoOps_eval_x25519Base_lossless ℓ hP C K spkSk)]
      refine eval_bindV_samp _ _ _ _ _ (eval_sRandom64C _) fun rSpk => ?_
      rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval, e2ePrincipalEntryToVal])
        (e2eCryptoOps_eval_sigSign_lossless ℓ hP C K uEntry.secIKAsign
          (encodeEC (P.x25519Base spkSk)) rSpk)]
      refine eval_bindV_samp _ _ _ _ _ (eval_sKemKeyGenC hP _) fun ⟨pqPk, pqSk⟩ => ?_
      refine eval_bindV_samp _ _ _ _ _ (eval_sRandom64C _) fun rPq => ?_
      rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval, e2ePrincipalEntryToVal])
            (e2eCryptoOps_eval_sigSign_lossless ℓ hP C K uEntry.secIKAsign (encodeKEM pqPk) rPq),
        eval_retC]
      cases st
      simp [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pu32OfNat, hst_eq, bundleV, e2eKeyIndStateToVal,
        e2ePrincipalEntryToVal, e2eSpkBundleEntryToVal]

theorem eval_genOpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (oE : E2EExpr Γ (FinT S.N_opk)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (genOpkBFuel (I := stepAIface ℓ I₀) H_A nFuel stV uE jE oE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.genOPK (uE.eval ρ) (jE.eval ρ) (oE.eval ρ))).run st)) := by
  simp only [genOpkBFuel, letV, eAny, finValE, Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval,
    eval_e2ePureOp, e2ePureOp_eval_finVal, eval_nat3EqE, env_get_zero, env_get_succ, pure_bind, hst_eq,
    stOpk, e2eKeyIndStateToVal, take_map_le _ hst.opkEntries_le]
  set u := uE.eval ρ
  set j := jE.eval ρ
  set o := oE.eval ρ
  rw [assoc_any_eq]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl sampleScalar32
  simp only [st_run_get_bind, st_run_ite]
  split_ifs with hdup
  · exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · simp only [st_run_lift_bind, st_run_set_bind, st_run_pure, map_bind, map_pure]
    refine eval_bindV_samp _ _ _ _ _ (eval_sBytes32C _) fun opkSk => ?_
    rw [eval_bindV_callPrim _ _ _ rfl (e2eCryptoOps_eval_x25519Base_lossless ℓ hP C K opkSk),
      eval_retC]
    cases st
    simp [Expr.eval, hst_eq, e2eKeyIndStateToVal, e2eOpkEntryToVal]

theorem eval_initiateCFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr Γ (sidT S))
    (uE : E2EExpr Γ (FinT S.N_id)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (initiateCFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV sidE uE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((runKeyIndInitiate false S P (sidOfV (sidE.eval ρ)) (uE.eval ρ)
          (bundleOfV (bndE.eval ρ))).run st)) := by
  set sid := sidOfV (sidE.eval ρ)
  have hsidE : sidE.eval ρ = sidV sid := (sidV_sidOfV (sidE.eval ρ)).symm
  set bnd := bundleOfV (bndE.eval ρ)
  have hbndE : bndE.eval ρ = bundleV bnd := (bundleV_bundleOfV (bndE.eval ρ)).symm
  set u := uE.eval ρ
  unfold initiateCFuel
  rw [eval_letV_eq (val := (sidV sid, (u.val, bundleV bnd)))
        (by simp [finValE, eval_e2ePureOp, e2ePureOp_eval_finVal, Expr.eval, hsidE, hbndE, u]),
    eval_iteC_eq (b := st.sessions.any (fun e => e.sid == sid)) (by
      simp only [eAny, Expr.eval, eval_v_cons, eval_v_refl, hst_eq, stSess,
        e2eKeyIndStateToVal, take_map_le _ hst.sessions_le, List.any_map]
      exact List.any_congr rfl fun e => by
        dsimp only [Function.comp_def]
        rw [eval_sidEqE]
        simp [e2eInitiatorEntryToVal, sidOfV_sidV, Expr.eval])]
  unfold runKeyIndInitiate sampleScalar32 sampleCoins32
  simp only [st_run_get_bind, st_run_ite]
  cases hdup : st.sessions.any (fun e => e.sid == sid)
  on_goal 2 =>
    simp only [↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_caseOptV_eq (v? := (st.principals.find? (fun (idx, _) => idx == u.val)).map
      (Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ)))) (by
    simp only [eFind, Expr.eval, eval_natEqE, eval_v_cons, eval_v_refl, env_get_zero, hst_eq,
      stPrin, e2eKeyIndStateToVal, take_map_le _ hst.principals_le]
    exact assoc_find_eq _ st.principals u.val)]
  rcases hfind : st.principals.find? (fun (idx, _) => idx == u.val) with _ | ⟨uIdx, uEntry⟩
  · simp only [hfind, Option.map]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [hfind, Option.map, Prod.map, id]
  rw [eval_bindV_pure (val := koskBundleOk P st.principals st.spkBundles st.opkEntries
        st.advKeys bnd) _ _ _ (by
        rw [eval_koskBundleOkCFuel hP nFuel _ _ _ (by simp [Expr.eval, hst_eq]) hst]
        simp [Expr.eval, bundleOfV_bundleV]),
    eval_iteC_eq (b := !koskBundleOk P st.principals st.spkBundles st.opkEntries
        st.advKeys bnd) (by simp [Expr.eval]), st_run_ite]
  by_cases hkosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bnd = true
  on_goal 2 =>
    simp only [hkosk, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [hkosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, st_run_lift_bind, map_bind]
  refine eval_bindV_samp _ _ _ _ _ (eval_sBytes32C _) fun ekASk => ?_
  refine eval_bindV_samp _ _ _ _ _ (eval_sBytes32C _) fun kemCoins => ?_
  set sigPkB := resolveSigPk P st.principals bnd.ikB
  rw [eval_bindV_pure (val := sigPkB) _ _ _ (by
        rw [eval_resolveSigPkCFuel hP nFuel _ _ _
          (by simp [Expr.eval, e2eKeyIndStateToVal, hst_eq]) hst.principals_le]
        simp [Expr.eval, bundleV, sigPkB]),
    eval_bindV_callPrim _ _ _
      (a := (sigPkB, encodeEC bnd.spkB, bnd.spkSig))
      (val := P.sigVerify sigPkB (encodeEC bnd.spkB) bnd.spkSig)
      (by simp [Expr.eval, bundleV]) rfl,
    eval_bindV_callPrim _ _ _
      (a := (sigPkB, encodeKEM bnd.pqspkB, bnd.pqspkSig))
      (val := P.sigVerify sigPkB (encodeKEM bnd.pqspkB) bnd.pqspkSig)
      (by simp [Expr.eval, bundleV]) rfl,
    eval_iteC_eq (b := !(P.sigVerify sigPkB (encodeEC bnd.spkB) bnd.spkSig &&
      P.sigVerify sigPkB (encodeKEM bnd.pqspkB) bnd.pqspkSig)) (by simp [Expr.eval]),
    st_run_ite]
  by_cases hsig :
      (P.sigVerify sigPkB (encodeEC bnd.spkB) bnd.spkSig &&
       P.sigVerify sigPkB (encodeKEM bnd.pqspkB) bnd.pqspkSig) = true
  on_goal 2 =>
    simp only [hsig, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval, bundleV])
        (e2eCryptoOps_eval_kemEncaps_lossless ℓ hP C K bnd.pqspkB kemCoins),
    eval_caseOptV_eq (v? := P.kemEncaps bnd.pqspkB kemCoins) (by simp [Expr.eval])]
  rcases P.kemEncaps bnd.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
  · exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  dsimp only
  rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval])
      (e2eCryptoOps_eval_x25519Base_lossless ℓ hP C K ekASk),
    eval_bindV_callPrim _ _ _
      (by simp [Expr.eval, e2ePrincipalEntryToVal, bundleV])
      (e2eCryptoOps_eval_x25519_lossless ℓ hP C K uEntry.secIKA0 bnd.spkB),
    eval_bindV_callPrim _ _ _ (by simp [Expr.eval, bundleV])
      (e2eCryptoOps_eval_x25519_lossless ℓ hP C K ekASk bnd.ikB),
    eval_bindV_callPrim _ _ _ (by simp [Expr.eval, bundleV])
      (e2eCryptoOps_eval_x25519_lossless ℓ hP C K ekASk bnd.spkB),
    eval_bindV_pure (val := bnd.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) _ _ _ (by
      rw [eval_caseOptV_eq (v? := bnd.opkB?) (by simp [Expr.eval, bundleV])]
      rcases bnd.opkB? with _ | ⟨oid, opkPk⟩
      · simp [eval_retC, Expr.eval]
      · dsimp only
        rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval])
          (e2eCryptoOps_eval_x25519_lossless ℓ hP C K ekASk opkPk)]
        simp [eval_retC, Expr.eval])]
  set secrets := buildSecrets (P.x25519 uEntry.secIKA0 bnd.spkB)
    (P.x25519 ekASk bnd.ikB) (P.x25519 ekASk bnd.spkB)
    (bnd.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
  set drKeyReal := P.hkdfDerive96 secrets
  set hdr : HandshakeHdr :=
    ⟨uEntry.ikAPk, P.x25519Base ekASk, bnd.spkId, bnd.opkB?.map Prod.fst,
     bnd.pqspkId, kemCt⟩
  set honestPeer := isHonestUncorruptedPeer P st.principals bnd.ikB
  set prov := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bnd
  set sessEntry : KeyIndInitiatorEntry S :=
    ⟨sid, honestPeer, bnd.ikB, bnd.spkB, bnd.opkB?.map Prod.snd, bnd.pqspkB,
     prov.1, prov.2.1, prov.2.2, ekASk, honestPeer.isSome, drKeyReal, drKeyReal,
     hdr, false, false⟩
  rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval, secrets])
        (e2eCryptoOps_eval_hkdfDerive96_lossless ℓ hP C K secrets),
    eval_bindV_pure (val := honestPeer) _ _ _ (by
      rw [eval_honestPeerCFuel hP nFuel _ _ _
        (by simp [Expr.eval, e2eKeyIndStateToVal, hst_eq]) hst.principals_le]
      simp [Expr.eval, bundleV, honestPeer]),
    eval_bindV_pure (val := (prov.1, (prov.2.1, prov.2.2))) _ _ _ (by
      rw [eval_checkProvCFuel hP nFuel _ _ _ (by simp [Expr.eval, hst_eq]) hst]
      simp [Expr.eval, bundleOfV_bundleV, prov]),
    eval_letV_eq (val := hdrV hdr) (by
      simp [Expr.eval, e2ePrincipalEntryToVal, bundleV, hdr, hdrV]),
    eval_letV_eq (val := e2eInitiatorEntryToVal sessEntry) (by
      simp [Expr.eval, bundleV, sessEntry, e2eInitiatorEntryToVal, drKeyReal, drKeyV]),
    eval_bindV_pure
      (val := (keyIndPartnerRandKey? P st.respSessions sessEntry).map drKeyV) _ _ _
      (eval_partnerRandKeyCFuel hP nFuel _ _ _
        (by simp [Expr.eval, e2eKeyIndStateToVal, hst_eq]) (by simp [Expr.eval])
        hst.respSessions_le),
    eval_bindV_eq (m := (stepAIface ℓ I₀).liftP (drKeyV <$>
        match keyIndPartnerRandKey? P st.respSessions sessEntry with
        | some k => pure k
        | none => sampleDRKey96)) (by
        rw [eval_caseOptV_eq
          (v? := (keyIndPartnerRandKey? P st.respSessions sessEntry).map drKeyV)
          (by simp [Expr.eval])]
        rcases keyIndPartnerRandKey? P st.respSessions sessEntry with _ | k
        · exact eval_sDrKey96C _
        · simp [eval_retC, Expr.eval])]
  unfold evalHkdfOrRo
  simp only [Bool.not_false, ↓reduceIte, st_run_lift_bind, pure_bind]
  let finish : DRKey → StateT (KeyIndState S) ProbComp KeyIndResponse := fun drKeyRand => do
    set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
    match findHonestPrincipal P st.principals bnd.ikB with
    | some _ => pure (.hdrResp hdr)
    | none => pure (.initUnfreshResp drKeyReal hdr)
  change _ = (stepAIface ℓ I₀).liftP (encKiStepOut <$>
    ((match keyIndPartnerRandKey? P st.respSessions sessEntry with
      | some drKeyRand => finish drKeyRand
      | none => liftM sampleDRKey96 >>= finish).run st))
  rcases keyIndPartnerRandKey? P st.respSessions sessEntry with _ | drKeyRand
  on_goal 1 =>
    simp only [finish, liftP_map, fmap_bind, st_run_lift_bind, st_run_set_bind, map_bind, liftP_bind]
    congr 1
    funext drKeyRand
  on_goal 2 =>
    simp only [finish, map_pure, liftP_pure, pure_bind, st_run_set_bind]
  all_goals
    rw [eval_bindV_pure (val := (findHonestPrincipal P st.principals bnd.ikB).map
            (Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ)))) _ _ _ (by
            rw [eval_findHonestCFuel hP nFuel _ _ _
              (by simp [Expr.eval, e2eKeyIndStateToVal, hst_eq]) hst.principals_le]
            simp [Expr.eval, bundleV]),
      eval_retC]
    simp only [rsE, setSessE, eLet, Expr.eval]
    rw [eval_ieSetRandE _ _ _ sessEntry (by simp [Expr.eval]) drKeyRand (by simp [Expr.eval])]
    rcases hfh : findHonestPrincipal P st.principals bnd.ikB with _ | ⟨_, _⟩
    all_goals
      cases st
      simp [eCaseOpt, Expr.eval, hst_eq, e2eKeyIndStateToVal, drKeyReal, drKeyV]

private theorem eval_initiate_guard (expectOpk : Bool) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (bndE : E2EExpr Γ bundleT)
    (cInit : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ (.prod keyIndRT (e2eKeyIndStateTy ℓ S)))
    (mInit : StateT (KeyIndState S) ProbComp KeyIndResponse)
    (ρ : Env Γ) {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hInit : cInit.eval ρ = (stepAIface ℓ I₀).liftP (encKiStepOut <$> mInit.run st)) :
    (Comp.ite (if expectOpk then isNoneE (bndOpkB bndE) else isSomeE (bndOpkB bndE))
      (.ret (rsE rNoneE (v stV))) cInit).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((if (if expectOpk then (bundleOfV (bndE.eval ρ)).opkB?.isNone
              else (bundleOfV (bndE.eval ρ)).opkB?.isSome) then
            pure .noneResp
          else mInit) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  set bnd := bundleOfV (bndE.eval ρ)
  have hbndE : bndE.eval ρ = bundleV bnd := (bundleV_bundleOfV (bndE.eval ρ)).symm
  cases expectOpk
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, eval_isNoneE, eval_isSomeE,
      bndOpkB, hbndE, bundleV]
    cases bnd.opkB?
    all_goals simp only [Option.isNone, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  · exact hInit
  · apply eval_ret_rNoneE
    simp [Expr.eval, hst_eq]
  · apply eval_ret_rNoneE
    simp [Expr.eval, hst_eq]
  · exact hInit

theorem eval_initiateOpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (iE : E2EExpr Γ (FinT S.N_send_opk)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (initiateOpkBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV uE iE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.initiateOPK (uE.eval ρ) (iE.eval ρ) (bundleOfV (bndE.eval ρ)))).run st)) :=
  eval_initiate_guard true stV bndE _ _ ρ hst_eq
    (by
      simpa only [Expr.eval, sidOfV] using
        eval_initiateCFuel (I₀ := I₀) hP nFuel stV (.inl (.pair uE iE)) uE bndE ρ hst_eq hst)

theorem eval_initiateNoOpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (iE : E2EExpr Γ (FinT S.N_send_no_opk)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (initiateNoOpkBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV uE iE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.initiateNoOPK (uE.eval ρ) (iE.eval ρ) (bundleOfV (bndE.eval ρ)))).run st)) :=
  eval_initiate_guard false stV bndE _ _ ρ hst_eq
    (by
      simpa only [Expr.eval, sidOfV] using
        eval_initiateCFuel (I₀ := I₀) hP nFuel stV (.inr (.inl (.pair uE iE))) uE bndE ρ hst_eq hst)

private abbrev acceptArgsTy (ℓ : ℕ) (S : Setup) (M : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT M))) hdrT

private abbrev seenResTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod .bool (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32)))))

private theorem eval_accept_prefix (hP : WellFormedPrimitivesδ P) (nFuel M nUsed : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (kE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (mE : E2EExpr Γ (FinT M)) (hdrE : E2EExpr Γ hdrT)
    (hdrOkE : E2EExpr (acceptArgsTy ℓ S M :: Γ) .bool)
    (usedE : E2EExpr (acceptArgsTy ℓ S M :: Γ) (.list (.prod .nat (.prod .nat .nat))))
    (ρ : Env Γ) {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st)
    (hdrOk : Bool)
    (hhdrOk : hdrOkE.eval (.cons ((kE.eval ρ, (jE.eval ρ, mE.eval ρ)), hdrE.eval ρ) ρ) = hdrOk)
    (usedList : List (ℕ × ℕ × ℕ))
    (husedEq : usedE.eval (.cons ((kE.eval ρ, (jE.eval ρ, mE.eval ρ)), hdrE.eval ρ) ρ) = usedList)
    (husedLen : usedList.length ≤ nUsed)
    (body :
      Var (.prod .nat e2ePrincipalEntryTy :: .bool :: acceptArgsTy ℓ S M :: Γ)
        (.prod .nat e2ePrincipalEntryTy) →
      Var (.prod (.prod .nat .nat) e2eSpkBundleEntryTy :: .prod .nat e2ePrincipalEntryTy ::
        .bool :: acceptArgsTy ℓ S M :: Γ) (.prod (.prod .nat .nat) e2eSpkBundleEntryTy) →
      Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀)
        (.prod (.prod .nat .nat) e2eSpkBundleEntryTy :: .prod .nat e2ePrincipalEntryTy ::
          .bool :: acceptArgsTy ℓ S M :: Γ)
        (.prod keyIndRT (e2eKeyIndStateTy ℓ S)))
    (mBody : PrincipalEntry → SpkBundleEntry → StateT (KeyIndState S) ProbComp KeyIndResponse)
    (hBody : hdrOk = true → ∀ kIdx kEntry bIdx bEntry,
      (body .zero .zero).eval
        (.cons (bIdx, e2eSpkBundleEntryToVal bEntry)
          (.cons (kIdx, e2ePrincipalEntryToVal kEntry)
            (.cons true (.cons ((kE.eval ρ, (jE.eval ρ, mE.eval ρ)), hdrE.eval ρ) ρ)))) =
        (stepAIface ℓ I₀).liftP (encKiStepOut <$> (mBody kEntry bEntry).run st)) :
    (letV (I := stepAIface ℓ I₀) (.pair (.pair kE (.pair jE mE)) hdrE) fun args =>
      .ite (.not hdrOkE)
        (.ret (rsE rNoneE (v stV)))
        (.ite (eAny nUsed usedE fun x =>
              nat3EqE (v x) (.pair (finValE H_A (.fst (.fst (v args))))
                (.pair (finValE H_A (.fst (.snd (.fst (v args)))))
                       (finValE H_A (.snd (.snd (.fst (v args))))))))
          (.ret (rsE rNoneE (v stV)))
          (bindV (koskSenderOkCFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel (v stV)
              (hdrIkA (.snd (v args)))) fun ksOk =>
            .ite (.not (v ksOk))
              (.ret (rsE rNoneE (v stV)))
              (caseOptV (eFind (min nFuel S.N_id) (stPrin (v stV)) fun p =>
                    natEqE (.fst (v p)) (finValE H_A (.fst (.fst (v args)))))
                (.ret (rsE rNoneE (v stV)))
                (fun kFound =>
                  caseOptV (eFind (min nFuel S.N_spk_tot) (stSpk (v stV)) fun b =>
                        nat2EqE (.fst (v b))
                          (.pair (finValE H_A (.fst (.fst (v args))))
                                 (finValE H_A (.fst (.snd (.fst (v args)))))))
                    (.ret (rsE rNoneE (v stV)))
                    (fun bFound => body kFound bFound)))))).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        (if !hdrOk then (pure .noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st
        else if usedList.contains ((kE.eval ρ).val, (jE.eval ρ).val, (mE.eval ρ).val) then
          (pure .noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st
        else if !koskSenderOk P st.principals st.advKeys (hdrOfV (hdrE.eval ρ)).ikAPk then
          (pure .noneResp : StateT (KeyIndState S) ProbComp KeyIndResponse).run st
        else
          ((do
            let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == (kE.eval ρ).val)
              | return .noneResp
            let some (_, bEntry) := st.spkBundles.find?
                (fun (idx, _) => idx == ((kE.eval ρ).val, (jE.eval ρ).val))
              | return .noneResp
            mBody kEntry bEntry) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st)) := by
  set hdr := hdrOfV (hdrE.eval ρ)
  have hhdrE : hdrE.eval ρ = hdrV hdr := (hdrV_hdrOfV (hdrE.eval ρ)).symm
  rw [eval_letV, eval_iteC_eq (b := !hdrOk) (by simp only [Expr.eval, hhdrOk])]
  by_cases hok : hdrOk = true
  on_goal 2 =>
    simp only [hok, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [eval_iteC_eq (b := usedList.contains ((kE.eval ρ).val, (jE.eval ρ).val, (mE.eval ρ).val)) (by
    simp only [eAny, Expr.eval, husedEq, List.take_of_length_le husedLen, finValE, eval_nat3EqE,
      eval_e2ePureOp, e2ePureOp_eval_finVal, v, ext_refl_wk, ext_step_wk, env_get_zero, env_get_succ]
    exact list_any_eq_contains usedList _)]
  cases hused : usedList.contains ((kE.eval ρ).val, (jE.eval ρ).val, (mE.eval ρ).val)
  on_goal 2 =>
    simp only [↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eval_bindV_pure _ _ _ (eval_koskSenderOkCFuel hP nFuel _ _ _ (by simp [Expr.eval, hst_eq]) hst)]
  simp only [Expr.eval, eval_v_refl, env_get_zero, hdrIkA, hhdrE, hdrV]
  by_cases hks : koskSenderOk P st.principals st.advKeys hdr.ikAPk = true
  on_goal 2 =>
    simp only [hks, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [hks, Bool.not_true, Bool.false_eq_true, ↓reduceIte, caseOptV, eFind, finValE,
    Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval, eval_natEqE, eval_e2ePureOp,
    e2ePureOp_eval_finVal, env_get_zero, env_get_succ, hst_eq, stPrin, e2eKeyIndStateToVal,
    take_map_le _ hst.principals_le]
  rw [assoc_find_eq]
  rcases hkfind : st.principals.find? (fun (idx, _) => idx == (kE.eval ρ).val) with _ | ⟨kIdx, kEntry⟩
  · simp only [hkfind, Option.map]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · simp only [hkfind, Option.map, Prod.map, id, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_finVal,
      eval_nat2EqE, env_get_zero, env_get_succ, hst_eq, stSpk, e2eKeyIndStateToVal,
      take_map_le _ hst.spkBundles_le]
    rw [assoc_find_eq]
    rcases hbfind : st.spkBundles.find? (fun (idx, _) => idx == ((kE.eval ρ).val, (jE.eval ρ).val)) with
      _ | ⟨bIdx, bEntry⟩
    · simp only [hbfind, Option.map]
      exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
    · simp only [hbfind, Option.map, Prod.map, id]
      exact hBody hok kIdx kEntry bIdx bEntry

private theorem eval_accept_tail (hP : WellFormedPrimitivesδ P) (nFuel M : ℕ)
    {Γ Δ : List (Ty (e2eSig ℓ))} [Ext Γ Δ]
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (argsV : Var Δ (acceptArgsTy ℓ S M))
    (kV : Var Δ (.prod .nat e2ePrincipalEntryTy))
    (bV : Var Δ (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))
    (opkSkE : E2EExpr (seenResTy ℓ :: Δ) (.opt (PB 32)))
    (stUpdE : E2EExpr (.opt (.prod .nat e2ePrincipalEntryTy) :: drKeyT :: .opt drKeyT ::
      seenResTy ℓ :: Δ) (e2eKeyIndStateTy ℓ S))
    (rEntE : E2EExpr (.opt (.prod .nat e2ePrincipalEntryTy) :: drKeyT :: .opt drKeyT ::
      seenResTy ℓ :: Δ) (e2eRespEntryTy ℓ S))
    (ρ : Env Δ) {st : KeyIndState S} {k : Fin S.N_id} {j : Fin S.N_recv} {mVal : Fin M}
    {hdr : HandshakeHdr} {kIdx : ℕ} {kEntry : PrincipalEntry} {bIdx : ℕ × ℕ}
    {bEntry : SpkBundleEntry} {opkSk? : Option Bytes}
    (hst_eq : (v (O := e2eOps ℓ P C K decT encT) stV).eval ρ = e2eKeyIndStateToVal st)
    (hargs_eq : (v (O := e2eOps ℓ P C K decT encT) argsV).eval ρ = ((k, (j, mVal)), hdrV hdr))
    (hk_eq : (v (O := e2eOps ℓ P C K decT encT) kV).eval ρ = (kIdx, e2ePrincipalEntryToVal kEntry))
    (hb_eq : (v (O := e2eOps ℓ P C K decT encT) bV).eval ρ = (bIdx, e2eSpkBundleEntryToVal bEntry))
    (hst : stListBounded S nFuel st)
    (hopkSk : ∀ seenPair, opkSkE.eval (.cons seenPair ρ) = opkSk?)
    (hmatch : (hdr.opkId? = none ∧ opkSk? = none) ∨
      (∃ oid osk, hdr.opkId? = some oid ∧ opkSk? = some osk))
    (stUpdated : List (Bytes × DRKey) → KeyIndState S)
    (rEnt : DRKey → KeyIndRespEntry S)
    (hStSess : (stUpdated st.roCache).sessions.length ≤ min nFuel S.N_send_tot)
    (hStUpd : ∀ dk,
      stUpdE.eval (.cons ((findHonestPrincipal P st.principals hdr.ikAPk).map
          (Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ))))
        (.cons (drKeyV dk) (.cons (some (drKeyV dk))
          (.cons (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
            hdr.spkId hdr.ekAPk) ρ)))) = e2eKeyIndStateToVal (stUpdated st.roCache))
    (hREnt : ∀ dk,
      rEntE.eval (.cons ((findHonestPrincipal P st.principals hdr.ikAPk).map
          (Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ))))
        (.cons (drKeyV dk) (.cons (some (drKeyV dk))
          (.cons (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
            hdr.spkId hdr.ekAPk) ρ)))) = e2eRespEntryToVal (rEnt dk)) :
    let seenPair := checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
      hdr.spkId hdr.ekAPk
    (letV (I := stepAIface ℓ I₀)
      (checkSeenEFuel (S := S) H_A nFuel (stSeen (v stV))
        (finValE H_A (.fst (.fst (v argsV))))
        (hdrPqId (.snd (v argsV))) (hdrSpkId (.snd (v argsV))) (hdrEkA (.snd (v argsV))))
      fun seenRes =>
        bindV (acceptKeysC H_A (peSec0 (.snd (v kV))) (beSpkSk (.snd (v bV))) opkSkE
            (bePqSk (.snd (v bV))) (.bool true) (.fst (v seenRes)) (.snd (v argsV))) fun acc? =>
          caseOptV (v acc?)
            (.ret (rsE rNoneE (v stV)))
            (fun drKey =>
              bindV (findHonestCFuel (S := S) H_A nFuel (stPrin (v stV))
                (hdrIkA (.snd (v argsV)))) fun fh =>
              bindV (recordRespCFuel H_A nFuel stUpdE rEntE) fun st2 =>
                .ret (rsE (eCaseOpt (v fh) (rDrKeyE (v drKey)) (fun _ => rAcceptFreshE))
                  (v st2)))).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((do
          let some _ := acceptKeys P
            ⟨kEntry.secIKA0, kEntry.ikAPk, bEntry.spkSk, bEntry.spkPk, opkSk?,
             bEntry.pqspkSk, bEntry.pqspkPk, true, seenPair.1, hdr⟩ | return .noneResp
          let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
          let (drKey, roCache') ← liftM (evalHkdfOrRo false P st.roCache
            (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
              (P.x25519 bEntry.spkSk hdr.ekAPk)
              (opkSk?.map fun osk => P.x25519 osk hdr.ekAPk) ss))
          set (stUpdated roCache')
          recordKeyIndResp S P (rEnt drKey)
          match findHonestPrincipal P st.principals hdr.ikAPk with
          | some _ => return .acceptFreshResp
          | none => return .drKeyResp drKey) :
          StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  dsimp only
  set seenPair := checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId
    hdr.spkId hdr.ekAPk
  rw [eval_letV,
    eval_checkSeenEFuel nFuel _ _ _ _ _ _ (by
      simpa only [Expr.eval, stSeen, e2eKeyIndStateToVal, hst_eq] using hst.seenKyberBaseKeys_le),
    eval_bindV_pure _ _ _ (eval_acceptKeysC hP _ _ _ _ _ _ _ _)]
  simp only [stSeen, e2eKeyIndStateToVal, hst_eq, hargs_eq, hk_eq, hb_eq, finValE,
    eval_e2ePureOp, e2ePureOp_eval_finVal, hdrPqId, hdrSpkId, hdrEkA, peSec0, beSpkSk, bePqSk,
    e2ePrincipalEntryToVal, e2eSpkBundleEntryToVal, hopkSk, eval_v_cons, eval_v_refl, Expr.eval,
    env_get_zero, hdrOfV_hdrV]
  simp only [hdrV]
  have hacc_eq :
      acceptKeys P
        ⟨kEntry.secIKA0, [], bEntry.spkSk, [], opkSk?, bEntry.pqspkSk, [], true, seenPair.1, hdr⟩ =
      acceptKeys P
        ⟨kEntry.secIKA0, kEntry.ikAPk, bEntry.spkSk, bEntry.spkPk, opkSk?,
         bEntry.pqspkSk, bEntry.pqspkPk, true, seenPair.1, hdr⟩ := rfl
  rw [hacc_eq]
  rcases hacc : acceptKeys P
      ⟨kEntry.secIKA0, kEntry.ikAPk, bEntry.spkSk, bEntry.spkPk, opkSk?,
       bEntry.pqspkSk, bEntry.pqspkPk, true, seenPair.1, hdr⟩ with _ | dk
  · rw [eval_caseOptV_eq (v? := none) (by simp [Expr.eval])]
    exact eval_ret_rNoneE (by simp only [eval_v_cons, hst_eq])
  · obtain ⟨ss, hdec, hdk_eq⟩ := acceptKeys_some_matched hacc hmatch
    dsimp only [Option.map] at hdec hdk_eq ⊢
    rw [hdec, eval_caseOptV_eq (v? := some (drKeyV dk)) (by simp [Expr.eval])]
    dsimp only
    rw [eval_bindV_pure
      (val := (findHonestPrincipal P st.principals hdr.ikAPk).map
        (Prod.map id (e2ePrincipalEntryToVal (ℓ := ℓ)))) _ _ _ (by
      rw [eval_findHonestCFuel hP nFuel _ _ _
        (by simp only [Expr.eval, stPrin, eval_v_cons, hst_eq, e2eKeyIndStateToVal])
        hst.principals_le]
      simp only [Expr.eval, hdrIkA, eval_v_cons, hargs_eq, hdrV])]
    unfold evalHkdfOrRo
    simp only [Bool.not_false, ↓reduceIte, st_run_lift_bind, st_run_set_bind, pure_bind, ← hdk_eq]
    rw [st_run_bind, eval_bindV,
      eval_recordRespCFuel hP nFuel _ _ _ (st := stUpdated st.roCache) (hStUpd dk) (r := rEnt dk)
        (hREnt dk) hStSess]
    simp only [liftP_bind, liftP_map, fmap_bind, map_bind]
    congr 1
    funext ⟨_, stFinal⟩
    rcases hfh : findHonestPrincipal P st.principals hdr.ikAPk with _ | ⟨_, _⟩
    all_goals simp [eval_retC, eCaseOpt, Expr.eval]

theorem eval_acceptOpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (kE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (oE : E2EExpr Γ (FinT S.N_opk))
    (hdrE : E2EExpr Γ hdrT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (acceptOpkBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV kE jE oE hdrE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.acceptOPK (kE.eval ρ) (jE.eval ρ) (oE.eval ρ) (hdrOfV (hdrE.eval ρ)))).run st)) := by
  set hdr := hdrOfV (hdrE.eval ρ)
  have hhdrE : hdrE.eval ρ = hdrV hdr := (hdrV_hdrOfV (hdrE.eval ρ)).symm
  set k := kE.eval ρ
  set j := jE.eval ρ
  set o := oE.eval ρ
  unfold acceptOpkBFuel pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind, st_run_ite, Bool.and_assoc]
  refine eval_accept_prefix (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
    hP nFuel S.N_opk (min nFuel S.N_opk_tot) stV kE jE oE hdrE _ _ ρ hst_eq hst _
    (by simp [finValE, eval_e2ePureOp, e2ePureOp_eval_finVal, e2ePureOp_eval_pu32OfNat,
      e2ePureOp_eval_pu32Eq, e2ePureOp_eval_pbytesLen, Expr.eval, hhdrE, hdrV, j, o])
    st.usedRecvOPK (by simp [Expr.eval, hst_eq, e2eKeyIndStateToVal]) hst.usedRecvOPK_le _ _ ?_
  intro hok kIdx kEntry bIdx bEntry
  simp only [caseOptV, eFind, Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval, eval_nat3EqE,
    finValE, eval_e2ePureOp, e2ePureOp_eval_finVal, env_get_zero, env_get_succ, hst_eq, stOpk,
    e2eKeyIndStateToVal, take_map_le _ hst.opkEntries_le]
  rw [assoc_find_eq]
  simp only [show kE.eval ρ = k from rfl, show jE.eval ρ = j from rfl, show oE.eval ρ = o from rfl]
  rcases hofind : st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
    _ | ⟨_, oEntry⟩
  · simp only [hofind, Option.map]
    apply eval_ret_rNoneE
    simp [Expr.eval, hst_eq]
  · simp only [hofind, Option.map, Prod.map, id, Expr.eval, env_get_zero, oeCons,
      e2eOpkEntryToVal, st_run_ite]
    cases hcons : oEntry.consumed
    on_goal 2 =>
      simp only [↓reduceIte]
      apply eval_ret_rNoneE
      simp [Expr.eval, hst_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hopk_id : hdr.opkId? = some (UInt32.ofNat o.val) := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact hok.2.2.1
    set stUpdated : List (Bytes × DRKey) → KeyIndState S := fun rc =>
      { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true })
          else (idx, e))
        usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
        seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val
          hdr.pqspkId hdr.spkId hdr.ekAPk).2
        roCache := rc }
    refine eval_accept_tail (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
      (Δ := .prod (.prod .nat (.prod .nat .nat)) e2eOpkEntryTy ::
        .prod (.prod .nat .nat) e2eSpkBundleEntryTy ::
        .prod .nat e2ePrincipalEntryTy :: .bool :: acceptArgsTy ℓ S S.N_opk :: Γ)
      hP nFuel S.N_opk stV (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ .zero))
      (.succ .zero) _ _ _ _ (j := j) (mVal := o) (kIdx := kIdx) (bIdx := bIdx)
      (by simp [Expr.eval, hst_eq]) (by simp [Expr.eval, hhdrE, k, j, o])
      (by simp [Expr.eval]) (by simp [Expr.eval]) hst (fun _ => by simp [Expr.eval])
      (Or.inr ⟨UInt32.ofNat o.val, oEntry.opkSk, hopk_id, rfl⟩)
      stUpdated
      (fun dk => ⟨.recvOPK k j o, kEntry.ikAPk, bEntry.spkPk, some oEntry.opkPk,
        bEntry.pqspkPk, hdr, (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
        dk, dk, false, false⟩)
      hst.sessions_le ?_ (fun _ => by
        simp [e2eRespEntryToVal, sidV, e2ePrincipalEntryToVal, e2eSpkBundleEntryToVal,
          Expr.eval, hhdrE, k, j, o])
    intro _
    simp only [setAcceptOpkE, eLet, eMap, v, ext_refl_wk, Expr.eval,
      eval_e2ePureOp, e2ePureOp_eval_finVal, eval_nat3EqE, env_get_zero, env_get_succ, hst_eq,
      stSecb, stPrin, stSpk, stSess, stResp, stUsedOpk, stUsedNoOpk, stRo, stAdv,
      e2eKeyIndStateToVal,
      take_map_le (Prod.map id (e2eOpkEntryToVal (ℓ := ℓ))) hst.opkEntries_le, stUpdated]
    rw [assoc_map_upd (e2eOpkEntryToVal (ℓ := ℓ)) st.opkEntries (k.val, j.val, o.val)
      (fun e => { e with consumed := true })]
    intro idx e
    by_cases h : idx = (k.val, j.val, o.val)
    all_goals simp [h, oeSetConsE, Expr.eval, e2eOpkEntryToVal]

theorem eval_acceptNoOpkBFuel (hP : WellFormedPrimitivesδ P) (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (kE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (lE : E2EExpr Γ (FinT S.N_no_opk))
    (hdrE : E2EExpr Γ hdrT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (acceptNoOpkBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV kE jE lE hdrE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.acceptNoOPK (kE.eval ρ) (jE.eval ρ) (lE.eval ρ) (hdrOfV (hdrE.eval ρ)))).run st)) := by
  set hdr := hdrOfV (hdrE.eval ρ)
  have hhdrE : hdrE.eval ρ = hdrV hdr := (hdrV_hdrOfV (hdrE.eval ρ)).symm
  set k := kE.eval ρ
  set j := jE.eval ρ
  set l := lE.eval ρ
  unfold acceptNoOpkBFuel pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind, st_run_ite, Bool.and_assoc]
  refine eval_accept_prefix (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
    hP nFuel S.N_no_opk (min nFuel S.N_no_opk_tot) stV kE jE lE hdrE _ _ ρ hst_eq hst _
    (by
      have hopkN : hdr.opkId?.isNone = (hdr.opkId? == none) := by
        cases hdr.opkId?
        all_goals rfl
      simp only [finValE, eval_isNoneE, eval_natEqE, eval_e2ePureOp, e2ePureOp_eval_finVal,
        e2ePureOp_eval_pu32OfNat, e2ePureOp_eval_pu32Eq, e2ePureOp_eval_pbytesLen, Expr.eval,
        v, ext_refl_wk, env_get_zero, hdrSpkId, hdrPqId, hdrOpkId, hdrIkA, hdrEkA, hhdrE, hdrV,
        hopkN, j])
    st.usedRecvNoOPK (by simp [Expr.eval, hst_eq, e2eKeyIndStateToVal]) hst.usedRecvNoOPK_le _ _ ?_
  intro hok kIdx kEntry bIdx bEntry
  have hopk_id : hdr.opkId? = none := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.2.2.1
  set stUpdated : List (Bytes × DRKey) → KeyIndState S := fun rc =>
    { st with
      usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val
        hdr.pqspkId hdr.spkId hdr.ekAPk).2
      roCache := rc }
  exact eval_accept_tail (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
    hP nFuel S.N_no_opk stV (.succ (.succ (.succ .zero))) (.succ .zero) .zero _ _ _ _
    (j := j) (mVal := l) (kIdx := kIdx) (bIdx := bIdx)
    (by simp [Expr.eval, hst_eq]) (by simp [Expr.eval, hhdrE, k, j, l])
    (by simp [Expr.eval]) (by simp [Expr.eval]) hst (fun _ => rfl) (Or.inl ⟨hopk_id, rfl⟩)
    stUpdated
    (fun dk => ⟨.recvNoOPK k j l, kEntry.ikAPk, bEntry.spkPk, none, bEntry.pqspkPk, hdr,
      (findHonestPrincipal P st.principals hdr.ikAPk).isSome, dk, dk, false, false⟩)
    hst.sessions_le
    (fun _ => by
      simp [finValE, eval_e2ePureOp, e2ePureOp_eval_finVal, Expr.eval, hst_eq, e2eKeyIndStateToVal,
        stUpdated, k, j, l])
    (fun _ => by
      simp [e2eRespEntryToVal, sidV, e2ePrincipalEntryToVal, e2eSpkBundleEntryToVal,
        Expr.eval, hhdrE, k, j, l])

private theorem eval_sid_find_branch (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : SessionId S) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st)
    (onSess : Var (e2eInitiatorEntryTy ℓ S :: sidT S :: Γ) (e2eInitiatorEntryTy ℓ S) →
      Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) (e2eInitiatorEntryTy ℓ S :: sidT S :: Γ)
        (.prod keyIndRT (e2eKeyIndStateTy ℓ S)))
    (onResp : Var (e2eRespEntryTy ℓ S :: sidT S :: Γ) (e2eRespEntryTy ℓ S) →
      Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) (e2eRespEntryTy ℓ S :: sidT S :: Γ)
        (.prod keyIndRT (e2eKeyIndStateTy ℓ S)))
    (mSess : KeyIndInitiatorEntry S → StateT (KeyIndState S) ProbComp KeyIndResponse)
    (mResp : KeyIndRespEntry S → StateT (KeyIndState S) ProbComp KeyIndResponse)
    (hSess : ∀ e, (onSess .zero).eval (.cons (e2eInitiatorEntryToVal e) (.cons (sidV sid) ρ)) =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$> (mSess e).run st))
    (hResp : ∀ r, (onResp .zero).eval (.cons (e2eRespEntryToVal r) (.cons (sidV sid) ρ)) =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$> (mResp r).run st)) :
    (caseOptV
      (eFind (min nFuel S.N_send_tot) (stSess (v stV)) fun e =>
        sidEqE H_A (ieSid (v e)) (v (Γ := sidT S :: Γ) .zero))
      (caseOptV
        (eFind (min nFuel S.N_recv_tot) (stResp (v stV)) fun r =>
          sidEqE H_A (reSid (v r)) (v (Γ := sidT S :: Γ) .zero))
        (.ret (rsE rNoneE (v stV)))
        onResp)
      onSess).eval (.cons (sidV sid) ρ) =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((match st.sessions.find? (fun e => e.sid == sid) with
          | some e => mSess e
          | none =>
            match st.respSessions.find? (fun r => r.sid == sid) with
            | none => pure .noneResp
            | some r => mResp r) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  simp only [caseOptV, eFind, Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval,
    env_get_succ, hst_eq, stSess, e2eKeyIndStateToVal, take_map_le _ hst.sessions_le]
  rw [list_find_sid_eq (e2eInitiatorEntryToVal (ℓ := ℓ)) (ieSid (Expr.var Var.zero)) (·.sid)
    (fun _ _ _ => rfl)]
  rcases hsfind : st.sessions.find? (fun e => e.sid == sid) with _ | e
  · simp only [hsfind, Option.map, Expr.eval, env_get_succ, hst_eq, stResp, e2eKeyIndStateToVal,
      take_map_le _ hst.respSessions_le]
    rw [list_find_sid_eq (e2eRespEntryToVal (ℓ := ℓ)) (reSid (Expr.var Var.zero)) (·.sid)
      (fun _ _ _ => rfl)]
    rcases hrfind : st.respSessions.find? (fun r => r.sid == sid) with _ | r
    · simp only [hrfind, Option.map]
      exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
    · simpa only [hrfind, Option.map] using hResp r
  · simpa only [hsfind, Option.map] using hSess e

private theorem eval_sess_upd_ret (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : SessionId S) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hlen : st.sessions.length ≤ min nFuel S.N_send_tot) (e : KeyIndInitiatorEntry S)
    (keyE : E2EExpr (e2eInitiatorEntryTy ℓ S :: sidT S :: Γ) drKeyT) (key : DRKey)
    (hkey : keyE.eval (.cons (e2eInitiatorEntryToVal e) (.cons (sidV sid) ρ)) = drKeyV key)
    (updE : E2EExpr (e2eInitiatorEntryTy ℓ S :: e2eInitiatorEntryTy ℓ S :: sidT S :: Γ)
      (e2eInitiatorEntryTy ℓ S))
    (upd : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hupd : ∀ x, updE.eval (.cons (e2eInitiatorEntryToVal x)
      (.cons (e2eInitiatorEntryToVal e) (.cons (sidV sid) ρ))) = e2eInitiatorEntryToVal (upd x)) :
    (Comp.ret (I := stepAIface ℓ I₀) (rsE (rDrKeyE keyE)
      (setSessE (v stV) (eMap (min nFuel S.N_send_tot) (stSess (v stV)) fun x =>
        .ite (sidEqE H_A (ieSid (v x)) (v (Γ := sidT S :: Γ) .zero)) updE (v x))))).eval
      (.cons (e2eInitiatorEntryToVal e) (.cons (sidV sid) ρ)) =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((do
          set { st with sessions := st.sessions.map fun (x : KeyIndInitiatorEntry S) =>
            if x.sid == sid then upd x else x }
          pure (.drKeyResp key)) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  simp only [eMap, Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval, env_get_zero, env_get_succ,
    hst_eq, hkey, take_map_le _ hlen, st_run_set_bind, st_run_pure, map_pure, liftP_pure,
    encKiStepOut, keyIndRenc, rsE, rDrKeyE, setSessE, eLet, stSecb, stPrin, stSpk, stOpk, stSess,
    e2eKeyIndStateToVal]
  rw [sid_map_upd (I₀ := I₀) (e2eInitiatorEntryToVal (ℓ := ℓ)) (ieSid (.var .zero)) (·.sid)
    (.var (.succ (.succ .zero))) sid _ (fun _ => rfl) (fun _ => rfl) upd _ hupd]

private theorem eval_resp_upd_ret (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : SessionId S) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hlen : st.respSessions.length ≤ min nFuel S.N_recv_tot) (r : KeyIndRespEntry S)
    (keyE : E2EExpr (e2eRespEntryTy ℓ S :: sidT S :: Γ) drKeyT) (key : DRKey)
    (hkey : keyE.eval (.cons (e2eRespEntryToVal r) (.cons (sidV sid) ρ)) = drKeyV key)
    (updE : E2EExpr (e2eRespEntryTy ℓ S :: e2eRespEntryTy ℓ S :: sidT S :: Γ) (e2eRespEntryTy ℓ S))
    (upd : KeyIndRespEntry S → KeyIndRespEntry S)
    (hupd : ∀ x, updE.eval (.cons (e2eRespEntryToVal x)
      (.cons (e2eRespEntryToVal r) (.cons (sidV sid) ρ))) = e2eRespEntryToVal (upd x)) :
    (Comp.ret (I := stepAIface ℓ I₀) (rsE (rDrKeyE keyE)
      (setRespE (v stV) (eMap (min nFuel S.N_recv_tot) (stResp (v stV)) fun x =>
        .ite (sidEqE H_A (reSid (v x)) (v (Γ := sidT S :: Γ) .zero)) updE (v x))))).eval
      (.cons (e2eRespEntryToVal r) (.cons (sidV sid) ρ)) =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((do
          set { st with respSessions := st.respSessions.map fun (x : KeyIndRespEntry S) =>
            if x.sid == sid then upd x else x }
          pure (.drKeyResp key)) : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  simp only [eMap, Comp.eval, v, ext_refl_wk, ext_step_wk, Expr.eval, env_get_zero, env_get_succ,
    hst_eq, hkey, take_map_le _ hlen, st_run_set_bind, st_run_pure, map_pure, liftP_pure,
    encKiStepOut, keyIndRenc, rsE, rDrKeyE, setRespE, eLet, stSecb, stPrin, stSpk, stOpk, stSess,
    stResp, e2eKeyIndStateToVal]
  rw [sid_map_upd (I₀ := I₀) (e2eRespEntryToVal (ℓ := ℓ)) (reSid (.var .zero)) (·.sid)
    (.var (.succ (.succ .zero))) sid _ (fun _ => rfl) (fun _ => rfl) upd _ hupd]

theorem eval_testBFuel (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (testBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV sidE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.testSession (sidOfV (sidE.eval ρ)))).run st)) := by
  set sid := sidOfV (sidE.eval ρ)
  have hsidE : sidE.eval ρ = sidV sid := (sidV_sidOfV (sidE.eval ρ)).symm
  simp only [testBFuel, letV, Comp.eval, pure_bind, hsidE]
  have htest := eval_isTestableEFuel (S := S) (I₀ := I₀) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nFuel (v (Γ := Γ) stV) (v (Γ := sidT S :: Γ) Var.zero)
    (.cons (sidV sid) ρ) (by simp [Expr.eval, hst_eq]) hst
  simp only [Expr.eval, htest, eval_v_refl, env_get_zero, sidOfV_sidV]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind, st_run_ite]
  by_cases htestable : isKeyIndSessionTestable st sid = true
  on_goal 2 =>
    simp only [htestable, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  simp only [htestable, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine eval_sid_find_branch (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    (I₀ := I₀) nFuel stV sid ρ hst_eq hst _ _ _ _ ?_ ?_
  · intro e
    refine eval_sess_upd_ret (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
      nFuel stV sid ρ hst_eq hst.sessions_le e _ (if st.secb then e.drKeyReal else e.drKeyRand)
      ?_ _ (fun x => { x with tested := true }) ?_
    · cases hsecb : st.secb
      all_goals simp [hsecb, Expr.eval, hst_eq, e2eKeyIndStateToVal, e2eInitiatorEntryToVal]
    · intro x
      simp [ieSetTestedE, Expr.eval, e2eInitiatorEntryToVal]
  · intro r
    refine eval_resp_upd_ret (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
      nFuel stV sid ρ hst_eq hst.respSessions_le r _ (if st.secb then r.drKeyReal else r.drKeyRand)
      ?_ _ (fun x => { x with tested := true }) ?_
    · cases hsecb : st.secb
      all_goals simp [hsecb, Expr.eval, hst_eq, e2eKeyIndStateToVal, e2eRespEntryToVal]
    · intro x
      simp [reSetTestedE, Expr.eval, e2eRespEntryToVal]

theorem eval_revealBFuel (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (revealBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV sidE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.revealSessionKey (sidOfV (sidE.eval ρ)))).run st)) := by
  set sid := sidOfV (sidE.eval ρ)
  have hsidE : sidE.eval ρ = sidV sid := (sidV_sidOfV (sidE.eval ρ)).symm
  simp only [revealBFuel, letV, Comp.eval, pure_bind, hsidE]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind]
  refine eval_sid_find_branch (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (I₀ := I₀) nFuel stV sid ρ hst_eq hst _ _ _ _ ?_ ?_
  · intro e
    rw [eval_iteC_eq (b := e.tested) (by simp [Expr.eval, e2eInitiatorEntryToVal]), st_run_ite]
    cases e.tested
    on_goal 2 =>
      simp only [↓reduceIte]
      apply eval_ret_rNoneE
      simp [Expr.eval, hst_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine eval_sess_upd_ret (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
      nFuel stV sid ρ hst_eq hst.sessions_le e _ e.drKeyReal ?_
      _ (fun x => { x with revealed := true }) ?_
    · simp [Expr.eval, e2eInitiatorEntryToVal]
    · intro x
      simp [ieSetRevE, Expr.eval, e2eInitiatorEntryToVal]
  · intro r
    rw [eval_iteC_eq (b := r.tested) (by simp [Expr.eval, e2eRespEntryToVal]), st_run_ite]
    cases r.tested
    on_goal 2 =>
      simp only [↓reduceIte]
      apply eval_ret_rNoneE
      simp [Expr.eval, hst_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine eval_resp_upd_ret (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (I₀ := I₀)
      nFuel stV sid ρ hst_eq hst.respSessions_le r _ r.drKeyReal ?_
      _ (fun x => { x with revealed := true }) ?_
    · simp [Expr.eval, e2eRespEntryToVal]
    · intro x
      simp [reSetRevE, Expr.eval, e2eRespEntryToVal]

theorem eval_revealSpkBFuel (nFuel : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : stListBounded S nFuel st) :
    (revealSpkBFuel (S := S) (I := stepAIface ℓ I₀) H_A nFuel stV uE jE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk (uE.eval ρ) (jE.eval ρ))).run st)) := by
  simp only [revealSpkBFuel, letV, caseOptV, eFind, eMap, finValE, Comp.eval, v, ext_refl_wk,
    ext_step_wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_finVal, eval_nat2EqE, env_get_zero,
    env_get_succ, pure_bind, hst_eq, stSpk, e2eKeyIndStateToVal, take_map_le _ hst.spkBundles_le]
  set u := uE.eval ρ
  set j := jE.eval ρ
  rw [assoc_find_eq]
  unfold pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl
  simp only [st_run_get_bind]
  rcases hbfind : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with _ | ⟨_, bEntry⟩
  · simp only [hbfind, Option.map]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])
  · simp only [hbfind, Option.map, Prod.map, id, Expr.eval, v, ext_refl_wk, env_get_zero,
      env_get_succ, hst_eq, take_map_le _ hst.spkBundles_le, st_run_set_bind, st_run_pure,
      map_pure, liftP_pure, encKiStepOut, keyIndRenc, rsE, rSpkSkE, setSpkE, eLet, stSecb, stPrin,
      beSpkSk, e2eKeyIndStateToVal, e2eSpkBundleEntryToVal]
    rw [assoc_map_upd (e2eSpkBundleEntryToVal (ℓ := ℓ)) st.spkBundles (u.val, j.val)
      (fun b => { b with revealed := true })]
    intro idx b
    by_cases h : idx = (u.val, j.val)
    all_goals simp [h, beSetRevE, Expr.eval, e2eSpkBundleEntryToVal]

theorem eval_initPrin1KeyB (hP : WellFormedPrimitivesδ P) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (initPrin1KeyB (I := stepAIface ℓ I₀) H_A stV uE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.initPrin (uE.eval ρ))).run st)) := by
  have ⟨hId, _, _, _, _, _⟩ := maxFuel_mins S st
  simpa only [initPrin1KeyB, initPrin1KeyBFuel, hId] using
    eval_initPrin1KeyBFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV uE ρ hst_eq
      hst.toStListBounded

theorem eval_corruptB {Γ} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr Γ (FinT S.N_id)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (corruptB (I := stepAIface ℓ I₀) H_A stV uE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.corruptIK (uE.eval ρ))).run st)) := by
  have ⟨hId, _, _, _, _, _⟩ := maxFuel_mins S st
  simpa only [corruptB, corruptBFuel, hId] using
    eval_corruptBFuel (I₀ := I₀) (KeyIndSetupBounded.maxFuel S st) stV uE ρ hst_eq
      hst.toStListBounded

theorem eval_genSpkB (hP : WellFormedPrimitivesδ P) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (genSpkB (I := stepAIface ℓ I₀) H_A stV uE jE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.genSPK (uE.eval ρ) (jE.eval ρ))).run st)) := by
  have ⟨hId, hSpk, _, _, _, _⟩ := maxFuel_mins S st
  simpa only [genSpkB, genSpkBFuel, hId, hSpk] using
    eval_genSpkBFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV uE jE ρ hst_eq
      hst.toStListBounded

theorem eval_genOpkB (hP : WellFormedPrimitivesδ P) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (oE : E2EExpr Γ (FinT S.N_opk)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (genOpkB (I := stepAIface ℓ I₀) H_A stV uE jE oE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.genOPK (uE.eval ρ) (jE.eval ρ) (oE.eval ρ))).run st)) := by
  have ⟨_, _, hOpk, _, _, _⟩ := maxFuel_mins S st
  simpa only [genOpkB, genOpkBFuel, hOpk] using
    eval_genOpkBFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV uE jE oE ρ hst_eq
      hst.toStListBounded

theorem eval_initiateC (hP : WellFormedPrimitivesδ P) (nAdv : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (sidE : E2EExpr Γ (sidT S))
    (uE : E2EExpr Γ (FinT S.N_id)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) (hadv : st.advKeys.length ≤ nAdv) :
    (initiateC (S := S) (I := stepAIface ℓ I₀) H_A nAdv stV sidE uE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((runKeyIndInitiate false S P (sidOfV (sidE.eval ρ)) (uE.eval ρ)
          (bundleOfV (bndE.eval ρ))).run st)) := by
  have ⟨hId, hSpk, hOpk, hSend, hRecv, _⟩ := maxFuel_mins S st
  rw [← eval_initiateCFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV sidE uE bndE ρ
    hst_eq hst.toStListBounded]
  simp only [initiateC, initiateCFuel, eval_letV, eval_iteC, hSend, hId]
  split_ifs
  · rfl
  · simp only [eval_caseOptV]
    split
    · rfl
    · simp only [eval_bindV]
      congr 1
      · rw [eval_koskBundleOkC (I₀ := I₀) hP nAdv _ _ _ (by simp [Expr.eval, hst_eq]) hst hadv,
            eval_koskBundleOkCFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) _ _ _
              (by simp [Expr.eval, hst_eq]) hst.toStListBounded]
      · funext _
        simp only [resolveSigPkC, resolveSigPkCFuel, honestPeerC, honestPeerCFuel, checkProvC,
          checkProvCFuel, partnerRandKeyC, partnerRandKeyCFuel, findHonestC, findHonestCFuel,
          hId, hSpk, hOpk, hRecv]

theorem eval_initiateOpkB (hP : WellFormedPrimitivesδ P) (nAdv : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (iE : E2EExpr Γ (FinT S.N_send_opk)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) (hadv : st.advKeys.length ≤ nAdv) :
    (initiateOpkB (S := S) (I := stepAIface ℓ I₀) H_A nAdv stV uE iE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.initiateOPK (uE.eval ρ) (iE.eval ρ) (bundleOfV (bndE.eval ρ)))).run st)) :=
  eval_initiate_guard true stV bndE _ _ ρ hst_eq
    (by
      simpa only [Expr.eval, sidOfV] using
        eval_initiateC (I₀ := I₀) hP nAdv stV (.inl (.pair uE iE)) uE bndE ρ hst_eq hst hadv)

theorem eval_initiateNoOpkB (hP : WellFormedPrimitivesδ P) (nAdv : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (uE : E2EExpr Γ (FinT S.N_id))
    (iE : E2EExpr Γ (FinT S.N_send_no_opk)) (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) (hadv : st.advKeys.length ≤ nAdv) :
    (initiateNoOpkB (S := S) (I := stepAIface ℓ I₀) H_A nAdv stV uE iE bndE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.initiateNoOPK (uE.eval ρ) (iE.eval ρ) (bundleOfV (bndE.eval ρ)))).run st)) :=
  eval_initiate_guard false stV bndE _ _ ρ hst_eq
    (by
      simpa only [Expr.eval, sidOfV] using
        eval_initiateC (I₀ := I₀) hP nAdv stV (.inr (.inl (.pair uE iE))) uE bndE ρ hst_eq hst hadv)

theorem eval_acceptOpkB (hP : WellFormedPrimitivesδ P) (nAdv : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (kE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (oE : E2EExpr Γ (FinT S.N_opk))
    (hdrE : E2EExpr Γ hdrT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) (hadv : st.advKeys.length ≤ nAdv) :
    (acceptOpkB (S := S) (I := stepAIface ℓ I₀) H_A nAdv stV kE jE oE hdrE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.acceptOPK (kE.eval ρ) (jE.eval ρ) (oE.eval ρ) (hdrOfV (hdrE.eval ρ)))).run st)) := by
  have ⟨hId, hSpk, hOpk, hSend, hRecv, _⟩ := maxFuel_mins S st
  rw [← eval_acceptOpkBFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV kE jE oE hdrE ρ
    hst_eq hst.toStListBounded]
  simp only [acceptOpkB, acceptOpkBFuel, eval_letV, eval_iteC, hOpk]
  split_ifs
  · rfl
  · rfl
  · simp only [eval_bindV]
    congr 1
    · rw [eval_koskSenderOkC (I₀ := I₀) hP nAdv _ _ _ (by simp [Expr.eval, hst_eq]) hst hadv,
          eval_koskSenderOkCFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) _ _ _
            (by simp [Expr.eval, hst_eq]) hst.toStListBounded]
    · funext _
      simp only [checkSeenE, checkSeenEFuel, findHonestC, findHonestCFuel, recordRespC,
        recordRespCFuel, hId, hSpk, hSend, hRecv]

theorem eval_acceptNoOpkB (hP : WellFormedPrimitivesδ P) (nAdv : ℕ) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (kE : E2EExpr Γ (FinT S.N_id))
    (jE : E2EExpr Γ (FinT S.N_recv)) (lE : E2EExpr Γ (FinT S.N_no_opk))
    (hdrE : E2EExpr Γ hdrT) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) (hadv : st.advKeys.length ≤ nAdv) :
    (acceptNoOpkB (S := S) (I := stepAIface ℓ I₀) H_A nAdv stV kE jE lE hdrE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P
          (.acceptNoOPK (kE.eval ρ) (jE.eval ρ) (lE.eval ρ) (hdrOfV (hdrE.eval ρ)))).run st)) := by
  have ⟨hId, hSpk, _, hSend, hRecv, hNoOpk⟩ := maxFuel_mins S st
  rw [← eval_acceptNoOpkBFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) stV kE jE lE hdrE ρ
    hst_eq hst.toStListBounded]
  simp only [acceptNoOpkB, acceptNoOpkBFuel, eval_letV, eval_iteC, hNoOpk]
  split_ifs
  · rfl
  · rfl
  · simp only [eval_bindV]
    congr 1
    · rw [eval_koskSenderOkC (I₀ := I₀) hP nAdv _ _ _ (by simp [Expr.eval, hst_eq]) hst hadv,
          eval_koskSenderOkCFuel (I₀ := I₀) hP (KeyIndSetupBounded.maxFuel S st) _ _ _
            (by simp [Expr.eval, hst_eq]) hst.toStListBounded]
    · funext _
      simp only [checkSeenE, checkSeenEFuel, findHonestC, findHonestCFuel, recordRespC,
        recordRespCFuel, hId, hSpk, hSend, hRecv]

theorem eval_testB {Γ} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (testB (S := S) (I := stepAIface ℓ I₀) H_A stV sidE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.testSession (sidOfV (sidE.eval ρ)))).run st)) := by
  have ⟨_, _, _, hSend, hRecv, _⟩ := maxFuel_mins S st
  simpa only [testB, testBFuel, isTestableE, isTestableEFuel, hSend, hRecv] using
    eval_testBFuel (I₀ := I₀) (KeyIndSetupBounded.maxFuel S st) stV sidE ρ hst_eq
      hst.toStListBounded

theorem eval_revealB {Γ} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (revealB (S := S) (I := stepAIface ℓ I₀) H_A stV sidE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.revealSessionKey (sidOfV (sidE.eval ρ)))).run st)) := by
  have ⟨_, _, _, hSend, hRecv, _⟩ := maxFuel_mins S st
  simpa only [revealB, revealBFuel, hSend, hRecv] using
    eval_revealBFuel (I₀ := I₀) (KeyIndSetupBounded.maxFuel S st) stV sidE ρ hst_eq
      hst.toStListBounded

theorem eval_revealSpkB {Γ} (stV : Var Γ (e2eKeyIndStateTy ℓ S))
    (uE : E2EExpr Γ (FinT S.N_id)) (jE : E2EExpr Γ (FinT S.N_recv)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st)
    (hst : KeyIndSetupBounded S st) :
    (revealSpkB (S := S) (I := stepAIface ℓ I₀) H_A stV uE jE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.revealSpkSk (uE.eval ρ) (jE.eval ρ))).run st)) := by
  have ⟨_, hSpk, _, _, _, _⟩ := maxFuel_mins S st
  simpa only [revealSpkB, revealSpkBFuel, hSpk] using
    eval_revealSpkBFuel (I₀ := I₀) (KeyIndSetupBounded.maxFuel S st) stV uE jE ρ hst_eq
      hst.toStListBounded

theorem eval_ro1KeyRealB (hP : WellFormedPrimitivesδ P) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (secE : E2EExpr Γ (PB 192)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st) :
    (ro1KeyRealB (S := S) (I := stepAIface ℓ I₀) H_A stV secE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.roQuery (secE.eval ρ))).run st)) := by
  unfold ro1KeyRealB pqxdhKeyIndImpl1KeyReal evalHkdfOrRo
  rw [eval_bindV_callPrim _ _ _ rfl (e2eCryptoOps_eval_hkdfDerive96_lossless ℓ hP C K (secE.eval ρ)),
    eval_retC]
  cases st
  simp [Expr.eval, hst_eq, drKeyV, e2eKeyIndStateToVal]

theorem eval_revealDh1KeyRealB {Γ} (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st) :
    (revealDh1KeyRealB (S := S) (O := e2eOps ℓ P C K decT encT) (I := stepAIface ℓ I₀) stV).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P .revealDhSecrets).run st)) :=
  eval_ret_rNoneE (by simp [Expr.eval, hst_eq])

theorem eval_registerB (hP : WellFormedPrimitivesδ P) {Γ}
    (stV : Var Γ (e2eKeyIndStateTy ℓ S)) (skE : E2EExpr Γ (PB 32)) (ρ : Env Γ)
    {st : KeyIndState S} (hst_eq : ρ.get stV = e2eKeyIndStateToVal st) :
    (registerB (S := S) (I := stepAIface ℓ I₀) H_A stV skE).eval ρ =
      (stepAIface ℓ I₀).liftP (encKiStepOut <$>
        ((pqxdhKeyIndImpl1KeyReal S P (.registerKey (skE.eval ρ))).run st)) := by
  set sk := skE.eval ρ
  unfold registerB pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl registerAdvKey
  rw [eval_letV_eq (val := sk) rfl,
    eval_iteC_eq (b := !(sk.length == 32))
      (by simp [eval_e2ePureOp, e2ePureOp_eval_pbytesLen, Expr.eval])]
  simp only [st_run_get_bind]
  by_cases hlen : sk.length = 32
  · simp only [hlen, beq_self_eq_true, bne_self_eq_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    rw [eval_bindV_callPrim _ _ _ (by simp [Expr.eval])
        (e2eCryptoOps_eval_x25519Base_lossless ℓ hP C K sk), eval_retC]
    cases st
    simp [Expr.eval, hst_eq, e2eKeyIndStateToVal]
  · simp only [beq_eq_false_iff_ne.mpr hlen, bne_iff_ne.mpr hlen, Bool.not_false, ↓reduceIte]
    exact eval_ret_rNoneE (by simp [Expr.eval, hst_eq])

end BranchProofs

/-! ## Zero-target-query bounds -/

section BranchZeroQueries

variable {ℓ : ℕ} {S : Setup} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
  {I : Iface (e2eSig ℓ) T}

@[simp] theorem queriesUB_revealDh1KeyRealB (w : I.Tag → ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) :
    compQueriesUB w (fun _ => 0) (revealDh1KeyRealB (O := O) (I := I) st) = 0 := by
  simp [revealDh1KeyRealB]

variable {H : E2EPqxdhHooks ℓ O I} {w : I.Tag → ℕ}

@[simp] theorem queriesUB_initPrin1KeyB (hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    compQueriesUB w (fun _ => 0) (initPrin1KeyB H st u) = 0 := by
  simp [initPrin1KeyB, queriesUB_sBytes32C hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_initPrin1KeyBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    compQueriesUB w (fun _ => 0) (initPrin1KeyBFuel H nFuel st u) = 0 := by
  simp [initPrin1KeyBFuel, queriesUB_sBytes32C hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_corruptB (_hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    compQueriesUB w (fun _ => 0) (corruptB H st u) = 0 := by simp [corruptB]

@[simp] theorem queriesUB_corruptBFuel (_hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id)) :
    compQueriesUB w (fun _ => 0) (corruptBFuel H nFuel st u) = 0 := by simp [corruptBFuel]

@[simp] theorem queriesUB_genSpkB (hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) :
    compQueriesUB w (fun _ => 0) (genSpkB H st u j) = 0 := by
  simp [genSpkB, queriesUB_sBytes32C hQ, queriesUB_sRandom64C hQ, queriesUB_sKemKeyGenC hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_genSpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) :
    compQueriesUB w (fun _ => 0) (genSpkBFuel H nFuel st u j) = 0 := by
  simp [genSpkBFuel, queriesUB_sBytes32C hQ, queriesUB_sRandom64C hQ, queriesUB_sKemKeyGenC hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_genOpkB (hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) :
    compQueriesUB w (fun _ => 0) (genOpkB H st u j o) = 0 := by
  simp [genOpkB, queriesUB_sBytes32C hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_genOpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) :
    compQueriesUB w (fun _ => 0) (genOpkBFuel H nFuel st u j o) = 0 := by
  simp [genOpkBFuel, queriesUB_sBytes32C hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_initiateC (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S))
    (u : Expr O Γ (FinT S.N_id)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateC H nAdv st sid u bnd) = 0 := by
  simp [initiateC, queriesUB_koskBundleOkC hQ, queriesUB_sBytes32C hQ, queriesUB_sDrKey96C hQ,
    queriesUB_resolveSigPkC hQ, queriesUB_honestPeerC hQ, queriesUB_checkProvC hQ,
    queriesUB_partnerRandKeyC hQ, queriesUB_findHonestC hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_initiateCFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S))
    (u : Expr O Γ (FinT S.N_id)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateCFuel H nFuel st sid u bnd) = 0 := by
  simp [initiateCFuel, queriesUB_koskBundleOkCFuel hQ, queriesUB_sBytes32C hQ, queriesUB_sDrKey96C hQ,
    queriesUB_resolveSigPkCFuel hQ, queriesUB_honestPeerCFuel hQ, queriesUB_checkProvCFuel hQ,
    queriesUB_partnerRandKeyCFuel hQ, queriesUB_findHonestCFuel hQ, hQ.callPrim_q]

@[simp] theorem queriesUB_initiateOpkB (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (i : Expr O Γ (FinT S.N_send_opk)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateOpkB H nAdv st u i bnd) = 0 := by
  simp [initiateOpkB, queriesUB_initiateC hQ]

@[simp] theorem queriesUB_initiateOpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (i : Expr O Γ (FinT S.N_send_opk)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateOpkBFuel H nFuel st u i bnd) = 0 := by
  simp [initiateOpkBFuel, queriesUB_initiateCFuel hQ]

@[simp] theorem queriesUB_initiateNoOpkB (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (i : Expr O Γ (FinT S.N_send_no_opk)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateNoOpkB H nAdv st u i bnd) = 0 := by
  simp [initiateNoOpkB, queriesUB_initiateC hQ]

@[simp] theorem queriesUB_initiateNoOpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (i : Expr O Γ (FinT S.N_send_no_opk)) (bnd : Expr O Γ bundleT) :
    compQueriesUB w (fun _ => 0) (initiateNoOpkBFuel H nFuel st u i bnd) = 0 := by
  simp [initiateNoOpkBFuel, queriesUB_initiateCFuel hQ]

@[simp] theorem queriesUB_acceptOpkB (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) (hdr : Expr O Γ hdrT) :
    compQueriesUB w (fun _ => 0) (acceptOpkB H nAdv st k j o hdr) = 0 := by
  simp [acceptOpkB, queriesUB_koskSenderOkC hQ, queriesUB_acceptKeysC hQ,
    queriesUB_findHonestC hQ, queriesUB_recordRespC hQ]

@[simp] theorem queriesUB_acceptOpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (o : Expr O Γ (FinT S.N_opk)) (hdr : Expr O Γ hdrT) :
    compQueriesUB w (fun _ => 0) (acceptOpkBFuel H nFuel st k j o hdr) = 0 := by
  simp [acceptOpkBFuel, queriesUB_koskSenderOkCFuel hQ, queriesUB_acceptKeysC hQ,
    queriesUB_findHonestCFuel hQ, queriesUB_recordRespCFuel hQ]

@[simp] theorem queriesUB_acceptNoOpkB (hQ : HooksNoTargetQueries H w) (nAdv : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (l : Expr O Γ (FinT S.N_no_opk)) (hdr : Expr O Γ hdrT) :
    compQueriesUB w (fun _ => 0) (acceptNoOpkB H nAdv st k j l hdr) = 0 := by
  simp [acceptNoOpkB, queriesUB_koskSenderOkC hQ, queriesUB_acceptKeysC hQ,
    queriesUB_findHonestC hQ, queriesUB_recordRespC hQ]

@[simp] theorem queriesUB_acceptNoOpkBFuel (hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (k : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) (l : Expr O Γ (FinT S.N_no_opk)) (hdr : Expr O Γ hdrT) :
    compQueriesUB w (fun _ => 0) (acceptNoOpkBFuel H nFuel st k j l hdr) = 0 := by
  simp [acceptNoOpkBFuel, queriesUB_koskSenderOkCFuel hQ, queriesUB_acceptKeysC hQ,
    queriesUB_findHonestCFuel hQ, queriesUB_recordRespCFuel hQ]

@[simp] theorem queriesUB_testB (_hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    compQueriesUB w (fun _ => 0) (testB H st sid) = 0 := by simp [testB]

@[simp] theorem queriesUB_testBFuel (_hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    compQueriesUB w (fun _ => 0) (testBFuel H nFuel st sid) = 0 := by simp [testBFuel]

@[simp] theorem queriesUB_ro1KeyRealB (hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sec : Expr O Γ (PB 192)) :
    compQueriesUB w (fun _ => 0) (ro1KeyRealB H st sec) = 0 := by
  simp [ro1KeyRealB, hQ.callPrim_q]

@[simp] theorem queriesUB_revealB (_hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    compQueriesUB w (fun _ => 0) (revealB H st sid) = 0 := by simp [revealB]

@[simp] theorem queriesUB_revealBFuel (_hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sid : Expr O Γ (sidT S)) :
    compQueriesUB w (fun _ => 0) (revealBFuel H nFuel st sid) = 0 := by simp [revealBFuel]

@[simp] theorem queriesUB_registerB (hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (sk : Expr O Γ (PB 32)) :
    compQueriesUB w (fun _ => 0) (registerB H st sk) = 0 := by
  simp [registerB, hQ.callPrim_q]

@[simp] theorem queriesUB_revealSpkB (_hQ : HooksNoTargetQueries H w) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) :
    compQueriesUB w (fun _ => 0) (revealSpkB H st u j) = 0 := by simp [revealSpkB]

@[simp] theorem queriesUB_revealSpkBFuel (_hQ : HooksNoTargetQueries H w) (nFuel : ℕ) {Γ}
    (st : Var Γ (e2eKeyIndStateTy ℓ S)) (u : Expr O Γ (FinT S.N_id))
    (j : Expr O Γ (FinT S.N_recv)) :
    compQueriesUB w (fun _ => 0) (revealSpkBFuel H nFuel st u j) = 0 := by simp [revealSpkBFuel]

end BranchZeroQueries

end Computational.Proofs.E2E.Dsl.PqxdhSimBranches
