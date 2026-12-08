/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import

/-!
# Shadow-Indexed Kind-Split `ReductionDsl` Program for One-Key Auth `gdhRecv`

Defines `a1g2RecvKindProg`, the `pqAtomicOps` per-query-kind `CostedReduction` for the Audit M5
Case-A (`DH1`-only, `.g4_fn`) one-key `Auth` Gap-DH reduction `fgAuth1KeyGapDhRecvAdv`.

Reuses all eight non-send/recv arms of `a1g2KindProg` verbatim via `a1gRecvLiftA1gArm` (carrying
`idealSessions` and `sendRecs` unchanged in the extra state slot), and defines the M5 `.g4_fn`
`send` and `recv` arms plus the 4-clause CDH extractor `fgExtractM5RecvK` (checking `advKeyPows`
modulo `pow8`, then `advRoLog`, `sendRecs`, and `respRecs`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv

open _root_.SignalPqxdh (Setup QueryBudget authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface gapDhDdhOracle
  B PSamp)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp compRename tlAuthSigDdh)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy iasMk iasEphAPk
  iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 sameSaltKeyE widenB matchIdealAuthHandshakeC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v bindV letV caseOptV findMV mapMV anyMV eAny eFind eMap eCaseOpt
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM
  bytesEmpty zero32 optFst optSnd
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stSecb stUpd
  peSecIKA0 peIkAPk peCorrupted sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed oeUpd
  buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk
  aNone aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC resolveSigPkC
  fgSimTy a1gRole2Ty a1gParams2Ty gs2Ty a1g2StTy
  fsBase fsL fsRootL fsLog fsResp fsPows fsUpd emptySimE pa2U pa2V
  q4 mkSecretPosC twoSideC twoSideOptC koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
  logScan2C findMap2C respCand2C sampleSpkPair2C)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy
  auxSessSliceE auxPutSessSliceE emptyFgAuthShadowAuxE
  liftGdh1 patchWithShadowC rootPatchWithShadowC a1gHaltGuard2E
  saFgSess saFgCtr saRootSess saRootCtr
  a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey)

section TypesAndHelpers

/-- Extra state carried by `a1g2RecvKindProg`: `(idealSessions, sendRecs)`. -/
abbrev m5RecvExtraTy : Ty pqSig :=
  .prod (.list idealAuthSessionTy) (.list (.prod .nat (B 32)))

/-- Shadow-indexed state type for `a1g2RecvKindProg`. -/
abbrev a1g2RecvShadowStTy : Ty pqAtomicSig :=
  .prod a1g2ShadowStTy (embedTy m5RecvExtraTy)

@[expose] def iasAdG {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B 8318) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))))

@[expose] def iasAeadCtG {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxWireLen) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd s))))))))))))

@[expose] def iasMsgPlainG {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxMsgLen) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd s)))))))))))))

@[expose] def iasMsgPlainWireG {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) :
    Expr pqxdhOps Γ (B authMaxWireLen) :=
  widenB authMaxMsgLen 4096 (iasMsgPlainG s)

@[expose] def sampleMsgKeys80GdhC {Γ : List (Ty pqSig)} :
    Comp pqxdhOps pqGapDhIface Γ _root_.SignalPqxdh.LegacyCosted.msgKeysT :=
  Comp.sample (I := pqGapDhIface) PSamp.msgKeys80 .unit

/-- Variable renaming `[a, b, d]` into `[b, a, c, d]`, polymorphic in `a b c d` so elaboration
does not unfold large `Ty` abbreviations. -/
@[expose] def liftA1gArmRen {a b c d : Ty pqAtomicSig} :
    ∀ {t : Ty pqAtomicSig}, Var [a, b, d] t → Var [b, a, c, d] t
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ .zero) => .succ (.succ (.succ .zero))

/-- Lifts an existing `[qTy, a1g2ShadowStTy, authQueryAtomicTy]` arm of `a1g2KindProg` to
`[qTy, a1g2RecvShadowStTy, authQueryAtomicTy]`, leaving `(idealSessions, sendRecs)` untouched. -/
@[expose] def a1gRecvLiftA1gArm {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  .bind (.ret (.fst .v1))
    (.bind (compRename (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy)
        (c := a1g2RecvShadowStTy) (d := authQueryAtomicTy)) arm)
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.var (.succ (.succ (.succ .zero)))))))))

/-- Exact bundle provenance check over `AuthHandshake.authStateTy` (`checkBundleProvenanceExactPrim`). -/
@[expose] def checkBundleProvExactGdhC (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqGapDhIface Δ (.prod .bool (.prod .bool .bool)) :=
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (buIkB (v bu)))) fun f =>
  caseOptV (v f) (.ret (.pair (.litBool false) (.pair (.litBool false) (.litBool false)))) fun p =>
  letV (.fst (v p)) fun k =>
  letV (eAny F.K_on (stSpks (v st)) fun b =>
    .boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu)))) fun spkH =>
  letV (eAny F.K_on (stSpks (v st)) fun b =>
    .boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.bytesBeq (sbPqspkPk (.snd (v b))) (buPqspkB (v bu)))) fun pqspkH =>
  bindV (caseOptV (buOpkB (v bu)) (.ret (.litBool false)) fun o =>
    anyMV F.M_dh (stOpks (v st)) fun e =>
      bindV (.queryPrimC .pow8 (oeOpkPk (.snd (v e)))) fun p1 =>
      bindV (.queryPrimC .pow8 (.snd (v o))) fun p2 =>
      .ret (.boolAnd (natEq (.fst (.fst (v e))) (v k)) (.bytesBeq (v p1) (v p2)))) fun opkH =>
  .ret (.pair (v spkH) (.pair (v opkH) (v pqspkH)))

/-- Ideal-SPK provenance check over `AuthHandshake.authStateTy` (`checkBundleSpkHonIdealPrim`). -/
@[expose] def checkBundleSpkHonIdealGdhC (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqGapDhIface Δ .bool :=
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (buIkB (v bu)))) fun f =>
  caseOptV (v f) (.ret (.litBool false)) fun p =>
  letV (.fst (v p)) fun k =>
  letV (.snd (v p)) fun pE =>
  anyMV F.M_dh (stSpks (v st)) fun b =>
    bindV (.queryPrimC .pow8 (sbSpkPk (.snd (v b)))) fun p1 =>
    bindV (.queryPrimC .pow8 (buSpkB (v bu))) fun p2 =>
    .ret (.boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.boolOr
        (.boolAnd (peCorrupted (v pE)) (.bytesBeq (v p1) (v p2)))
        (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu)))))

end TypesAndHelpers

section LegacyInitAndSubroutines

/-- Case-A (`DH1`-only) target-principal sampler for `fgAuth1KeyGapDhRecvAdv`. -/
@[expose] def sampleRoleRecv2C (S : Setup) {Δ : List (Ty pqSig)} :
    Comp pqxdhOps pqGapDhIface Δ a1gRole2Ty :=
  if S.N_id = 0 then
    .ret (.inl (.litNat 0))
  else
    bindV (.sampleIndexC S.N_id) fun uT =>
    .ret (.inl (v uT))

@[expose] def fgInitRecv2Dsl (S : Setup) :
    Comp pqxdhOps pqGapDhIface [.prod (B 32) (B 32)] (.prod .unit gs2Ty) :=
  bindV (sampleRoleRecv2C S) fun role =>
  bindV (sampleSpkPair2C S) fun spk? =>
  bindV .sampleBoolC fun secb =>
  let uv : Expr pqxdhOps [.bool, .opt (.prod .nat .nat), a1gRole2Ty, .prod (B 32) (B 32)]
      (.prod (B 32) (B 32)) := .var (.vs (.vs (.vs .vz)))
  .ret (.pair .litUnit (.pair
    (.pair (.fst uv) (.pair (.snd uv) (.pair (v role) (v spk?))))
    (emptySimE (v secb))))

@[expose] def a1g2RecvInitDsl (S : Setup) (K : Nat) :
    Comp pqxdhOps pqSigAndDdhIface [.prod (B 32) (B 32)] (.prod .unit a1g2StTy) :=
  bindV (liftGdhComp (fgInitRecv2Dsl S)) fun r =>
  .ret (.pair .unit (.pair (.snd (v r)) (.litNat (min K (min S.N_spk_tot S.N_recv)))))

/-- Shadow-maintaining M5 `.g4_fn` `send` subroutine (`fgAuthM5RecvSendGdh`). -/
@[expose] def fgM5RecvSendShadowC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (saux : Var Γ₂ sessAuxLegTy) (extra : Var Γ₃ m5RecvExtraTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqGapDhIface Δ
      (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
  letV (fsBase (v sim)) fun st => letV (fsPows (v sim)) fun pows =>
  letV (.fst (v x)) fun u => letV (.fst (.snd (v x))) fun i =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then .inl (.pair (v u) (v i)) else .inr (.inl (.pair (v u) (v i)))) fun sid =>
  let retNone : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ'],
      Comp pqxdhOps pqGapDhIface Δ'
        (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
    fun {_ _ _ _} => .ret (.pair aNone (.pair (v sim) (.pair (v saux) (v extra))))
  .iteC (sendGuardE opk (v x)) retNone <|
  .iteC (.boolNot (natEq (.bytesLen (v m0)) (.bytesLen (v m1)))) retNone <|
  .iteC (eAny F.K_on (stUsedS (v st)) fun e => sidEq (v e) (v sid)) retNone <|
  caseOptV (eFind F.K_on (stPrin (v st)) fun e => natEq (.fst (v e)) (v u)) retNone fun uE =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (buIkB (v bu)))) fun pp =>
  letV (eCaseOpt (v pp) (.litBool false) fun p => .boolNot (peCorrupted (.snd (v p)))) fun fresh =>
  .iteC (.boolAnd (.boolNot (v fresh)) (.boolNot (.bytesBeq (v m0) (v m1)))) retNone <|
  bindV (Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S F.K_on st pows bu)) fun ok =>
  .iteC (.boolNot (v ok)) retNone <|
  bindV .sampleBytes32C fun ekSk =>
  bindV .sampleBytes32C fun coins =>
  bindV .sampleBytes32C fun ephSk =>
  bindV .sampleBytes32C fun spqrCoins =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S F.K_on st (buIkB (v bu)))) fun spk =>
  bindV (.queryPrimC (.sigVerify 33)
      (.pair (v spk) (.pair (encEC (buSpkB (v bu))) (buSpkSig (v bu)))))
    fun v1 =>
  bindV (.queryPrimC (.sigVerify 1569)
      (.pair (v spk) (.pair (encKEM (buPqspkB (v bu))) (buPqspkSig (v bu)))))
    fun v2 =>
  .iteC (.boolNot (.boolAnd (v v1) (v v2))) retNone <|
  bindV (.queryPrimC .kemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc) retNone fun sc =>
  bindV (.queryPrimC .x25519Base (v ekSk)) fun ekPk =>
  bindV (.queryPrimC .x25519Base (v ephSk)) fun ephPk =>
  bindV (checkBundleProvExactGdhC S F st bu) fun prov =>
  bindV (checkBundleSpkHonIdealGdhC S F st bu) fun spkHonId =>
  letV (.boolOr (v fresh) (.boolAnd (isSomeE (v pp)) (.boolAnd (v spkHonId) (.snd (.snd (v prov))))))
    fun isIdeal =>
  letV (.ite (v fresh) (.ite (stSecb (v st)) (v m1) (v m0)) (v m0)) fun msgPlain =>
  .iteC (v isIdeal)
    (bindV .sampleDrKey96C fun drKey =>
     bindV .sampleBytes32C fun rk1 =>
     bindV .sampleBytes32C fun ck10 =>
     bindV .sampleBytes32C fun mkSeed =>
     bindV .sampleBytes32C fun ck11 =>
     bindV (.queryPrimC (.spqrInitSend 32 authMaxWireLen)
         (.pair (.snd (.snd (v drKey))) (v spqrCoins))) fun sp? =>
     caseOptV (v sp?) retNone fun sp =>
     bindV sampleMsgKeys80GdhC fun mk =>
     letV (firstMsgADE (peIkAPk (.snd (v uE))) (buIkB (v bu)) (v ephPk) (.snd (.snd (v sp))))
       fun ad =>
     bindV (.queryPrimC (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
         (.pair (v mk) (.pair (v ad) (v msgPlain)))) fun ct =>
     letV (.pair (hdMk (peIkAPk (.snd (v uE))) (v ekPk) (buSpkId (v bu)) (optFst (buOpkB (v bu)))
         (buPqspkId (v bu)) (.snd (v sc))) (.pair (v ephPk) (.pair (.snd (.snd (v sp))) (v ct))))
       fun wm =>
     letV (seMk (v sid) (buIkB (v bu)) (buSpkB (v bu)) (optSnd (buOpkB (v bu))) (buPqspkB (v bu))
         (.fst (v prov)) (.litBool false) (.snd (.snd (v prov))) (v ekSk) (v ephSk) (v fresh)
         (.boolAnd (v fresh) (.boolNot (.bytesBeq (v m0) (v m1))))) fun se =>
     letV (iasMk (v sid) (peIkAPk (.snd (v uE))) (buIkB (v bu)) (buSpkB (v bu))
         (optSnd (buOpkB (v bu))) (v ekPk) (buPqspkB (v bu)) (.snd (v sc)) (v ephPk)
         (.fst (.snd (v sp))) (.snd (.snd (v sp))) (v ad) (v ct) (v msgPlain)
         (v drKey) (v rk1) (v ck10) (v mkSeed) (v ck11) (v mk)) fun idealE =>
     .ret (.pair (eCaseOpt (v pp)
         (aSendUnfresh (v drKey) (v rk1) (v ck11) (v wm))
         fun _ => aSendFresh (v wm))
       (.pair
         (fsUpd (v sim) (base := stUpd (v st) (sess := .listCons (v se) (stSess (v st)))
             (usedS := .listCons (v sid) (stUsedS (v st)))))
         (.pair (v saux)
           (.pair (.listCons (v idealE) (.fst (v extra))) (.snd (v extra)))))))
    (letV (.listCons (.pair (v u) (buSpkB (v bu))) (.snd (v extra))) fun sendRecs' =>
     bindV (Comp.liftChal (C := gapDhDdhOracle) (lookupSpkSkC S F.K_on st pows (buSpkB (v bu))))
       fun spkSk =>
     bindV (twoSideC (q4 (peSecIKA0 (.snd (v uE))) (v spkSk)
         (peIkAPk (.snd (v uE))) (buSpkB (v bu))))
       fun p1 =>
     bindV (twoSideC (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (buIkB (v bu)))) fun p2 =>
     bindV (twoSideC (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (buSpkB (v bu)))) fun p3 =>
     bindV (twoSideOptC (eCaseOpt (buOpkB (v bu)) .noneE fun o =>
         .someE (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (.snd (v o))))) fun p4 =>
     letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (.fst (v sc)))))) fun pk =>
     bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dr =>
     bindV (.queryPrimC .x25519 (.pair (v ephSk) (buSpkB (v bu)))) fun dhR =>
     bindV (mkSecretPosC (v dhR)) fun posR =>
     bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dr))) (v posR)
         (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
     bindV (.queryPrimC .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
     bindV (.queryPrimC .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
     bindV (.queryPrimC (.spqrInitSend 32 authMaxWireLen)
         (.pair (.snd (.snd (.fst (v dr)))) (v spqrCoins))) fun sp? =>
     caseOptV (v sp?)
       (.ret (.pair aNone (.pair
         (fsUpd (v sim) (fgL := .fst (.snd (v dr))) (rootL := .fst (.snd (v rkOut))))
         (.pair
           (.pair (.fst (.snd (.snd (v dr))))
             (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))
           (.pair (.fst (v extra)) (v sendRecs')))))) fun sp =>
     bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.fst (.snd (v sp))))) fun mk =>
     letV (firstMsgADE (peIkAPk (.snd (v uE))) (buIkB (v bu)) (v ephPk) (.snd (.snd (v sp))))
       fun ad =>
     bindV (.queryPrimC (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
         (.pair (v mk) (.pair (v ad) (v msgPlain)))) fun ct =>
     letV (.pair (hdMk (peIkAPk (.snd (v uE))) (v ekPk) (buSpkId (v bu)) (optFst (buOpkB (v bu)))
         (buPqspkId (v bu)) (.snd (v sc))) (.pair (v ephPk) (.pair (.snd (.snd (v sp))) (v ct))))
       fun wm =>
     letV (seMk (v sid) (buIkB (v bu)) (buSpkB (v bu)) (optSnd (buOpkB (v bu))) (buPqspkB (v bu))
         (.fst (v prov)) (.litBool false) (.snd (.snd (v prov))) (v ekSk) (v ephSk) (v fresh)
         (.boolAnd (v fresh) (.boolNot (.bytesBeq (v m0) (v m1))))) fun se =>
     .ret (.pair (eCaseOpt (v pp)
         (aSendUnfresh (.fst (v dr)) (.fst (.fst (v rkOut))) (v ck11) (v wm))
         fun _ => aSendFresh (v wm))
       (.pair
         (fsUpd (v sim) (base := stUpd (v st) (sess := .listCons (v se) (stSess (v st)))
             (usedS := .listCons (v sid) (stUsedS (v st))))
           (fgL := .fst (.snd (v dr))) (rootL := .fst (.snd (v rkOut))))
         (.pair
           (.pair (.fst (.snd (.snd (v dr))))
             (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))
           (.pair (.fst (v extra)) (v sendRecs'))))))

/-- Closed `[sim, saux, extra, x]` M5 `send` legacy wrapper. -/
@[expose] def fgM5RecvSendShadowLegC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqGapDhIface
      [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy))]
      (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
  letV (.fst (.var .vz)) fun sim =>
  letV (.fst (.snd (.var (.vs .vz)))) fun saux =>
  letV (.fst (.snd (.snd (.var (.vs (.vs .vz)))))) fun extra =>
  letV (.snd (.snd (.snd (.var (.vs (.vs (.vs .vz))))))) fun x =>
  fgM5RecvSendShadowC S F opk sim saux extra x

/-- Shadow-maintaining M5 `.g4_fn` `recv` subroutine (`fgAuthM5RecvOPKGdh` / `fgAuthM5RecvNoOPKGdh`). -/
@[expose] def fgM5RecvShadowC (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (saux : Var Γ₂ sessAuxLegTy) (extra : Var Γ₃ m5RecvExtraTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqGapDhIface Δ (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :=
  letV (fsBase (v sim)) fun st => letV (fsPows (v sim)) fun pows =>
  letV (.snd (.snd (.snd (v x)))) fun msg =>
  letV (pmHdr (v msg)) fun hdr =>
  letV (.pair (.fst (v x)) (.pair (.fst (.snd (v x))) (.fst (.snd (.snd (v x)))))) fun kjo =>
  let retNone : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'],
      Comp pqxdhOps pqGapDhIface Δ' (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :=
    fun {_ _ _} => .ret (.pair aNone (.pair (v sim) (v saux)))
  .iteC (.boolNot (.boolAnd (.boolAnd (.boolAnd (.boolAnd (.boolAnd
      (.u32Beq (hdSpkId (v hdr)) (.u32OfNat (.fst (.snd (v x)))))
      (.u32Beq (hdPqspkId (v hdr)) (.u32OfNat (.fst (.snd (v x))))))
      (optU32Eq (hdOpkId (v hdr))
        (if opk then .someE (.u32OfNat (.fst (.snd (.snd (v x))))) else .noneE)))
      (natEq (.bytesLen (hdIkAPk (v hdr))) (.litNat 32)))
      (natEq (.bytesLen (hdEkAPk (v hdr))) (.litNat 32)))
      (natEq (.bytesLen (pmEphAPk (v msg))) (.litNat 32))))
    retNone <|
  .iteC (eAny F.K_on (if opk then stUsedO (v st) else stUsedN (v st)) fun e => nat3Eq (v e) (v kjo))
    retNone <|
  bindV (Comp.liftChal (C := gapDhDdhOracle)
      (koskSenderOkPowsC S F.K_on st pows (hdIkAPk (v hdr))))
    fun ok =>
  .iteC (.boolNot (v ok)) retNone <|
  caseOptV (eFind F.K_on (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    retNone fun kE =>
  caseOptV (eFind F.K_on (stSpks (v st)) fun e =>
      nat2Eq (.fst (v e)) (.pair (.fst (v x)) (.fst (.snd (v x)))))
    retNone fun bE =>
  bindV (if opk then
      caseOptV (eFind F.K_on (stOpks (v st)) fun e => nat3Eq (.fst (v e)) (v kjo))
          (.ret .noneE) fun oE =>
        .ret (.ite (oeConsumed (.snd (v oE))) .noneE
          (.someE (.someE (.pair (oeOpkSk (.snd (v oE))) (oeOpkPk (.snd (v oE)))))))
    else .ret (.someE .noneE)) fun oChk =>
  caseOptV (v oChk) retNone fun oKey =>
  letV (kyberCheckE F.K_on (stKyb (v st)) (.pair (.fst (v x)) (.pair (hdPqspkId (v hdr))
      (.pair (hdSpkId (v hdr)) (hdEkAPk (v hdr)))))) fun kc =>
  bindV (.queryPrimC .isCanonical (hdEkAPk (v hdr))) fun can =>
  bindV (.queryPrimC .isCanonical (pmEphAPk (v msg))) fun canE =>
  .iteC (.boolOr (.boolOr (.boolNot (.fst (v kc))) (.boolNot (v can))) (.boolNot (v canE)))
    retNone <|
  bindV (.queryPrimC .kemDecaps (.pair (sbPqspkSk (.snd (v bE))) (hdKemCt (v hdr)))) fun ss? =>
  caseOptV (v ss?) retNone fun ss =>
  bindV (twoSideOptC (eCaseOpt (v oKey) .noneE fun o =>
      .someE (q4 (.litBytes 32 []) (.fst (v o)) (hdEkAPk (v hdr)) (.snd (v o))))) fun p4 =>
  letV (.snd (v kE)) fun kE' => letV (.snd (v bE)) fun bE' =>
  letV (peIkAPk (v kE')) fun ikBPk =>
  letV (sbSpkPk (v bE')) fun spkBPk =>
  letV (optSnd (v oKey)) fun opkBPk? =>
  letV (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkPk (v bE')) fun pqspkBPk =>
  bindV (findMV (min F.K_on S.N_send_tot) (.fst (v extra)) fun s =>
      Comp.liftChal (C := gapDhDdhOracle)
        (matchIdealAuthHandshakeC ikBPk spkBPk opkBPk? pqspkBPk hdr s))
    fun matched? =>
  letV (firstMsgADE (hdIkAPk (v hdr)) (v ikBPk) (pmEphAPk (v msg)) (pmPqMsg (v msg))) fun ad =>
  caseOptV (v matched?)
    (bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (hdIkAPk (v hdr)) (v spkBPk))) fun p1 =>
     bindV (twoSideC (q4 (.litBytes 32 []) (peSecIKA0 (v kE')) (hdEkAPk (v hdr)) (v ikBPk))) fun p2 =>
     bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (hdEkAPk (v hdr)) (v spkBPk))) fun p3 =>
     letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (v ss))))) fun pk =>
     bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dkL =>
     bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (pmEphAPk (v msg)) (v spkBPk))) fun posR =>
     bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dkL))) (v posR)
         (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
     letV (fsUpd (v sim) (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut)))) fun simP =>
     letV (.pair (.fst (.snd (.snd (v dkL))))
         (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut))))) fun sauxP =>
     bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (hdIkAPk (v hdr)))) fun sp =>
     .iteC (eCaseOpt (v sp) (.litBool false) fun s => .boolNot (peCorrupted (.snd (v s))))
       (.ret (.pair aNone (.pair (v simP) (v sauxP)))) <|
     bindV (.queryPrimC .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
     bindV (.queryPrimC .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
     bindV (.queryPrimC (.spqrInitRecv 32 authMaxWireLen)
         (.pair (.snd (.snd (.fst (v dkL)))) (pmPqMsg (v msg)))) fun spqr? =>
     caseOptV (v spqr?) (.ret (.pair aNone (.pair (v simP) (v sauxP)))) fun spqr =>
     bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v spqr)))) fun mk =>
     bindV (.queryPrimC (.aeadDec 8318 authMaxWireLen authMaxWireLen)
         (.pair (v mk) (.pair (v ad) (pmAeadCt (v msg))))) fun pt? =>
     caseOptV (v pt?) (.ret (.pair aNone (.pair (v simP) (v sauxP)))) fun pt =>
     letV (if opk then
         stUpd (v st)
           (opks := eMap F.K_on (stOpks (v st)) fun e =>
             .ite (nat3Eq (.fst (v e)) (v kjo))
               (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
           (usedO := .listCons (v kjo) (stUsedO (v st))) (kyb := .snd (v kc))
       else
         stUpd (v st) (usedN := .listCons (v kjo) (stUsedN (v st))) (kyb := .snd (v kc))) fun st' =>
     .ret (.pair (eCaseOpt (v sp)
         (aRecvUnfresh (.fst (v dkL)) (.fst (.fst (v rkOut))) (v ck11) (v pt))
         fun _ => aRecvHonest)
       (.pair (fsUpd (v simP) (base := v st')) (v sauxP))))
    (fun s =>
     bindV (.queryPrimC .pow8 (pmEphAPk (v msg))) fun pEph1 =>
     bindV (.queryPrimC .pow8 (iasEphAPk (v s))) fun pEph2 =>
     .iteC (.boolNot (.bytesBeq (v pEph1) (v pEph2))) retNone <|
     bindV (.queryPrimC (.spqrInitRecv 32 authMaxWireLen)
         (.pair (.snd (.snd (iasDrKey (v s)))) (pmPqMsg (v msg)))) fun spqr? =>
     caseOptV (v spqr?) retNone fun spqr =>
     .iteC (.boolAnd (.boolAnd (sameSaltKeyE (.snd (v spqr)) (iasSpqrSalt? (v s)))
         (.bytesBeq (v ad) (iasAdG (v s))))
         (.bytesBeq (pmAeadCt (v msg)) (iasAeadCtG (v s))))
       (bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (hdIkAPk (v hdr)))) fun sp =>
        letV (if opk then
            stUpd (v st)
              (opks := eMap F.K_on (stOpks (v st)) fun e =>
                .ite (nat3Eq (.fst (v e)) (v kjo))
                  (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
              (usedO := .listCons (v kjo) (stUsedO (v st))) (kyb := .snd (v kc))
          else
            stUpd (v st) (usedN := .listCons (v kjo) (stUsedN (v st))) (kyb := .snd (v kc))) fun st' =>
        .ret (.pair (eCaseOpt (v sp)
            (aRecvUnfresh (iasDrKey (v s)) (iasRk1 (v s)) (iasCk1_1 (v s)) (iasMsgPlainWireG (v s)))
            fun _ => aRecvHonest)
          (.pair (fsUpd (v sim) (base := v st')) (v saux))))
       retNone)

/-- Closed `[sim, saux, extra, x]` M5 `recv` legacy wrapper, prepending valid `(bKey, ikA, ekA)`
records to `respRecs` before `fgM5RecvShadowC`. -/
@[expose] def fgM5RecvShadowB (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqGapDhIface
      [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy))]
      (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :=
  letV (.fst (.var .vz)) fun sim =>
  letV (.fst (.snd (.var (.vs .vz)))) fun saux =>
  letV (.fst (.snd (.snd (.var (.vs (.vs .vz)))))) fun extra =>
  letV (.snd (.snd (.snd (.var (.vs (.vs (.vs .vz))))))) fun x =>
  letV (pmHdr (.snd (.snd (.snd (v x))))) fun hdr =>
  letV (fsUpd (v sim) (resp :=
      .ite (.boolAnd (natEq (.bytesLen (hdIkAPk (v hdr))) (.litNat 32))
                     (natEq (.bytesLen (hdEkAPk (v hdr))) (.litNat 32)))
        (.listCons (.pair (.pair (.fst (v x)) (.fst (.snd (v x))))
                          (.pair (hdIkAPk (v hdr)) (hdEkAPk (v hdr))))
                   (fsResp (v sim)))
        (fsResp (v sim)))) fun simR =>
  fgM5RecvShadowC S F opk simR saux extra x

/-- Send-record `DH1` candidate extractor for `fgExtractM5RecvK` (`initSendRecDh1CandWithPowsGdh`). -/
@[expose] def initSendRecDh1CandK (F : AuthKindFuels)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (spkPows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (rec : Var Γ₃ (.prod .nat (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqGapDhIface Δ (B 32) :=
  bindV (.queryPrimC .pow8 (.snd (v rec))) fun w =>
  letV (eCaseOpt (eFind F.M_dh (v spkPows) fun e =>
        .boolAnd (.boolNot (bytesEmpty (.fst (v e)))) (.bytesBeq (.snd (v e)) (v w)))
      (eCaseOpt (eFind F.K_on (fsPows (v sim)) fun e => .bytesBeq (.snd (v e)) (v w))
        (.litBytes 32 []) fun e => .fst (v e))
      fun e => .fst (v e)) fun spkSk =>
  letV (eCaseOpt (eFind F.K_on (stPrin (fsBase (v sim))) fun e => natEq (.fst (v e)) (.fst (v rec)))
      (.litBytes 32 []) fun e => peIkAPk (.snd (v e))) fun ikA =>
  .queryPrimC .x25519 (.pair (v spkSk) (v ikA))

/-- 4-clause CDH extractor for `a1g2RecvKindProg` (`extractCdhFromAuthM5Recv`). -/
@[expose] def fgExtractM5RecvK (S : Setup) (F : AuthKindFuels) :
    Comp pqxdhOps pqGapDhIface [.prod gs2Ty (.list (.prod .nat (B 32)))] (B 32) :=
  letV (.fst (.fst (.var .vz))) fun pa =>
  letV (.snd (.fst (.var (.vs .vz)))) fun sim =>
  letV (.snd (.var (.vs (.vs .vz)))) fun sendRecs =>
  bindV (.queryPrimC .pow8 (pa2U (v pa))) fun powU =>
  caseOptV (eFind F.K_on (fsPows (v sim)) fun e => .bytesBeq (.snd (v e)) (v powU))
    (bindV (logScan2C F.M_off pa sim 32) fun f =>
     caseOptV (v f)
       (bindV (mapMV F.M_dh (stSpks (fsBase (v sim))) fun e =>
           bindV (.queryPrimC .pow8 (sbSpkPk (.snd (v e)))) fun w =>
           .ret (.pair (sbSpkSk (.snd (v e))) (v w))) fun spkPows =>
        bindV (findMap2C pa F.M_dh (v sendRecs) fun rec =>
            initSendRecDh1CandK F sim spkPows rec) fun f2 =>
        caseOptV (v f2)
          (bindV (findMap2C pa F.M_sess (fsResp (v sim)) fun r =>
              respCand2C S F.K_on sim r (.fst (.snd (v r)))) fun f3 =>
           .ret (eCaseOpt (v f3) zero32 fun z => v z))
          fun z => .ret (v z))
       fun z => .ret (v z))
    (fun hit => .queryPrimC .x25519 (.pair (.fst (v hit)) (pa2V (v pa))))

end LegacyInitAndSubroutines

section AtomicProgram

/-- `send` arm for `a1g2RecvKindProg`: checks target-principal corruption halt guard, then runs
`fgM5RecvSendShadowLegC` via `liftGdh1` and updates `(sim, aux, extra)`. -/
@[expose] def a1gRecvArm_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
    (.ret (.pair aNoneAtomicE .v1))
    (.bind
      (liftGdh1 (fgM5RecvSendShadowLegC S F opk)
        (.pair (.snd (.fst (.fst (.fst .v1))))
          (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
      (.ret (.pair (.fst .v0)
        (.pair
          (.pair
            (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
              (.snd (.fst (.fst .v2))))
            (auxPutSessSliceE (.snd (.fst .v2)) (.fst (.snd (.snd .v0)))))
          (.snd (.snd (.snd .v0)))))))

/-- `recv` arm for `a1g2RecvKindProg`: checks target-principal corruption halt guard, then runs
`fgM5RecvShadowB` via `liftGdh1` and updates `(sim, aux)` while preserving `extra`. -/
@[expose] def a1gRecvArm_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
    (.ret (.pair aNoneAtomicE .v1))
    (.bind
      (liftGdh1 (fgM5RecvShadowB S F opk)
        (.pair (.snd (.fst (.fst (.fst .v1))))
          (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
      (.ret (.pair (.fst .v0)
        (.pair
          (.pair
            (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
              (.snd (.fst (.fst .v2))))
            (auxPutSessSliceE (.snd (.fst .v2)) (.snd (.snd .v0))))
          (.snd .v2)))))

@[expose] def a1g2RecvKindInit (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)]
      (.prod .unit a1g2RecvShadowStTy) :=
  .bind (mapComp tlAuthSigDdh (a1g2RecvInitDsl S b.q_total))
    (.ret (.pair (.fst .v0)
      (.pair (.pair (.snd .v0) emptyFgAuthShadowAuxE) (.pair .nil .nil))))

@[expose] def a1g2RecvKindHandle (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gRecvLiftA1gArm (a1gArm_initPrin F))
    (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPK F))
    (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_send S F true)
    (a1gRecvArm_send S F false)
    (a1gRecvArm_recv S F true)
    (a1gRecvArm_recv S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F))
    (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F))
    (a1gRecvLiftA1gArm (a1gArm_registerKey F))

@[expose] def a1g2RecvKindFinish (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2RecvShadowStTy, .bool] (PB 32) :=
  let F := AuthKindFuels.ofBudget S b
  liftGdh1 (fgExtractM5RecvK S F) (.pair (.fst (.fst (.fst .v0))) (.snd (.snd .v0)))

/-- Kind-split shadow-indexed `CostedReduction` for the M5 Case-A (`DH1`-only) one-key `Auth`
`GapDhWithSign` reduction `fgAuth1KeyGapDhRecvAdv`. -/
@[expose] def a1g2RecvKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ      := a1g2RecvShadowStTy
  init   := a1g2RecvKindInit S b
  handle := a1g2RecvKindHandle S b
  finish := a1g2RecvKindFinish S b

end AtomicProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
