/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import

/-!
# Hoisted Shadow-Indexed Kind-Split Program for Audit-M5 Auth `gdhRecv` (`AuthGapDhKRecvH`)

Untrusted, proof-side only. Defines `a1g2RecvKindProgH`, the hoisted and B5-clamped counterpart
of `a1g2RecvKindProg` (Audit-M5 Arm 4 / Case-A `DH1`-only one-key `Auth` Gap-DH):

* Reuses all 8 non-send/recv arms of `a1g2KindHandleH` via `a1gRecvLiftA1gArm` (using the hoisted
  `a1gArm_genSPKH` and `a1gArm_roRootQueryH`).
* `fgM5RecvSendShadowCH` adds the `sendBundleOkB5E` length guard + `clampBundleB5E` clamp once,
  uses `findHonestHC` / `koskBundleOkPowsHC` / `resolveSigPkHC`, and uses hoisted
  `checkBundleProvExactGdhCH` / `checkBundleSpkHonIdealGdhCH` (so no `pow8` of a wire-supplied
  key sits inside a bounded scan, and every stored key in `se`, `idealE`, and `sendRecs'` has
  constant width `32` / `1568`).
* `fgM5RecvShadowCH` / `fgM5RecvShadowBH` clamps `hdIkAPk` / `hdEkAPk` / `pmEphAPk` to `32` bytes
  after the header length guard, uses `koskSenderOkPowsHC` and `findHonestHC`, and hoists all five
  `pow8` queries plus the `1568`-byte `hdKemCt` guard/clamp out of the `matchIdealAuthHandshake`
  scan (`matchIdealAuthHandshakePreC`).
* Reuses `a1g2RecvKindInit` and `a1g2RecvKindFinish` verbatim.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH

open _root_.SignalPqxdh (Setup QueryBudget authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface gapDhDdhOracle B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (idealAuthSessionTy iasMk iasIkAPk
  iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt iasEphAPk iasSpqrSalt?
  iasDrKey iasRk1 iasCk1_1 sameSaltKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v bindV letV caseOptV findMV anyMV eAny eFind eMap eCaseOpt
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM
  optFst optSnd
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stSecb stUpd
  peSecIKA0 peIkAPk peCorrupted sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk
  aNone aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestHC koskBundleOkPowsHC resolveSigPkHC isAdvPowsC
  fgSimTy fsBase fsL fsRootL fsResp fsPows fsUpd
  q4 mkSecretPosC twoSideC twoSideOptC lookupSpkSkC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy auxSessSliceE auxPutSessSliceE liftGdh1 patchWithShadowC rootPatchWithShadowC
  a1gHaltGuard2E saFgSess saFgCtr saRootSess saRootCtr
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E a1gArm_genSPKH a1gArm_roRootQueryH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  m5RecvExtraTy a1g2RecvShadowStTy iasAdG iasAeadCtG iasMsgPlainWireG sampleMsgKeys80GdhC
  a1gRecvLiftA1gArm a1g2RecvKindInit a1g2RecvKindFinish)

section HoistedHelpers

/-- Clamps every fixed-width byte field of a `preKeyBundleTy` to its canonical byte length
(`32` / `64` / `1568`). Equals `bu` identically whenever `sendBundleOkB5E opk bu = true`
(and `bu.opkB? = none` when `opk = false`). -/
@[expose] def clampBundleB5E {Γ : List (Ty pqSig)}
    (bu : Expr pqxdhOps Γ preKeyBundleTy) : Expr pqxdhOps Γ preKeyBundleTy :=
  buMk
    (.bytesTakeK 32 (buIkB bu))
    (buSpkId bu)
    (.bytesTakeK 32 (buSpkB bu))
    (.bytesTakeK 64 (buSpkSig bu))
    (eCaseOpt (buOpkB bu) .noneE fun o => .someE (.pair (.fst (v o)) (.bytesTakeK 32 (.snd (v o)))))
    (buPqspkId bu)
    (.bytesTakeK 1568 (buPqspkB bu))
    (.bytesTakeK 64 (buPqspkSig bu))

/-- `koskSenderOkPowsC` over `findHonestHC` (hoists `pow8 ik` out of the `stPrin` scan). -/
@[expose] def koskSenderOkPowsHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  letV ik fun ik =>
  bindV (findHonestHC S K st (v ik)) fun f =>
  bindV (isAdvPowsC K pows (v ik)) fun idA =>
  .ret (.boolOr (isSomeE (v f)) (v idA))

/-- Hoisted `checkBundleProvExactGdhC`: uses `findHonestHC` and computes `pow8 (.snd (v o))`
once before scanning `stOpks`. -/
@[expose] def checkBundleProvExactGdhCH (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqGapDhIface Δ (.prod .bool (.prod .bool .bool)) :=
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (buIkB (v bu)))) fun f =>
  caseOptV (v f) (.ret (.pair (.litBool false) (.pair (.litBool false) (.litBool false)))) fun p =>
  letV (.fst (v p)) fun k =>
  letV (eAny F.K_on (stSpks (v st)) fun b =>
    .boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu)))) fun spkH =>
  letV (eAny F.K_on (stSpks (v st)) fun b =>
    .boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.bytesBeq (sbPqspkPk (.snd (v b))) (buPqspkB (v bu)))) fun pqspkH =>
  bindV (caseOptV (buOpkB (v bu)) (.ret (.litBool false)) fun o =>
    bindV (.queryPrimC .pow8 (.snd (v o))) fun p2 =>
    anyMV F.M_dh (stOpks (v st)) fun e =>
      bindV (.queryPrimC .pow8 (oeOpkPk (.snd (v e)))) fun p1 =>
      .ret (.boolAnd (natEq (.fst (.fst (v e))) (v k)) (.bytesBeq (v p1) (v p2)))) fun opkH =>
  .ret (.pair (v spkH) (.pair (v opkH) (v pqspkH)))

/-- Hoisted `checkBundleSpkHonIdealGdhC`: uses `findHonestHC` and computes `pow8 (buSpkB (v bu))`
once before scanning `stSpks`. -/
@[expose] def checkBundleSpkHonIdealGdhCH (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqGapDhIface Δ .bool :=
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (buIkB (v bu)))) fun f =>
  caseOptV (v f) (.ret (.litBool false)) fun p =>
  letV (.fst (v p)) fun k =>
  letV (.snd (v p)) fun pE =>
  bindV (.queryPrimC .pow8 (buSpkB (v bu))) fun p2 =>
  anyMV F.M_dh (stSpks (v st)) fun b =>
    bindV (.queryPrimC .pow8 (sbSpkPk (.snd (v b)))) fun p1 =>
    .ret (.boolAnd (natEq (.fst (.fst (v b))) (v k))
      (.boolOr
        (.boolAnd (peCorrupted (v pE)) (.bytesBeq (v p1) (v p2)))
        (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu)))))

/-- Loop body of hoisted `matchIdealAuthHandshakeC`: compares precomputed `pow8` values
`(pIk1, pPeerIk1, pSpk1, pOpk1?, pEk1)` and pre-clamped `kemLenOk` / `kemCt1568` against stored
ideal session `s`, querying `pow8` only on constant-width stored session keys. -/
@[expose] def matchIdealAuthHandshakePreC
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List (Ty pqSig)}
    (pIk1 : Var Γ₁ (B 32)) (pPeerIk1 : Var Γ₂ (B 32)) (pSpk1 : Var Γ₃ (B 32))
    (pOpk1? : Var Γ₄ (.opt (B 32))) (pEk1 : Var Γ₅ (B 32))
    (pqspkB : Var Γ₆ (B 1568)) (kemLenOk : Var Γ₇ .bool) (kemCt1568 : Var Γ₈ (B 1568))
    (s : Var Γ₉ idealAuthSessionTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ] :
    Comp pqxdhOps pqGapDhIface Δ .bool :=
  bindV (.queryPrimC .pow8 (iasIkAPk (v s))) fun pIk2 =>
  bindV (.queryPrimC .pow8 (iasPeerIkPk (v s))) fun pPeerIk2 =>
  bindV (.queryPrimC .pow8 (iasPeerSpkPk (v s))) fun pSpk2 =>
  bindV (caseOptV (v pOpk1?)
    (caseOptV (iasPeerOpkPk? (v s)) (.ret (.litBool true)) fun _ => .ret (.litBool false))
    fun q1 => caseOptV (iasPeerOpkPk? (v s)) (.ret (.litBool false)) fun pk2 =>
      bindV (.queryPrimC .pow8 (v pk2)) fun q2 =>
      .ret (.bytesBeq (v q1) (v q2))) fun opkOk =>
  bindV (.queryPrimC .pow8 (iasEkAPk (v s))) fun pEk2 =>
  .ret (.boolAnd
    (.boolAnd
      (.boolAnd
        (.boolAnd
          (.boolAnd
            (.boolAnd
              (.bytesBeq (v pIk1) (v pIk2))
              (.bytesBeq (v pPeerIk1) (v pPeerIk2)))
            (.bytesBeq (v pSpk1) (v pSpk2)))
          (v opkOk))
        (.bytesBeq (v pEk1) (v pEk2)))
      (.bytesBeq (v pqspkB) (iasPeerPqspkPk (v s))))
    (.boolAnd (v kemLenOk) (.bytesBeq (v kemCt1568) (iasKemCt (v s)))))

end HoistedHelpers

section HoistedSubroutines

/-- Hoisted and B5-clamped shadow-maintaining M5 `.g4_fn` `send` subroutine. -/
@[expose] def fgM5RecvSendShadowCH (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (saux : Var Γ₂ sessAuxLegTy) (extra : Var Γ₃ m5RecvExtraTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqGapDhIface Δ
      (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
  let retNone : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ'],
      Comp pqxdhOps pqGapDhIface Δ'
        (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
    fun {_ _ _ _} => .ret (.pair aNone (.pair (v sim) (.pair (v saux) (v extra))))
  .iteC (sendGuardE opk (v x)) retNone <|
  .iteC (.boolNot (sendBundleOkB5E opk (.fst (.snd (.snd (v x)))))) retNone <|
  letV (fsBase (v sim)) fun st => letV (fsPows (v sim)) fun pows =>
  letV (.fst (v x)) fun u => letV (.fst (.snd (v x))) fun i =>
  letV (clampBundleB5E (.fst (.snd (.snd (v x))))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then .inl (.pair (v u) (v i)) else .inr (.inl (.pair (v u) (v i)))) fun sid =>
  .iteC (.boolNot (natEq (.bytesLen (v m0)) (.bytesLen (v m1)))) retNone <|
  .iteC (eAny F.K_on (stUsedS (v st)) fun e => sidEq (v e) (v sid)) retNone <|
  caseOptV (eFind F.K_on (stPrin (v st)) fun e => natEq (.fst (v e)) (v u)) retNone fun uE =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (buIkB (v bu)))) fun pp =>
  letV (eCaseOpt (v pp) (.litBool false) fun p => .boolNot (peCorrupted (.snd (v p)))) fun fresh =>
  .iteC (.boolAnd (.boolNot (v fresh)) (.boolNot (.bytesBeq (v m0) (v m1)))) retNone <|
  bindV (Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsHC S F.K_on st pows bu)) fun ok =>
  .iteC (.boolNot (v ok)) retNone <|
  bindV .sampleBytes32C fun ekSk =>
  bindV .sampleBytes32C fun coins =>
  bindV .sampleBytes32C fun ephSk =>
  bindV .sampleBytes32C fun spqrCoins =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkHC S F.K_on st (buIkB (v bu)))) fun spk =>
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
  bindV (checkBundleProvExactGdhCH S F st bu) fun prov =>
  bindV (checkBundleSpkHonIdealGdhCH S F st bu) fun spkHonId =>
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

/-- Closed `[sim, saux, extra, x]` hoisted M5 `send` legacy wrapper. -/
@[expose] def fgM5RecvSendShadowLegCH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqGapDhIface
      [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy))]
      (.prod authRespTy (.prod fgSimTy (.prod sessAuxLegTy m5RecvExtraTy))) :=
  letV (.fst (.var .vz)) fun sim =>
  letV (.fst (.snd (.var (.vs .vz)))) fun saux =>
  letV (.fst (.snd (.snd (.var (.vs (.vs .vz)))))) fun extra =>
  letV (.snd (.snd (.snd (.var (.vs (.vs (.vs .vz))))))) fun x =>
  fgM5RecvSendShadowCH S F opk sim saux extra x

/-- Hoisted shadow-maintaining M5 `.g4_fn` `recv` subroutine (`fgM5RecvShadowC` with
32-byte header/ephemeral clamps, `koskSenderOkPowsHC`, `findHonestHC`, and hoisted
`matchIdealAuthHandshakePreC`). -/
@[expose] def fgM5RecvShadowCH (S : Setup) (F : AuthKindFuels) (opk : Bool)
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
  letV (.bytesTakeK 32 (hdIkAPk (v hdr))) fun ikA32 =>
  letV (.bytesTakeK 32 (hdEkAPk (v hdr))) fun ekA32 =>
  letV (.bytesTakeK 32 (pmEphAPk (v msg))) fun ephA32 =>
  .iteC (eAny F.K_on (if opk then stUsedO (v st) else stUsedN (v st)) fun e => nat3Eq (v e) (v kjo))
    retNone <|
  bindV (Comp.liftChal (C := gapDhDdhOracle)
      (koskSenderOkPowsHC S F.K_on st pows (v ikA32)))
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
      (.pair (hdSpkId (v hdr)) (v ekA32))))) fun kc =>
  bindV (.queryPrimC .isCanonical (v ekA32)) fun can =>
  bindV (.queryPrimC .isCanonical (v ephA32)) fun canE =>
  .iteC (.boolOr (.boolOr (.boolNot (.fst (v kc))) (.boolNot (v can))) (.boolNot (v canE)))
    retNone <|
  bindV (.queryPrimC .kemDecaps (.pair (sbPqspkSk (.snd (v bE))) (hdKemCt (v hdr)))) fun ss? =>
  caseOptV (v ss?) retNone fun ss =>
  bindV (twoSideOptC (eCaseOpt (v oKey) .noneE fun o =>
      .someE (q4 (.litBytes 32 []) (.fst (v o)) (v ekA32) (.snd (v o))))) fun p4 =>
  letV (.snd (v kE)) fun kE' => letV (.snd (v bE)) fun bE' =>
  letV (peIkAPk (v kE')) fun ikBPk =>
  letV (sbSpkPk (v bE')) fun spkBPk =>
  letV (optSnd (v oKey)) fun opkBPk? =>
  letV (sbPqspkPk (v bE')) fun pqspkBPk =>
  bindV (.queryPrimC .pow8 (v ikA32)) fun pIk1 =>
  bindV (.queryPrimC .pow8 (v ikBPk)) fun pPeerIk1 =>
  bindV (.queryPrimC .pow8 (v spkBPk)) fun pSpk1 =>
  bindV (caseOptV (v opkBPk?) (.ret .noneE) fun pk1 =>
      bindV (.queryPrimC .pow8 (v pk1)) fun q1 => .ret (.someE (v q1))) fun pOpk1? =>
  bindV (.queryPrimC .pow8 (v ekA32)) fun pEk1 =>
  letV (natEq (.bytesLen (hdKemCt (v hdr))) (.litNat 1568)) fun kemLenOk =>
  letV (.bytesTakeK 1568 (hdKemCt (v hdr))) fun kemCt1568 =>
  bindV (findMV (min F.K_on S.N_send_tot) (.fst (v extra)) fun s =>
      matchIdealAuthHandshakePreC pIk1 pPeerIk1 pSpk1 pOpk1? pEk1 pqspkBPk kemLenOk kemCt1568 s)
    fun matched? =>
  letV (firstMsgADE (v ikA32) (v ikBPk) (v ephA32) (pmPqMsg (v msg))) fun ad =>
  caseOptV (v matched?)
    (bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (v ikA32) (v spkBPk))) fun p1 =>
     bindV (twoSideC (q4 (.litBytes 32 []) (peSecIKA0 (v kE')) (v ekA32) (v ikBPk))) fun p2 =>
     bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (v ekA32) (v spkBPk))) fun p3 =>
     letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (v ss))))) fun pk =>
     bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dkL =>
     bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (v ephA32) (v spkBPk))) fun posR =>
     bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dkL))) (v posR)
         (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
     letV (fsUpd (v sim) (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut)))) fun simP =>
     letV (.pair (.fst (.snd (.snd (v dkL))))
         (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut))))) fun sauxP =>
     bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (v ikA32))) fun sp =>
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
     bindV (.queryPrimC .pow8 (v ephA32)) fun pEph1 =>
     bindV (.queryPrimC .pow8 (iasEphAPk (v s))) fun pEph2 =>
     .iteC (.boolNot (.bytesBeq (v pEph1) (v pEph2))) retNone <|
     bindV (.queryPrimC (.spqrInitRecv 32 authMaxWireLen)
         (.pair (.snd (.snd (iasDrKey (v s)))) (pmPqMsg (v msg)))) fun spqr? =>
     caseOptV (v spqr?) retNone fun spqr =>
     .iteC (.boolAnd (.boolAnd (sameSaltKeyE (.snd (v spqr)) (iasSpqrSalt? (v s)))
         (.bytesBeq (v ad) (iasAdG (v s))))
         (.bytesBeq (pmAeadCt (v msg)) (iasAeadCtG (v s))))
       (bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (v ikA32))) fun sp =>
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

/-- Closed `[sim, saux, extra, x]` hoisted M5 `recv` legacy wrapper, prepending valid
32-byte-clamped `(bKey, ikA, ekA)` records to `respRecs` before `fgM5RecvShadowCH`. -/
@[expose] def fgM5RecvShadowBH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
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
                          (.pair (.bytesTakeK 32 (hdIkAPk (v hdr)))
                                 (.bytesTakeK 32 (hdEkAPk (v hdr)))))
                   (fsResp (v sim)))
        (fsResp (v sim)))) fun simR =>
  fgM5RecvShadowCH S F opk simR saux extra x

end HoistedSubroutines

section AtomicProgram

/-- Hoisted `send` arm for `a1g2RecvKindProgH`. -/
@[expose] def a1gRecvArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
    (.ret (.pair aNoneAtomicE .v1))
    (.bind
      (liftGdh1 (fgM5RecvSendShadowLegCH S F opk)
        (.pair (.snd (.fst (.fst (.fst .v1))))
          (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
      (.ret (.pair (.fst .v0)
        (.pair
          (.pair
            (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
              (.snd (.fst (.fst .v2))))
            (auxPutSessSliceE (.snd (.fst .v2)) (.fst (.snd (.snd .v0)))))
          (.snd (.snd (.snd .v0)))))))

/-- Hoisted `recv` arm for `a1g2RecvKindProgH`. -/
@[expose] def a1gRecvArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  .ite (a1gHaltGuard2E F.K_on (.fst (.fst (.fst (.fst .v1)))) (.snd (.fst (.fst (.fst .v1)))))
    (.ret (.pair aNoneAtomicE .v1))
    (.bind
      (liftGdh1 (fgM5RecvShadowBH S F opk)
        (.pair (.snd (.fst (.fst (.fst .v1))))
          (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))))
      (.ret (.pair (.fst .v0)
        (.pair
          (.pair
            (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
              (.snd (.fst (.fst .v2))))
            (auxPutSessSliceE (.snd (.fst .v2)) (.snd (.snd .v0))))
          (.snd .v2)))))

/-- Hoisted 12-arm handle for `a1g2RecvKindProgH`: reuses the 8 non-send/recv arms of
`a1g2KindHandleH` via `a1gRecvLiftA1gArm` plus `a1gRecvArm_sendH` / `a1gRecvArm_recvH`. -/
@[expose] def a1g2RecvKindHandleH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gRecvLiftA1gArm (a1gArm_initPrin F))
    (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F))
    (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true)
    (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true)
    (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F))
    (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F))
    (a1gRecvLiftA1gArm (a1gArm_registerKey F))

/-- Hoisted kind-split shadow-indexed `CostedReduction` for the M5 Case-A (`DH1`-only)
one-key `Auth` `GapDhWithSign` reduction (`a1g2RecvKindProg`). -/
@[expose] def a1g2RecvKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ      := a1g2RecvShadowStTy
  init   := a1g2RecvKindInit S b
  handle := a1g2RecvKindHandleH S b
  finish := a1g2RecvKindFinish S b

end AtomicProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
