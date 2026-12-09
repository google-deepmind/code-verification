/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist -- proof-setup: allow-public-import

/-!
# Hoisted Shadow-Index One-Key `Auth` `GapDhWithSign` / `GapSigEufCma` Programs (E8 lane A2)

`a1g2KindProgH` and `a1s2KindProgH` are `a1g2KindProg` / `a1s2KindProg` with the two send arms
replaced by hoisted copies:

* `fgSend2ShadowCH` uses `findHonestHC`, `koskBundleOkPowsHC` and `resolveSigPkHC`, so no `pow8`
  on a wire-supplied bundle key sits inside a `K_on`-bounded scan;
* `a1sSendCheckLegCH` uses `extractHC` (via `honestPeerHC`).

Every other arm, `init` and `finish` are reused verbatim. The finish-side `pow8 (sePeerSpk s)` of
`initDh1Cand2C` runs once per stored session (each stored blob is processed once per run), so it
is not a per-step re-scan and is left unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH

open _root_.SignalPqxdh (authMaxMsgLen authMaxWireLen authMaxAdLen)
open _root_.SignalPqxdh (Setup QueryBudget authSpec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface gapDhDdhOracle sigAndDdhOracle B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy preKeyBundleTy fgPosTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV eAny eFind eCaseOpt eCaseSum
  natEq nat2Eq sidEq isSomeE sendGuardE firstMsgADE encEC encKEM optFst optSnd
  stPrin stSpks stSess stUsedS stSecb stUpd
  peSecIKA0 peIkAPk peSecIKAsign peCorrupted sbMk sbSpkPk sbPqspkPk
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk seMk aNone aBundle aSendFresh aSendUnfresh
  fgSimTy sendQTy a1gParams2Ty a1sStTy a1sRS
  fsBase fsL fsRootL fsPows fsUpd pa2U pa2V pa2Role pa2TS q4 mkSecretPosC twoSideC twoSideOptC lookupSpkSkC
  a1sG a1sTp a1sTpk a1sMk a1sBase
  findHonestHC koskBundleOkPowsHC resolveSigPkHC extractHC
)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.ReductionDsl.Expr (litBytes)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy exprRename)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlSearchPair32C avlInsertAtPathC
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRespAtomicTy aNoneAtomicE
  aRootKdfAtomicE
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
  auxSessSliceE auxPutSessSliceE liftCs1 liftGdh0 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
  sampleRootPair64LegC rootSessScanC simPrependRootE
  patchWithShadowC rootPatchWithShadowC
  a1gWrapCoreArm a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv
  a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey
  a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sDelegateCoreArm a1sWrapNonSendArm
  a1sArm_initPrin a1sArm_corrupt a1sArm_genOPK a1sArm_recv
  a1sArm_roQuery a1sArm_revealDh a1sArm_registerKey
  a1g2KindInit a1g2KindFinish a1s2KindInit a1s2KindFinish
)

/-- B5 wire-length guard for `fgSend2ShadowCH` on bundle `bu`. -/
@[expose] def sendBundleOkB5E {Γ : List (Ty pqSig)} (opk : Bool)
    (bu : Expr pqxdhOps Γ preKeyBundleTy) : Expr pqxdhOps Γ .bool :=
  .boolAnd
    (.boolAnd
      (.boolAnd
        (.boolAnd
          (.boolAnd
            (natEq (.bytesLen (buIkB bu)) (.litNat 32))
            (natEq (.bytesLen (buSpkB bu)) (.litNat 32)))
          (if opk then
             eCaseOpt (buOpkB bu) (.litBool false) fun o =>
               natEq (.bytesLen (.snd (v o))) (.litNat 32)
           else .litBool true))
        (natEq (.bytesLen (buPqspkB bu)) (.litNat 1568)))
      (natEq (.bytesLen (buSpkSig bu)) (.litNat 64)))
    (natEq (.bytesLen (buPqspkSig bu)) (.litNat 64))

/-- `fgGenSpk2C` with `bytesTakeK` clamps before `encEC` / `encKEM` in `sigSign`. -/
@[expose] def fgGenSpk2CH (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqGapDhIface Δ (.prod authRespTy fgSimTy) :=
  letV (fsBase (v sim)) fun st =>
  .iteC (eAny K (stSpks (v st)) fun e => nat2Eq (.fst (v e)) (v x)) (.ret (.pair aNone (v sim))) <|
  caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (.pair aNone (v sim))) fun uE =>
  letV (eCaseOpt (pa2TS (v pa)) (.litBool false) fun bPair => nat2Eq (v x) (v bPair)) fun isT =>
  bindV .sampleBytes32C fun skRaw =>
  bindV (.queryPrimC .x25519Base (v skRaw)) fun pkRaw =>
  letV (.ite (v isT) (.litBytes 32 []) (v skRaw)) fun spkSk =>
  letV (.ite (v isT) (pa2V (v pa)) (v pkRaw)) fun spkPk =>
  bindV .sampleRandom64C fun r1 =>
  bindV (.queryPrimC (.sigSign 33)
      (.pair (peSecIKAsign (.snd (v uE)))
        (.pair (encEC (.bytesTakeK 32 (v spkPk))) (v r1))))
    fun sig1 =>
  bindV .sampleRandom64C fun seed =>
  bindV (.queryPrimC .kemKeyGen (v seed)) fun kp =>
  bindV .sampleRandom64C fun r2 =>
  bindV (.queryPrimC (.sigSign 1569) (.pair (peSecIKAsign (.snd (v uE)))
    (.pair (encKEM (.bytesTakeK 1568 (.fst (v kp)))) (v r2)))) fun sig2 =>
  .ret (.pair (aBundle (buMk (peIkAPk (.snd (v uE))) (.u32OfNat (.snd (v x))) (v spkPk)
      (v sig1) .noneE (.u32OfNat (.snd (v x))) (.fst (v kp)) (v sig2)))
    (fsUpd (v sim) (base := stUpd (v st) (spks := .listCons (.pair (v x) (sbMk (v spkSk) (v spkPk)
      (v sig1) (.snd (v kp)) (.fst (v kp)) (v sig2) (.litBool false))) (stSpks (v st))))))

/-- `a1gGenSpk2C` with `bytesTakeK` clamps before `encEC` / `encKEM` in `sigChalQ_dsl`. -/
@[expose] def a1gGenSpk2CH (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (sigB : Var Γ₃ .nat)
    (x : Var Γ₄ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqSigAndDdhIface Δ (.prod authRespTy (.prod fgSimTy .nat)) :=
  letV (fsBase (v sim)) fun st =>
  .iteC (eAny K (stSpks (v st)) fun e => nat2Eq (.fst (v e)) (v x))
    (.ret (.pair aNone (.pair (v sim) (v sigB)))) <|
  caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (.pair aNone (.pair (v sim) (v sigB)))) fun uE =>
  .iteC (natEq (v sigB) (.litNat 0)) (.ret (.pair aNone (.pair (v sim) (v sigB)))) <|
  letV (eCaseOpt (pa2TS (v pa)) (.litBool false) fun bPair => nat2Eq (v x) (v bPair)) fun isT =>
  bindV .sampleBytes32C fun skRaw =>
  bindV (.queryPrimC .x25519Base (v skRaw)) fun pkRaw =>
  letV (.ite (v isT) (.litBytes 32 []) (v skRaw)) fun spkSk =>
  letV (.ite (v isT) (pa2V (v pa)) (v pkRaw)) fun spkPk =>
  bindV (sigChalQ_dsl 33 (encEC (.bytesTakeK 32 (v spkPk)))) fun sig1 =>
  bindV .sampleRandom64C fun seed =>
  bindV (.queryPrimC .kemKeyGen (v seed)) fun kp =>
  bindV (sigChalQ_dsl 1569 (encKEM (.bytesTakeK 1568 (.fst (v kp))))) fun sig2 =>
  .ret (.pair (aBundle (buMk (peIkAPk (.snd (v uE))) (.u32OfNat (.snd (v x))) (v spkPk)
      (v sig1) .noneE (.u32OfNat (.snd (v x))) (.fst (v kp)) (v sig2)))
    (.pair
      (fsUpd (v sim) (base := stUpd (v st) (spks := .listCons (.pair (v x) (sbMk (v spkSk)
        (v spkPk) (v sig1) (.snd (v kp)) (.fst (v kp)) (v sig2) (.litBool false)))
        (stSpks (v st)))))
      (.sub (v sigB) (.litNat 1))))

/-- Hoisted `a1gGenSpk2LegC` with `bytesTakeK` clamps before `encEC` / `encKEM`. -/
@[expose] def a1gGenSpk2LegCH (F : AuthKindFuels) :
    Comp pqxdhOps pqSigAndDdhIface
      [.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))]
      (.prod authRespTy (.prod fgSimTy .nat)) :=
  let inp : Var [.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))]
      (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))) := .vz
  letV (.fst (v inp)) fun pa =>
  letV (.fst (.snd (v inp))) fun sim =>
  letV (.fst (.snd (.snd (v inp)))) fun sigB =>
  letV (.snd (.snd (.snd (v inp)))) fun x =>
  .iteC (eCaseSum (pa2Role (v pa)) (fun uT => natEq (.fst (v x)) (v uT)) (fun _ => .litBool false))
    (a1gGenSpk2CH F.K_on pa sim sigB x)
    (bindV (liftGdhComp (fgGenSpk2CH F.K_on pa sim x)) fun r =>
      .ret (.pair (.fst (v r)) (.pair (.snd (v r)) (v sigB))))

/-- Alias for the `a1s` `genSPK` leg (shared with `a1gGenSpk2LegCH`). -/
abbrev a1sGenSpk2LegCH := a1gGenSpk2LegCH

/-- `fgSend2ShadowC` with B5 bundle length guard, `bytesTakeK` clamps, and hoisted
`findHonestHC` / `koskBundleOkPowsHC` / `resolveSigPkHC`. -/
@[expose] def fgSend2ShadowCH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqGapDhIface
      [.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))]
      (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :=
  let inp : Var [.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))]
      (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))) := .vz
  letV (.fst (v inp)) fun pa =>
  letV (.fst (.snd (v inp))) fun sim =>
  letV (.fst (.snd (.snd (v inp)))) fun saux =>
  letV (.snd (.snd (.snd (v inp)))) fun x =>
  .iteC (sendGuardE opk (v x)) (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  .iteC (.boolNot (sendBundleOkB5E opk (.fst (.snd (.snd (v x))))))
    (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  letV (fsBase (v sim)) fun st => letV (fsPows (v sim)) fun pows =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then .inl (.pair (.fst (v x)) (.fst (.snd (v x))))
    else .inr (.inl (.pair (.fst (v x)) (.fst (.snd (v x)))))) fun sid =>
  .iteC (.boolNot (natEq (.bytesLen (v m0)) (.bytesLen (v m1))))
    (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  .iteC (eAny F.K_on (stUsedS (v st)) fun e => sidEq (v e) (v sid))
    (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  caseOptV (eFind F.K_on (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (.pair aNone (.pair (v sim) (v saux)))) fun uE =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestHC S F.K_on st (buIkB (v bu)))) fun pp =>
  letV (eCaseOpt (v pp) (.litBool false) fun p => .boolNot (peCorrupted (.snd (v p))))
    fun fresh =>
  .iteC (.boolAnd (.boolNot (v fresh)) (.boolNot (.bytesBeq (v m0) (v m1))))
    (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  bindV (Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsHC S F.K_on st pows bu)) fun ok =>
  .iteC (.boolNot (v ok)) (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  letV (eCaseSum (pa2Role (v pa)) (fun _ => .litBool false) fun s =>
      eCaseSum (v s)
        (fun p => if opk then nat2Eq (.pair (.fst (v x)) (.fst (.snd (v x)))) (v p) else .litBool false)
        (fun p => if opk then .litBool false else nat2Eq (.pair (.fst (v x)) (.fst (.snd (v x)))) (v p)))
    fun isT =>
  bindV .sampleBytes32C fun ekRaw =>
  bindV .sampleBytes32C fun coins =>
  bindV .sampleBytes32C fun ephSk =>
  bindV .sampleBytes32C fun spqrCoins =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkHC S F.K_on st (buIkB (v bu)))) fun spk =>
  bindV (.queryPrimC (.sigVerify 33)
      (.pair (v spk) (.pair (encEC (.bytesTakeK 32 (buSpkB (v bu)))) (buSpkSig (v bu)))))
    fun v1 =>
  bindV (.queryPrimC (.sigVerify 1569)
      (.pair (v spk) (.pair (encKEM (.bytesTakeK 1568 (buPqspkB (v bu)))) (buPqspkSig (v bu)))))
    fun v2 =>
  .iteC (.boolNot (.boolAnd (v v1) (v v2))) (.ret (.pair aNone (.pair (v sim) (v saux)))) <|
  bindV (.queryPrimC .kemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc) (.ret (.pair aNone (.pair (v sim) (v saux)))) fun sc =>
  bindV (.queryPrimC .x25519Base (v ekRaw)) fun ekPkRaw =>
  letV (.ite (v isT) (litBytes 32 []) (v ekRaw)) fun ekSk =>
  letV (.ite (v isT) (pa2U (v pa)) (v ekPkRaw)) fun ekPk =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (lookupSpkSkC S F.K_on st pows (buSpkB (v bu))))
    fun spkSk =>
  bindV (twoSideC (q4 (peSecIKA0 (.snd (v uE))) (v spkSk)
      (peIkAPk (.snd (v uE))) (buSpkB (v bu))))
    fun p1 =>
  bindV (twoSideC (q4 (v ekSk) (litBytes 32 []) (v ekPk) (buIkB (v bu)))) fun p2 =>
  bindV (twoSideC (q4 (v ekSk) (litBytes 32 []) (v ekPk) (buSpkB (v bu)))) fun p3 =>
  bindV (twoSideOptC (eCaseOpt (buOpkB (v bu)) .noneE fun o =>
      .someE (q4 (v ekSk) (litBytes 32 []) (v ekPk) (.snd (v o))))) fun p4 =>
  letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (.fst (v sc)))))) fun pk =>
  bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dr =>
  bindV (.queryPrimC .x25519Base (v ephSk)) fun ephPk =>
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
      (.pair (.fst (.snd (.snd (v dr))))
        (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))))) fun sp =>
  bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.fst (.snd (v sp))))) fun mk =>
  letV (firstMsgADE (peIkAPk (.snd (v uE))) (buIkB (v bu)) (v ephPk) (.snd (.snd (v sp))))
    fun ad =>
  bindV (.queryPrimC (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) (.pair (v mk) (.pair (v ad)
      (.ite (v fresh) (.ite (stSecb (v st)) (v m1) (v m0)) (v m0))))) fun ct =>
  letV (.pair (hdMk (peIkAPk (.snd (v uE))) (v ekPk) (buSpkId (v bu)) (optFst (buOpkB (v bu)))
      (buPqspkId (v bu)) (.snd (v sc))) (.pair (v ephPk) (.pair (.snd (.snd (v sp))) (v ct))))
    fun wm =>
  letV (eCaseOpt (v pp) (.pair (.litBool false) (.litBool false)) fun p =>
      .pair (eAny F.K_on (stSpks (v st)) fun b => .boolAnd (natEq (.fst (.fst (v b))) (.fst (v p)))
          (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu))))
        (eAny F.K_on (stSpks (v st)) fun b => .boolAnd (natEq (.fst (.fst (v b))) (.fst (v p)))
          (.bytesBeq (sbPqspkPk (.snd (v b))) (buPqspkB (v bu))))) fun hon =>
  letV (seMk (v sid) (buIkB (v bu)) (buSpkB (v bu)) (optSnd (buOpkB (v bu))) (buPqspkB (v bu))
      (.fst (v hon)) (.litBool false) (.snd (v hon)) (v ekSk) (v ephSk) (v fresh)
      (.boolAnd (v fresh) (.boolNot (.bytesBeq (v m0) (v m1))))) fun se =>
  .ret (.pair (eCaseOpt (v pp)
      (aSendUnfresh (.fst (v dr)) (.fst (.fst (v rkOut))) (v ck11) (v wm))
      fun _ => aSendFresh (v wm))
    (.pair
      (fsUpd (v sim) (base := stUpd (v st) (sess := .listCons (v se) (stSess (v st)))
          (usedS := .listCons (v sid) (stUsedS (v st))))
        (fgL := .fst (.snd (v dr))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dr))))
        (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))))

/-- `a1sSendCheckLegC` with the hoisted `extractHC`. -/
@[expose] def a1sSendCheckLegCH (S : Setup) (F : AuthKindFuels) :
    Comp pqxdhOps pqSigAndDdhIface [.prod a1sStTy sendQTy] (.sum a1sRS .unit) :=
  let inp : Var [.prod a1sStTy sendQTy] (.prod a1sStTy sendQTy) := .vz
  letV (.fst (v inp)) fun s =>
  letV (.snd (v inp)) fun x =>
  letV (a1sTp (v s)) fun tp =>
  letV (a1sTpk (v s)) fun tpk =>
  letV (a1sBase (v s)) fun st =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  bindV (liftBase (C := sigAndDdhOracle) (extractHC S F.K_on tp tpk st bu)) fun fg =>
  .iteC (isSomeE (v fg))
    (.ret (.inl (.pair aNone (a1sMk (a1sG (v s)) (a1sTp (v s)) (a1sTpk (v s)) (v fg)))))
    (.ret (.inr .litUnit))

@[expose] def fgCoreArm_genSPKH (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) :
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
  .bind (.ret auxE)
    (.bind (liftCs1 (a1gGenSpk2LegCH F)
        (.pair (exprRename Var.succ paE)
          (.pair (exprRename Var.succ simE)
            (.pair (exprRename Var.succ sigBE) (exprRename Var.succ xE)))))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v1))))

@[expose] def a1gArm_genSPKH (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  a1gWrapCoreArm F .v1
    (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)

@[expose] def a1sArm_genSPKH (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  a1sWrapNonSendArm F .v1
    (fgCoreArm_genSPKH F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)

@[expose] def fgCoreArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
  .bind (.ret (.pair sigBE auxE))
    (.bind (liftGdh1 (fgSend2ShadowCH S F opk)
        (.pair (exprRename Var.succ paE)
          (.pair (exprRename Var.succ simE)
            (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))))
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0)))))))

@[expose] def a1gArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface
      [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  a1gWrapCoreArm F .v1
    (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)

@[expose] def a1sArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthSigAndDdhIface
      [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  .ite (a1sIsFrozenE (.fst .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.bind (liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst .v1) .v0))
      (.caseSum .v0
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
        (a1sDelegateCoreArm F .v3
          (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
            (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2))))

@[expose] def roRootBoth32E {Γ : List (Ty pqAtomicSig)}
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) : Expr pqAtomicOps Γ .bool :=
  .and (.eqN (aop (.pbytesLen 32) (.fst inpE)) (.nat 32))
    (.eqN (aop (.pbytesLen 32) (.snd inpE)) (.nat 32))

/-- `fgCoreArm_roRootQuery` with 32-byte length guard + `pbytesTakeK 32 32` clamps before
`mkSecretPosC`, `rootSessScanC`, and `simPrependRootE`. -/
@[expose] def fgCoreArm_roRootQueryH (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
  let keyPairE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  .bind (.ret (.pair simE (.pair sigBE (.pair auxE (.pair inpE keyPairE)))))
    (.bind
      (.ite (roRootBoth32E (.fst (.snd (.snd (.snd .v0)))))
        (liftGdh1 (mkSecretPosC (.var .vz))
          (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0)))))))
        (.ret (.inl (.pair (aop (.pbytesLit 32 []) .unit) (.bool false)))))
      (.bind (avlSearchPair32C F.K_cap
          (auxFgRootRoAvlE (.fst (.snd (.snd .v1))))
          (.snd (.snd (.snd (.snd .v1)))))
        (.bind
          (.ite (roRootBoth32E (.fst (.snd (.snd (.snd .v2)))))
            (let minIdxE := Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))
             let rkClampedE := aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))
             liftGdh1 (rootSessScanC F.K_on)
               (.pair (.pair rkClampedE .v1)
                 (.pair minIdxE (auxFgRootSessE (.fst (.snd (.snd .v2)))))))
            (.ret .none))
          (.caseOpt .v0
            (.caseOpt (.fst .v1)
              (.bind (liftGdh0 sampleRootPair64LegC)
                (.bind (avlInsertAtPathC F.K_cap
                    (auxFgRootRoAvlE (.fst (.snd (.snd .v4))))
                    (.snd .v2)
                    (.snd (.snd (.snd (.snd .v4))))
                    (.pair .v0 (auxFgRootCtrE (.fst (.snd (.snd .v4))))))
                  (.ret (.pair (aRootKdfAtomicE .v1)
                    (.pair
                      (.pair
                        (simPrependRootE (.fst .v5)
                          (.pair
                            (.ite (roRootBoth32E (.fst (.snd (.snd (.snd .v5)))))
                              (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
                              (aop (.pbytesLit 32 []) .unit))
                            (.pair .v4 .v1)))
                        (.fst (.snd .v5)))
                      (let aux5 := Expr.fst (.snd (.snd .v5))
                       fgAuxMkE (auxFgSessE aux5) (auxFgCtrE aux5) (auxFgRoAvlE aux5)
                         (auxFgRootSessE aux5) (.add (auxFgRootCtrE aux5) (.nat 1))
                         .v0 (auxRawAvlE aux5)))))))
              (.ret (.pair (aRootKdfAtomicE (.fst .v0))
                (.pair (.pair (.fst .v4) (.fst (.snd .v4))) (.fst (.snd (.snd .v4)))))))
            (.ret (.pair (aRootKdfAtomicE (.snd (.snd (.snd .v0))))
              (.pair (.pair (.fst .v4) (.fst (.snd .v4))) (.fst (.snd (.snd .v4))))))))))

@[expose] def a1gArm_roRootQueryH (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthSigAndDdhIface
      [.prod (PB 32) (PB 32), a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  a1gWrapCoreArm F .v1
    (fgCoreArm_roRootQueryH F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0)

@[expose] def a1sArm_roRootQueryH (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthSigAndDdhIface
      [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  a1sWrapNonSendArm F .v1
    (fgCoreArm_roRootQueryH F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)

@[expose] def a1g2KindHandleH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gArm_initPrin F)
    (a1gArm_corrupt F)
    (a1gArm_genSPKH F)
    (a1gArm_genOPK F)
    (a1gArm_sendH S F true)
    (a1gArm_sendH S F false)
    (a1gArm_recv S F true)
    (a1gArm_recv S F false)
    (a1gArm_roQuery F)
    (a1gArm_roRootQueryH F)
    (a1gArm_revealDh F)
    (a1gArm_registerKey F)

/-- Hoisted kind-split shadow-indexed `CostedReduction` for one-key `Auth` `GapDhWithSign`. -/
@[expose] def a1g2KindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ      := a1g2ShadowStTy
  init   := a1g2KindInit S b
  handle := a1g2KindHandleH S b
  finish := a1g2KindFinish S b

@[expose] def a1s2KindHandleH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1sArm_initPrin F)
    (a1sArm_corrupt F)
    (a1sArm_genSPKH F)
    (a1sArm_genOPK F)
    (a1sArm_sendH S F true)
    (a1sArm_sendH S F false)
    (a1sArm_recv S F true)
    (a1sArm_recv S F false)
    (a1sArm_roQuery F)
    (a1sArm_roRootQueryH F)
    (a1sArm_revealDh F)
    (a1sArm_registerKey F)

/-- Hoisted kind-split shadow-indexed `CostedReduction` for one-key `Auth` `GapSigEufCma`. -/
@[expose] def a1s2KindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (PB 32) .unit .bool (.prod (PB 1569) (PB 64)) where
  σ      := a1s2ShadowStTy
  init   := a1s2KindInit S b
  handle := a1s2KindHandleH S b
  finish := a1s2KindFinish

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
