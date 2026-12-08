/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm

/-!
# Two-Fuel `AuthPrfHmac` Branch Bounds for the Hoisted Arms (E8 lane A2)

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` `AuthPrfHmac` arms `intSendPrepKC`, `hmSendKC`,
`hmSchedPrepKC`, `hmSchedKC`, `hmRecvTailKC`, and `hmRecvKC` of `AuthCoreKArmsH` (the
`pow8`-hoisted counterparts of `AuthCoreKBranchCostHm`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH

open _root_.SignalPqxdh (authMaxMsgLen authMaxWireLen authMaxAdLen)

open _root_.ReductionDsl (Ty Var Expr Comp bits)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps B primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy pauseTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (authHybridStateFixedTy prfMkCoreTy prfMkStepPreTy authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaSlotSendResTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
  (muStTy intPrepTy schedPrepArgsTy schedPrepTy schedArgsTy schedResTy hmRecvDataTy hmResTy hmPreTy hmPreHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (sendKC recvKB shcrFinishSendKC shcrSendKC shcrAcceptKB shcrResumeKC
   authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB cpaSendSlotKB cpaRecvKC
   intSendPrepKC hmSendKC hmSchedPrepKC hmSchedKC hmRecvTailKC hmRecvKC)

section HmBranchBounds

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (bits_mul)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (exprLitSize pqOpLitSize r64W castLegacySamp)
open _root_.SignalPqxdh (F_X25519 firstMsgHdrLen)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqBytesOps pqU32Ops)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT RSF RSH Ext sendQTy recvQTy sessionIdTy authMkSaltCacheTy idealAuthSessionTy
  handshakeHdrTy preKeyBundleTy principalEntryTy opkEntryTy authHybridStateTy preKeyMsgTy
  v letV bindV caseOptV caseSumV findMV anyMV
  eLet eLet2 eCaseOpt eCaseSum eFind eAny eMap
  natEq natLt nat2Eq nat3Eq optU32Eq sidEq sameSaltKeyE saltBytesE kyberEq kyberCheckE
  bytesLen bytesBeq bytes2Eq bytesVarint litB catB bytesCons widenB takeKB
  u32OfNat u32Beq boolOr boolBeq isSomeE optFst optSnd
  samplePrim queryPrim encEC encKEM buildSecretsE firstMsgADE sendGuardE
  aNone aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfSlots ahsfMk ahsfMkSlots ahsfUpd
  emptyAuthSlotStE assMk
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  peCorrupted peIkAPk peSecIKA0 peSecIKAsign peIkSignPk
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbPqspkId pkbPqspkB pkbPqspkSig pkbOpkB?
  sbSpkPk sbSpkSk sbPqspkPk sbPqspkSk oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
  hdMk pmMk seMk ikrMk rkrMk iasMk
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt
  pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt
  iasSid iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasSpqrSalt? iasDrKey iasRk1 iasMkSeed iasCk1_1 iasEphAPk
  findHonestC findHonestHC isAdvRegC isGameSpkHC isGameOpkHC koskBundleOkHC koskSenderOkC
  resolveSigPkHC checkBundleProvenanceExactHC hkdfRoC rootRoC matchIdealHC
  koskBundleOkHC_cost koskSenderOkC_cost checkBundleProvenanceExactHC_cost
  matchIdealHC_cost
  hkdfRoC_cost rootRoC_cost firstMsgADE_cost buildSecretsE_cost sidEq_cost
  optU32Eq_cost sameSaltKeyE_cost kyberCheckE_cost
  koskBundleOkHC_queries koskSenderOkC_queries checkBundleProvenanceExactHC_queries
  matchIdealHC_queries
  cost_encEC cost_encKEM cost_letC cost_samplePrim cost_queryPrim
  cost_bytesLen cost_bytesBeq cost_boolOr cost_litB cost_catB cost_takeKB
  cost_u32OfNat cost_u32Beq
  letV_cost_le bindV_cost_le caseOptV_cost_le caseSumV_cost_le
  queries_letC primW primWS bits_0 bits_1 bits_32
)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (
  getDBytes defaultMsgKeysE
  defaultMsgKeys_cipherKey_length defaultMsgKeys_macKey_length defaultMsgKeys_iv_length
  iasAdE iasAeadCtE iasMsgPlainE iasCk1_0E
  spkHonIdealFromPeerHC spkHonIdealFromPeerHC_cost spkHonIdealFromPeerHC_queries
)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muKeyIdTy encContTy intFinArgsTy schedOutTy schedFinArgsTy
  bytesTake bytesDrop natLe muKeys muChal muPend muBad muMk
  etmBodyE etmBody24E etmTagE macInputE muKeyIdEq initKeyIdE pendFilterE pendHitE
  ipUEntry ipPeer ipFim ipFresh ipIdeal ipMsgPlain ipT3 ipKeys6 ipDrKey ipRks4
  ipSalt ipPqMsg ipAd ipProv ipRoC ipRootC
  hmKeyIdC encPostC hmEncPreIdC hmForgeIdC finishIntHC
  sendSidE hmSendTailHC hmRecvPrepC forgeRetIdC hmSchedFinC finErasedE
  cost_bytesTake cost_bytesDrop cost_widenB_ct cost_natLe
  etmBodyE_cost etmBodyE_widenB_cost etmBody24E_cost etmTagE_cost macInputE_cost
  pendFilterE_cost pendHitE_cost encPostC_cost finishIntHC_cost
  bits_8 bits_24 bits_firstMsgHdrLen
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm (
  brHm_queries_authPrf_letC brHm_defaultMsgKeysE_litSize
  brHm_findHonestC_r64 brHm_isAdvRegC_r64 brHm_hkdfRoC_r64 brHm_rootRoC_r64
  brHm_initKeyIdE_cost brHm_hmEncPreIdC_cost brHm_hmEncPreIdC_r64
  brHm_hmSchedFinC_r64 brHm_hmSchedFinC_cost_le brHm_hmSchedFinC_queries_le
  brHm_hmSchedFinC_size_le brHm_hmSchedFinC_litSize_le
  brHm_finErasedE_litSize_eq brHm_letV_finErasedE_size_le
  brHm_hmRecvPrepC_r64 brHm_hmRecvPrepC_cost_le brHm_hmRecvPrepC_queries_le
  brHm_hmRecvPrepC_size_le brHm_hmRecvPrepC_litSize_le
  brHm_letV_queries_le brHm_bindV_queries_le brHm_caseOptV_queries_le
  brHm_letV_size_le brHm_bindV_size_le brHm_caseOptV_size_le
  brHm_letV_litSize_le brHm_bindV_litSize_le brHm_caseOptV_litSize_le
)

private theorem hm_msg_val : (_root_.SignalPqxdh.authMaxMsgLen : Nat) = 4096 := rfl
private theorem hm_wire_val : (_root_.SignalPqxdh.authMaxWireLen : Nat) = 8192 := rfl
private theorem hm_bits_4096 : bits 4096 = 13 := by decide
private theorem hm_bits_mono {m n : ℕ} (h : m ≤ n) : bits m ≤ bits n :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1
private theorem hm_F_X25519_length : F_X25519.length = 32 := by simp [F_X25519]

private abbrev hm_zP : pqPrimIface.Tag → ℕ := fun _ => 0
private abbrev hm_r64S : pqPrimIface.smp.Samp → ℕ := sampR64W (I := pqPrimIface) rfl
private abbrev shTy := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy

@[local simp] private theorem hm_r64S_bool : hm_r64S .bool = 0 := rfl
@[local simp] private theorem hm_r64S_bytes32 : hm_r64S .bytes32 = 0 := rfl
@[local simp] private theorem hm_r64S_drKey96 : hm_r64S .drKey96 = 0 := rfl
@[local simp] private theorem hm_r64S_msgKeys80 : hm_r64S .msgKeys80 = 0 := rfl
@[local simp] private theorem hm_r64S_index (_n : ℕ) : hm_r64S (.index _n) = 0 := rfl

local macro "max_omega" : tactic => `(tactic| (
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega))

set_option maxRecDepth 200000 in
local macro "hmH_size_simp" : tactic => `(tactic| (
  simp only [intSendPrepKC, AuthCoreKArmsBaseH.intSendPrepKC, hmSendTailHC, sendSidE, hmEncPreIdC,
    hmKeyIdC, encPostC, finishIntHC, AuthCoreKArmsBaseH.hmSchedPrepKC,
    spkHonIdealFromPeerHC, findHonestC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC,
    koskBundleOkHC, resolveSigPkHC, hkdfRoC, rootRoC, checkBundleProvenanceExactHC, matchIdealHC,
    initKeyIdE, muKeyIdEq, pendFilterE, pendHitE, macInputE, etmBodyE, etmBody24E,
    bytesTake, bytesDrop, defaultMsgKeysE, getDBytes, buildSecretsE, firstMsgADE, sidEq,
    natEq, natLt, nat2Eq, nat3Eq, optU32Eq, isSomeE, optFst, optSnd, boolOr, eLet2,
    muKeys, muChal, muPend, muBad, muMk,
    ipUEntry, ipPeer, ipFim, ipFresh, ipIdeal, ipMsgPlain, ipT3, ipKeys6, ipDrKey,
    ipRks4, ipSalt, ipPqMsg, ipAd, ipProv, ipRoC, ipRootC,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfMkSlots, ahsfUpd,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys, stMk, stUpd,
    peCorrupted, peIkAPk, peSecIKA0, peIkSignPk,
    pkbIkB, pkbSpkId, pkbSpkB, pkbSpkSig, pkbPqspkId, pkbPqspkB, pkbPqspkSig, pkbOpkB?,
    sbSpkPk, sbSpkSk, sbPqspkPk, oeOpkSk, oeOpkPk,
    hdMk, pmMk, seMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    hdrIkAPk, hdrEkAPk, hdrKemCt, pkmHdr, pkmEphAPk, pkmPqRatchetMsg,
    iasCk1_0E, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk,
    iasKemCt, iasDrKey, iasRk1, iasMkSeed, iasCk1_1, iasEphAPk,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
    v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.ReductionDsl.Comp.letC, bindV, letV, caseOptV, caseSumV, findMV, anyMV,
    eLet, eCaseOpt, eCaseSum, eFind, eAny,
    litB, catB, bytesCons, widenB, takeKB, bytesLen, bytesBeq, bytes2Eq, bytesVarint,
    u32OfNat, u32Beq, samplePrim, queryPrim, encEC, encKEM,
    Comp.size, Expr.size, bits_0, bits_1, bits_8, bits_24, bits_32, bits_firstMsgHdrLen,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, id_eq];
  try dsimp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.ReductionDsl.Ops.sum,
    pqBytesOps, pqU32Ops, Sum.elim]))

set_option maxRecDepth 200000 in
local macro "hmH_litsz_simp" : tactic => `(tactic| (
  simp only [intSendPrepKC, AuthCoreKArmsBaseH.intSendPrepKC, hmSendTailHC, sendSidE, hmEncPreIdC,
    hmKeyIdC, encPostC, finishIntHC, AuthCoreKArmsBaseH.hmSchedPrepKC,
    spkHonIdealFromPeerHC, findHonestC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC,
    koskBundleOkHC, resolveSigPkHC, hkdfRoC, rootRoC, checkBundleProvenanceExactHC, matchIdealHC,
    initKeyIdE, muKeyIdEq, pendFilterE, pendHitE, macInputE, etmBodyE, etmBody24E,
    bytesTake, bytesDrop, brHm_defaultMsgKeysE_litSize, getDBytes, buildSecretsE, firstMsgADE, sidEq,
    natEq, natLt, nat2Eq, nat3Eq, optU32Eq, isSomeE, optFst, optSnd, boolOr, eLet2,
    muKeys, muChal, muPend, muBad, muMk,
    ipUEntry, ipPeer, ipFim, ipFresh, ipIdeal, ipMsgPlain, ipT3, ipKeys6, ipDrKey,
    ipRks4, ipSalt, ipPqMsg, ipAd, ipProv, ipRoC, ipRootC,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfMkSlots, ahsfUpd,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asRoCache, asRootRoCache, asAdvKeys, stMk, stUpd,
    peCorrupted, peIkAPk, peSecIKA0, peIkSignPk,
    pkbIkB, pkbSpkId, pkbSpkB, pkbSpkSig, pkbPqspkId, pkbPqspkB, pkbPqspkSig, pkbOpkB?,
    sbSpkPk, sbSpkSk, sbPqspkPk, oeOpkSk, oeOpkPk,
    hdMk, pmMk, seMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    hdrIkAPk, hdrEkAPk, hdrKemCt, pkmHdr, pkmEphAPk, pkmPqRatchetMsg,
    iasCk1_0E, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk,
    iasKemCt, iasDrKey, iasRk1, iasMkSeed, iasCk1_1, iasEphAPk,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
    v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.ReductionDsl.Comp.letC, bindV, letV, caseOptV, caseSumV, findMV, anyMV,
    eLet, eCaseOpt, eCaseSum, eFind, eAny,
    litB, catB, bytesCons, widenB, takeKB, bytesLen, bytesBeq, bytes2Eq, bytesVarint,
    u32OfNat, u32Beq, samplePrim, queryPrim, encEC, encKEM,
    compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, hm_F_X25519_length,
    Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, id_eq]))

@[local simp] private theorem hm_findHonestHC_r64 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ik).queries hm_zP hm_r64S = 0 := by
  simp [findHonestHC, letV, findMV, bindV, queryPrim, brHm_queries_authPrf_letC, hm_zP, Comp.queries]

@[local simp] private theorem hm_isGameSpkHC_r64 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkHC S K st pk).queries hm_zP hm_r64S = 0 := by
  simp [isGameSpkHC, letV, anyMV, bindV, queryPrim, brHm_queries_authPrf_letC, hm_zP, Comp.queries]

@[local simp] private theorem hm_isGameOpkHC_r64 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkHC S K st pk).queries hm_zP hm_r64S = 0 := by
  simp [isGameOpkHC, letV, anyMV, bindV, queryPrim, brHm_queries_authPrf_letC, hm_zP, Comp.queries]

@[local simp] private theorem hm_koskBundleOkHC_r64 (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkHC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).queries hm_zP hm_r64S = 0 := by
  simp [koskBundleOkHC, bindV, caseOptV, brHm_isAdvRegC_r64, Comp.queries]

@[local simp] private theorem hm_checkBundleProvenanceExactHC_r64 (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleProvenanceExactHC S K st bu : Comp pqxdhOps pqPrimIface Δ _).queries hm_zP hm_r64S = 0 := by
  simp [checkBundleProvenanceExactHC, bindV, caseOptV, letV, anyMV, queryPrim,
    brHm_queries_authPrf_letC, hm_zP, Comp.queries]

@[local simp] private theorem hm_spkHonIdealFromPeerHC_r64 (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (st : Var Γ₁ authStateTy)
    (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (spkHonIdealFromPeerHC S K st pp bu : Comp pqxdhOps pqPrimIface Δ .bool).queries hm_zP hm_r64S = 0 := by
  simp [spkHonIdealFromPeerHC, caseOptV, letV, anyMV, bindV, queryPrim,
    brHm_queries_authPrf_letC, hm_zP, Comp.queries]

@[local simp] private theorem hm_intSendPrepKC_r64 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (AuthCoreKArmsBaseH.intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries hm_zP hm_r64S = 0 := by
  simp [AuthCoreKArmsBaseH.intSendPrepKC, letV, bindV, caseOptV, samplePrim, queryPrim,
    brHm_queries_authPrf_letC, brHm_hkdfRoC_r64, brHm_rootRoC_r64, hm_zP, Comp.queries]

theorem intSendPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).cost ≤
      52410 + 3569 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro := by
  cases opk <;>
  · simp only [hm_msg_val, hm_wire_val, hm_bits_4096, intSendPrepKC, AuthCoreKArmsBaseH.intSendPrepKC,
      koskBundleOkHC_cost, spkHonIdealFromPeerHC_cost, checkBundleProvenanceExactHC_cost,
      hkdfRoC_cost, rootRoC_cost, firstMsgADE_cost, buildSecretsE_cost, sidEq_cost,
      findHonestC, findHonestHC, getDBytes, optSnd, bindV, letV, caseOptV, findMV, eFind, eAny, eCaseOpt,
      natEq, isSomeE, ahsfHybrid, ahsBase, asSecb, asPrincipals, asUsedSendSessions, asRoCache,
      asRootRoCache, peSecIKA0, peIkAPk, peIkSignPk, peCorrupted,
      pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
      cost_encEC, cost_encKEM, cost_letC, cost_samplePrim, cost_queryPrim,
      cost_bytesLen, cost_bytesBeq, cost_boolOr, cost_litB,
      PSamp.cost, PSamp.ty, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost,
      PNat.val_ofNat, List.length_nil, ite_true, ite_false, Bool.false_eq_true]; max_omega

theorem intSendPrepKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 25 + 20 * min K_on S.N_dh := by
  change (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries primW primWS ≤ _
  cases opk <;>
  · simp only [intSendPrepKC, AuthCoreKArmsBaseH.intSendPrepKC,
      koskBundleOkHC_queries, spkHonIdealFromPeerHC_queries, checkBundleProvenanceExactHC_queries,
      hkdfRoC, rootRoC, findHonestC, findHonestHC, bindV, letV, caseOptV, findMV,
      queries_letC, samplePrim, queryPrim, primW, primWS, Comp.queries,
      ite_true, ite_false, Bool.false_eq_true]; max_omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
theorem intSendPrepKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).size ≤
      12000 + 30 * bits K_on + 10 * bits K_ro := by
  cases opk <;>
  · hmH_size_simp
    have hmdh : bits (min K_on S.N_dh) ≤ bits K_on := hm_bits_mono (Nat.min_le_left _ _)
    have hb4dh : bits (4 * min K_on S.N_dh) ≤ bits K_on + 3 := by
      have h := bits_mul 4 (min K_on S.N_dh)
      have : bits 4 = 3 := by decide
      omega
    have hb64 : bits 64 = 7 := by decide
    have hb96 : bits 96 = 7 := by decide
    have hb128 : bits 128 = 8 := by decide
    have hb160 : bits 160 = 8 := by decide
    have hb192 : bits 192 = 8 := by decide
    omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
theorem intSendPrepKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x) ≤ 4000 := by
  cases opk <;> (hmH_litsz_simp; omega)

private theorem hm_hmSendTailHC_bounds (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ sendQTy) (p : Var Γ₅ intPrepTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh shTy) [Ext Γsh Δ] :
    (hmSendTailHC S K opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ hmPreHTy).cost ≤ 54800 + K * 1750 ∧
    (hmSendTailHC S K opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ hmPreHTy).queries hm_zP hm_r64S = 0 ∧
    (hmSendTailHC S K opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ hmPreHTy).queries primW primWS ≤ 5 ∧
    (hmSendTailHC S K opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ hmPreHTy).size ≤ 2900 + 10 * bits K ∧
    compLitSize (hmSendTailHC S K opk jt fhst mst x p sh : Comp pqxdhOps pqPrimIface Δ hmPreHTy) ≤ 500 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases opk <;>
    · simp only [hm_msg_val, hm_wire_val, hmSendTailHC, sendSidE, brHm_hmEncPreIdC_cost,
        finishIntHC_cost, brHm_initKeyIdE_cost, getDBytes, defaultMsgKeysE,
        defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length, defaultMsgKeys_iv_length,
        ipAd, ipMsgPlain, ipIdeal, ipRks4, ipSalt, ipT3, ipFim, bindV, letV, caseSumV, eCaseOpt,
        cost_letC, cost_queryPrim, cost_litB, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v,
        Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil, ite_true, ite_false, Bool.false_eq_true]
      max_omega
  · simp [hmSendTailHC, finishIntHC, letV, bindV, caseOptV, caseSumV, queryPrim,
      brHm_queries_authPrf_letC, brHm_hmEncPreIdC_r64, hm_zP, Comp.queries]
  · cases opk <;>
    · simp only [hmSendTailHC, hmEncPreIdC, hmKeyIdC, finishIntHC, bindV, letV, caseOptV, caseSumV,
        queries_letC, samplePrim, queryPrim, primW, primWS, Comp.queries]; omega
  · set_option linter.unusedSimpArgs false in
    set_option maxRecDepth 100000 in
    cases opk <;> (hmH_size_simp; omega)
  · set_option linter.unusedSimpArgs false in
    set_option maxRecDepth 100000 in
    cases opk <;> (hmH_litsz_simp; omega)

theorem hmSendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).cost ≤
      107300 + 5319 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro := by
  unfold hmSendKC AuthCoreKArmsBaseH.hmSendKC
  have hPrep := intSendPrepKC_cost_le S K_on K_ro opk (Δ := Δ) fhst x; unfold intSendPrepKC at hPrep
  have hTail := (hm_hmSendTailHC_bounds S K_on opk (Δ := intPrepTy :: .opt intPrepTy :: Δ)
    jt fhst mst x (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy) sh).1
  cases opk <;>
  · simp only [sendGuardE, isSomeE, pkbOpkB?, aNone, bindV, caseOptV,
      v, Comp.cost, Expr.cost, ite_true, ite_false, Bool.false_eq_true]; omega

theorem hmSendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 := by
  change (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries hm_zP hm_r64S ≤ 2
  have hTail := (hm_hmSendTailHC_bounds S K_on opk (Δ := intPrepTy :: .opt intPrepTy :: Δ)
    jt fhst mst x (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy) sh).2.1
  simp [hmSendKC, AuthCoreKArmsBaseH.hmSendKC, bindV, caseOptV, Comp.queries, hTail]

theorem hmSendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 30 + 20 * min K_on S.N_dh := by
  change (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries primW primWS ≤ _
  unfold hmSendKC AuthCoreKArmsBaseH.hmSendKC
  have hPrep : (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries primW primWS ≤
      25 + 20 * min K_on S.N_dh := intSendPrepKC_queries_prim_le S K_on K_ro opk (Δ := Δ) fhst x
  unfold intSendPrepKC at hPrep
  have hTail := (hm_hmSendTailHC_bounds S K_on opk (Δ := intPrepTy :: .opt intPrepTy :: Δ)
    jt fhst mst x (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy) sh).2.2.1
  simp only [bindV, caseOptV, Comp.queries]; omega

theorem hmSendKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).size ≤
      15000 + 40 * bits K_on + 10 * bits K_ro := by
  unfold hmSendKC AuthCoreKArmsBaseH.hmSendKC
  have hPrep := intSendPrepKC_size_le S K_on K_ro opk (Δ := Δ) fhst x; unfold intSendPrepKC at hPrep
  have hTail := (hm_hmSendTailHC_bounds S K_on opk (Δ := intPrepTy :: .opt intPrepTy :: Δ)
    jt fhst mst x (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy) sh).2.2.2.1
  cases opk <;>
  · simp only [sendGuardE, isSomeE, pkbOpkB?, aNone, bindV, caseOptV,
      v, Comp.size, Expr.size, ↓reduceIte, Bool.false_eq_true]; omega

theorem hmSendKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    compLitSize (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 5000 := by
  unfold hmSendKC AuthCoreKArmsBaseH.hmSendKC
  have hPrep := intSendPrepKC_litSize_le S K_on K_ro opk (Δ := Δ) fhst x; unfold intSendPrepKC at hPrep
  have hTail := (hm_hmSendTailHC_bounds S K_on opk (Δ := intPrepTy :: .opt intPrepTy :: Δ)
    jt fhst mst x (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy) sh).2.2.2.2
  cases opk <;>
  · simp only [sendGuardE, isSomeE, pkbOpkB?, aNone, bindV, caseOptV,
      v, compLitSize, exprLitSize, ↓reduceIte, Bool.false_eq_true]; omega

@[local simp] private theorem hm_matchIdealHC_r64
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (sp : Var Γ₆ (.prod idealAuthSessionTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.p8PeerTy))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (matchIdealHC ikB spkB opkB? pqspkB hdr sp : Comp pqxdhOps pqPrimIface Δ .bool).queries hm_zP hm_r64S = 0 := by
  simp [matchIdealHC, bindV, caseOptV, queryPrim, hm_zP, Comp.queries]

private theorem hm_hmSchedPrepKC_aux (S : Setup) (K_on K_ro : ℕ) {Δ : List PT}
    {Γsh : List (Ty pqSig)} (sh : Var Γsh shTy) [Ext Γsh Δ] (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a).queries hm_zP hm_r64S = 0 ∧
    (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a).queries primW primWS ≤
      6 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot ∧
    (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a).size ≤ a.size + 2500 + 3 * bits K_on + 3 * bits K_ro ∧
    compLitSize (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a) ≤ exprLitSize a + 500 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [AuthCoreKArmsBaseH.hmSchedPrepKC, letV, bindV, caseOptV, findMV, samplePrim, queryPrim,
      brHm_findHonestC_r64, hm_findHonestHC_r64, hm_matchIdealHC_r64, brHm_hkdfRoC_r64, brHm_rootRoC_r64,
      brHm_queries_authPrf_letC, hm_zP, hm_r64S_bytes32, hm_r64S_drKey96, Comp.queries]; omega
  · simp only [AuthCoreKArmsBaseH.hmSchedPrepKC, matchIdealHC_queries, hkdfRoC, rootRoC,
      findHonestC, findHonestHC, bindV, letV, caseOptV, findMV, queries_letC, samplePrim, queryPrim,
      primW, primWS, Comp.queries]; max_omega
  · set_option linter.unusedSimpArgs false in
    set_option maxRecDepth 100000 in
    hmH_size_simp
    have hmdh : bits (min K_on S.N_dh) ≤ bits K_on := hm_bits_mono (Nat.min_le_left _ _)
    have hmsess : bits (min K_on S.N_sess_tot) ≤ bits K_on := hm_bits_mono (Nat.min_le_left _ _)
    omega
  · set_option linter.unusedSimpArgs false in
    set_option maxRecDepth 100000 in
    hmH_litsz_simp; omega

theorem hmSchedPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)} {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ]
    (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    (hmSchedPrepKC S K_on K_ro sh a).cost ≤
      a.cost + 9200 + 69 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  simp only [hm_wire_val, hmSchedPrepKC, AuthCoreKArmsBaseH.hmSchedPrepKC,
    matchIdealHC_cost, hkdfRoC_cost, rootRoC_cost, findHonestC, findHonestHC, iasCk1_0E,
    bindV, letV, caseOptV, findMV, eCaseOpt, isSomeE,
    ahsBase, ahsIdealSessions, asPrincipals, asRoCache, asRootRoCache,
    peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkPk,
    hdrIkAPk, pkmHdr, pkmEphAPk, pkmPqRatchetMsg,
    iasDrKey, iasRk1, iasMkSeed, iasCk1_1, iasEphAPk,
    cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesBeq, cost_boolOr,
    PSamp.cost, PSamp.ty, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost,
    PNat.val_ofNat]; max_omega

private theorem hm_hmSchedKC_aux (S : Setup) (K_on K_ro : ℕ) {Δ : List PT}
    {Γsh : List (Ty pqSig)} (sh : Var Γsh shTy) [Ext Γsh Δ] (a : Expr pqxdhOps Δ schedArgsTy) :
    (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a).queries hm_zP hm_r64S = 0 ∧
    (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a).queries primW primWS ≤
      8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot ∧
    (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a).size ≤ a.size + 7200 + 20 * bits K_on + 3 * bits K_ro ∧
    compLitSize (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a) ≤ exprLitSize a + 1100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AuthCoreKArmsBaseH.hmSchedKC, letV, bindV, caseOptV, brHm_queries_authPrf_letC,
      (hm_hmSchedPrepKC_aux S K_on K_ro sh _).1, brHm_hmSchedFinC_r64, Comp.queries]
  · unfold AuthCoreKArmsBaseH.hmSchedKC
    refine le_trans (brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <|
      brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <|
      brHm_bindV_queries_le _ _ (hm_hmSchedPrepKC_aux S K_on K_ro sh _).2.1 <|
      brHm_caseOptV_queries_le _ _ _ (by simp only [Comp.queries]; exact le_rfl)
        (brHm_hmSchedFinC_queries_le S K_on _)) (by omega)
  · unfold AuthCoreKArmsBaseH.hmSchedKC
    refine le_trans (brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_bindV_size_le _ _ (hm_hmSchedPrepKC_aux S K_on K_ro sh _).2.2.1 <|
      brHm_caseOptV_size_le _ _ _ (by simp only [v, Comp.size, Expr.size]; exact le_rfl)
        (brHm_hmSchedFinC_size_le S K_on _)) (by simp only [v, Expr.size]; omega)
  · unfold AuthCoreKArmsBaseH.hmSchedKC
    refine le_trans (brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_bindV_litSize_le _ _ (hm_hmSchedPrepKC_aux S K_on K_ro sh _).2.2.2 <|
      brHm_caseOptV_litSize_le _ _ _ (by simp only [v, compLitSize, exprLitSize]; exact le_rfl)
        (brHm_hmSchedFinC_litSize_le S K_on _)) (by simp only [v, exprLitSize]; omega)

theorem hmSchedKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)} {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ]
    (a : Expr pqxdhOps Δ schedArgsTy) :
    (hmSchedKC S K_on K_ro sh a).cost ≤
      a.cost + 360300 + 969 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  unfold hmSchedKC AuthCoreKArmsBaseH.hmSchedKC
  have hPrep : ∀ {Δ' : List (Ty pqSig)} [Ext Γsh Δ'] (p : Expr pqxdhOps Δ' schedPrepArgsTy),
      (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh p).cost ≤
        p.cost + 9200 + 69 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
          531 * K_ro := fun p => hmSchedPrepKC_cost_le S K_on K_ro sh p
  refine le_trans (letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
    letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| bindV_cost_le _ _ (hPrep _) <|
    caseOptV_cost_le _ _ _ (by simp only [v, Comp.cost, Expr.cost]; exact le_rfl)
      (brHm_hmSchedFinC_cost_le S K_on _)) (by simp only [v, Expr.cost]; omega)

private theorem hm_hmRecvTailKC_aux (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh shTy) [Ext Γsh Δ] :
    (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh).queries hm_zP hm_r64S = 0 ∧
    (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh).queries primW primWS ≤
      8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot ∧
    (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh).size ≤
      8000 + 22 * bits K_on + 3 * bits K_ro ∧
    compLitSize (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh) ≤ 1100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AuthCoreKArmsBaseH.hmRecvTailKC, letV, bindV, brHm_queries_authPrf_letC,
      (hm_hmSchedKC_aux S K_on K_ro sh _).1, Comp.queries]
  · unfold AuthCoreKArmsBaseH.hmRecvTailKC
    refine le_trans (brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <|
      brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <|
      brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <| brHm_letV_queries_le _ _ <|
      brHm_bindV_queries_le _ _ (hm_hmSchedKC_aux S K_on K_ro sh _).2.1
        (by simp only [letV, queries_letC, Comp.queries]; exact le_rfl)) (by omega)
  · set_option linter.unusedSimpArgs false in
    unfold AuthCoreKArmsBaseH.hmRecvTailKC
    refine le_trans (brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_bindV_size_le _ _ (hm_hmSchedKC_aux S K_on K_ro sh _).2.2.1 <|
      brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <| brHm_letV_size_le _ _ <|
      brHm_letV_finErasedE_size_le K_on opk _ _ _ _ _ _
        (by simp only [ahsfRecvCount, emptyAuthSlotStE, assMk, Expr.litBool, Expr.litNat,
              Expr.listNil, v, Comp.size, Expr.size, bits_0, bits_1]; exact le_rfl))
      (by simp only [ahsfRecvCount, ahsfMkSaltCache, v, Expr.size]; omega)
  · unfold AuthCoreKArmsBaseH.hmRecvTailKC
    refine le_trans (brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_bindV_litSize_le _ _ (hm_hmSchedKC_aux S K_on K_ro sh _).2.2.2 <|
      brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <| brHm_letV_litSize_le _ _ <|
      brHm_letV_litSize_le _ _ (by simp only [ahsfRecvCount, v, compLitSize, exprLitSize]; exact le_rfl))
      (by simp only [brHm_finErasedE_litSize_eq, ahsfRecvCount, ahsfMkSaltCache, v, exprLitSize]; omega)

theorem hmRecvTailKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh).cost ≤
      361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro := by
  unfold hmRecvTailKC AuthCoreKArmsBaseH.hmRecvTailKC
  have hSched : ∀ {Δ' : List (Ty pqSig)} [Ext Γsh Δ'] (p : Expr pqxdhOps Δ' schedArgsTy),
      (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh p).cost ≤
        p.cost + 360300 + 969 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
          531 * K_ro := fun p => hmSchedKC_cost_le S K_on K_ro sh p
  refine le_trans (letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
    letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
    letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
    bindV_cost_le (N := 500 + K_on * 40) _ _ (hSched _) ?_)
    (by simp only [ahsfRecvCount, ahsfMkSaltCache, v, Expr.cost]; omega)
  cases opk <;>
  · simp only [finErasedE, letV, eMap, eCaseOpt, natEq, nat2Eq, nat3Eq,
      ahsfRecvCount, ahsfMk, ahsfMkSlots, emptyAuthSlotStE, assMk,
      ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asAdvKeys, stMk, stUpd, oeOpkSk, oeOpkPk, oeMk, oeUpd,
      aNone, aRecvHonest, aRecvUnfresh, cost_letC, v, Comp.cost, Expr.cost,
      bits_0, bits_1, ite_true, ite_false, Bool.false_eq_true]; max_omega

theorem hmRecvKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).cost ≤
      368400 + 1469 * K_on + 630 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro := by
  unfold hmRecvKC AuthCoreKArmsBaseH.hmRecvKC
  have hTail : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ'] [Ext Γ₄ Δ'] [Ext Γsh Δ']
      (d : Var Δ' hmRecvDataTy),
      (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).cost ≤
        361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro :=
    fun d => hmRecvTailKC_cost_le S K_on K_ro opk jt fhst mst x d sh
  refine le_trans (bindV_cost_le _ _ (brHm_hmRecvPrepC_cost_le S K_on opk fhst x) <|
    caseOptV_cost_le _ _ _
      (by simp only [aNone, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, v, Comp.cost, Expr.cost, bits_1]; exact le_rfl)
      (bindV_cost_le _ _ (hTail .zero) (by simp only [v, Comp.cost, Expr.cost]; exact le_rfl)))
    (by simp only [v, Expr.cost]; omega)

theorem hmRecvKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 := by
  change (AuthCoreKArmsBaseH.hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries hm_zP hm_r64S ≤ 2
  have hTail := (hm_hmRecvTailKC_aux S K_on K_ro opk (Δ := hmRecvDataTy :: .opt hmRecvDataTy :: Δ)
    jt fhst mst x (.zero : Var (hmRecvDataTy :: .opt hmRecvDataTy :: Δ) hmRecvDataTy) sh).1
  simp [AuthCoreKArmsBaseH.hmRecvKC, bindV, caseOptV, brHm_hmRecvPrepC_r64, hTail, Comp.queries]

theorem hmRecvKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      30 + 10 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot := by
  unfold hmRecvKC AuthCoreKArmsBaseH.hmRecvKC
  change (bindV _ _).queries (fun _ => 1) (fun _ => 0) ≤ _
  refine le_trans (brHm_bindV_queries_le _ _ (brHm_hmRecvPrepC_queries_le S K_on opk fhst x) <|
    brHm_caseOptV_queries_le _ _ _ (by simp only [Comp.queries]; exact le_rfl)
      (brHm_bindV_queries_le _ _ (hm_hmRecvTailKC_aux S K_on K_ro opk jt fhst mst x .zero sh).2.1
        (by simp only [Comp.queries]; exact le_rfl))) (by omega)

theorem hmRecvKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).size ≤
      16000 + 40 * bits K_on + 10 * bits K_ro := by
  unfold hmRecvKC AuthCoreKArmsBaseH.hmRecvKC
  refine le_trans (brHm_bindV_size_le _ _ (brHm_hmRecvPrepC_size_le S K_on opk fhst x) <|
    brHm_caseOptV_size_le _ _ _
      (by simp only [aNone, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, v, Comp.size, Expr.size, bits_1]; exact le_rfl)
      (brHm_bindV_size_le _ _ (hm_hmRecvTailKC_aux S K_on K_ro opk jt fhst mst x .zero sh).2.2.1
        (by simp only [v, Comp.size, Expr.size]; exact le_rfl)))
    (by simp only [v, Expr.size]; omega)

theorem hmRecvKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {Γsh : List (Ty pqSig)} (sh : Var Γsh _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) [Ext Γsh Δ] :
    compLitSize (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 5000 := by
  unfold hmRecvKC AuthCoreKArmsBaseH.hmRecvKC
  refine le_trans (brHm_bindV_litSize_le _ _ (brHm_hmRecvPrepC_litSize_le S K_on opk fhst x) <|
    brHm_caseOptV_litSize_le _ _ _
      (by simp only [aNone, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, v, compLitSize, exprLitSize]; exact le_rfl)
      (brHm_bindV_litSize_le _ _ (hm_hmRecvTailKC_aux S K_on K_ro opk jt fhst mst x .zero sh).2.2.2
        (by simp only [v, compLitSize, exprLitSize]; exact le_rfl)))
    (by simp only [v, exprLitSize]; omega)

end HmBranchBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH
