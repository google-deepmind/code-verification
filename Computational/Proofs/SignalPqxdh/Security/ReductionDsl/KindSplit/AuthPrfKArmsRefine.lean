/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval -- proof-setup: allow-public-import

/-!
# Shadow-writing hoisted PRF/AEAD/HMAC branches refine the originals (E8 Auth refine)

Branch-level refinement of `AuthCoreKArmsBaseH` against `AuthCoreKArmsBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup authMaxWireLen)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B PTag)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext v idealShadowTy RSF
  authHybridStateFixedTy ahsfHybrid ahsIdealSessions sendQTy recvQTy findHonestHC findHonestC
  authStateTy prfMkCoreTy mkcFhst)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim el_letEq el_letEqH el_let el_letL
  el_bindEq el_bindL el_bindLH el_ret el_bind el_ite el_caseOpt el_caseSum eh_letEq eh_letEqH eh_let
  eh_letL eh_bindEq eh_bindL eh_ret eh_bind eh_ite eh_caseOpt eh_caseSum)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (ShElimInv
  ext_refl_wk get_cons_succ get_cons_zero scanHC_eval scanO_eval scan_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine (findHonest_elim
  resolveSigPk_elim koskBundleOk_celim checkBundleSpkHonIdeal_celim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (finishCpa_elim2
  finishSendMk_elim finishSend_elim hmSendTail_elim optSnd_eval shOf withSh withShF withShP)

/-- Unfold the `AuthPrf` binder-style wrappers to raw `Comp` constructors. -/
local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

local macro "norm_eval" : tactic => `(tactic| simp only [v, Expr.eval,
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
  ext_refl_wk, get_cons_succ, get_cons_zero, optSnd_eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, Bool.false_eq_true, Bool.true_eq_false,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKAsign,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkSignPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peCorrupted,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeConsumed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrOpkId?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmHdr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soOb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMarkMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMarkMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roBCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roOb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoBCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseSpkHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asePqspkHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseFresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseChallenged,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrKemSs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrKemSs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerIkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerOpkPk?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMsgKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natLt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encKEM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberCheckE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionSlotIndexE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aNone,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aInitPrin,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aBundle,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRootKdf,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE,
  ↓reduceIte])

/-- Close a cross-context evaluation equality. -/
local macro "ceq" : tactic => `(tactic| first
  | (simp only [v, Expr.eval,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
      ext_refl_wk, get_cons_succ, get_cons_zero]; done)
  | ((try norm_eval) <;> rfl))

local macro "norm_eval_all" : tactic => `(tactic| simp only [v, Expr.eval,
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
  ext_refl_wk, get_cons_succ, get_cons_zero, optSnd_eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, Bool.false_eq_true, Bool.true_eq_false,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32OfNat,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peSecIKAsign,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkSignPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peCorrupted,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sbPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkSk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeOpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.oeConsumed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkSig,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrSpkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrOpkId?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrPqspkId,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmHdr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soOb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.soMarkMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.snoMarkMatched,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roBCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roOb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.roM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoBCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoA0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoB0,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoSb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoA1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoPk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rnoM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseSpkHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asePqspkHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseFresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseChallenged,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ikrKemSs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rkrKemSs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasIkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerIkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerSpkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerOpkPk?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEkAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerPqspkPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasKemCt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEphAPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt?,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMsgKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asPrincipals,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSpkBundles,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asOpkEntries,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedSendSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedRecvNoOPK,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asUsedKyberTriples,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSentNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRecvdNoOPKEvents,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asAdvKeys,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natLt,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberEq,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encKEM,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.kyberCheckE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionSlotIndexE,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aNone,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aInitPrin,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aPk,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aCorr,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aBundle,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvHonest,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRecvUnfresh,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aDrKey,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aRootKdf,
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendGuardE,
  ↓reduceIte] at *)

/-- Close an early-return `noneDone` goal under `ShElimInv`. -/
local macro "rett" : tactic => `(tactic| (
  refine Prod.ext rfl ?_
  assumption))

local macro "elL" : tactic => `(tactic| refine el_letEq _ rfl fun _ => ?_)
local macro "elB" : tactic => `(tactic| refine el_bindEq _ rfl fun _ => ?_)
local macro "elR" : tactic => `(tactic| refine el_ite _ rfl (el_ret _ (by rett)) ?_)
local macro "elO" : tactic => `(tactic| refine el_caseOpt _ rfl (el_ret _ (by rett)) fun _ => ?_)

local macro "cB" : tactic => `(tactic| refine CElim.bind (CElim.refl _) ?_)
local macro "cI" : tactic => `(tactic| refine CElim.ite _ (CElim.refl _) ?_)
local macro "cO" : tactic => `(tactic| refine CElim.caseOpt _ (CElim.refl _) ?_)

section Congr

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (eAny eFind sidEq sessionIdTy)

/-- Cross-context congruence for `eAny` at a common bound. -/
theorem eAny_congr_eq {Γ₁ Γ₂ : List (Ty pqSig)} {τ : Ty pqSig} {K : ℕ}
    {xs₁ : Expr pqxdhOps Γ₁ (.list τ)} {xs₂ : Expr pqxdhOps Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → Expr pqxdhOps (τ :: Γ₁) .bool}
    {p₂ : Var (τ :: Γ₂) τ → Expr pqxdhOps (τ :: Γ₂) .bool} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hp : ∀ a, (p₁ .zero).eval (.cons a env₁) = (p₂ .zero).eval (.cons a env₂)) :
    (eAny K xs₁ p₁).eval env₁ = (eAny K xs₂ p₂).eval env₂ := by
  simp only [eAny, Expr.eval, hxs]
  congr 1; funext a; exact hp a

/-- Cross-context congruence for `eFind` at a common bound. -/
theorem eFind_congr_eq {Γ₁ Γ₂ : List (Ty pqSig)} {τ : Ty pqSig} {K : ℕ}
    {xs₁ : Expr pqxdhOps Γ₁ (.list τ)} {xs₂ : Expr pqxdhOps Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → Expr pqxdhOps (τ :: Γ₁) .bool}
    {p₂ : Var (τ :: Γ₂) τ → Expr pqxdhOps (τ :: Γ₂) .bool} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hp : ∀ a, (p₁ .zero).eval (.cons a env₁) = (p₂ .zero).eval (.cons a env₂)) :
    (eFind K xs₁ p₁).eval env₁ = (eFind K xs₂ p₂).eval env₂ := by
  simp only [eFind, Expr.eval, hxs]
  congr 1; funext a; exact hp a

/-- Cross-context congruence for `sidEq`. -/
theorem sidEq_congr_eq {Γ₁ Γ₂ : List (Ty pqSig)}
    {a₁ b₁ : Expr pqxdhOps Γ₁ sessionIdTy} {env₁ : Env Γ₁}
    {a₂ b₂ : Expr pqxdhOps Γ₂ sessionIdTy} {env₂ : Env Γ₂}
    (ha : a₁.eval env₁ = a₂.eval env₂) (hb : b₁.eval env₁ = b₂.eval env₂) :
    (sidEq a₁ b₁).eval env₁ = (sidEq a₂ b₂).eval env₂ := by
  dsimp only [sidEq, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq, v, Expr.eval,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
    ext_refl_wk]
  simp only [get_cons_succ, get_cons_zero, ha, hb]
  all_goals rfl

end Congr

section CkSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}

/-- **Advantage side** of the PRF-ck send branch. -/
theorem authCkSend_elim (P : Primitives) (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authCkSendKB S K_on K_ro opk idx chalP fhst x sh).eval ρ) =
      withShF P <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authCkSendKB S K_on K_ro opk idx chalP fhst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.authCkSendKB AuthCoreKArmsBase.authCkSendKB
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ hnd => ?_
  subst hnd
  simp only [ShElimInv] at hI
  elR
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elR; elL; elL; elL; elL; elR; elR; elO; elL
  refine el_bindEq _ (findHonest_elim S K_on P _ _ _) fun _ => ?_
  elL; elR; elL
  refine el_bindEq _ ((koskBundleOk_celim S K_on P _ _).eval _) fun _ => ?_
  elR; elB; elB; elB; elB
  refine el_bindEq _ (resolveSigPk_elim S K_on P _ _ _) fun _ => ?_
  elB; elB; elR; elB; elO; elL; elL; elB; elB
  refine el_bindEq _ ((checkBundleSpkHonIdeal_celim S K_on P _ _).eval _) fun _ => ?_
  elL; elL; elL
  refine el_ite _ rfl ?_ ?_
  · elB; elB; elB; elO; elL; elL; elL; elB; elL; elL; elB; elL; elB
    refine el_bind _ (withSh P) (finishSend_elim S K_on P _ _ _ _ ?_) fun _ => ?_
    · subst hhst; revert hI; norm_eval; exact id
    refine el_ret _ ?_
    rfl
  · elB; elB; elB; elB; elL; elB; elL; elL; elB; elB; elL; elL; elL; elB; elB; elB; elO; elL; elL
    elB; elL; elB
    refine el_bind _ (withSh P) (finishSend_elim S K_on P _ _ _ _ ?_) fun _ => ?_
    · subst hhst; revert hI; norm_eval; exact id
    refine el_ret _ ?_
    rfl

end CkSend


section Recv

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (prepRecv_celimP)
open Computational.Proofs.ReductionDsl.QueryEmul (CElimP CElimP.eval)

/-- **Advantage side** of the PRF-ck recv branch: the shadow is only read (by the recv-prep scan),
so the branch is `primElim0`-equal to the original. -/
theorem authCkRecv_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives) (idx : Var Γ₁ .nat)
    (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authCkRecvKB S K_on K_ro opk idx chalP fhst x sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ))]
  unfold AuthCoreKArmsBaseH.authCkRecvKB AuthCoreKArmsBase.authCkRecvKB
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elL; elL
  refine el_bindEq _ ((prepRecv_celimP S K_on P opk _ _ _ _ fun _ h => h).eval _ ?_) fun _ => ?_
  · subst hhst; revert hI; norm_eval; exact id
  exact (id_map _).symm

/-- **Advantage side** of the PRF-mk recv prefix (shadow read-only). -/
theorem authMkRecvPre_elim {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (P : Primitives)
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (mkcFhst (v core)))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authMkRecvPreKB S K_on K_ro opk core x sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ))]
  unfold AuthCoreKArmsBaseH.authMkRecvPreKB AuthCoreKArmsBase.authMkRecvPreKB
  unfold_vhelpers
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hf => ?_
  elL
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elL; elL
  refine el_bindEq _ ((prepRecv_celimP S K_on P opk _ _ _ _ fun _ h => h).eval _ ?_) fun _ => ?_
  · subst hhst; subst hf; revert hI; norm_eval; exact id
  exact (id_map _).symm

end Recv

section IntPrep

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine
  (checkBundleProvenanceExact_celim spkHonIdealFromPeer_celim)

/-- The HMAC send-prep arm (no shadow) is `primElim0`-equal to the original. -/
theorem intSendPrep_celim {Γ₁ Γ₂ Δ : List (Ty pqSig)} (P : Primitives)
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (AuthCoreKArmsBaseH.intSendPrepKC S K_on K_ro opk fhst x)
      (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro opk fhst x) := by
  unfold AuthCoreKArmsBaseH.intSendPrepKC AuthCoreKArmsBase.intSendPrepKC
  unfold_vhelpers
  cB; cB; cB; cB; cB; cB; cI; cI; cO; cB
  refine CElim.bind (CElim.atom fun ρ => findHonest_elim S K_on P _ _ ρ) ?_
  cB; cI; cB
  refine CElim.bind (koskBundleOk_celim S K_on P _ _) ?_
  cI; cB; cB; cB; cB; cB; cB; cB; cI; cB; cO; cB; cB; cB
  refine CElim.bind (checkBundleProvenanceExact_celim S K_on P _ _) ?_
  refine CElim.bind (spkHonIdealFromPeer_celim S K_on P _ _ _) ?_
  exact CElim.refl _

end IntPrep

section MkSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfMkStepPreTy)

/-- The PRF-mk send-prefix output map on the advantage side: a finished step carries the shadow of
its new core; a challenge pause keeps the incoming shadow `sh0`. -/
@[expose] def withShMkPre (P : Primitives) (sh0 : idealShadowTy.denote) :
    (prfMkStepPreTy : Ty pqSig).denote → (Ty.prod prfMkStepPreTy idealShadowTy : Ty pqSig).denote
  | .inl rc => (.inl rc, shOf P rc.2.2.2.2.1.2.2.2)
  | .inr y => (.inr y, sh0)

/-- **Advantage side** of the PRF-mk send prefix. -/
theorem authMkSendPre_elim {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (P : Primitives)
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (mkcFhst (v core)))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.authMkSendPreKB S K_on K_ro opk core x sh).eval ρ) =
      withShMkPre P ((v sh).eval ρ) <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro opk core x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.authMkSendPreKB AuthCoreKArmsBase.authMkSendPreKB
  unfold_vhelpers
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hf => ?_
  elL
  refine el_letEqH _ rfl fun _ hnd => ?_
  subst hnd
  simp only [ShElimInv] at hI
  elR
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elR; elL; elL; elL; elL; elR; elR; elO; elL
  refine el_bindEq _ (findHonest_elim S K_on P _ _ _) fun _ => ?_
  elL; elR; elL
  refine el_bindEq _ ((koskBundleOk_celim S K_on P _ _).eval _) fun _ => ?_
  elR; elB; elB; elB; elB
  refine el_bindEq _ (resolveSigPk_elim S K_on P _ _ _) fun _ => ?_
  elB; elB; elR; elB; elO; elL; elL; elB; elB
  refine el_bindEq _ ((checkBundleSpkHonIdeal_celim S K_on P _ _).eval _) fun _ => ?_
  elL; elL; elL
  refine el_ite _ rfl ?_ ?_
  · elB; elB; elB; elO; elL; elL; elL; elL
    refine el_letEqH _ rfl fun _ hf' => ?_
    refine el_ite _ rfl ?_ ?_
    · elB
      exact el_ret _ (Prod.ext rfl rfl)
    refine el_ite _ rfl ?_ ?_
    · elB; elB
      refine el_bind _ (withShF P) (finishSendMk_elim S K_on P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_)
        fun _ => ?_
      · subst hf' hf; revert hI; norm_eval; exact id
      exact el_ret _ rfl
    · elB; elB; elB
      refine el_bind _ (withShF P) (finishSendMk_elim S K_on P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_)
        fun _ => ?_
      · subst hf' hf; revert hI; norm_eval; exact id
      exact el_ret _ rfl
  · elB; elB; elB; elB; elL; elB; elL; elL; elB; elB; elL; elL; elL; elB; elB; elB; elO; elL; elL
    elB; elL; elB
    refine el_bind _ (withSh P) (finishSend_elim S K_on P _ _ _ _ ?_) fun _ => ?_
    · subst hhst; subst hf; revert hI; norm_eval; exact id
    exact el_ret _ rfl

end MkSend

section CpaSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaSlotSendResTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine
  (checkBundleProvenanceExact_celim spkHonIdealFromPeer_celim)

/-- The CPA slot-send output map on the advantage side: a finished slot carries the shadow of its
new state; a challenge pause keeps the incoming shadow `sh0`. -/
@[expose] def withShC (P : Primitives) (sh0 : idealShadowTy.denote) :
    (cpaSlotSendResTy : Ty pqSig).denote →
      (Ty.prod cpaSlotSendResTy idealShadowTy : Ty pqSig).denote
  | .inl rc => (.inl rc, shOf P rc.2.2.1.2.2.2)
  | .inr y => (.inr y, sh0)

/-- **Advantage side** of the CPA slot-send arm. -/
theorem cpaSendSlot_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives) (allowPause : Bool)
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (fhst : Var Γ₃ authHybridStateFixedTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh).eval ρ) =
      withShC P ((v sh).eval ρ) <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.cpaSendSlotKB AuthCoreKArmsBase.cpaSendSlotKB
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ hnd => ?_
  subst hnd
  simp only [ShElimInv] at hI
  elR
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elL; elL; elL; elR; elR; elO; elL
  refine el_bindEq _ (findHonest_elim S K_on P _ _ _) fun _ => ?_
  elL; elR
  refine el_bindEq _ ((koskBundleOk_celim S K_on P _ _).eval _) fun _ => ?_
  elR; elB; elB; elB; elB; elL; elB; elB; elR; elB; elO; elL; elL; elB
  refine el_bindEq _ ((checkBundleProvenanceExact_celim S K_on P _ _).eval _) fun _ => ?_
  refine el_bindEq _ ((spkHonIdealFromPeer_celim S K_on P _ _ _).eval _) fun _ => ?_
  elL; elB; elB; elB; elB; elL; elL; elB; elB; elB; elL; elL; elB; elL; elL; elL; elB; elL; elL
  elB; elO; elL; elL; elL; elL
  refine el_ite _ rfl ?_ ?_
  · elL
    cases allowPause
    · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
      elB; elB
      refine el_bind _ (withShF P)
        (finishCpa_elim2 P _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_) fun _ => ?_
      · revert hI; norm_eval; exact id
      exact el_ret _ rfl
    · simp only [↓reduceIte]
      refine el_ite _ rfl (el_ret _ (Prod.ext rfl rfl)) ?_
      elB; elB
      refine el_bind _ (withShF P)
        (finishCpa_elim2 P _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_) fun _ => ?_
      · revert hI; norm_eval; exact id
      exact el_ret _ rfl
  · elB; elB
    refine el_bind _ (withShF P)
      (finishCpa_elim2 P _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl ?_) fun _ => ?_
    · revert hI; norm_eval; exact id
    exact el_ret _ rfl

end CpaSend

section HmSend

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

/-- **Advantage side** of the HMAC send arm. -/
theorem hmSend_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)
    (x : Var Γ₄ sendQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmSendKC S K_on K_ro opk jt fhst mst x sh).eval ρ) =
      withShP P <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmSendKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.hmSendKC AuthCoreKArmsBase.hmSendKC
  unfold_vhelpers
  simp only [ShElimInv] at hI
  refine el_ite _ rfl (el_ret _ (by refine congrArg Sum.inl (Prod.ext rfl ?_); assumption)) ?_
  refine el_bindEq _ ((intSendPrep_celim S K_on K_ro opk P _ _).eval _) fun _ => ?_
  refine el_caseOpt _ rfl
    (el_ret _ (by refine congrArg Sum.inl (Prod.ext rfl ?_); assumption)) fun _ => ?_
  exact hmSendTail_elim P S K_on opk _ _ _ _ _ _ _ hI

end HmSend

section Scan

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (findMV eCaseOpt idealAuthSessionTy
  handshakeHdrTy matchIdealHC matchIdealAuthHandshakeC p8PeerTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (fstProj_eval)

/-- **Advantage side, scan segment, continuation form.** The shadow scan followed by the `.fst`
projection refines the ideal-session scan, for any output map of the continuation. -/
theorem scanSeg_el {Γs Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : List (Ty pqSig)} {u t' : Ty pqSig} (P : Primitives)
    (n : Nat) (LH : Expr pqxdhOps Γs idealShadowTy)
    (LO : Expr pqxdhOps Γs (.list idealAuthSessionTy))
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    [Ext Γ₁ Γs] [Ext Γ₂ Γs] [Ext Γ₃ Γs] [Ext Γ₄ Γs] [Ext Γ₅ Γs] (f : u.denote → t'.denote)
    (k' : Comp pqxdhOps pqPrimIface
      (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) t')
    (k : Comp pqxdhOps pqPrimIface (.opt idealAuthSessionTy :: Γs) u)
    (ρ : Env Γs) (hl : ShElimInv P (LH.eval ρ) (LO.eval ρ))
    (hk : ∀ a b, simulateQ (primElim0 P) (k'.eval (.cons a (.cons b ρ))) =
      f <$> simulateQ (primElim0 P) (k.eval (.cons a ρ))) :
    simulateQ (primElim0 P)
      ((Comp.bind (findMV n LH fun s => matchIdealHC ikB spkB opkB? pqspkB hdr s)
          (Comp.bind (.ret (eCaseOpt (v (Var.zero : Var (.opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _))
            .none fun p => .some (.fst (v p)))) k')).eval ρ) =
    f <$> simulateQ (primElim0 P)
      ((Comp.bind (findMV n LO fun s => matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s)
          k).eval ρ) := by
  simp only [Comp.eval, pure_bind]
  rw [scanHC_eval, scanO_eval, simulateQ_bind, simulateQ_bind, scan_elim P n _ _ _ _ _ hl,
    bind_map_left, map_bind]
  congr 1
  funext m
  rw [hk, fstProj_eval, Option.map_map]
  congr
  cases m <;> rfl

end Scan

section CpaRecvTail

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (aNone aRecvHonest aRecvUnfresh ahsBase
  ahsUpd ahsfMk asOpkEntries asRoCache asRootRoCache asUsedRecvNoOPK asUsedRecvOPK
  authHybridStateTy authMkSaltCacheTy bindV bytesBeq caseOptV eCaseOpt eFind eMap firstMsgADE
  handshakeHdrTy hdrIkAPk hkdfRoC iasCk1_1 iasDrKey iasEphAPk iasMkSeed iasMsgKeys iasRk1 iasSid
  iasSpqrSalt? idealAuthSessionTy letV nat3Eq oeUpd p8PeerTy peIkAPk pkmAeadCt pkmEphAPk
  pkmPqRatchetMsg preKeyMsgTy principalEntryTy queryPrim rootRoC sameSaltKeyE samplePrim sbSpkSk
  sidEq spkBundleEntryTy stUpd)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (iasAdE iasAeadCtE iasMsgPlainE iasCk1_0E
  widenMsgW)

/-- The CPA recv arm after the ideal-session scan, shared verbatim by `AuthCoreKArmsBaseH` and
`AuthCoreKArmsBase`, abstracted over the variables it reads. -/
@[expose] def cpaRecvTailK (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γst Γsec ΓbE Γmsg Γun Γca Γrc Γrc' ΓhD Γhdr ΓkE Γkjo Γkc Γm Δ : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool) (cache : Var Γca authMkSaltCacheTy)
    (rc : Var Γrc .nat) (rc' : Var Γrc' .nat) (hstDec : Var ΓhD authHybridStateTy)
    (hdr : Var Γhdr handshakeHdrTy) (kE : Var ΓkE principalEntryTy)
    (kjo : Var Γkjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32)))))))
    (matched? : Var Γm (.opt idealAuthSessionTy))
    [Ext Γst Δ] [Ext Γsec Δ] [Ext ΓbE Δ] [Ext Γmsg Δ] [Ext Γun Δ] [Ext Γca Δ] [Ext Γrc Δ]
    [Ext Γrc' Δ] [Ext ΓhD Δ] [Ext Γhdr Δ] [Ext ΓkE Δ] [Ext Γkjo Δ] [Ext Γkc Δ] [Ext Γm Δ] :
    Comp pqxdhOps pqPrimIface Δ RSF :=
  bindV (caseOptV (v matched?)
      (.ite (v isUncorr)
        (bindV (samplePrim .drKey96) fun dk => .ret (.pair (v dk) (asRoCache (v st))))
        (hkdfRoC K_ro st (v secrets)))
      fun s => .ret (.pair (iasDrKey (v s)) (asRoCache (v st)))) fun drOut =>
  letV (.fst (v drOut)) fun drKey =>
  letV (.snd (v drOut)) fun roC' =>
  bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
  bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
      bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
      bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
      .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
  bindV (caseOptV (v matched?)
      (.ite (v isUncorr)
        (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
          .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))
        (rootRoC K_ro st (.fst (v drKey)) (v dhR)))
      fun s => .ite (v sameEph)
        (.ret (.pair (.pair (iasRk1 (v s)) (iasCk1_0E (v s))) (asRootRoCache (v st))))
        (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
          .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))) fun rkOut =>
  letV (.fst (.fst (v rkOut))) fun rk1 =>
  letV (.snd (.fst (v rkOut))) fun ck1_0 =>
  letV (.snd (v rkOut)) fun rootC' =>
  bindV (caseOptV (v matched?)
      (.ite (v isUncorr)
        (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
          .ret (.pair (v ms) (v cn)))
        (bindV (queryPrim .chainKdfSeed (v ck1_0)) fun ms =>
         bindV (queryPrim .chainKdfNext (v ck1_0)) fun cn => .ret (.pair (v ms) (v cn))))
      fun s => .ite (v sameEph)
        (.ret (.pair (iasMkSeed (v s)) (iasCk1_1 (v s))))
        (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
          .ret (.pair (v ms) (v cn))))
    fun mkc =>
  letV (.fst (v mkc)) fun mkSeed =>
  letV (.snd (v mkc)) fun ck1_1 =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
      (.pair (.snd (.snd (v drKey))) (pkmPqRatchetMsg (v msg)))) fun sp? =>
  letV (ahsUpd (v hstDec)) fun hstDecV =>
  caseOptV (v sp?)
    (.ret (.pair aNone (ahsfMk (v hstDecV) (v rc') (v cache)))) fun sp =>
  letV (.snd (v sp)) fun spqrSalt? =>
  letV (eCaseOpt (v matched?) (.bool false) fun s =>
      .and (v sameEph) (sameSaltKeyE (v spqrSalt?) (iasSpqrSalt? (v s)))) fun sameMk =>
  bindV (caseOptV (v matched?)
      (.ite (v isUncorr)
        (bindV (samplePrim .msgKeys80) fun mk => .ret (.pair (v mk) (v cache)))
        (bindV (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (v spqrSalt?))) fun mk =>
          .ret (.pair (v mk) (v cache))))
      fun s => .ite (v sameMk) (.ret (.pair (iasMsgKeys (v s)) (v cache)))
        (.ite (v sameEph)
          (letV (.pair (iasSid (v s)) (v spqrSalt?)) fun cKey =>
           caseOptV (eFind K_on (v cache) fun e =>
               .and (sidEq (.fst (.fst (v e))) (iasSid (v s)))
                 (sameSaltKeyE (.snd (.fst (v e))) (v spqrSalt?)))
             (bindV (samplePrim .msgKeys80) fun mk =>
               .ret (.pair (v mk) (.cons (.pair (v cKey) (.pair (v rc) (v mk))) (v cache))))
             fun e => .ret (.pair (.snd (.snd (v e))) (v cache)))
          (bindV (samplePrim .msgKeys80) fun mk => .ret (.pair (v mk) (v cache))))) fun mkOut =>
  letV (.fst (v mkOut)) fun mks =>
  letV (.snd (v mkOut)) fun cache' =>
  letV (firstMsgADE (hdrIkAPk (v hdr)) (peIkAPk (v kE)) (pkmEphAPk (v msg))
      (pkmPqRatchetMsg (v msg))) fun ad =>
  letV (.pair aNone (ahsfMk (v hstDecV) (v rc') (v cache')) : Expr pqxdhOps _ RSF) fun noneDec =>
  bindV (.ite (v sameMk)
      (.ret (eCaseOpt (v matched?) .none fun s =>
        .ite (.and (bytesBeq 8318 (v ad) (iasAdE (v s)))
            (bytesBeq authMaxWireLen (pkmAeadCt (v msg)) (iasAeadCtE (v s))))
          (.some (widenMsgW (iasMsgPlainE (v s)))) .none))
      (.ite (v isUncorr) (.ret .none)
        (queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen)
          (.pair (v mks) (.pair (v ad) (pkmAeadCt (v msg))))))) fun pt? =>
  caseOptV (v pt?) (.ret (v noneDec)) fun pt =>
  bindV (findHonestC S K_on st (hdrIkAPk (v hdr))) fun snd2? =>
  letV (eCaseOpt (v snd2?) (aRecvUnfresh (v drKey) (v rk1) (v ck1_1) (v pt)) fun _ => aRecvHonest)
    fun resp =>
  letV (ahsBase (v hstDec)) fun stD =>
  letV (if opk then
      stUpd (v stD)
        (opks := eMap K_on (asOpkEntries (v st)) fun e =>
          .ite (nat3Eq (.fst (v e)) (v kjo))
            (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .bool true))) (v e))
        (usedO := .cons (v kjo) (asUsedRecvOPK (v st)))
        (kyb := .snd (v kc)) (ro := v roC') (root := v rootC')
    else
      stUpd (v stD)
        (usedN := .cons (v kjo) (asUsedRecvNoOPK (v st)))
        (kyb := .snd (v kc)) (ro := v roC') (root := v rootC')) fun base' =>
  .ret (.pair (v resp) (ahsfMk (ahsUpd (v hstDec) (base := v base')) (v rc') (v cache')))

/-- The shared tail under the shadow scan's extra binder is a renaming of the original. -/
theorem cpaRecvTailK_ren (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γst Γsec ΓbE Γmsg Γun Γca Γrc Γrc' ΓhD Γhdr ΓkE Γkjo Γkc Γs : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool) (cache : Var Γca authMkSaltCacheTy)
    (rc : Var Γrc .nat) (rc' : Var Γrc' .nat) (hstDec : Var ΓhD authHybridStateTy)
    (hdr : Var Γhdr handshakeHdrTy) (kE : Var ΓkE principalEntryTy)
    (kjo : Var Γkjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32)))))))
    [Ext Γst Γs] [Ext Γsec Γs] [Ext ΓbE Γs] [Ext Γmsg Γs] [Ext Γun Γs] [Ext Γca Γs] [Ext Γrc Γs]
    [Ext Γrc' Γs] [Ext ΓhD Γs] [Ext Γhdr Γs] [Ext ΓkE Γs] [Ext Γkjo Γs] [Ext Γkc Γs]
    :
    cpaRecvTailK (Δ := .opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs)
        S K_on K_ro opk st secrets bE msg isUncorr cache rc rc' hstDec hdr kE kjo kc
        (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _) =
      Computational.Proofs.SignalPqxdh.AtomicLift.compRename
        (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen Var.succ)
        (cpaRecvTailK (Δ := .opt idealAuthSessionTy :: Γs) S K_on K_ro opk st secrets bE msg isUncorr cache rc rc' hstDec hdr kE kjo kc
          (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)) := by
  cases opk <;> rfl

/-- The shared tail evaluates the same under the shadow scan's extra binder. -/
theorem cpaRecvTailK_eval (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γst Γsec ΓbE Γmsg Γun Γca Γrc Γrc' ΓhD Γhdr ΓkE Γkjo Γkc Γs : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool) (cache : Var Γca authMkSaltCacheTy)
    (rc : Var Γrc .nat) (rc' : Var Γrc' .nat) (hstDec : Var ΓhD authHybridStateTy)
    (hdr : Var Γhdr handshakeHdrTy) (kE : Var ΓkE principalEntryTy)
    (kjo : Var Γkjo (.prod .nat (.prod .nat .nat)))
    (kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32)))))))
    [Ext Γst Γs] [Ext Γsec Γs] [Ext ΓbE Γs] [Ext Γmsg Γs] [Ext Γun Γs] [Ext Γca Γs] [Ext Γrc Γs]
    [Ext Γrc' Γs] [Ext ΓhD Γs] [Ext Γhdr Γs] [Ext ΓkE Γs] [Ext Γkjo Γs] [Ext Γkc Γs]
    (ρ : Env Γs) (a : (Ty.opt idealAuthSessionTy).denote)
    (b : (Ty.opt (.prod idealAuthSessionTy p8PeerTy)).denote) :
    (cpaRecvTailK S K_on K_ro opk st secrets bE msg isUncorr cache rc rc' hstDec hdr kE kjo kc
        (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _)).eval
        (.cons a (.cons b ρ)) =
      (cpaRecvTailK S K_on K_ro opk st secrets bE msg isUncorr cache rc rc' hstDec hdr kE kjo kc
        (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)).eval (.cons a ρ) := by
  rw [cpaRecvTailK_ren]
  refine Computational.Proofs.SignalPqxdh.AtomicLift.compRename_eval _ _ _ _ fun v => ?_
  cases v <;> rfl

end CpaRecvTail

section CpaRecv

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

local macro "elRi" : tactic => `(tactic| refine el_ite _ rfl (el_ret _ rfl) ?_)
local macro "elOi" : tactic => `(tactic| refine el_caseOpt _ rfl (el_ret _ rfl) fun _ => ?_)

/-- **Advantage side** of the CPA recv arm: the shadow is only read (by the ideal-session scan), so
the arm is `primElim0`-equal to the original. -/
theorem cpaRecv_elim {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (P : Primitives)
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.cpaRecvKC S K_on K_ro opk fhst x sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ))]
  unfold AuthCoreKArmsBaseH.cpaRecvKC AuthCoreKArmsBase.cpaRecvKC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ hhst => ?_
  elL; elL; elL; elL; elL; elL; elRi; elRi; elB; elRi; elOi; elOi; elL; elL; elB
  refine el_caseSum _ rfl (fun _ => el_ret _ rfl) fun _ => ?_
  elL; elB; elB; elRi; elB; elOi; elL
  refine el_letEqH _ rfl fun _ hdec => ?_
  elB; elB; elB; elB; elL; elL; elL; elL; elB; elL; elL; elL; elL
  refine scanSeg_el P _ _ _ _ _ _ _ _ id _ _ _ ?_ fun _ _ => ?_
  · subst hdec hhst; revert hI; norm_eval; exact id
  rw [id_map]
  exact congrArg _ (cpaRecvTailK_eval S K_on K_ro opk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end CpaRecv

section HmSchedTail

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (asRoCache asRootRoCache bindV boolOr
  bytesBeq caseOptV hkdfRoC iasCk1_1 iasDrKey iasEphAPk iasMkSeed iasRk1 idealAuthSessionTy
  isSomeE letV p8PeerTy pkmEphAPk pkmPqRatchetMsg preKeyMsgTy queryPrim rootRoC samplePrim
  sbSpkSk spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (iasCk1_0E)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (schedPrepTy)

/-- The HMAC schedule-prep arm after the ideal-session scan, shared verbatim by
`AuthCoreKArmsBaseH` and `AuthCoreKArmsBase`, abstracted over the variables it reads. -/
@[expose] def hmSchedPrepTailK (K_ro : ℕ) {Γst Γsec ΓbE Γmsg Γun Γm Δ : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool)
    (matched? : Var Γm (.opt idealAuthSessionTy))
    [Ext Γst Δ] [Ext Γsec Δ] [Ext ΓbE Δ] [Ext Γmsg Δ] [Ext Γun Δ] [Ext Γm Δ] :
    Comp pqxdhOps pqPrimIface Δ (.opt schedPrepTy) :=
  letV (boolOr (isSomeE (v matched?)) (v isUncorr)) fun useIdeal =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .drKey96) fun dk => .ret (.pair (v dk) (asRoCache (v st))))
        fun s => .ret (.pair (iasDrKey (v s)) (asRoCache (v st))))
      (hkdfRoC K_ro st (v secrets))) fun drOut =>
  letV (.fst (v drOut)) fun drKey =>
  letV (.snd (v drOut)) fun roC' =>
  bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
  bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
      bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
      bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
      .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
          .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st))))
        fun s => .ite (v sameEph)
          (.ret (.pair (.pair (iasRk1 (v s)) (iasCk1_0E (v s))) (asRootRoCache (v st))))
          (bindV (samplePrim .bytes32) fun r => bindV (samplePrim .bytes32) fun c =>
            .ret (.pair (.pair (v r) (v c)) (asRootRoCache (v st)))))
      (rootRoC K_ro st (.fst (v drKey)) (v dhR))) fun rkOut =>
  letV (.fst (.fst (v rkOut))) fun rk1 =>
  letV (.snd (.fst (v rkOut))) fun ck1_0 =>
  letV (.snd (v rkOut)) fun rootC' =>
  bindV (.ite (v useIdeal)
      (caseOptV (v matched?)
        (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
          .ret (.pair (v ms) (v cn)))
        fun s => .ite (v sameEph)
          (.ret (.pair (iasMkSeed (v s)) (iasCk1_1 (v s))))
          (bindV (samplePrim .bytes32) fun ms => bindV (samplePrim .bytes32) fun cn =>
            .ret (.pair (v ms) (v cn))))
      (bindV (queryPrim .chainKdfSeed (v ck1_0)) fun ms =>
       bindV (queryPrim .chainKdfNext (v ck1_0)) fun cn => .ret (.pair (v ms) (v cn))))
    fun mkc =>
  letV (.fst (v mkc)) fun mkSeed =>
  letV (.snd (v mkc)) fun ck1_1 =>
  bindV (queryPrim (.spqrInitRecv 32 authMaxWireLen)
      (.pair (.snd (.snd (v drKey))) (pkmPqRatchetMsg (v msg)))) fun sp? =>
  caseOptV (v sp?) (.ret .none) fun sp =>
  .ret (.some (.pair (v isUncorr) (.pair (v matched?) (.pair (v useIdeal) (.pair (v drKey)
    (.pair (v roC') (.pair (v sameEph) (.pair (v rk1) (.pair (v ck1_0) (.pair (v rootC')
      (.pair (v mkSeed) (.pair (v ck1_1) (.snd (v sp))))))))))))))

/-- The shared schedule-prep tail evaluates the same under the shadow scan's extra binder. -/
theorem hmSchedPrepTailK_eval (K_ro : ℕ) {Γst Γsec ΓbE Γmsg Γun Γs : List (Ty pqSig)}
    (st : Var Γst authStateTy) (secrets : Var Γsec (B 192)) (bE : Var ΓbE spkBundleEntryTy)
    (msg : Var Γmsg preKeyMsgTy) (isUncorr : Var Γun .bool)
    [Ext Γst Γs] [Ext Γsec Γs] [Ext ΓbE Γs] [Ext Γmsg Γs] [Ext Γun Γs]
    (ρ : Env Γs) (a : (Ty.opt idealAuthSessionTy).denote)
    (b : (Ty.opt (.prod idealAuthSessionTy p8PeerTy)).denote) :
    (hmSchedPrepTailK K_ro st secrets bE msg isUncorr
        (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _)).eval
        (.cons a (.cons b ρ)) =
      (hmSchedPrepTailK K_ro st secrets bE msg isUncorr
        (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)).eval (.cons a ρ) := by
  have hren :
      hmSchedPrepTailK (Δ := .opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs)
          K_ro st secrets bE msg isUncorr
          (Var.zero : Var (.opt idealAuthSessionTy :: .opt (.prod idealAuthSessionTy p8PeerTy) :: Γs) _) =
        Computational.Proofs.SignalPqxdh.AtomicLift.compRename
          (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen Var.succ)
          (hmSchedPrepTailK (Δ := .opt idealAuthSessionTy :: Γs) K_ro st secrets bE msg isUncorr
            (Var.zero : Var (.opt idealAuthSessionTy :: Γs) _)) := rfl
  rw [hren]
  refine Computational.Proofs.SignalPqxdh.AtomicLift.compRename_eval _ _ _ _ fun v => ?_
  cases v <;> rfl

end HmSchedTail

section HmRecv

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (schedPrepArgsTy schedArgsTy hmRecvDataTy
  hmPreTy hmPreHTy muStTy)

/-- **Advantage side** of the HMAC schedule-prep step: equal to the original, given the shadow
invariant against the decapsulated state's ideal sessions. -/
theorem hmSchedPrep_elim {Γ₀ Δ : List (Ty pqSig)} (P : Primitives) (sh : Var Γ₀ idealShadowTy)
    [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedPrepArgsTy) (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (.fst a)).eval ρ)) :
    simulateQ (primElim0 P) ((AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a).eval ρ) =
      simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmSchedPrepKC AuthCoreKArmsBase.hmSchedPrepKC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => ?_
  refine el_letEqH _ rfl fun _ hh => ?_
  elL; elL; elL; elL; elL; elL; elL; elB; elL; elL; elL; elL
  refine scanSeg_el P _ _ _ _ _ _ _ _ id _ _ _ ?_ fun _ _ => ?_
  · subst hh ha; revert hI; norm_eval; exact id
  rw [id_map]
  exact congrArg _ (hmSchedPrepTailK_eval K_ro _ _ _ _ _ _ _ _)

/-- **Advantage side** of the HMAC schedule step. -/
theorem hmSched_elim {Γ₀ Δ : List (Ty pqSig)} (P : Primitives) (sh : Var Γ₀ idealShadowTy)
    [Ext Γ₀ Δ] (a : Expr pqxdhOps Δ schedArgsTy) (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ)
      ((ahsIdealSessions (.fst (.fst (.snd (.snd (.snd a)))))).eval ρ)) :
    simulateQ (primElim0 P) ((AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a).eval ρ) =
      simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedKC S K_on K_ro a).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P) ((AuthCoreKArmsBase.hmSchedKC S K_on K_ro a).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmSchedKC AuthCoreKArmsBase.hmSchedKC
  unfold_vhelpers
  refine el_letEqH _ rfl fun _ ha => ?_
  elL; elL; elL
  refine el_letEqH _ rfl fun _ hpa => ?_
  elL
  refine el_bindEq _ (hmSchedPrep_elim S K_on K_ro P _ _ _ ?_) fun _ => ?_
  · subst hpa ha; revert hI; norm_eval; exact id
  refine el_caseOpt _ rfl (el_ret _ rfl) fun _ => ?_
  rw [id_map]

/-- **Advantage side** of the HMAC recv tail, given the shadow invariant against the
decapsulated state's ideal sessions. -/
theorem hmRecvTail_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (.fst (.snd (.snd (.snd (.snd (v d))))))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk jt fhst mst x d sh).eval ρ) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval ρ) := by
  rw [← id_map (simulateQ (primElim0 P)
    ((AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval ρ))]
  unfold AuthCoreKArmsBaseH.hmRecvTailKC AuthCoreKArmsBase.hmRecvTailKC
  unfold_vhelpers
  elL; elL; elL; elL; elL; elL
  refine el_letEqH _ rfl fun _ hd => ?_
  elL; elL
  refine el_bindEq _ (hmSched_elim S K_on K_ro P _ _ _ ?_) fun _ => ?_
  · subst hd; revert hI; norm_eval; exact id
  rw [id_map]

end HmRecv

section HmRecvTop

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool)

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmRecvDataTy hmPreTy hmPreHTy muStTy
  hmRecvPrepC)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
  (hl_letV hl_letV_eq hl_bindV hl_ite hl_caseOptV hl_caseSumV hl_ret)

/-- Leaf invariants transfer through any simulation into `OracleComp`. -/
theorem holdsOnLeaves_simulateQ {ι ι' : Type} {spec : OracleSpec.{0, 0} ι}
    {spec' : OracleSpec.{0, 0} ι'} {α : Type} (impl : QueryImpl spec (OracleComp spec'))
    {Q : α → Prop} {m : OracleComp spec α} (hm : HoldsOnLeaves Q m) :
    HoldsOnLeaves Q (simulateQ impl m) := by
  classical
  have he : (m >>= fun a => Pure.pure (a, decide (Q a))) = (m >>= fun a => Pure.pure (a, true)) :=
    hm.bind_congr _ _ (fun a ha => by simp [ha])
  refine ⟨fun {β} F G hFG => ?_⟩
  let H : α × Bool → OracleComp spec' β := fun p => if p.2 then G p.1 else F p.1
  have hF : F = fun a => H (a, decide (Q a)) := by
    funext a; by_cases ha : Q a <;> simp [H, ha, hFG a]
  have hG : G = fun a => H (a, true) := by funext a; simp [H]
  have he' := congrArg (fun x => simulateQ impl x >>= H) he
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] at he'
  rw [hF, hG]; exact he'

/-- `el_bindEq`, with the continuation relation needed only on the leaves of the shared prefix. -/
theorem el_bindEqLeaves {Γ' Γ : List (Ty pqSig)} {a t t' : Ty pqSig} (P : Primitives)
    {f : t.denote → t'.denote} (Q : a.denote → Prop)
    {c' : Comp pqxdhOps pqPrimIface Γ' a} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k' : Comp pqxdhOps pqPrimIface (a :: Γ') t'} {k : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (h : c'.eval ρ' = c.eval ρ) (hQ : HoldsOnLeaves Q (c.eval ρ))
    (hk : ∀ x, Q x → simulateQ (primElim0 P) (k'.eval (.cons x ρ')) =
      f <$> simulateQ (primElim0 P) (k.eval (.cons x ρ))) :
    simulateQ (primElim0 P) ((Comp.bind c' k').eval ρ') =
      f <$> simulateQ (primElim0 P) ((Comp.bind c k).eval ρ) := by
  simp only [Comp.eval, simulateQ_bind, h, map_bind]
  exact (holdsOnLeaves_simulateQ _ hQ).bind_congr _ _ hk

/-- `el_caseOpt`, remembering the scrutinee in the `some` branch. -/
theorem el_caseOptH {Γ' Γ : List (Ty pqSig)} {a t t' : Ty pqSig} (P : Primitives)
    {f : t.denote → t'.denote}
    {e' : Expr pqxdhOps Γ' (.opt a)} {e : Expr pqxdhOps Γ (.opt a)}
    {n' : Comp pqxdhOps pqPrimIface Γ' t'} {n : Comp pqxdhOps pqPrimIface Γ t}
    {s' : Comp pqxdhOps pqPrimIface (a :: Γ') t'} {s : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hn : simulateQ (primElim0 P) (n'.eval ρ') = f <$> simulateQ (primElim0 P) (n.eval ρ))
    (hs : ∀ x, e.eval ρ = some x → simulateQ (primElim0 P) (s'.eval (.cons x ρ')) =
      f <$> simulateQ (primElim0 P) (s.eval (.cons x ρ))) :
    simulateQ (primElim0 P) ((Comp.caseOpt e' n' s').eval ρ') =
      f <$> simulateQ (primElim0 P) ((Comp.caseOpt e n s).eval ρ) := by
  simp only [Comp.eval, he]
  cases h : e.eval ρ with
  | none => exact hn
  | some x => exact hs x h

/-- Leaf predicate: a successful HMAC recv prep output carries a decapsulated state whose ideal
sessions are `I0`. -/
def HstDecIdealEq
    (I0 : (Ty.list _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy : Ty pqSig).denote)
    (d? : (Ty.opt hmRecvDataTy : Ty pqSig).denote) : Prop :=
  ∀ d, d? = some d → d.2.2.2.2.1.2.2.2 = I0

/-- Every successful leaf of the shared HMAC recv prep carries a decapsulated state with the
same ideal sessions as the incoming state. -/
theorem hmRecvPrep_idealS {Γ₁ Γ₂ Δ : List (Ty pqSig)} (K : ℕ)
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env Δ) :
    HoldsOnLeaves (HstDecIdealEq ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ))
      ((hmRecvPrepC S K opk fhst x).eval ρ) := by
  have hNone : ∀ {Γ' : List (Ty pqSig)} (ρ' : Env Γ'),
      HoldsOnLeaves (HstDecIdealEq ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ))
        ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt hmRecvDataTy))).eval ρ') :=
    fun _ => HoldsOnLeaves.pure (by intro _ h; cases h)
  unfold hmRecvPrepC
  refine hl_letV_eq fun hst hhstEq => ?_
  refine hl_letV fun _ => ?_
  iterate 3 refine hl_letV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_ite (hNone _) ?_
  refine hl_bindV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  iterate 2 refine hl_letV fun _ => ?_
  refine hl_bindV fun _ => ?_
  refine hl_caseSumV (fun _ => hNone _) fun _ => ?_
  refine hl_letV fun _ => ?_
  iterate 2 refine hl_bindV fun _ => ?_
  refine hl_ite (hNone _) ?_
  refine hl_bindV fun _ => ?_
  refine hl_caseOptV (hNone _) fun _ => ?_
  refine hl_letV fun _ => ?_
  refine hl_letV_eq fun hstDec hhstDecEq => ?_
  iterate 4 refine hl_bindV fun _ => ?_
  refine hl_letV fun _ => ?_
  refine hl_bindV fun _ => ?_
  refine hl_ret ?_
  intro d hSome
  simp only [v, Expr.eval,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
    ext_refl_wk, get_cons_succ, get_cons_zero] at hSome
  cases hSome
  subst hhstDecEq hhstEq
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsInitKemRecs, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsRecvKemRecs,
    ahsIdealSessions, ahsfHybrid, v, Expr.eval]
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine.ext_step_wk,
    ext_refl_wk, get_cons_succ, get_cons_zero]

/-- The HMAC recv output map on the advantage side when the shadow passes through unchanged. -/
@[expose] def withShK (sh0 : idealShadowTy.denote) : hmPreTy.denote → hmPreHTy.denote :=
  Sum.map (fun r => (r, sh0)) id

/-- **Advantage side** of the HMAC recv arm: the shadow is only read, and is passed through. -/
theorem hmRecv_elim {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)} (P : Primitives)
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) (sh : Var Γ₅ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] (ρ : Env Δ)
    (hI : ShElimInv P ((v sh).eval ρ) ((ahsIdealSessions (ahsfHybrid (v fhst))).eval ρ)) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsBaseH.hmRecvKC S K_on K_ro opk jt fhst mst x sh).eval ρ) =
      withShK ((v sh).eval ρ) <$> simulateQ (primElim0 P)
        ((AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  unfold AuthCoreKArmsBaseH.hmRecvKC AuthCoreKArmsBase.hmRecvKC
  unfold_vhelpers
  refine el_bindEqLeaves P (HstDecIdealEq _) rfl (hmRecvPrep_idealS S opk K_on fhst x ρ) fun d hd => ?_
  refine el_caseOptH P rfl (el_ret _ ?_) fun d' hdd => ?_
  · norm_eval; rfl
  refine el_bindEq _ (hmRecvTail_elim S K_on K_ro opk P _ _ _ _ _ _ _ ?_) fun _ => ?_
  · have hd' := hd d' (by revert hdd; norm_eval; exact id)
    revert hI hd'; norm_eval; intro hI hd'; rw [hd']; exact hI
  exact el_ret _ (by norm_eval; rfl)

end HmRecvTop

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine
