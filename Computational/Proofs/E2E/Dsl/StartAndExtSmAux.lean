/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.M3Interfaces -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.TablesHonest

/-!
# Auxiliary pure expressions for session start and promoted routing

Defines tag-3 PreKey wire-parser equivalences, bounded list and header helpers over the
driver-state types, initial `sessionSchemeFixedSpk` party and game state constructors, and the
pure promotion guard and instance-creation expressions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.StartAndExtSmAux

open _root_.Computational.Proofs.E2E.Dsl.ClampsLossless
  (e2ePartneredInnerBytes_lossless spqrV1InitOp_eval_lossless)
open _root_.Computational.Proofs.E2E.Dsl.DrSessionSimHooks (keyVec_bytesToKey32_vec)
open _root_.Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsDec e2eGsEnc e2eGsTy)
open _root_.Computational.Proofs.E2E.Dsl.M3Interfaces
  (DrvMirrorBounded e2eDrvStateEnc e2eDrvStateTy e2eInstMetaEnc e2eInstMetaTy e2eMirrorBaseEnc
   e2eMirrorBaseTy e2eMirrorBundleEntryTy e2eMirrorOpkEntryTy e2eMirrorPrinEntryTy e2eMirrorSendEnc
   e2eMirrorSendEntryTy e2eModelInstEnc e2eModelInstTy)
open _root_.Computational.Proofs.E2E.Dsl.PqxdhSimTypes
  (Ext bndIkB bndOpkB bndPqB bndSpkB cost_v e2eKeyIndStateTy eAny eCaseOpt eCaseSum eFind eLet
   eval_optMapE hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId optMapE take_map_le v)
open _root_.Computational.Proofs.E2E.Dsl.SmReachInv
  (SmReachBounded dedupComp smReachBounded_initState)
open _root_.Computational.Proofs.E2E.Dsl.TablesHonest
  (bundleOfV_bundleV cost_e2eCryptoOp cost_e2ePureOp e2eCryptoOp e2ePureOp eval_e2eCryptoOp
   eval_e2ePureOp hdrOfV_hdrV sidOfV_sidV sidV_sidOfV)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.LibsignalSession
  (Crypto GhostState KeyPair Params PrivateKey PublicKey SessionState currentVersion
   initializeInitiatorSession initializeRecipientSession maxReceiverChains rootCreateChain)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open _root_.CryptoGames.SM (GameState initState)
open _root_.CryptoVerification.E2E
  (BHE2EDrvState BHModelInst Bytes ModelDriverBase ModelDriverInstanceMeta PreKeyMessageFields
   SampledSessionKey bhBaseOpkOk bhBytesWord bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
   bhDrvSessionInitPrin? bhE2EFinishStartSpk bhE2EGuard bhExpectedPreKeyMsg bhHdrOfPreKeyMsg
   bhIdKeyOf bhInitRegId bhKeySOf bhOpkAvailable bhParseDjbKeyField bhParseInnerMsgFieldWithRest
   bhParseKyberCtField bhParseOptPreKeyId bhParseUint32Field bhPartneredInnerBytes
   bhReadProstVarint initKeysOfSampled paramsIdsWithSpqr sessionSchemeFixedSpk)
open _root_.CryptoVerification.E2E.Costed
  (BV256 E2ECryptoOp E2EPureOp FinT GhostStT IdKey PU32 U32 boolToParty bundleOfV bundleT bundleV
   drKeyOfV e2eDecodePreKeyMsg e2eDecodePreKeyRaw e2eExpectedPreKeyMsg e2eHdrOfPreKeyMsg e2eOps
   e2eParseDjbKeyField e2eParseInnerMsgField e2eParseKyberCtField e2eParseOptPreKeyId
   e2eParseUint32Field e2ePartneredInnerBytes e2eReadProstVarint e2eSig ghostJoinEval hdrOfV hdrT
   hdrV keyIndRT keyIndRdec sidOfV sidT)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open _root_.ReductionDsl (Env Expr Ops Ty Var bits)

/-! ## Per-constructor `E2EPureOp.eval` lemmas -/

private theorem e2ePureOp_eval_finEq {ℓ n : ℕ} (p : Fin n × Fin n) :
    E2EPureOp.eval ℓ (.finEq n) p = (p.1 == p.2) := rfl

private theorem e2ePureOp_eval_finVal {ℓ n : ℕ} (k : Fin n) :
    E2EPureOp.eval ℓ (.finVal n) k = k.val := rfl

private theorem e2ePureOp_eval_pu32Eq {ℓ : ℕ} (p : UInt32 × UInt32) :
    E2EPureOp.eval ℓ .pu32Eq p = (p.1 == p.2) := rfl

private theorem e2ePureOp_eval_pu32OfNat {ℓ : ℕ} (n : ℕ) :
    E2EPureOp.eval ℓ .pu32OfNat n = UInt32.ofNat n := rfl

private theorem e2ePureOp_eval_pu32ToNat {ℓ : ℕ} (k : UInt32) :
    E2EPureOp.eval ℓ .pu32ToNat k = k.toNat := rfl

private theorem e2ePureOp_eval_pbytesEq {ℓ : ℕ} (w₁ w₂ : ℕ+)
    (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ (.pbytesEq w₁ w₂) p = (p.1 == p.2) := rfl

private theorem e2ePureOp_eval_pbytesLen {ℓ : ℕ} (w : ℕ+) (x : SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ (.pbytesLen w) x = x.length := rfl

private theorem e2ePureOp_eval_pbytesToBv256 {ℓ : ℕ} (bs : SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ .pbytesToBv256 bs = bhBytesWord bs := rfl

private theorem e2ePureOp_eval_u32Lit {ℓ : ℕ} (v : BitVec 32) (u : PUnit) :
    E2EPureOp.eval ℓ (.u32Lit v) u = v := rfl

private theorem e2ePureOp_eval_u32OfNat {ℓ : ℕ} (n : ℕ) :
    E2EPureOp.eval ℓ .u32OfNat n = BitVec.ofNat 32 n := rfl

private theorem e2ePureOp_eval_idKeyOfPbytes {ℓ : ℕ} (bs : SignalPqxdh.Bytes) :
    E2EPureOp.eval ℓ .idKeyOfPbytes bs = bhIdKeyOf bs := rfl

private theorem e2ePureOp_eval_ghostStateJoin {ℓ : ℕ}
    (x : (E2EPureOp.dom ℓ .ghostStateJoin).denote) :
    E2EPureOp.eval ℓ .ghostStateJoin x = ghostJoinEval (ℓ := ℓ) x := rfl

/-! ## Tag-3 PreKey wire parser equivalences -/

section WireEquiv

theorem e2eReadProstVarint_eq : ∀ bs : List (BitVec 8),
    e2eReadProstVarint bs = bhReadProstVarint bs
  | [] => rfl
  | b :: rest => by
    simp only [e2eReadProstVarint, bhReadProstVarint]
    split_ifs
    · rfl
    · rw [e2eReadProstVarint_eq rest]

theorem e2eParseOptPreKeyId_eq (bs : List (BitVec 8)) :
    e2eParseOptPreKeyId bs = bhParseOptPreKeyId bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [e2eParseOptPreKeyId, bhParseOptPreKeyId, e2eReadProstVarint_eq]

theorem e2eParseUint32Field_eq (k : BitVec 8) (bs : List (BitVec 8)) :
    e2eParseUint32Field k bs = bhParseUint32Field k bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [e2eParseUint32Field, bhParseUint32Field, e2eReadProstVarint_eq]

theorem e2eParseDjbKeyField_eq (k : BitVec 8) (bs : List (BitVec 8)) :
    e2eParseDjbKeyField k bs = bhParseDjbKeyField k bs := by
  unfold e2eParseDjbKeyField bhParseDjbKeyField
  rfl

theorem e2eParseInnerMsgField_eq (bs : List (BitVec 8)) :
    e2eParseInnerMsgField bs = bhParseInnerMsgFieldWithRest bs := by
  rcases bs with _ | ⟨b, rest⟩
  · rfl
  · unfold e2eParseInnerMsgField bhParseInnerMsgFieldWithRest
    by_cases hb : b = 0x22#8
    · subst hb
      simp [e2eReadProstVarint_eq]
    · split <;> simp_all

theorem e2eParseKyberCtField_eq (bs : List (BitVec 8)) :
    e2eParseKyberCtField bs = bhParseKyberCtField bs := by
  unfold e2eParseKyberCtField bhParseKyberCtField
  rfl

theorem e2eDecodePreKeyRaw_eq (c : Bytes) :
    e2eDecodePreKeyRaw c = bhDecodePreKeyMsgERaw c := by
  unfold e2eDecodePreKeyRaw bhDecodePreKeyMsgERaw
  rcases c with _ | ⟨t, _ | ⟨ver, proto⟩⟩
  · rfl
  · rfl
  · simp only [e2eParseOptPreKeyId_eq, e2eParseDjbKeyField_eq, e2eParseInnerMsgField_eq,
      e2eParseUint32Field_eq, e2eParseKyberCtField_eq]

@[simp] theorem e2eDecodePreKeyMsg_eq (c : Bytes) :
    e2eDecodePreKeyMsg c = bhDecodePreKeyMsgE c := by
  unfold e2eDecodePreKeyMsg bhDecodePreKeyMsgE
  rw [e2eDecodePreKeyRaw_eq]
  cases bhDecodePreKeyMsgERaw c <;> rfl

@[simp] theorem e2eHdrOfPreKeyMsg_eq (m : PreKeyMessageFields) :
    e2eHdrOfPreKeyMsg m = bhHdrOfPreKeyMsg m := rfl

@[simp] theorem e2eExpectedPreKeyMsg_eq (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (inner : Bytes) :
    e2eExpectedPreKeyMsg regIdA hdr inner = bhExpectedPreKeyMsg regIdA hdr inner := rfl

theorem e2ePartneredInnerBytes_false_eq (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) :
    e2ePartneredInnerBytes false regIdA hdr c = bhPartneredInnerBytes false regIdA hdr c := by
  rw [e2ePartneredInnerBytes_lossless]
  unfold bhPartneredInnerBytes
  simp only [Bool.not_false, ↓reduceIte, e2eDecodePreKeyMsg_eq, e2eExpectedPreKeyMsg_eq]
  cases bhDecodePreKeyMsgE c <;> rfl

end WireEquiv

/-! ## Field projections, bounded list helpers, and header equality -/

section ListAndHdrHelpers

variable {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)

@[expose] def mbPrins {O : Ops (e2eSig ℓ)} {Γ} (ds : Expr O Γ (e2eMirrorBaseTy S ℓ)) :
    Expr O Γ (.list (e2eMirrorPrinEntryTy S)) := .fst ds
@[expose] def mbBundles {O : Ops (e2eSig ℓ)} {Γ} (ds : Expr O Γ (e2eMirrorBaseTy S ℓ)) :
    Expr O Γ (.list (e2eMirrorBundleEntryTy S)) := .fst (.snd ds)
@[expose] def mbOpks {O : Ops (e2eSig ℓ)} {Γ} (ds : Expr O Γ (e2eMirrorBaseTy S ℓ)) :
    Expr O Γ (.list (e2eMirrorOpkEntryTy S)) := .fst (.snd (.snd ds))
@[expose] def mbSends {O : Ops (e2eSig ℓ)} {Γ} (ds : Expr O Γ (e2eMirrorBaseTy S ℓ)) :
    Expr O Γ (.list (e2eMirrorSendEntryTy S ℓ)) := .snd (.snd (.snd ds))

@[expose] def imBobAccepted {O : Ops (e2eSig ℓ)} {Γ} (im : Expr O Γ (e2eInstMetaTy S ℓ)) :
    Expr O Γ .bool := .fst im
@[expose] def imIkACorr {O : Ops (e2eSig ℓ)} {Γ} (im : Expr O Γ (e2eInstMetaTy S ℓ)) :
    Expr O Γ .bool := .fst (.snd im)
@[expose] def imRespPrin {O : Ops (e2eSig ℓ)} {Γ} (im : Expr O Γ (e2eInstMetaTy S ℓ)) :
    Expr O Γ (.opt (FinT S.N_id)) := .fst (.snd (.snd im))
@[expose] def imRespSpkIdx {O : Ops (e2eSig ℓ)} {Γ} (im : Expr O Γ (e2eInstMetaTy S ℓ)) :
    Expr O Γ (.opt (FinT S.N_recv)) := .fst (.snd (.snd (.snd im)))
@[expose] def imOpkId {O : Ops (e2eSig ℓ)} {Γ} (im : Expr O Γ (e2eInstMetaTy S ℓ)) :
    Expr O Γ (.opt PU32) := .snd (.snd (.snd (.snd im)))

@[expose] def miSid {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ (sidT S) := .fst d
@[expose] def miHdr {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ hdrT := .fst (.snd d)
@[expose] def miIdA {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ IdKey := .fst (.snd (.snd d))
@[expose] def miIdB {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ IdKey := .fst (.snd (.snd (.snd d)))
@[expose] def miSpkCoins {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ BV256 := .fst (.snd (.snd (.snd (.snd d))))
def miGs {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ)) :
    Expr O Γ (.opt (e2eGsTy ℓ)) := .snd (.snd (.snd (.snd (.snd d))))

@[expose] def miSetGsE {O : Ops (e2eSig ℓ)} {Γ} (d : Expr O Γ (e2eModelInstTy S ℓ))
    (gs? : Expr O Γ (.opt (e2eGsTy ℓ))) : Expr O Γ (e2eModelInstTy S ℓ) :=
  eLet (.pair d gs?) fun p =>
    .pair (miSid (.fst (v p))) (.pair (miHdr (.fst (v p))) (.pair (miIdA (.fst (v p)))
      (.pair (miIdB (.fst (v p))) (.pair (miSpkCoins (.fst (v p))) (.snd (v p))))))

@[expose] def drvBase {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (e2eMirrorBaseTy S ℓ) := .fst σ
@[expose] def drvCorrPrins {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.list (FinT S.N_id)) := .fst (.snd σ)
@[expose] def drvRevAndConsumed {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.prod (.list (.prod (FinT S.N_id) (FinT S.N_recv)))
      (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))))) := .fst (.snd (.snd σ))
@[expose] def drvRevSpks {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.list (.prod (FinT S.N_id) (FinT S.N_recv))) := .fst (.fst (.snd (.snd σ)))
@[expose] def drvConsumedOpks {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)))) :=
  .snd (.fst (.snd (.snd σ)))
@[expose] def drvInsts {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.list (e2eModelInstTy S ℓ)) := .fst (.snd (.snd (.snd σ)))
@[expose] def drvInstMeta {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (.list (e2eInstMetaTy S ℓ)) := .fst (.snd (.snd (.snd (.snd σ))))
@[expose] def drvSt {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ (e2eKeyIndStateTy ℓ S) := .fst (.snd (.snd (.snd (.snd (.snd σ)))))
@[expose] def drvB {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ .bool := .fst (.snd (.snd (.snd (.snd (.snd (.snd σ))))))
def drvPaused {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ)) :
    Expr O Γ .bool := .snd (.snd (.snd (.snd (.snd (.snd (.snd σ))))))

@[expose] def drvSetInstsAndMetaE {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ))
    (insts : Expr O Γ (.list (e2eModelInstTy S ℓ)))
    (metaL : Expr O Γ (.list (e2eInstMetaTy S ℓ))) : Expr O Γ (e2eDrvStateTy S ℓ) :=
  eLet (.pair σ (.pair insts metaL)) fun p =>
    .pair (drvBase (.fst (v p))) (.pair (drvCorrPrins (.fst (v p)))
      (.pair (drvRevAndConsumed (.fst (v p)))
        (.pair (.fst (.snd (v p)))
          (.pair (.snd (.snd (v p)))
            (.snd (.snd (.snd (.snd (.snd (.fst (v p)))))))))))

@[expose] def drvSetInstMetaE {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ))
    (metaL : Expr O Γ (.list (e2eInstMetaTy S ℓ))) : Expr O Γ (e2eDrvStateTy S ℓ) :=
  eLet (.pair σ metaL) fun p =>
    .pair (drvBase (.fst (v p))) (.pair (drvCorrPrins (.fst (v p)))
      (.pair (drvRevAndConsumed (.fst (v p)))
        (.pair (drvInsts (.fst (v p)))
          (.pair (.snd (v p))
            (.snd (.snd (.snd (.snd (.snd (.fst (v p)))))))))))

@[expose] def drvSetInstsAndPausedE {O : Ops (e2eSig ℓ)} {Γ} (σ : Expr O Γ (e2eDrvStateTy S ℓ))
    (insts : Expr O Γ (.list (e2eModelInstTy S ℓ)))
    (pausedE : Expr O Γ .bool) : Expr O Γ (e2eDrvStateTy S ℓ) :=
  eLet (.pair σ (.pair insts pausedE)) fun p =>
    .pair (drvBase (.fst (v p))) (.pair (drvCorrPrins (.fst (v p)))
      (.pair (drvRevAndConsumed (.fst (v p)))
        (.pair (.fst (.snd (v p)))
          (.pair (drvInstMeta (.fst (v p)))
            (.pair (drvSt (.fst (v p)))
              (.pair (drvB (.fst (v p))) (.snd (.snd (v p)))))))))

@[simp] theorem eval_miSetGsE {O : Ops (e2eSig ℓ)} {Γ}
    (dE : Expr O Γ (e2eModelInstTy S ℓ)) (gsE : Expr O Γ (.opt (e2eGsTy ℓ))) (ρ : Env Γ)
    {d : BHModelInst S ℓ} {gs? : Option (GameState (GhostState Bytes) (Plain ℓ) Bytes)}
    (hd : dE.eval ρ = e2eModelInstEnc d) (hgs : gsE.eval ρ = gs?.map e2eGsEnc) :
    (miSetGsE dE gsE).eval ρ = e2eModelInstEnc { d with gs := gs? } :=
  E2EStateRepr.eval_miSetGsE dE gsE ρ hd hgs

@[simp] theorem eval_drvSetInstMetaE {O : Ops (e2eSig ℓ)} {Γ}
    (σE : Expr O Γ (e2eDrvStateTy S ℓ))
    (metaE : Expr O Γ (.list (e2eInstMetaTy S ℓ))) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} {ms : List (ModelDriverInstanceMeta S)}
    (hσ : σE.eval ρ = e2eDrvStateEnc σ) (hm : metaE.eval ρ = ms.map e2eInstMetaEnc) :
    (drvSetInstMetaE σE metaE).eval ρ = e2eDrvStateEnc { σ with instMeta := ms } :=
  E2EStateRepr.eval_drvSetInstMetaE σE metaE ρ hσ hm

@[simp] theorem eval_drvSetInstsAndPausedE {O : Ops (e2eSig ℓ)} {Γ}
    (σE : Expr O Γ (e2eDrvStateTy S ℓ))
    (instsE : Expr O Γ (.list (e2eModelInstTy S ℓ)))
    (pausedE : Expr O Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} {ds : List (BHModelInst S ℓ)}
    (hσ : σE.eval ρ = e2eDrvStateEnc σ) (hds : instsE.eval ρ = ds.map e2eModelInstEnc) :
    (drvSetInstsAndPausedE σE instsE pausedE).eval ρ =
      e2eDrvStateEnc { σ with insts := ds, paused := pausedE.eval ρ } := by
  simp only [drvSetInstsAndPausedE, drvBase, drvCorrPrins, drvRevAndConsumed,
    drvInstMeta, drvSt, drvB, eLet, v, Ext.wk, Expr.eval, Env.get, hσ, hds, e2eDrvStateEnc]

@[expose] def listSnocE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (xs : Expr O Γ (.list τ)) (x : Expr O Γ τ) : Expr O Γ (.list τ) :=
  .appendL (K + 1) xs (.cons x .nil)

@[simp] theorem eval_listSnocE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (xs : Expr O Γ (.list τ)) (x : Expr O Γ τ) (ρ : Env Γ)
    (hlen : (xs.eval ρ).length ≤ K) :
    (listSnocE K xs x).eval ρ = xs.eval ρ ++ [x.eval ρ] :=
  E2EStateRepr.eval_listSnocE K xs x ρ hlen

@[expose] def listGetOptE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) : Expr O Γ (.opt τ) :=
  eLet (.pair l (.pair idx (.len l))) fun p =>
    .snd (.foldrB K (.fst (v p)) (.pair (.nat 0) .none)
      (.pair (.add (.fst .v1) (.nat 1))
        (.ite (.eqN (.add (.fst (.snd .v2)) (.add (.fst .v1) (.nat 1))) (.snd (.snd .v2)))
          (.some .v0) (.snd .v1))))

@[simp] theorem eval_listGetOptE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (listGetOptE K l idx).eval ρ = (l.eval ρ)[idx.eval ρ]? :=
  E2EStateRepr.eval_listGetOptE K l idx ρ hlen

theorem cost_listGetOptE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) :
    (listGetOptE K l idx).cost ≤ 2 * l.cost + idx.cost + 32 * K + 20 :=
  E2EStateRepr.cost_listGetOptE K l idx

attribute [local irreducible] listGetOptE

@[expose] def listSetE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) (val : Expr O Γ τ) : Expr O Γ (.list τ) :=
  eLet (.pair l (.pair idx (.pair val (.len l)))) fun p =>
    .snd (.foldrB K (.fst (v p)) (.pair (.nat 0) .nil)
      (.pair (.add (.fst .v1) (.nat 1))
        (.cons
          (.ite (.eqN (.add (.fst (.snd .v2)) (.add (.fst .v1) (.nat 1)))
                      (.snd (.snd (.snd .v2))))
            (.fst (.snd (.snd .v2))) .v0)
          (.snd .v1))))

@[simp] theorem eval_listSetE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) (val : Expr O Γ τ) (ρ : Env Γ)
    (hlen : (l.eval ρ).length ≤ K) :
    (listSetE K l idx val).eval ρ = (l.eval ρ).set (idx.eval ρ) (val.eval ρ) :=
  E2EStateRepr.eval_listSetE K l idx val ρ hlen

theorem cost_listSetE (K : ℕ) {O : Ops (e2eSig ℓ)} {Γ} {τ : Ty (e2eSig ℓ)}
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) (val : Expr O Γ τ) :
    (listSetE K l idx val).cost ≤ 2 * l.cost + idx.cost + val.cost + 36 * K + 24 :=
  E2EStateRepr.cost_listSetE K l idx val

attribute [local irreducible] listSetE

@[expose] def e2eSidEqE {Γ} (a b : E2EExpr Γ (sidT S)) : E2EExpr Γ .bool :=
  eLet (.pair a b) fun p =>
    eCaseSum (.fst (v p))
      (fun a1 => eCaseSum (.snd (v p))
        (fun b1 => .and
          (e2ePureOp (.finEq S.N_id) (.pair (.fst (v a1)) (.fst (v b1))))
          (e2ePureOp (.finEq S.N_send_opk) (.pair (.snd (v a1)) (.snd (v b1)))))
        (fun _ => .bool false))
      (fun ar => eCaseSum (.snd (v p))
        (fun _ => .bool false)
        (fun br => eCaseSum (v ar)
          (fun a2 => eCaseSum (v br)
            (fun b2 => .and
              (e2ePureOp (.finEq S.N_id) (.pair (.fst (v a2)) (.fst (v b2))))
              (e2ePureOp (.finEq S.N_send_no_opk) (.pair (.snd (v a2)) (.snd (v b2)))))
            (fun _ => .bool false))
          (fun ar2 => eCaseSum (v br)
            (fun _ => .bool false)
            (fun br2 => eCaseSum (v ar2)
              (fun a3 => eCaseSum (v br2)
                (fun b3 => .and
                  (e2ePureOp (.finEq S.N_id) (.pair (.fst (v a3)) (.fst (v b3))))
                  (.and
                    (e2ePureOp (.finEq S.N_recv) (.pair (.fst (.snd (v a3))) (.fst (.snd (v b3)))))
                    (e2ePureOp (.finEq S.N_opk) (.pair (.snd (.snd (v a3))) (.snd (.snd (v b3)))))))
                (fun _ => .bool false))
              (fun a4 => eCaseSum (v br2)
                (fun _ => .bool false)
                (fun b4 => .and
                  (e2ePureOp (.finEq S.N_id) (.pair (.fst (v a4)) (.fst (v b4))))
                  (.and
                    (e2ePureOp (.finEq S.N_recv) (.pair (.fst (.snd (v a4))) (.fst (.snd (v b4)))))
                    (e2ePureOp (.finEq S.N_no_opk)
                      (.pair (.snd (.snd (v a4))) (.snd (.snd (v b4))))))))))))

@[simp] theorem eval_e2eSidEqE {Γ} (a b : E2EExpr Γ (sidT S)) (ρ : Env Γ) :
    (e2eSidEqE a b).eval ρ = (sidOfV (a.eval ρ) == sidOfV (b.eval ρ)) := by
  rcases ha : a.eval ρ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  all_goals rcases hb : b.eval ρ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  all_goals simp only [e2eSidEqE, sidOfV, eLet, eCaseSum, v, Ext.wk,
    Expr.eval, eval_e2ePureOp, e2ePureOp_eval_finEq, Env.get, ha, hb]
  all_goals try rfl
  all_goals rw [Bool.eq_iff_iff]
  all_goals simp [beq_iff_eq]

theorem cost_e2eSidEqE {Γ} (a b : E2EExpr Γ (sidT S)) :
    (e2eSidEqE a b).cost ≤ a.cost + b.cost + 80 := by
  simp only [e2eSidEqE, eLet, eCaseSum, Expr.cost, cost_v, cost_e2ePureOp, E2EPureOp.cost]
  omega

attribute [local irreducible] e2eSidEqE

@[expose] def optPu32EqE {Γ} (a b : E2EExpr Γ (.opt PU32)) : E2EExpr Γ .bool :=
  eLet (.pair a b) fun p =>
    eCaseOpt (.fst (v p))
      (eCaseOpt (.snd (v p)) (.bool true) (fun _ => .bool false))
      (fun x => eCaseOpt (.snd (v p)) (.bool false)
        (fun y => e2ePureOp .pu32Eq (.pair (v x) (v y))))

@[simp] theorem eval_optPu32EqE {Γ} (a b : E2EExpr Γ (.opt PU32)) (ρ : Env Γ) :
    (optPu32EqE a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  rcases ha : a.eval ρ with _ | x
  all_goals rcases hb : b.eval ρ with _ | y
  all_goals simp only [optPu32EqE, eLet, eCaseOpt, v, Ext.wk,
    Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pu32Eq, Env.get, ha, hb]
  all_goals rfl

@[expose] def hdrEqE {Γ} (a b : E2EExpr Γ hdrT) : E2EExpr Γ .bool :=
  eLet (.pair a b) fun p =>
    .and
      (.and
        (e2ePureOp (.pbytesEq 32 32) (.pair (hdrIkA (.fst (v p))) (hdrIkA (.snd (v p)))))
        (e2ePureOp (.pbytesEq 32 32) (.pair (hdrEkA (.fst (v p))) (hdrEkA (.snd (v p))))))
      (.and
        (.and
          (e2ePureOp .pu32Eq (.pair (hdrSpkId (.fst (v p))) (hdrSpkId (.snd (v p)))))
          (optPu32EqE (hdrOpkId (.fst (v p))) (hdrOpkId (.snd (v p)))))
        (.and
          (e2ePureOp .pu32Eq (.pair (hdrPqId (.fst (v p))) (hdrPqId (.snd (v p)))))
          (e2ePureOp (.pbytesEq 1568 1568) (.pair (hdrKemCt (.fst (v p))) (hdrKemCt (.snd (v p)))))))

@[simp] theorem eval_hdrEqE {Γ} (a b : E2EExpr Γ hdrT) (ρ : Env Γ) :
    (hdrEqE a b).eval ρ = (hdrOfV (a.eval ρ) == hdrOfV (b.eval ρ)) := by
  rcases ha : a.eval ρ with ⟨ik1, ek1, s1, o1, p1, k1⟩
  rcases hb : b.eval ρ with ⟨ik2, ek2, s2, o2, p2, k2⟩
  simp only [hdrEqE, hdrOfV, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt,
    eLet, v, Ext.wk, Expr.eval, eval_optPu32EqE,
    eval_e2ePureOp, e2ePureOp_eval_pbytesEq, e2ePureOp_eval_pu32Eq, Env.get, ha, hb]
  rw [Bool.eq_iff_iff]
  simp [beq_iff_eq, SignalPqxdh.HandshakeHdr.mk.injEq, and_assoc]

theorem cost_hdrEqE {Γ} (a b : E2EExpr Γ hdrT) :
    (hdrEqE a b).cost ≤ a.cost + b.cost + 3400 := by
  simp only [hdrEqE, optPu32EqE, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt,
    eLet, eCaseOpt, Expr.cost, cost_v, cost_e2ePureOp, E2EPureOp.cost, PNat.val_ofNat]
  omega

attribute [local irreducible] hdrEqE

@[expose] def bhDrvSessionInitPrinE {Γ} (sidE : E2EExpr Γ (sidT S)) : E2EExpr Γ (.opt (FinT S.N_id)) :=
  eCaseSum sidE
    (fun ui => .some (.fst (v ui)))
    (fun r => eCaseSum (v r) (fun ui => .some (.fst (v ui))) (fun _ => .none))

@[simp] theorem eval_bhDrvSessionInitPrinE {Γ} (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ) :
    (bhDrvSessionInitPrinE sidE).eval ρ = bhDrvSessionInitPrin? (sidOfV (sidE.eval ρ)) := by
  rcases h : sidE.eval ρ with ⟨u, _⟩ | ⟨u, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    simp only [bhDrvSessionInitPrinE, bhDrvSessionInitPrin?, sidOfV, eCaseSum,
      v, Ext.wk, Expr.eval, Env.get, h]

@[expose] def bhInitRegIdE {Γ} (sidE : E2EExpr Γ (sidT S)) : E2EExpr Γ U32 :=
  eCaseOpt (bhDrvSessionInitPrinE sidE)
    (e2ePureOp (.u32Lit 0#32) .unit)
    (fun u => e2ePureOp .u32OfNat (e2ePureOp (.finVal S.N_id) (v u)))

@[simp] theorem eval_bhInitRegIdE {Γ} (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ) :
    (bhInitRegIdE sidE).eval ρ = bhInitRegId (sidOfV (sidE.eval ρ)) := by
  simp only [bhInitRegIdE, bhInitRegId, eCaseOpt, Expr.eval, eval_bhDrvSessionInitPrinE]
  rcases bhDrvSessionInitPrin? (sidOfV (sidE.eval ρ)) with _ | u
  · simp only [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32Lit]
  · simp only [v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_u32OfNat,
      e2ePureOp_eval_finVal, Env.get]

end ListAndHdrHelpers

/-! ## Initial `sessionSchemeFixedSpk` party and game state expressions -/

section SessionInit

variable {ℓ : ℕ} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)

private theorem privKey_roundtrip (sk : PrivateKey) :
    PrivateKey.mk (keyToBytesVec32 (bytesToKey32 sk.bytes.toList)) = sk := by
  cases sk with
  | mk bs =>
    simp [keyVec_bytesToKey32_vec]

/-- Construct Bob's initial `GhostState Bytes` for `sessionSchemeFixedSpk` from
`((idA, idB), (spkCoins, ((rk, ck), pqrKey)))`. -/
@[expose] def initFixedSpkBobE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256))) :
    E2EExpr Γ GhostStT :=
  eLet (.pair idsE keysE) fun p =>
    eLet (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (v p)))) fun kpB =>
      eLet (e2eCryptoOp .spqrV1InitOp
          (.pair (.bool false) (.snd (.snd (.snd (v p)))))) fun pqSt =>
        e2ePureOp .ghostStateJoin
          (.pair (.bool true)
            (.pair (e2ePureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
              (.pair (.snd (.fst (v p)))
                (.pair (.some (.fst (.fst (v p))))
                  (.pair (.fst (.fst (.snd (.snd (v p)))))
                    (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                      (.pair (.bool false)
                        (.pair (.nat 0)
                          (.pair .nil
                            (.pair (.some (.pair (v kpB)
                                      (.pair (.snd (.fst (.snd (.snd (v p)))))
                                        (e2ePureOp (.u32Lit 0#32) .unit))))
                              (.pair .nil (v pqSt))))))))))))

@[simp] theorem eval_initFixedSpkBobE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256)))
    (ρ : Env Γ) (ac : BitVec 256) :
    let (idA, idB) := idsE.eval ρ
    let (spkCoins, ((rk, ck), pqrKey)) := keysE.eval ρ
    (initFixedSpkBobE idsE keysE).eval ρ =
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).initB
        ((rk, ck), (ac, pqrKey)) := by
  rcases hids : idsE.eval ρ with ⟨idA, idB⟩
  rcases hkeys : keysE.eval ρ with ⟨spkCoins, ⟨⟨rk, ck⟩, pqrKey⟩⟩
  simp only [initFixedSpkBobE, eLet, v, Ext.wk, Expr.eval, Env.get,
    hids, hkeys, eval_e2eCryptoOp, eval_e2ePureOp, e2ePureOp_eval_ghostStateJoin,
    e2ePureOp_eval_u32Lit]
  have hspqr : ∀ isAlice pqrKey,
      E2ECryptoOp.eval ℓ P C K .spqrV1InitOp (isAlice, pqrKey) = _ :=
    spqrV1InitOp_eval_lossless ℓ P C K
  rw [hspqr]
  dsimp only [E2ECryptoOp.eval, ghostJoinEval, Option.map, List.take, List.map, boolToParty,
    sessionSchemeFixedSpk, paramsIdsWithSpqr, Params.initB, initKeysOfSampled,
    initializeRecipientSession, SessionState.setSenderChain, SessionState.new,
    spqrV1SessionUniformCoins]
  rw [privKey_roundtrip]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

theorem cost_initFixedSpkBobE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256))) :
    (initFixedSpkBobE idsE keysE).cost ≤ idsE.cost + keysE.cost + 31300 := by
  simp only [initFixedSpkBobE, eLet, Expr.cost, cost_v,
    cost_e2eCryptoOp, E2ECryptoOp.cost, cost_e2ePureOp, E2EPureOp.cost,
    bits, show Nat.log 2 0 = 0 from rfl]
  omega

attribute [local irreducible] initFixedSpkBobE

/-- Construct Alice's initial `GhostState Bytes` for `sessionSchemeFixedSpk` from
`((idA, idB), (spkCoins, (((rk, ck), (ac, pqrKey)))))`. -/
@[expose] def initFixedSpkAliceE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))) :
    E2EExpr Γ GhostStT :=
  eLet (.pair idsE keysE) fun p =>
    eLet (.pair
        (.fst (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (v p)))))
        (.pair
          (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd (.snd (v p))))))
          (e2eCryptoOp .spqrV1InitOp
            (.pair (.bool true) (.snd (.snd (.snd (.snd (v p))))))))) fun mid =>
      eCaseOpt
        (e2eCryptoOp .sessionRootCreateChain
          (.pair (.fst (.fst (.snd (.snd (v p)))))
            (.pair (.fst (v mid)) (.snd (.fst (.snd (v mid)))))))
        (e2ePureOp .ghostStateJoin
          (.pair (.bool false)
            (.pair (e2ePureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
              (.pair (.fst (.fst (v p)))
                (.pair (.some (.snd (.fst (v p))))
                  (.pair (.fst (.fst (.snd (.snd (v p)))))
                    (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                      (.pair (.bool true)
                        (.pair (.nat 0)
                          (.pair (.cons (.nat 0) .nil)
                            (.pair .none
                              (.pair
                                (.cons
                                  (.pair (.fst (v mid))
                                    (.pair
                                      (.some (.pair (.snd (.fst (.snd (.snd (v p)))))
                                        (e2ePureOp (.u32Lit 0#32) .unit)))
                                      .nil))
                                  .nil)
                                (.snd (.snd (v mid)))))))))))))))
        (fun rc =>
          e2ePureOp .ghostStateJoin
            (.pair (.bool false)
              (.pair (e2ePureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
                (.pair (.fst (.fst (v p)))
                  (.pair (.some (.snd (.fst (v p))))
                    (.pair (.fst (v rc))
                      (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                        (.pair (.bool true)
                          (.pair (.nat 0)
                            (.pair (.cons (.nat 0) .nil)
                              (.pair (.some (.pair (.fst (.snd (v mid)))
                                        (.pair (.snd (v rc))
                                          (e2ePureOp (.u32Lit 0#32) .unit))))
                                (.pair
                                  (.cons
                                    (.pair (.fst (v mid))
                                      (.pair
                                        (.some (.pair (.snd (.fst (.snd (.snd (v p)))))
                                          (e2ePureOp (.u32Lit 0#32) .unit)))
                                        .nil))
                                    .nil)
                                  (.snd (.snd (v mid)))))))))))))))

@[simp] theorem eval_initFixedSpkAliceE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256))))
    (ρ : Env Γ) :
    let (idA, idB) := idsE.eval ρ
    let (spkCoins, kS) := keysE.eval ρ
    (initFixedSpkAliceE idsE keysE).eval ρ =
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).initA kS := by
  rcases hids : idsE.eval ρ with ⟨idA, idB⟩
  rcases hkeys : keysE.eval ρ with ⟨spkCoins, ⟨⟨rk, ck⟩, ⟨ac, pqrKey⟩⟩⟩
  simp only [initFixedSpkAliceE, eLet, eCaseOpt, v, Ext.wk,
    Expr.eval, Env.get, hids, hkeys, eval_e2eCryptoOp, eval_e2ePureOp,
    e2ePureOp_eval_ghostStateJoin, e2ePureOp_eval_u32Lit]
  have hspqr : ∀ isAlice pqrKey,
      E2ECryptoOp.eval ℓ P C K .spqrV1InitOp (isAlice, pqrKey) = _ :=
    spqrV1InitOp_eval_lossless ℓ P C K
  rw [hspqr]
  dsimp only [E2ECryptoOp.eval, sessionSchemeFixedSpk, paramsIdsWithSpqr, Params.initA,
    initKeysOfSampled, initializeInitiatorSession, spqrV1SessionUniformCoins]
  rw [privKey_roundtrip]
  have h5 : ¬ (maxReceiverChains < 1) := by
    decide
  cases hrc : rootCreateChain C rk
      (KeyPair.generate C spkCoins).publicKey (KeyPair.generate C ac).privateKey with
  | error e =>
    dsimp only [Except.bind]
    simp [ghostJoinEval, boolToParty, SessionState.new, SessionState.addReceiverChain,
      SessionState.setUnacknowledgedPreKeyMessage, h5]
  | ok pair =>
    rcases pair with ⟨rk', ⟨ckSendKey, ckSendIdx⟩⟩
    have hidx : ckSendIdx = 0#32 := by
      unfold rootCreateChain at hrc
      split at hrc
      all_goals simp_all
    subst hidx
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [ghostJoinEval, boolToParty, SessionState.new, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage, h5]

theorem cost_initFixedSpkAliceE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (keysE : E2EExpr Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))) :
    (initFixedSpkAliceE idsE keysE).cost ≤ idsE.cost + keysE.cost + 62500 := by
  simp only [initFixedSpkAliceE, eLet, eCaseOpt, Expr.cost, cost_v,
    cost_e2eCryptoOp, E2ECryptoOp.cost, cost_e2ePureOp, E2EPureOp.cost,
    bits, show Nat.log 2 0 = 0 from rfl]
  omega

attribute [local irreducible] initFixedSpkAliceE

/-- Construct the initial encoded `SM.GameState` (`e2eGsTy ℓ`) for `sessionSchemeFixedSpk` from
`((idA, idB), (spkCoins, (kS, b)))`. -/
@[expose] def initFixedSpkGsE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (argE : E2EExpr Γ (.prod BV256
      (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))) :
    E2EExpr Γ (e2eGsTy ℓ) :=
  eLet (.pair idsE argE) fun p =>
    .pair
      (.pair
        (initFixedSpkAliceE (.fst (v p))
          (.pair (.fst (.snd (v p))) (.fst (.snd (.snd (v p))))))
        (initFixedSpkBobE (.fst (v p))
          (.pair (.fst (.snd (v p)))
            (.pair (.fst (.fst (.snd (.snd (v p)))))
              (.snd (.snd (.fst (.snd (.snd (v p))))))))))
      (.pair (.snd (.snd (.snd (v p))))
        (.pair (.bool false)
          (.pair (.pair (.nat 0) (.nat 0))
            (.pair (.pair (.nat 0) (.nat 0))
              (.pair .none
                (.pair .nil
                  (.pair .nil
                    (.pair .nil
                      (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0)))
                        (.pair .nil .nil))))))))))

@[simp] theorem eval_initFixedSpkGsE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (argE : E2EExpr Γ (.prod BV256
      (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool)))
    (ρ : Env Γ) :
    let (idA, idB) := idsE.eval ρ
    let (spkCoins, (kS, b)) := argE.eval ρ
    (initFixedSpkGsE idsE argE).eval ρ =
      e2eGsEnc (initState
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).sendPart
        kS b) := by
  rcases hids : idsE.eval ρ with ⟨idA, idB⟩
  rcases harg : argE.eval ρ with ⟨spkCoins, ⟨⟨⟨rk, ck⟩, ⟨ac, pqrKey⟩⟩, b⟩⟩
  simp only [initFixedSpkGsE, eLet, v, Ext.wk, Expr.eval, Env.get, hids, harg]
  rw [eval_initFixedSpkAliceE, eval_initFixedSpkBobE (ac := ac)]
  rfl

theorem cost_initFixedSpkGsE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (argE : E2EExpr Γ (.prod BV256
      (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))) :
    (initFixedSpkGsE idsE argE).cost ≤ idsE.cost + argE.cost + 93900 := by
  let τ0 : Ty (e2eSig ℓ) :=
    .prod (.prod IdKey IdKey)
      (.prod BV256 (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))
  have ha := cost_initFixedSpkAliceE
    (.fst (.var .zero) : E2EExpr (τ0 :: Γ) _)
    (.pair (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero)))))
  have hb := cost_initFixedSpkBobE
    (.fst (.var .zero) : E2EExpr (τ0 :: Γ) _)
    (.pair (.fst (.snd (.var .zero)))
      (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
        (.snd (.snd (.fst (.snd (.snd (.var .zero))))))))
  unfold initFixedSpkGsE
  dsimp only [v, Ext.wk]
  simp only [eLet, Expr.cost, bits, show Nat.log 2 0 = 0 from rfl] at ha hb ⊢
  omega

theorem smReachBounded_initFixedSpkGsE {Γ}
    (idsE : E2EExpr Γ (.prod IdKey IdKey))
    (argE : E2EExpr Γ (.prod BV256
      (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool)))
    (ρ : Env Γ) :
    SmReachBounded C K 0 (e2eGsDec ((initFixedSpkGsE idsE argE).eval ρ)) := by
  rcases hids : idsE.eval ρ with ⟨idA, idB⟩
  rcases harg : argE.eval ρ with ⟨spkCoins, ⟨kS, b⟩⟩
  have hev := eval_initFixedSpkGsE idsE argE ρ
  simp only [hids, harg] at hev
  rw [hev]
  have hdec :
      e2eGsDec (e2eGsEnc (initState
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).sendPart
        kS b)) =
      initState
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).sendPart
        kS b := by
    dsimp only [initState, e2eGsEnc, e2eGsDec, dedupComp, List.map]
    congr 1
    all_goals funext p
    all_goals cases p
    all_goals rfl
  rw [hdec]
  exact smReachBounded_initState C K idA idB ℓ spkCoins kS b

attribute [local irreducible] initFixedSpkGsE

end SessionInit

/-! ## Promotion guard and pure `finishStartSpk` combinators -/

section StartPure

variable {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)

@[expose] def bhBaseOpkOkE (nOpks : ℕ) {Γ}
    (dsE : E2EExpr Γ (e2eMirrorBaseTy S ℓ))
    (uE : E2EExpr Γ (FinT S.N_id)) (jE : E2EExpr Γ (FinT S.N_recv))
    (bndE : E2EExpr Γ bundleT) : E2EExpr Γ .bool :=
  eLet (.pair dsE (.pair uE (.pair jE bndE))) fun p =>
    eCaseOpt (bndOpkB (.snd (.snd (.snd (v p)))))
      (.bool true)
      (fun opkPair =>
        eAny nOpks (mbOpks (.fst (v p))) fun e =>
          .and
            (.and
              (e2ePureOp (.finEq S.N_id)
                (.pair (.fst (.fst (v e))) (.fst (.snd (v p)))))
              (e2ePureOp (.finEq S.N_recv)
                (.pair (.fst (.snd (.fst (v e)))) (.fst (.snd (.snd (v p)))))))
            (.and
              (.and
                (e2ePureOp .pu32Eq
                  (.pair
                    (e2ePureOp .pu32OfNat
                      (e2ePureOp (.finVal S.N_opk) (.snd (.snd (.fst (v e))))))
                    (.fst (v opkPair))))
                (.eqN
                  (e2ePureOp (.finVal S.N_opk) (.snd (.snd (.fst (v e)))))
                  (e2ePureOp .pu32ToNat (.fst (v opkPair)))))
              (e2ePureOp (.pbytesEq 32 32)
                (.pair (.snd (v e)) (.snd (v opkPair))))))

@[simp] theorem eval_bhBaseOpkOkE (nOpks : ℕ) {Γ}
    (dsE : E2EExpr Γ (e2eMirrorBaseTy S ℓ))
    (uE : E2EExpr Γ (FinT S.N_id)) (jE : E2EExpr Γ (FinT S.N_recv))
    (bndE : E2EExpr Γ bundleT) (ρ : Env Γ) {ds : ModelDriverBase S}
    (hds : dsE.eval ρ = e2eMirrorBaseEnc ds) (hOpks : ds.opks.length ≤ nOpks) :
    (bhBaseOpkOkE nOpks dsE uE jE bndE).eval ρ =
      bhBaseOpkOk ds (uE.eval ρ) (jE.eval ρ) (bundleOfV (bndE.eval ρ)) := by
  rcases hbnd : bndE.eval ρ with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  simp only [bhBaseOpkOkE, bhBaseOpkOk, bundleOfV, bndOpkB, mbOpks, e2eMirrorBaseEnc,
    eLet, eCaseOpt, eAny, v, Ext.wk, Expr.eval, Env.get, hds, hbnd]
  cases opkB? with
  | none => rfl
  | some pair =>
    rcases pair with ⟨opkId, opkPk⟩
    simp only [Expr.eval, eval_e2ePureOp, e2ePureOp_eval_finEq, e2ePureOp_eval_pu32Eq,
      e2ePureOp_eval_pu32OfNat, e2ePureOp_eval_finVal, e2ePureOp_eval_pu32ToNat,
      e2ePureOp_eval_pbytesEq, Env.get, List.take_of_length_le hOpks]
    apply List.any_congr rfl
    rintro ⟨⟨u', j', o'⟩, pk⟩
    rw [Bool.eq_iff_iff]
    simp [beq_iff_eq, and_assoc]

theorem cost_bhBaseOpkOkE (nOpks : ℕ) {Γ}
    (dsE : E2EExpr Γ (e2eMirrorBaseTy S ℓ))
    (uE : E2EExpr Γ (FinT S.N_id)) (jE : E2EExpr Γ (FinT S.N_recv))
    (bndE : E2EExpr Γ bundleT) :
    (bhBaseOpkOkE nOpks dsE uE jE bndE).cost ≤
      dsE.cost + uE.cost + jE.cost + bndE.cost + 144 * nOpks + 32 := by
  simp only [bhBaseOpkOkE, bndOpkB, mbOpks, eLet, eCaseOpt, eAny,
    Expr.cost, cost_v, cost_e2ePureOp, E2EPureOp.cost, PNat.val_ofNat]
  omega

attribute [local irreducible] bhBaseOpkOkE

@[expose] def guardFindBundleE (nBundles : ℕ) {Γ}
    (bundlesE : E2EExpr Γ (.list (e2eMirrorBundleEntryTy S)))
    (bndE : E2EExpr Γ bundleT) (hdrE : E2EExpr Γ hdrT) :
    E2EExpr Γ (.opt (.prod (FinT S.N_id) (FinT S.N_recv))) :=
  eLet (.pair bundlesE (.pair bndE hdrE)) fun p =>
    optMapE
      (eFind nBundles (.fst (v p)) fun e =>
        .and
          (.and
            (e2ePureOp (.pbytesEq 32 32)
              (.pair (.fst (.snd (v e))) (bndSpkB (.fst (.snd (v p))))))
            (e2ePureOp (.pbytesEq 1568 1568)
              (.pair (.snd (.snd (v e))) (bndPqB (.fst (.snd (v p)))))))
          (.and
            (e2ePureOp .pu32Eq
              (.pair (hdrSpkId (.snd (.snd (v p))))
                     (e2ePureOp .pu32OfNat
                       (e2ePureOp (.finVal S.N_recv) (.snd (.fst (v e)))))))
            (e2ePureOp .pu32Eq
              (.pair (hdrPqId (.snd (.snd (v p))))
                     (e2ePureOp .pu32OfNat
                       (e2ePureOp (.finVal S.N_recv) (.snd (.fst (v e)))))))))
      (fun e => .fst (v e))

@[expose] def guardCheckPrinOpkE (nPrins nOpks : ℕ) {Γ}
    (baseE : E2EExpr Γ (e2eMirrorBaseTy S ℓ))
    (ujE : E2EExpr Γ (.prod (FinT S.N_id) (FinT S.N_recv)))
    (bndE : E2EExpr Γ bundleT) : E2EExpr Γ .bool :=
  eLet (.pair baseE (.pair ujE bndE)) fun p =>
    .and
      (eAny nPrins (mbPrins (.fst (v p))) fun e =>
        .and
          (e2ePureOp (.finEq S.N_id) (.pair (.fst (v e)) (.fst (.fst (.snd (v p))))))
          (e2ePureOp (.pbytesEq 32 32) (.pair (.snd (v e)) (bndIkB (.snd (.snd (v p)))))))
      (bhBaseOpkOkE nOpks (.fst (v p))
        (.fst (.fst (.snd (v p)))) (.snd (.fst (.snd (v p)))) (.snd (.snd (v p))))

theorem cost_guardFindBundleE (nBundles : ℕ) {Γ}
    (bundlesE : E2EExpr Γ (.list (e2eMirrorBundleEntryTy S)))
    (bndE : E2EExpr Γ bundleT) (hdrE : E2EExpr Γ hdrT) :
    (guardFindBundleE nBundles bundlesE bndE hdrE).cost ≤
      bundlesE.cost + bndE.cost + hdrE.cost + 3300 * nBundles + 20 := by
  unfold guardFindBundleE
  dsimp only [v, Ext.wk]
  simp only [bndSpkB, bndPqB, hdrSpkId, hdrPqId, optMapE, eLet, eCaseOpt, eFind,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost, PNat.val_ofNat]
  omega

theorem cost_guardCheckPrinOpkE (nPrins nOpks : ℕ) {Γ}
    (baseE : E2EExpr Γ (e2eMirrorBaseTy S ℓ))
    (ujE : E2EExpr Γ (.prod (FinT S.N_id) (FinT S.N_recv)))
    (bndE : E2EExpr Γ bundleT) :
    (guardCheckPrinOpkE nPrins nOpks baseE ujE bndE).cost ≤
      baseE.cost + ujE.cost + bndE.cost + 84 * nPrins + 144 * nOpks + 60 := by
  let τp : Ty (e2eSig ℓ) :=
    .prod (e2eMirrorBaseTy S ℓ) (.prod (.prod (FinT S.N_id) (FinT S.N_recv)) bundleT)
  have hopk := cost_bhBaseOpkOkE nOpks
    (.fst (.var .zero) : E2EExpr (τp :: Γ) _) (.fst (.fst (.snd (.var .zero))))
    (.snd (.fst (.snd (.var .zero)))) (.snd (.snd (.var .zero)))
  dsimp only [τp] at hopk
  unfold guardCheckPrinOpkE
  dsimp only [v, Ext.wk]
  simp only [mbPrins, bndIkB, eLet, eAny, Expr.cost, cost_e2ePureOp,
    E2EPureOp.cost, PNat.val_ofNat] at hopk ⊢
  omega

@[expose] def guardCorrOkE (nCorr : ℕ) {Γ}
    (corrE : E2EExpr Γ (.list (FinT S.N_id))) (uE : E2EExpr Γ (FinT S.N_id))
    (bndE : E2EExpr Γ bundleT) : E2EExpr Γ .bool :=
  eLet (.pair corrE (.pair uE (bndOpkB bndE))) fun p =>
    eCaseOpt (.snd (.snd (v p)))
      (.not (eAny nCorr (.fst (v p)) fun c =>
        e2ePureOp (.finEq S.N_id) (.pair (.fst (.snd (v p))) (v c))))
      (fun _ => .bool true)

theorem eval_guardCorrOkE (nCorr : ℕ) {Γ}
    (corrE : E2EExpr Γ (.list (FinT S.N_id))) (uE : E2EExpr Γ (FinT S.N_id))
    (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {corr : List (Fin S.N_id)} {u : Fin S.N_id} {bnd : SignalPqxdh.PreKeyBundleInput}
    (hc : corrE.eval ρ = corr) (hu : uE.eval ρ = u) (hbnd : bndE.eval ρ = bundleV bnd)
    (hlen : corr.length ≤ nCorr) :
    (guardCorrOkE nCorr corrE uE bndE).eval ρ = (bnd.opkB?.isSome || !corr.contains u) :=
  E2EStateRepr.eval_guardCorrOkE nCorr corrE uE bndE ρ hc hu hbnd hlen

theorem cost_guardCorrOkE (nCorr : ℕ) {Γ}
    (corrE : E2EExpr Γ (.list (FinT S.N_id))) (uE : E2EExpr Γ (FinT S.N_id))
    (bndE : E2EExpr Γ bundleT) :
    (guardCorrOkE nCorr corrE uE bndE).cost ≤
      corrE.cost + uE.cost + bndE.cost + 16 * nCorr + 32 := by
  unfold guardCorrOkE
  dsimp only [v, Ext.wk]
  simp only [bndOpkB, eLet, eCaseOpt, eAny, Expr.cost, cost_e2ePureOp, E2EPureOp.cost]
  omega

@[expose] def guardOpkAvailableE (qStart nCons : ℕ) {Γ}
    (metaE : E2EExpr Γ (.list (e2eInstMetaTy S ℓ)))
    (consE : E2EExpr Γ (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)))))
    (ujE : E2EExpr Γ (.prod (FinT S.N_id) (FinT S.N_recv)))
    (bndE : E2EExpr Γ bundleT) : E2EExpr Γ .bool :=
  eLet (.pair metaE (.pair consE (.pair ujE (bndOpkB bndE)))) fun p =>
    eCaseOpt (.snd (.snd (.snd (v p))))
      (.bool true)
      (fun opk =>
        .and
          (.not (eAny qStart (.fst (v p)) fun im =>
            .and
              (.and
                (eCaseOpt (imRespPrin (v im))
                  (.bool false)
                  (fun rp => e2ePureOp (.finEq S.N_id) (.pair (v rp) (.fst (.fst (.snd (.snd (v p))))))))
                (eCaseOpt (imRespSpkIdx (v im))
                  (.bool false)
                  (fun rs => e2ePureOp (.finEq S.N_recv) (.pair (v rs) (.snd (.fst (.snd (.snd (v p)))))))))
              (eCaseOpt (imOpkId (v im))
                (.bool false)
                (fun oid => e2ePureOp .pu32Eq (.pair (v oid) (.fst (v opk)))))))
          (.not (eAny nCons (.fst (.snd (v p))) fun c =>
            .and
              (.and
                (e2ePureOp (.finEq S.N_id) (.pair (.fst (v c)) (.fst (.fst (.snd (.snd (v p)))))))
                (e2ePureOp (.finEq S.N_recv) (.pair (.fst (.snd (v c))) (.snd (.fst (.snd (.snd (v p))))))))
              (.eqN (e2ePureOp (.finVal S.N_opk) (.snd (.snd (v c))))
                    (e2ePureOp .pu32ToNat (.fst (v opk)))))))

theorem eval_guardOpkAvailableE (qStart nCons : ℕ) {Γ}
    (metaE : E2EExpr Γ (.list (e2eInstMetaTy S ℓ)))
    (consE : E2EExpr Γ (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)))))
    (ujE : E2EExpr Γ (.prod (FinT S.N_id) (FinT S.N_recv)))
    (bndE : E2EExpr Γ bundleT) (ρ : Env Γ)
    {instMeta : List (ModelDriverInstanceMeta S)}
    {consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk)}
    {uj : Fin S.N_id × Fin S.N_recv} {bnd : SignalPqxdh.PreKeyBundleInput}
    (hm : metaE.eval ρ = instMeta.map (e2eInstMetaEnc (ℓ := ℓ)))
    (hco : consE.eval ρ = consumedOpks) (huj : ujE.eval ρ = uj)
    (hbnd : bndE.eval ρ = bundleV bnd)
    (hMeta : instMeta.length ≤ qStart) (hCons : consumedOpks.length ≤ nCons) :
    (guardOpkAvailableE qStart nCons metaE consE ujE bndE).eval ρ =
      bhOpkAvailable instMeta consumedOpks uj.1 uj.2 bnd :=
  E2EStateRepr.eval_guardOpkAvailableE qStart nCons metaE consE ujE bndE ρ hm hco huj hbnd
    hMeta hCons

theorem cost_guardOpkAvailableE (qStart nCons : ℕ) {Γ}
    (metaE : E2EExpr Γ (.list (e2eInstMetaTy S ℓ)))
    (consE : E2EExpr Γ (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)))))
    (ujE : E2EExpr Γ (.prod (FinT S.N_id) (FinT S.N_recv)))
    (bndE : E2EExpr Γ bundleT) :
    (guardOpkAvailableE qStart nCons metaE consE ujE bndE).cost ≤
      metaE.cost + consE.cost + ujE.cost + bndE.cost + 45 * qStart + 65 * nCons + 60 := by
  unfold guardOpkAvailableE
  dsimp only [v, Ext.wk]
  simp only [bndOpkB, imRespPrin, imRespSpkIdx, imOpkId, eLet, eCaseOpt, eAny,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte,
    Nat.reduceAdd]
  omega

/-- Promotion guard `bhE2EGuard` over `e2eDrvStateTy S ℓ`. -/
@[expose] def bhE2EGuardE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) :
    E2EExpr Γ (.opt (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))) :=
  eLet (.pair σE sidE) fun ps =>
    .ite (eAny qStart (drvInsts (.fst (v ps))) fun d =>
            e2eSidEqE (miSid (v d)) (.snd (v ps)))
      .none
      (eCaseOpt
        (eFind nSends (mbSends (drvBase (.fst (v ps)))) fun sbh =>
          e2eSidEqE (.fst (v sbh)) (.snd (v ps)))
        .none
        (fun sbh =>
          .ite (eAny qStart (drvInsts (.fst (v ps))) fun d =>
                  e2ePureOp (.pbytesEq 32 32)
                    (.pair (hdrEkA (miHdr (v d))) (hdrEkA (.snd (.snd (v sbh))))))
            .none
            (eCaseOpt
              (guardFindBundleE nBundles (mbBundles (drvBase (.fst (v ps))))
                (.fst (.snd (v sbh))) (.snd (.snd (v sbh))))
              .none
              (fun uj =>
                .ite (.and (.and (guardCheckPrinOpkE nPrins nOpks (drvBase (.fst (v ps)))
                        (v uj) (.fst (.snd (v sbh))))
                      (guardOpkAvailableE qStart nPrins (drvInstMeta (.fst (v ps)))
                        (drvConsumedOpks (.fst (v ps))) (v uj) (.fst (.snd (v sbh)))))
                      (guardCorrOkE nPrins (drvCorrPrins (.fst (v ps))) (.fst (v uj))
                        (.fst (.snd (v sbh)))))
                  (.some (.pair (.snd (.snd (v sbh))) (.pair (.fst (.snd (v sbh))) (v uj))))
                  .none))))

@[simp] theorem eval_bhE2EGuardE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) (hMeta : σ.instMeta.length ≤ qStart)
    (hPrins : σ.prins.length ≤ nPrins) (hBundles : σ.bundles.length ≤ nBundles)
    (hOpks : σ.opks.length ≤ nOpks) (hSends : σ.sends.length ≤ nSends)
    (hCorr : σ.corrPrins.length ≤ nPrins) (hCons : σ.consumedOpks.length ≤ nPrins) :
    (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ =
      (bhE2EGuard σ (sidOfV (sidE.eval ρ))).map
        (fun (hdr, bnd, uj) => (hdrV hdr, (bundleV bnd, uj))) := by
  set sid := sidOfV (sidE.eval ρ)
  set ρ0 : Env ((e2eDrvStateTy S ℓ).prod (sidT S) :: Γ) := .cons (e2eDrvStateEnc σ, sidE.eval ρ) ρ
  simp only [bhE2EGuardE, bhE2EGuard, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase,
    mbSends, mbBundles, e2eDrvStateEnc, e2eMirrorBaseEnc, v, Ext.wk, Expr.eval, Env.get, hσ,
    take_map_le _ hInsts, take_map_le _ hSends, List.any_map, List.find?_map, Function.comp_def]
  rw [show σ.insts.any _ = σ.insts.any (fun d => d.sid == sid) from
      List.any_congr rfl fun d => by
        simp only [eval_e2eSidEqE, miSid, e2eModelInstEnc, Expr.eval, Env.get, sidOfV_sidV, sid]]
  cases σ.insts.any (fun d => d.sid == sid) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show σ.sends.find? _ = σ.sends.find? (fun x => x.1 == sid) from
        List.find?_congr rfl fun ⟨_, _, _⟩ _ => by
          simp only [eval_e2eSidEqE, e2eMirrorSendEnc, Expr.eval, Env.get, sidOfV_sidV, sid]]
    cases σ.sends.find? (fun x => x.1 == sid) with
    | none => rfl
    | some sbh =>
      rcases sbh with ⟨s0, bnd, hdr⟩
      dsimp only [Option.map]
      rw [show σ.insts.any _ = σ.insts.any (fun d => d.hdr.ekAPk == hdr.ekAPk) from
          List.any_congr rfl fun d => by
            simp only [miHdr, hdrEkA, hdrV, e2eModelInstEnc, e2eMirrorSendEnc,
              eval_e2ePureOp, e2ePureOp_eval_pbytesEq, Expr.eval, Env.get]]
      cases σ.insts.any (fun d => d.hdr.ekAPk == hdr.ekAPk) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, guardFindBundleE, eLet, eval_optMapE, eFind,
          bndSpkB, bndPqB, hdrSpkId, hdrPqId, v, Ext.wk, Expr.eval, eval_e2ePureOp,
          e2ePureOp_eval_pbytesEq, e2ePureOp_eval_pu32Eq, e2ePureOp_eval_pu32OfNat,
          e2ePureOp_eval_finVal, Env.get, List.take_of_length_le hBundles]
        let pBnd :
            ((Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) → Bool :=
          fun x =>
            x.2.1 == bnd.spkB && x.2.2 == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat x.1.2.val &&
            hdr.pqspkId == UInt32.ofNat x.1.2.val
        rw [show σ.bundles.find? _ = σ.bundles.find? pBnd from
            List.find?_congr rfl fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => by
              simp only [pBnd, e2eMirrorSendEnc, bundleV, hdrV, Bool.and_assoc]]
        cases σ.bundles.find? pBnd with
        | none => rfl
        | some b =>
          rcases b with ⟨⟨u, j⟩, _⟩
          dsimp only [Option.map]
          have hChk :
              (guardCheckPrinOpkE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
                nPrins nOpks
                (Expr.var Var.zero.succ.succ).fst.fst (Expr.var Var.zero)
                (Expr.var Var.zero.succ).snd.fst).eval
                (.cons (u, j) (.cons (e2eMirrorSendEnc (s0, bnd, hdr)) ρ0)) =
              (σ.prins.any (fun x => x.1 == u && x.2 == bnd.ikB) &&
                bhBaseOpkOk σ.toModelDriverBase u j bnd) := by
            simp only [guardCheckPrinOpkE, eLet, eAny, mbPrins, bndIkB, ρ0,
              e2eDrvStateEnc, e2eMirrorBaseEnc, e2eMirrorSendEnc,
              v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_finEq,
              e2ePureOp_eval_pbytesEq, Env.get, List.take_of_length_le hPrins]
            rw [eval_bhBaseOpkOkE nOpks _ _ _ _ _ rfl hOpks]
            simp only [Expr.eval, Env.get, bundleOfV_bundleV]
            rfl
          dsimp only [ρ0, e2eDrvStateEnc, e2eMirrorBaseEnc] at hChk
          rw [hChk,
            eval_guardOpkAvailableE (instMeta := σ.instMeta) (consumedOpks := σ.consumedOpks)
              (uj := (u, j)) (bnd := bnd) qStart nPrins _ _ _ _ _ rfl rfl rfl rfl hMeta hCons,
            eval_guardCorrOkE (corr := σ.corrPrins) (u := u) (bnd := bnd) nPrins _ _ _ _
              rfl rfl rfl hCorr]
          split_ifs
          all_goals simp only [e2eMirrorSendEnc]

theorem cost_bhE2EGuardE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) :
    (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).cost ≤
      σE.cost + sidE.cost + 230 * qStart + 96 * nSends + 3300 * nBundles +
        165 * nPrins + 144 * nOpks + 280 := by
  let τps : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (sidT S)
  let τsbh : Ty (e2eSig ℓ) := e2eMirrorSendEntryTy S ℓ
  let τuj : Ty (e2eSig ℓ) := .prod (FinT S.N_id) (FinT S.N_recv)
  have hs0 := cost_e2eSidEqE
    (miSid (.var .zero) : E2EExpr (e2eModelInstTy S ℓ :: τps :: Γ) _) (.snd (.var (.succ .zero)))
  have hs1 := cost_e2eSidEqE
    (.fst (.var .zero) : E2EExpr (τsbh :: τps :: Γ) _) (.snd (.var (.succ .zero)))
  have hfb := cost_guardFindBundleE nBundles
    (mbBundles (drvBase (.fst (.var (.succ .zero)))) : E2EExpr (τsbh :: τps :: Γ) _)
    (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))
  have hcp := cost_guardCheckPrinOpkE nPrins nOpks
    (drvBase (.fst (.var (.succ (.succ .zero)))) : E2EExpr (τuj :: τsbh :: τps :: Γ) _)
    (.var .zero) (.fst (.snd (.var (.succ .zero))))
  have hoa := cost_guardOpkAvailableE qStart nPrins
    (drvInstMeta (.fst (.var (.succ (.succ .zero)))) : E2EExpr (τuj :: τsbh :: τps :: Γ) _)
    (drvConsumedOpks (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))
  have hcc := cost_guardCorrOkE nPrins
    (drvCorrPrins (.fst (.var (.succ (.succ .zero)))) : E2EExpr (τuj :: τsbh :: τps :: Γ) _)
    (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero))))
  unfold bhE2EGuardE
  dsimp only [v, Ext.wk, τps, τsbh, τuj, e2eMirrorSendEntryTy, e2eModelInstTy,
    e2eMirrorBaseTy, e2eDrvStateTy] at hs0 hs1 hfb hcp hoa hcc ⊢
  simp only [drvInsts, drvInstMeta, drvConsumedOpks, drvBase, drvCorrPrins,
    mbSends, mbBundles, miSid, miHdr, hdrEkA,
    eLet, eCaseOpt, eAny, eFind, Expr.cost, cost_e2ePureOp, E2EPureOp.cost,
    PNat.val_ofNat] at hs0 hs1 hfb hcp hoa hcc ⊢
  have hq := Nat.mul_le_mul_left qStart (Nat.add_le_add_right hs0 1)
  have hns := Nat.mul_le_mul_left nSends (Nat.add_le_add_right hs1 1)
  omega

attribute [local irreducible] bhE2EGuardE

@[expose] def prepStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) :
    E2EExpr Γ (.opt (.prod (FinT S.N_id) (FinT S.N_recv))) :=
  optMapE (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE)
    (fun x => .snd (.snd (v x)))

@[simp] theorem eval_prepStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) (hMeta : σ.instMeta.length ≤ qStart)
    (hPrins : σ.prins.length ≤ nPrins) (hBundles : σ.bundles.length ≤ nBundles)
    (hOpks : σ.opks.length ≤ nOpks) (hSends : σ.sends.length ≤ nSends)
    (hCorr : σ.corrPrins.length ≤ nPrins) (hCons : σ.consumedOpks.length ≤ nPrins) :
    (prepStartSpkE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ =
      (bhE2EGuard σ (sidOfV (sidE.eval ρ))).map (fun (_, _, uj) => uj) := by
  simp only [prepStartSpkE, eval_optMapE,
    eval_bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE ρ hσ
      hInsts hMeta hPrins hBundles hOpks hSends hCorr hCons]
  rcases bhE2EGuard σ (sidOfV (sidE.eval ρ)) with _ | ⟨_, _, _⟩
  all_goals simp only [Option.map, v, Ext.wk, Expr.eval, Env.get]

theorem cost_prepStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (sidE : E2EExpr Γ (sidT S)) :
    (prepStartSpkE qStart nPrins nBundles nOpks nSends σE sidE).cost ≤
      σE.cost + sidE.cost + 230 * qStart + 96 * nSends + 3300 * nBundles +
        165 * nPrins + 144 * nOpks + 288 := by
  have hg := cost_bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE
  simp only [prepStartSpkE, optMapE, eCaseOpt, Expr.cost, cost_v]
  omega

attribute [local irreducible] prepStartSpkE

@[expose] def extractDrKey32E {Γ} (krE : E2EExpr Γ keyIndRT) :
    E2EExpr Γ (.opt (.prod (.prod BV256 BV256) BV256)) :=
  eCaseSum krE (fun _ => .none) fun r1 =>
  eCaseSum (v r1) (fun _ => .none) fun r2 =>
  eCaseSum (v r2) (fun _ => .none) fun r3 =>
  eCaseSum (v r3) (fun _ => .none) fun r4 =>
  eCaseSum (v r4) (fun _ => .none) fun r5 =>
  eCaseSum (v r5) (fun _ => .none) fun r6 =>
  eCaseSum (v r6) (fun _ => .none) fun r7 =>
  eCaseSum (v r7) (fun _ => .none) fun r8 =>
  eCaseSum (v r8)
    (fun dk =>
      .ite (.and
              (.and
                (.eqN (e2ePureOp (.pbytesLen 32) (.fst (v dk))) (.nat 32))
                (.eqN (e2ePureOp (.pbytesLen 32) (.fst (.snd (v dk)))) (.nat 32)))
              (.eqN (e2ePureOp (.pbytesLen 32) (.snd (.snd (v dk)))) (.nat 32)))
        (.some (.pair
          (.pair
            (e2ePureOp .pbytesToBv256 (.fst (v dk)))
            (e2ePureOp .pbytesToBv256 (.fst (.snd (v dk)))))
          (e2ePureOp .pbytesToBv256 (.snd (.snd (v dk))))))
        .none)
    (fun _ => .none)

@[simp] theorem eval_extractDrKey32E {Γ} (krE : E2EExpr Γ keyIndRT) (ρ : Env Γ) :
    (extractDrKey32E krE).eval ρ =
      match keyIndRdec (krE.eval ρ) with
      | .drKeyResp dk =>
        if dk.rootKey.length == 32 && dk.chainKey.length == 32 && dk.pqrKey.length == 32 then
          some ((bhBytesWord dk.rootKey, bhBytesWord dk.chainKey), bhBytesWord dk.pqrKey)
        else none
      | _ => none := by
  rcases h : krE.eval ρ with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ |
      ⟨rk, ck, pqk⟩ | ⟨_, _, _, _⟩ | _
  all_goals simp only [extractDrKey32E, keyIndRdec, drKeyOfV, bhBytesWord, eCaseSum,
    v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pbytesLen, e2ePureOp_eval_pbytesToBv256,
    Env.get, h]
  by_cases h1 : rk.length = 32
  all_goals by_cases h2 : ck.length = 32
  all_goals by_cases h3 : pqk.length = 32
  all_goals simp [BEq.beq, h1, h2, h3]

theorem cost_extractDrKey32E {Γ} (krE : E2EExpr Γ keyIndRT) :
    (extractDrKey32E krE).cost ≤ krE.cost + 180 := by
  simp only [extractDrKey32E, eCaseSum, Expr.cost, cost_v,
    cost_e2ePureOp, E2EPureOp.cost, PNat.val_ofNat, bits, show Nat.log 2 32 = 5 from rfl]
  omega

attribute [local irreducible] extractDrKey32E

@[expose] def extractSpkSk32E {Γ} (krE : E2EExpr Γ keyIndRT) : E2EExpr Γ (.opt BV256) :=
  eCaseSum krE (fun _ => .none) fun r1 =>
  eCaseSum (v r1) (fun _ => .none) fun r2 =>
  eCaseSum (v r2) (fun _ => .none) fun r3 =>
  eCaseSum (v r3) (fun _ => .none) fun r4 =>
  eCaseSum (v r4) (fun _ => .none) fun r5 =>
  eCaseSum (v r5) (fun _ => .none) fun r6 =>
  eCaseSum (v r6) (fun _ => .none) fun r7 =>
  eCaseSum (v r7) (fun _ => .none) fun r8 =>
  eCaseSum (v r8) (fun _ => .none) fun r9 =>
  eCaseSum (v r9) (fun _ => .none) fun sk =>
    .ite (.eqN (e2ePureOp (.pbytesLen 32) (v sk)) (.nat 32))
      (.some (e2ePureOp .pbytesToBv256 (v sk)))
      .none

@[simp] theorem eval_extractSpkSk32E {Γ} (krE : E2EExpr Γ keyIndRT) (ρ : Env Γ) :
    (extractSpkSk32E krE).eval ρ =
      match keyIndRdec (krE.eval ρ) with
      | .spkSkResp spkSk =>
        if spkSk.length == 32 then some (bhBytesWord spkSk) else none
      | _ => none := by
  rcases h : krE.eval ρ with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _, _, _⟩ | sk
  all_goals simp only [extractSpkSk32E, keyIndRdec, bhBytesWord, eCaseSum,
    v, Ext.wk, Expr.eval, eval_e2ePureOp, e2ePureOp_eval_pbytesLen, e2ePureOp_eval_pbytesToBv256,
    Env.get, h]
  by_cases hs : sk.length = 32
  all_goals simp [BEq.beq, hs]

theorem cost_extractSpkSk32E {Γ} (krE : E2EExpr Γ keyIndRT) :
    (extractSpkSk32E krE).cost ≤ krE.cost + 80 := by
  simp only [extractSpkSk32E, eCaseSum, Expr.cost, cost_v,
    cost_e2ePureOp, E2EPureOp.cost, PNat.val_ofNat, bits, show Nat.log 2 32 = 5 from rfl]
  omega

attribute [local irreducible] extractSpkSk32E

/-- Standalone slot-level builder: given `(sid, (hdr, (bnd, (u, j))))` and `(kr1, (kr2, (ac, bMode?)))`,
constructs `Option (e2eModelInstTy S ℓ × e2eInstMetaTy S ℓ)`. -/
@[expose] def finishStartSlotE {Γ}
    (guardHitE : E2EExpr Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : E2EExpr Γ (.prod keyIndRT
      (.prod keyIndRT (.prod BV256 (.opt .bool))))) :
    E2EExpr Γ (.opt (.prod (e2eModelInstTy S ℓ) (e2eInstMetaTy S ℓ))) :=
  eLet (.pair guardHitE argsE) fun p =>
    eCaseOpt (extractDrKey32E (.fst (.snd (v p)))) .none fun dkWords =>
      eCaseOpt (extractSpkSk32E (.fst (.snd (.snd (v p))))) .none fun spkCoins =>
        eLet (.pair
            (.pair
              (e2ePureOp .idKeyOfPbytes (hdrIkA (.fst (.snd (.fst (v p))))))
              (e2ePureOp .idKeyOfPbytes (bndIkB (.fst (.snd (.snd (.fst (v p))))))))
            (.pair (v spkCoins)
              (.pair (.fst (v dkWords))
                (.pair (.fst (.snd (.snd (.snd (v p))))) (.snd (v dkWords)))))) fun initIn =>
          .some (.pair
            (.pair (.fst (.fst (v p)))
              (.pair (.fst (.snd (.fst (v p))))
                (.pair (.fst (.fst (v initIn)))
                  (.pair (.snd (.fst (v initIn)))
                    (.pair (.fst (.snd (v initIn)))
                      (eCaseOpt (.snd (.snd (.snd (.snd (v p)))))
                        .none
                        (fun bBit =>
                          .some (initFixedSpkGsE (.fst (v initIn))
                            (.pair (.fst (.snd (v initIn)))
                              (.pair (.snd (.snd (v initIn))) (v bBit)))))))))))
            (.pair (.bool false)
              (.pair (.bool false)
                (.pair (.some (.fst (.snd (.snd (.snd (.fst (v p)))))))
                  (.pair (.some (.snd (.snd (.snd (.snd (.fst (v p)))))))
                    (hdrOpkId (.fst (.snd (.fst (v p))))))))))

@[simp] theorem eval_finishStartSlotE {Γ}
    (guardHitE : E2EExpr Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : E2EExpr Γ (.prod keyIndRT
      (.prod keyIndRT (.prod BV256 (.opt .bool)))))
    (ρ : Env Γ) :
    let (sidVal, (hdrVal, (bndVal, (u, j)))) := guardHitE.eval ρ
    let (kr1Val, (kr2Val, (ac, bMode?))) := argsE.eval ρ
    let hdr := hdrOfV hdrVal
    let bnd := bundleOfV bndVal
    (finishStartSlotE guardHitE argsE).eval ρ =
      match keyIndRdec kr1Val, keyIndRdec kr2Val with
      | .drKeyResp dk, .spkSkResp spkSk =>
        if dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
           dk.pqrKey.length == 32 && spkSk.length == 32 then
          let idA := bhIdKeyOf hdr.ikAPk
          let idB := bhIdKeyOf bnd.ikB
          let spkCoins := bhBytesWord spkSk
          let kS : SampledSessionKey := bhKeySOf dk ac
          let sch := sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
          let gs := bMode?.map (fun b => initState sch.sendPart kS b)
          some (e2eModelInstEnc { sid := sidOfV sidVal, hdr, idA, idB, spkCoins, gs },
                e2eInstMetaEnc { respPrin := some u, respSpkIdx := some j,
                                 instOpkId? := hdr.opkId? })
        else none
      | _, _ => none := by
  rcases hgh : guardHitE.eval ρ with ⟨sidVal, ⟨hdrVal, ⟨bndVal, ⟨u, j⟩⟩⟩⟩
  rcases hargs : argsE.eval ρ with ⟨kr1Val, ⟨kr2Val, ⟨ac, bMode?⟩⟩⟩
  simp only [finishStartSlotE, eLet, eCaseOpt, v, Ext.wk,
    Expr.eval, Env.get, hgh, hargs, eval_extractDrKey32E, eval_extractSpkSk32E]
  generalize keyIndRdec kr1Val = r1
  generalize keyIndRdec kr2Val = r2
  cases r1 with
  | drKeyResp dk =>
    cases r2 with
    | spkSkResp spkSk =>
      cases hdk : (dk.rootKey.length == 32 && dk.chainKey.length == 32 && dk.pqrKey.length == 32) with
      | false =>
        simp only [hdk, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      | true =>
        simp only [hdk, ↓reduceIte, Bool.true_and]
        cases hsk : (spkSk.length == 32) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          rcases hdrVal with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
          rcases bndVal with ⟨ikB, bSpkId, spkB, spkSig, opkB?, bPqId, pqspkB, pqspkSig⟩
          cases bMode? with
          | none =>
            simp only [Option.map, Expr.eval, Env.get, hdrIkA, bndIkB, hdrOpkId,
              e2eModelInstEnc, e2eInstMetaEnc, hdrOfV, bundleOfV, hdrV, bhIdKeyOf,
              eval_e2ePureOp, e2ePureOp_eval_idKeyOfPbytes, sidV_sidOfV]
          | some b =>
            simp only [Option.map, Expr.eval, Env.get, hdrIkA, bndIkB, hdrOpkId,
              e2eModelInstEnc, e2eInstMetaEnc, hdrOfV, bundleOfV, hdrV, bhIdKeyOf, bhKeySOf,
              eval_e2ePureOp, e2ePureOp_eval_idKeyOfPbytes, sidV_sidOfV]
            rw [eval_initFixedSpkGsE]
            simp only [Expr.eval, Env.get]
    | _ =>
      split
      all_goals rfl
  | _ => rfl

theorem cost_finishStartSlotE {Γ}
    (guardHitE : E2EExpr Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : E2EExpr Γ (.prod keyIndRT
      (.prod keyIndRT (.prod BV256 (.opt .bool))))) :
    (finishStartSlotE guardHitE argsE).cost ≤
      guardHitE.cost + argsE.cost + 94500 := by
  let τp : Ty (e2eSig ℓ) :=
    .prod (.prod (sidT S) (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv)))))
          (.prod keyIndRT (.prod keyIndRT (.prod BV256 (.opt .bool))))
  let τdk : Ty (e2eSig ℓ) := .prod (.prod BV256 BV256) BV256
  let τin : Ty (e2eSig ℓ) :=
    .prod (.prod IdKey IdKey) (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))
  have hdr := cost_extractDrKey32E (.fst (.snd (.var .zero)) : E2EExpr (τp :: Γ) _)
  have hsk := cost_extractSpkSk32E
    (.fst (.snd (.snd (.var (.succ .zero)))) : E2EExpr (τdk :: τp :: Γ) _)
  have hgs := cost_initFixedSpkGsE
    (.fst (.var (.succ .zero)) : E2EExpr (.bool :: τin :: BV256 :: τdk :: τp :: Γ) _)
    (.pair (.fst (.snd (.var (.succ .zero))))
      (.pair (.snd (.snd (.var (.succ .zero)))) (.var .zero)))
  unfold finishStartSlotE
  dsimp only [v, Ext.wk]
  simp only [hdrIkA, bndIkB, hdrOpkId, eLet, eCaseOpt,
    Expr.cost, cost_e2ePureOp, E2EPureOp.cost] at hdr hsk hgs ⊢
  omega

attribute [local irreducible] finishStartSlotE

/-- General `bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac` over `e2eDrvStateTy S ℓ`. -/
@[expose] def finishStartSpkGenE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (bModeE : E2EExpr Γ (.opt .bool))
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))) :
    E2EExpr Γ (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) :=
  eLet (.pair (.pair bModeE σE) argsE) fun p =>
    eCaseOpt
      (bhE2EGuardE qStart nPrins nBundles nOpks nSends
        (.snd (.fst (v p))) (.fst (.snd (v p))))
      (.pair .none (.snd (.fst (v p))))
      (fun gHit =>
        eCaseOpt
          (finishStartSlotE
            (.pair (.fst (.snd (v p))) (v gHit))
            (.pair (.fst (.snd (.snd (v p))))
              (.pair (.fst (.snd (.snd (.snd (v p)))))
                (.pair (.snd (.snd (.snd (.snd (v p)))))
                  (.fst (.fst (v p)))))))
          (.pair .none (.snd (.fst (v p))))
          (fun slotPair =>
            .pair
              (.some (.len (drvInsts (.snd (.fst (v p))))))
              (drvSetInstsAndMetaE (.snd (.fst (v p)))
                (listSnocE qStart (drvInsts (.snd (.fst (v p)))) (.fst (v slotPair)))
                (listSnocE qStart (drvInstMeta (.snd (.fst (v p)))) (.snd (v slotPair))))))

@[simp] theorem eval_finishStartSpkGenE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (bModeE : E2EExpr Γ (.opt .bool))
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (ρ : Env Γ) {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hbnd : DrvMirrorBounded nPrins nBundles nOpks nSends 0 qStart σ ∨
      (σ.insts.length ≤ qStart ∧ σ.instMeta.length ≤ qStart ∧ σ.prins.length ≤ nPrins ∧
       σ.bundles.length ≤ nBundles ∧ σ.opks.length ≤ nOpks ∧ σ.sends.length ≤ nSends ∧
       σ.corrPrins.length ≤ nPrins ∧ σ.consumedOpks.length ≤ nPrins)) :
    let (sidVal, (kr1Val, (kr2Val, ac))) := argsE.eval ρ
    let res := bhE2EFinishStartSpk C K (bModeE.eval ρ) σ
      (sidOfV sidVal) (keyIndRdec kr1Val) (keyIndRdec kr2Val) ac
    (finishStartSpkGenE qStart nPrins nBundles nOpks nSends bModeE σE argsE).eval ρ =
      (res.1, e2eDrvStateEnc res.2) := by
  have ⟨hInsts, hMeta, hPrins, hBundles, hOpks, hSends, hCorr, hCons⟩ :
      σ.insts.length ≤ qStart ∧ σ.instMeta.length ≤ qStart ∧ σ.prins.length ≤ nPrins ∧
      σ.bundles.length ≤ nBundles ∧ σ.opks.length ≤ nOpks ∧ σ.sends.length ≤ nSends ∧
      σ.corrPrins.length ≤ nPrins ∧ σ.consumedOpks.length ≤ nPrins := by
    rcases hbnd with h | h
    · exact ⟨h.insts_le, h.instMeta_le, h.prins_le, h.bundles_le, h.opks_le, h.sends_le,
        h.corrPrins_le.trans (Nat.zero_le _), h.consumedOpks_le.trans (Nat.zero_le _)⟩
    · exact h
  rcases hargs : argsE.eval ρ with ⟨sidVal, ⟨kr1Val, ⟨kr2Val, ac⟩⟩⟩
  simp only [finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk,
    Expr.eval, Env.get, hσ, hargs]
  rw [eval_bhE2EGuardE qStart nPrins nBundles nOpks nSends _ _ _
    rfl hInsts hMeta hPrins hBundles hOpks hSends hCorr hCons]
  simp only [Expr.eval, Env.get, bhE2EFinishStartSpk]
  rcases hg : bhE2EGuard σ (sidOfV sidVal) with _ | ⟨hdr, bnd, ⟨u, j⟩⟩
  · rfl
  · dsimp only [Option.map]
    rw [eval_finishStartSlotE]
    simp only [Expr.eval, Env.get, hdrOfV_hdrV, bundleOfV_bundleV]
    rcases keyIndRdec kr1Val with _ | _ | _ | _ | _ | _ | _ | _ | dk | _ | _
    all_goals try rfl
    rcases keyIndRdec kr2Val with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | spkSk
    all_goals try rfl
    dsimp only
    cases (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      dsimp only [Expr.eval, Env.get, drvInsts, drvInstMeta,
        drvSetInstsAndMetaE, drvBase, drvCorrPrins, drvRevAndConsumed, eLet, v, Ext.wk]
      rw [eval_listSnocE qStart _ _ _ (by simpa [Expr.eval, Env.get, e2eDrvStateEnc] using hInsts),
          eval_listSnocE qStart _ _ _ (by simpa [Expr.eval, Env.get, e2eDrvStateEnc] using hMeta)]
      simp only [Expr.eval, Env.get, e2eDrvStateEnc,
        List.length_map, List.map_append, List.map_cons, List.map_nil]
      cases bModeE.eval ρ with
      | none => rfl
      | some _ => rfl

theorem cost_finishStartSpkGenE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (bModeE : E2EExpr Γ (.opt .bool))
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))) :
    (finishStartSpkGenE qStart nPrins nBundles nOpks nSends bModeE σE argsE).cost ≤
      bModeE.cost + σE.cost + argsE.cost +
        240 * qStart + 96 * nSends + 3300 * nBundles + 165 * nPrins + 144 * nOpks + 94940 := by
  let τp : Ty (e2eSig ℓ) :=
    .prod (.prod (.opt .bool) (e2eDrvStateTy S ℓ))
          (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))
  let τg : Ty (e2eSig ℓ) :=
    .prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv)))
  have hg := cost_bhE2EGuardE qStart nPrins nBundles nOpks nSends
    (.snd (.fst (.var .zero)) : E2EExpr (τp :: Γ) _) (.fst (.snd (.var .zero)))
  have hsl := cost_finishStartSlotE
    (.pair (.fst (.snd (.var (.succ .zero)))) (.var .zero) : E2EExpr (τg :: τp :: Γ) _)
    (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
      (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
        (.pair (.snd (.snd (.snd (.snd (.var (.succ .zero))))))
          (.fst (.fst (.var (.succ .zero)))))))
  dsimp only [τp, τg] at hg hsl
  unfold finishStartSpkGenE
  dsimp only [v, Ext.wk]
  simp only [drvSetInstsAndMetaE, drvBase, drvCorrPrins, drvRevAndConsumed,
    drvInsts, drvInstMeta, listSnocE, eLet, eCaseOpt, Expr.cost, cost_v] at hg hsl ⊢
  omega

attribute [local irreducible] finishStartSpkGenE

def finishStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))) :
    E2EExpr Γ (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) :=
  eLet (.pair σE argsE) fun p =>
    finishStartSpkGenE qStart nPrins nBundles nOpks nSends
      (.some (drvB (.fst (v p)))) (.fst (v p)) (.snd (v p))

@[simp] theorem eval_finishStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (ρ : Env Γ) {σ : BHE2EDrvState S ℓ} (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ qStart) (hMeta : σ.instMeta.length ≤ qStart)
    (hPrins : σ.prins.length ≤ nPrins) (hBundles : σ.bundles.length ≤ nBundles)
    (hOpks : σ.opks.length ≤ nOpks) (hSends : σ.sends.length ≤ nSends)
    (hCorr : σ.corrPrins.length ≤ nPrins) (hCons : σ.consumedOpks.length ≤ nPrins) :
    let (sidVal, (kr1Val, (kr2Val, ac))) := argsE.eval ρ
    let res := bhE2EFinishStartSpk C K (some σ.b) σ
      (sidOfV sidVal) (keyIndRdec kr1Val) (keyIndRdec kr2Val) ac
    (finishStartSpkE qStart nPrins nBundles nOpks nSends σE argsE).eval ρ =
      (res.1, e2eDrvStateEnc res.2) := by
  simp only [finishStartSpkE, eLet, Expr.eval, hσ]
  rw [eval_finishStartSpkGenE qStart nPrins nBundles nOpks nSends _ _ _ _
    rfl (Or.inr ⟨hInsts, hMeta, hPrins, hBundles, hOpks, hSends, hCorr, hCons⟩)]
  simp only [drvB, v, Ext.wk, Expr.eval, Env.get, e2eDrvStateEnc]

theorem cost_finishStartSpkE (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (argsE : E2EExpr Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))) :
    (finishStartSpkE qStart nPrins nBundles nOpks nSends σE argsE).cost ≤
      σE.cost + argsE.cost +
        260 * qStart + 96 * nSends + 3300 * nBundles + 180 * nPrins + 144 * nOpks + 94960 := by
  let τp : Ty (e2eSig ℓ) :=
    .prod (e2eDrvStateTy S ℓ) (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))
  have hg := cost_finishStartSpkGenE qStart nPrins nBundles nOpks nSends
    (.some (drvB (.fst (.var .zero))) : E2EExpr (τp :: Γ) _)
    (.fst (.var .zero)) (.snd (.var .zero))
  dsimp only [τp] at hg
  unfold finishStartSpkE
  dsimp only [v, Ext.wk]
  simp only [drvB, eLet, Expr.cost] at hg ⊢
  omega

attribute [local irreducible] finishStartSpkE

end StartPure

end Computational.Proofs.E2E.Dsl.StartAndExtSmAux
