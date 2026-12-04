/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndCore -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKem -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyShcr -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import

/-!
# Hoisted Shadow-Indexed `KemShCr` Initiate/Accept Arms (E8 lane A1)

Copies of the `KeyIndCoreK` `KemShCr` initiate/accept legs and their atomic wrappers in which every
`pow8` on a wire-supplied bundle key is computed once per leg (`bundleP8C`) and passed to the
hoisted helpers of `KeyIndHoist`; session entries store `pow8` of the peer keys in their `sePeer*`
slots (read by `partnerHC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec)
open _root_.ReductionDsl (
  Ty Var Expr Comp Env Iface
  pqAtomicSig pqAtomicOps pqPrimIface pqKeyIndCodec
  AtomicPureOp B PB drKeyT bundleT hdrT sidT bits
)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift embedTy embedVal mapExpr mapComp exprRename compRename
  finSidToNatExpr tlPrimKeyInd
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlTy avlEmptyE dfltB192E dfltDrKeyE
  avlSearchB192C avlInsertAtPathC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  accPayToNatE atomicRNoneE dispatchKeyIndQ finPairToNatE finTripleToNatE initFinishPreRoC
  initPayToNatE roListLegacyTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6 shcrAccMidTy
  shcrActiveGenSpkLeg shcrCorruptLeg shcrGenOpkLeg shcrGenSpkLeg shcrInitMidTy
  shcrInitPrin1KeyLeg shcrInitPrin2KeyLeg shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg
  shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE
  shcrTestLeg wkTop3
)

section LegacySplits

open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT RS SCS accInpTy accQTy acceptKeysC bindV buIkB buMk buOpkB buPqspkB buPqspkId buPqspkSig
  buSpkB buSpkId buSpkSig buildSecretsE caseOptV checkProvC checkSigsC corruptB eAny eCaseOpt
  eFind eMap encEC encKEM eqB eqU32 findHonestC findMV genOpkB genSpkB getDBytes hdEkAPk hdIkAPk
  hdKemCt hdMk hdOpkId hdPqspkId hdSpkId honestPeerC initGuardE initPrin1KeyB initPrinB initQTy
  initSidE isNoneRespE isSomeE keyIndRespTy keyIndStateTy koskBundleOkC koskSenderOkC kyberCheckE
  lenB letV nat2Eq nat3Eq natEq nonZero32 oeConsumed oeOpkPk oeOpkSk oeUpd onBase optFst optSnd
  optU32Eq partnerC pauseTy peIkAPk peSecIKA0 peSecIKAsign preCheckC principalEntryTy qHdr qJ qK
  qKJO qKemDecaps qKemEncaps qO qSigSign qSigVerify qX25519 qX25519Base rAccFresh rBundle rDrKey
  rHdr rInitUnfresh rNone reDrRand reMk recordRespC registerB resolveSigPkC revealB revealDhB
  revealSpkB rs sBytes32 sDrKey96 sRandom64 sbMk sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk scBase scCnt
  scIR scRR scTB scTPk scTSk scUpd seMk seSid seUpd shcrExtractC shcrFinE shcrGenSpkB shcrStTy
  sidEq spkBundleEntryTy stKyb stOpks stPrin stResps stRo stSess stSpks stUpd stUsedN stUsedO
  testB tryPauseC u32OfNat v
  bundleP8C findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC checkProvHC
  partnerHC recordRespHC stAdv orE qPow8 scSIdx
)

/-- `koskBundleOkC` with `pow8` of the bundle's `ik`/`spk`/`opk?` supplied (the adversary-registry
    checks reuse the supplied values instead of re-querying `pow8`). -/
@[expose] def koskBundleOkHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (ikP8 : Var Γ₂ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (spkP8 : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (opkP8 : Var Γ₄ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (v ikP8)) fun f =>
  bindV (isGameSpkHC S K st (v spkP8)) fun spkG =>
  letV (eAny K (stAdv (v st)) fun e => eqB (v ikP8) (.fst (v e))) fun idA =>
  letV (eAny K (stAdv (v st)) fun e => eqB (v spkP8) (.fst (v e))) fun spkA =>
  caseOptV (v opkP8)
    (.ret (.and (.and (orE (isSomeE (v f)) (v idA)) (orE (v spkG) (v spkA)))
      (.bool true)))
    fun o =>
      bindV (isGameOpkHC S K st (v o)) fun opkG =>
      letV (eAny K (stAdv (v st)) fun e => eqB (v o) (.fst (v e))) fun opkA =>
      .ret (.and (.and (orE (isSomeE (v f)) (v idA)) (orE (v spkG) (v spkA)))
        (orE (v opkG) (v opkA)))

/-- `preCheckC` with supplied bundle `pow8` values. -/
@[expose] def preCheckHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT)
    (u : Var Γ₃ .nat) (_bu : Var Γ₄ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (ikP8 : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (spkP8 : Var Γ₆ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (opkP8 : Var Γ₇ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ (.opt (.prod .nat principalEntryTy)) :=
  .ite (eAny K (stSess (v st)) fun e => sidEq (seSid (v e)) (v sid)) (.ret .none) <|
  caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (v u)) (.ret .none) fun uE =>
  bindV (koskBundleOkHC S K st ikP8 spkP8 opkP8) fun ok =>
  .ret (.ite (.not (v ok)) .none (.some (v uE)))

/-- `checkSigsC` with supplied `pow8 ik`. -/
@[expose] def checkSigsHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (ikP8 : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ .bool :=
  bindV (resolveSigPkHC S K st ikP8 (buIkB (v bu))) fun spk =>
  bindV (qSigVerify 33 (.pair (v spk) (.pair (encEC (buSpkB (v bu))) (buSpkSig (v bu)))))
    fun v1 =>
  bindV (qSigVerify 1569 (.pair (v spk) (.pair (encKEM (buPqspkB (v bu))) (buPqspkSig (v bu)))))
    fun v2 =>
  .ret (.and (v v1) (v v2))

/-- `tryPauseC` with the bundle `pow8` values computed once. -/
@[expose] def tryPauseHC (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ shcrStTy) (x : Var Γ₂ initQTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ (.opt pauseTy) :=
  .ite (initGuardE opk (v x)) (.ret .none) <|
  letV (.snd (.snd (v x))) fun bu => letV (initSidE opk (v x)) fun sid =>
  letV (scBase (v s)) fun st => letV (.fst (v x)) fun u =>
  bindV (bundleP8C (v bu)) fun bp8 =>
  letV (.fst (v bp8)) fun ikP8 =>
  letV (.fst (.snd (v bp8))) fun spkP8 =>
  letV (.snd (.snd (v bp8))) fun opkP8 =>
  bindV (preCheckHC S K st sid u bu ikP8 spkP8 opkP8) fun pc =>
  caseOptV (v pc) (.ret .none) fun uE =>
  bindV (checkSigsHC S K st bu ikP8) fun ok =>
  .ret (.ite (.not (v ok)) .none
    (.ite (natEq (scCnt (v s)) (scSIdx (v s))) (.some (.pair (v sid) (.pair (v bu) (v uE)))) .none))

@[expose] def shcrInitiatePreRoCH (S : Setup) (K : Nat) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [shcrStTy, initQTy] (.sum SCS shcrInitMidTy) :=
  let s : Var [shcrStTy, initQTy] shcrStTy := .zero
  let x : Var [shcrStTy, initQTy] initQTy := .succ .zero
  .ite (initGuardE opk (v x)) (.ret (.inl (.pair rNone (v s)))) <|
  letV (.snd (.snd (v x))) fun bu => letV (initSidE opk (v x)) fun sid =>
  letV (scBase (v s)) fun st => letV (.fst (v x)) fun u =>
  bindV (bundleP8C (v bu)) fun bp8 =>
  letV (.fst (v bp8)) fun ikP8 =>
  letV (.fst (.snd (v bp8))) fun spkP8 =>
  letV (.snd (.snd (v bp8))) fun opkP8 =>
  bindV (preCheckHC S K st sid u bu ikP8 spkP8 opkP8) fun pc =>
  caseOptV (v pc) (.ret (.inl (.pair rNone (v s)))) fun uE =>
  bindV sBytes32 fun ekSk =>
  bindV sBytes32 fun coins =>
  bindV (checkSigsHC S K st bu ikP8) fun ok =>
  .ite (.not (v ok)) (.ret (.inl (.pair rNone (v s)))) <|
  bindV (qKemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc)
    (.ret (.inl (.pair rNone (scUpd (v s) (cnt := .add (scCnt (v s)) (.nat 1)))))) fun sc =>
  bindV (initFinishPreRoC bu uE ekSk sc) fun sp =>
  .ret (.inr (.pair (.fst (v sp)) (.pair (v sid) (.pair (v bu)
    (.pair (v uE) (.pair (v ekSk) (.pair (v sc) (.snd (v sp)))))))))

@[expose] def initFinishPostRoCH (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT)
    (bu : Var Γ₃ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sc : Var Γ₆ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                        (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    (ekPk : Var Γ₇ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (dk : Var Γ₈ _root_.SignalPqxdh.LegacyCosted.drKeyT)
    (roNew : Var Γ₉ roListLegacyTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ] :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ RS :=
  bindV (bundleP8C (v bu)) fun bp8 =>
  letV (.fst (v bp8)) fun ikP8 =>
  letV (.fst (.snd (v bp8))) fun spkP8 =>
  letV (.snd (.snd (v bp8))) fun opkP8 =>
  letV (hdMk (peIkAPk (.snd (v uE))) (v ekPk) (buSpkId (v bu)) (optFst (buOpkB (v bu)))
      (buPqspkId (v bu)) (.snd (v sc))) fun hdr =>
  bindV (honestPeerHC S K st (v ikP8)) fun hp =>
  bindV (checkProvHC S K st bu ikP8 spkP8 (v opkP8)) fun prov =>
  letV (seMk (v sid) (v hp) (v ikP8) (v spkP8) (v opkP8)
      (buPqspkB (v bu)) (.fst (v prov)) (.fst (.snd (v prov))) (.snd (.snd (v prov))) (v ekSk)
      (isSomeE (v hp)) (v dk) (v dk) (v hdr) (.bool false) (.bool false)) fun se =>
  bindV (findMV (min K S.N_sess_tot) (stResps (v st)) fun r => partnerHC se r) fun found =>
  bindV (caseOptV (v found) sDrKey96 fun r => .ret (reDrRand (v r))) fun drr =>
  bindV (findHonestHC S K st (v ikP8)) fun fh =>
  .ret (rs (eCaseOpt (v fh) (rInitUnfresh (v dk) (v hdr)) fun _ => rHdr (v hdr))
    (stUpd (v st) (sess := .cons (seUpd (v se) (drRand := v drr)) (stSess (v st)))
      (ro := v roNew)))

@[expose] def shcrInitiatePostRoCH (S : Setup) (K : Nat) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy, shcrStTy] SCS :=
  let Δ     : List PT :=
    [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrInitMidTy, shcrStTy]
  let dk    : Var Δ _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
  let roNew : Var Δ roListLegacyTy := .succ .zero
  let mid   : Var Δ shcrInitMidTy := .succ (.succ .zero)
  let s     : Var Δ shcrStTy := .succ (.succ (.succ .zero))
  letV (scBase (v s)) fun st =>
  letV (.fst (.snd (v mid))) fun sid =>
  letV (.fst (.snd (.snd (v mid)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v mid))))) fun uE =>
  letV (.fst (.snd (.snd (.snd (.snd (v mid)))))) fun ekSk =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v mid))))))) fun sc =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (v mid))))))) fun ekPk =>
  bindV (initFinishPostRoCH S K st sid bu uE ekSk sc ekPk dk roNew) fun r =>
  .ret (shcrFinE (v s) (v sid) (v bu) (v sc) (v r))

@[expose] def shcrResumePostRoCH (S : Setup) (K : Nat) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy,
       .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
       shcrStTy, pauseTy,
       .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)]
      SCS :=
  let Δ     : List PT :=
    [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy,
     .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
     shcrStTy, pauseTy,
     .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)]
  let dk    : Var Δ _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
  let roNew : Var Δ roListLegacyTy := .succ .zero
  let ep    : Var Δ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                           (_root_.SignalPqxdh.LegacyCosted.B 32)) := .succ (.succ .zero)
  let s     : Var Δ shcrStTy := .succ (.succ (.succ .zero))
  let d     : Var Δ pauseTy := .succ (.succ (.succ (.succ .zero)))
  let sc    : Var Δ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                           (_root_.SignalPqxdh.LegacyCosted.B 1568)) :=
    .succ (.succ (.succ (.succ (.succ .zero))))
  letV (scBase (v s)) fun st =>
  letV (.fst (v d)) fun sid =>
  letV (.fst (.snd (v d))) fun bu =>
  letV (.snd (.snd (v d))) fun uE =>
  letV (.fst (v ep)) fun ekSk =>
  letV (.snd (v ep)) fun ekPk =>
  bindV (initFinishPostRoCH S K st sid bu uE ekSk sc ekPk dk roNew) fun r =>
  letV (shcrFinE (v s) (v sid) (v bu) (v sc) (v r)) fun out =>
  .ret (.pair (.fst (v out)) (scUpd (.snd (v out)) (chosen := buPqspkB (v bu))))

/-- `koskSenderOkC` with the header's `pow8 ik` supplied (`ikP8`). -/
@[expose] def koskSenderOkHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (ikP8 : Var Γ₂ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (v ikP8)) fun f =>
  .ret (orE (isSomeE (v f)) (eAny K (stAdv (v st)) fun e => eqB (v ikP8) (.fst (v e))))

/-- `coreAcceptPreRoC` with the header's `pow8 ik` computed once (`koskSenderOkHC`). -/
@[expose] def coreAcceptPreRoCH (S : Setup) (K : Nat) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ accQTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ (.opt shcrAccMidTy) :=
  if opk then
    .ite (.not (.and (.and (.and (.and
        (eqU32 (hdSpkId (qHdr (v x))) (u32OfNat (qJ (v x))))
        (eqU32 (hdPqspkId (qHdr (v x))) (u32OfNat (qJ (v x)))))
        (optU32Eq (hdOpkId (qHdr (v x))) (.some (u32OfNat (qO (v x))))))
        (natEq (lenB (hdIkAPk (qHdr (v x)))) (.nat 32)))
        (natEq (lenB (hdEkAPk (qHdr (v x)))) (.nat 32))))
      (.ret .none) <|
    .ite (eAny K (stUsedO (v st)) fun e => nat3Eq (qKJO (v x)) (v e)) (.ret .none) <|
    bindV (qPow8 (hdIkAPk (qHdr (v x)))) fun hIkP8 =>
    bindV (koskSenderOkHC S K st hIkP8) fun ok =>
    .ite (.not (v ok)) (.ret .none) <|
    caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (qK (v x)))
      (.ret .none) fun kE =>
    caseOptV (eFind K (stSpks (v st)) fun e => nat2Eq (.fst (v e)) (.pair (qK (v x)) (qJ (v x))))
      (.ret .none) fun bE =>
    caseOptV (eFind K (stOpks (v st)) fun e => nat3Eq (.fst (v e)) (qKJO (v x)))
      (.ret .none) fun oE =>
    .ite (oeConsumed (.snd (v oE))) (.ret .none) <|
    letV (kyberCheckE K (stKyb (v st)) (.pair (qK (v x)) (.pair (hdPqspkId (qHdr (v x)))
        (.pair (hdSpkId (qHdr (v x))) (hdEkAPk (qHdr (v x))))))) fun rk =>
    bindV (acceptKeysC (.pair (peSecIKA0 (.snd (v kE))) (.pair (sbSpkSk (.snd (v bE)))
        (.pair (.some (oeOpkSk (.snd (v oE)))) (.pair (sbPqspkSk (.snd (v bE)))
          (.pair (.fst (v rk)) (qHdr (v x)))))))) fun acc =>
    caseOptV (v acc) (.ret .none) fun _ =>
    bindV (qKemDecaps (.pair (sbPqspkSk (.snd (v bE))) (hdKemCt (qHdr (v x))))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    bindV (qX25519 (.pair (sbSpkSk (.snd (v bE))) (hdIkAPk (qHdr (v x))))) fun dh1 =>
    bindV (qX25519 (.pair (peSecIKA0 (.snd (v kE))) (hdEkAPk (qHdr (v x))))) fun dh2 =>
    bindV (qX25519 (.pair (sbSpkSk (.snd (v bE))) (hdEkAPk (qHdr (v x))))) fun dh3 =>
    bindV (qX25519 (.pair (oeOpkSk (.snd (v oE))) (hdEkAPk (qHdr (v x))))) fun dh4 =>
    let stMid := stUpd (v st)
      (opks := eMap K (stOpks (v st)) fun e =>
        .ite (nat3Eq (.fst (v e)) (qKJO (v x)))
          (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .bool true))) (v e))
      (usedO := .cons (qKJO (v x)) (stUsedO (v st)))
      (kyb := .snd (v rk))
    .ret (.some (.pair (buildSecretsE (v dh1) (v dh2) (v dh3) (.some (v dh4)) (v ss))
      (.pair stMid (.pair (v kE) (.pair (v bE) (.some (oeOpkPk (.snd (v oE)))))))))
  else
    .ite (.not (.and (.and (.and (.and
        (eqU32 (hdSpkId (qHdr (v x))) (u32OfNat (qJ (v x))))
        (eqU32 (hdPqspkId (qHdr (v x))) (u32OfNat (qJ (v x)))))
        (optU32Eq (hdOpkId (qHdr (v x))) .none))
        (natEq (lenB (hdIkAPk (qHdr (v x)))) (.nat 32)))
        (natEq (lenB (hdEkAPk (qHdr (v x)))) (.nat 32))))
      (.ret .none) <|
    .ite (eAny K (stUsedN (v st)) fun e => nat3Eq (qKJO (v x)) (v e)) (.ret .none) <|
    bindV (qPow8 (hdIkAPk (qHdr (v x)))) fun hIkP8 =>
    bindV (koskSenderOkHC S K st hIkP8) fun ok =>
    .ite (.not (v ok)) (.ret .none) <|
    caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (qK (v x)))
      (.ret .none) fun kE =>
    caseOptV (eFind K (stSpks (v st)) fun e => nat2Eq (.fst (v e)) (.pair (qK (v x)) (qJ (v x))))
      (.ret .none) fun bE =>
    letV (kyberCheckE K (stKyb (v st)) (.pair (qK (v x)) (.pair (hdPqspkId (qHdr (v x)))
        (.pair (hdSpkId (qHdr (v x))) (hdEkAPk (qHdr (v x))))))) fun rk =>
    bindV (acceptKeysC (.pair (peSecIKA0 (.snd (v kE))) (.pair (sbSpkSk (.snd (v bE)))
        (.pair .none (.pair (sbPqspkSk (.snd (v bE)))
          (.pair (.fst (v rk)) (qHdr (v x)))))))) fun acc =>
    caseOptV (v acc) (.ret .none) fun _ =>
    bindV (qKemDecaps (.pair (sbPqspkSk (.snd (v bE))) (hdKemCt (qHdr (v x))))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    bindV (qX25519 (.pair (sbSpkSk (.snd (v bE))) (hdIkAPk (qHdr (v x))))) fun dh1 =>
    bindV (qX25519 (.pair (peSecIKA0 (.snd (v kE))) (hdEkAPk (qHdr (v x))))) fun dh2 =>
    bindV (qX25519 (.pair (sbSpkSk (.snd (v bE))) (hdEkAPk (qHdr (v x))))) fun dh3 =>
    let stMid := stUpd (v st)
      (usedN := .cons (qKJO (v x)) (stUsedN (v st)))
      (kyb := .snd (v rk))
    .ret (.some (.pair (buildSecretsE (v dh1) (v dh2) (v dh3) .none (v ss))
      (.pair stMid (.pair (v kE) (.pair (v bE) .none)))))

@[expose] def shcrAcceptPreRoCH (S : Setup) (K : Nat) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [shcrStTy, accQTy] (.opt shcrAccMidTy) :=
  let s : Var [shcrStTy, accQTy] shcrStTy := .zero
  let x : Var [shcrStTy, accQTy] accQTy := .succ .zero
  letV (scBase (v s)) fun st =>
  coreAcceptPreRoCH S K opk st x

@[expose] def shcrAcceptPostRoCH (S : Setup) (K : Nat) (opk : Bool) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrAccMidTy, shcrStTy, accQTy]
      SCS :=
  let Δ     : List PT :=
    [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrAccMidTy, shcrStTy, accQTy]
  let dk    : Var Δ _root_.SignalPqxdh.LegacyCosted.drKeyT := .zero
  let roNew : Var Δ roListLegacyTy := .succ .zero
  let mid   : Var Δ shcrAccMidTy := .succ (.succ .zero)
  let s     : Var Δ shcrStTy := .succ (.succ (.succ .zero))
  let x     : Var Δ accQTy := .succ (.succ (.succ (.succ .zero)))
  letV (scBase (v s)) fun stOrig =>
  letV (stUpd (.fst (.snd (v mid))) (ro := v roNew)) fun st1 =>
  letV (.fst (.snd (.snd (v mid)))) fun kE =>
  letV (.fst (.snd (.snd (.snd (v mid))))) fun bE =>
  letV (.snd (.snd (.snd (.snd (v mid))))) fun opkPk? =>
  let sidE : Expr pqxdhOps _ _root_.SignalPqxdh.LegacyCosted.sidT :=
    if opk then .inr (.inr (.inl (qKJO (v x)))) else .inr (.inr (.inr (qKJO (v x))))
  bindV (qPow8 (hdIkAPk (qHdr (v x)))) fun hIkP8 =>
  bindV (findHonestHC S K stOrig (v hIkP8)) fun sh =>
  bindV (recordRespHC S K (.pair (reMk sidE (peIkAPk (.snd (v kE)))
      (sbSpkPk (.snd (v bE))) (v opkPk?) (sbPqspkPk (.snd (v bE))) (qHdr (v x))
      (isSomeE (v sh)) (v dk) (v dk) (.bool false) (.bool false)) (v st1))) fun st2 =>
  bindV (findHonestHC S K stOrig (v hIkP8)) fun sh2 =>
  let respE := eCaseOpt (v sh2) (rDrKey (v dk)) fun _ => rAccFresh
  letV (.pair respE (scUpd (v s) (base := v st2))) fun r =>
  .ite (isNoneRespE (.fst (v r))) (.ret (v r)) <|
  caseOptV (eFind K (stSpks (scBase (.snd (v r)))) fun e =>
      nat2Eq (.fst (v e)) (.pair (qK (v x)) (qJ (v x))))
    (.ret (v r)) fun bE2 =>
  bindV (qKemDecaps (.pair (sbPqspkSk (.snd (v bE2))) (hdKemCt (qHdr (v x))))) fun ss? =>
  caseOptV (v ss?) (.ret (v r)) fun ss =>
  .ret (.pair (.fst (v r)) (scUpd (.snd (v r)) (rR := .cons
    (.pair (.nat 0)
      (.pair (qK (v x)) (.pair (qJ (v x)) (.pair (sbPqspkPk (.snd (v bE2)))
        (.pair (sbPqspkSk (.snd (v bE2))) (.pair (hdKemCt (qHdr (v x))) (v ss)))))))
    (scRR (.snd (v r))))))

end LegacySplits

@[expose] def shcrInitArmPostKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) (initPayToNatE N_s S .v0)
    (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S K_on opk)))
    (.caseSum .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
      (.bind (roShadowQueryC tlPrimKeyInd capRo
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4)
          (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K_on)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

@[expose] def shcrInitArmPreKH (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
       shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
            (.prod (PB 1568)
              (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)
                     shcrKindStTy))) :=
  .bind (runAt2 (.fst .v1) (initPayToNatE N_s S .v0)
    (mapComp tlPrimKeyInd (tryPauseHC S K_on opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)))
    (.caseOpt .v0
      (.bind (compRename wkTop3 (shcrInitArmPostKH S K_on capRo N_s opk))
        (.ret (.inl .v0)))
      (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0)))))))))
        (.pair .v0 .v3)))))

@[expose] def shcrAccArmPostKH (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqPrimIface
      [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
       shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  .bind (runAt2 (.fst .v1) (accPayToNatE N_o S .v0)
    (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S K_on opk)))
    (.caseOpt .v0
      (.ret (.pair atomicRNoneE .v2))
      (.bind (roShadowQueryC tlPrimKeyInd capRo
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (accPayToNatE N_o S .v3)
          (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S K_on opk)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))

/-- Shadow-indexed post-pause `KemShCr` query handler (`oneKey = true` selects 1-key active arms). -/
@[expose] def shcrKindHandlePostCH (oneKey : Bool) (S : Setup) (K_on capRo : ℕ) :
    Comp pqAtomicOps pqPrimIface [shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  let initLeg   := if oneKey then shcrInitPrin1KeyLeg K_on else shcrInitPrin2KeyLeg K_on
  let genSpkLeg := if oneKey then shcrActiveGenSpkLeg S K_on else shcrGenSpkLeg S K_on
  dispatchKeyIndQ S .v1
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) initLeg)
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K_on))
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) genSpkLeg)
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K_on))
    (shcrInitArmPostKH S K_on capRo S.N_send_opk true)
    (shcrInitArmPostKH S K_on capRo S.N_send_no_opk false)
    (shcrAccArmPostKH S K_on capRo S.N_opk true)
    (shcrAccArmPostKH S K_on capRo S.N_no_opk false)
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrTestLeg K_on))
    (shcrRoArmK S capRo)
    (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg K_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrRevSessLeg K_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg)
    (shcrLiftLegArmK S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K_on))

/-- Shadow-indexed pre-pause `KemShCr` query handler (`oneKey = true` selects 1-key active arms). -/
@[expose] def shcrKindHandlePreCH (oneKey : Bool) (S : Setup) (K_on capRo : ℕ) :
    Comp pqAtomicOps pqPrimIface [shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
            (.prod (PB 1568)
              (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)
                     shcrKindStTy))) :=
  let initLeg   := if oneKey then shcrInitPrin1KeyLeg K_on else shcrInitPrin2KeyLeg K_on
  let genSpkLeg := if oneKey then shcrActiveGenSpkLeg S K_on else shcrGenSpkLeg S K_on
  let wrapInl {A} (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) :
      Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q] _ :=
    .bind c (.ret (.inl .v0))
  dispatchKeyIndQ S .v1
    (wrapInl (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) initLeg))
    (wrapInl (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K_on)))
    (wrapInl (shcrLiftLegArmK S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) genSpkLeg))
    (wrapInl (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K_on)))
    (shcrInitArmPreKH S K_on capRo S.N_send_opk true)
    (shcrInitArmPreKH S K_on capRo S.N_send_no_opk false)
    (wrapInl (shcrAccArmPostKH S K_on capRo S.N_opk true))
    (wrapInl (shcrAccArmPostKH S K_on capRo S.N_no_opk false))
    (wrapInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrTestLeg K_on)))
    (wrapInl (shcrRoArmK S capRo))
    (wrapInl (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg K_on)))
    (wrapInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrRevSessLeg K_on)))
    (wrapInl (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg))
    (wrapInl (shcrLiftLegArmK S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K_on)))

/-- Shadow-indexed `KemShCr` resume stage updating both `stRo` and `roAvl`. -/
@[expose] def shcrKindResumeCH (S : Setup) (K_on capRo : ℕ) :
    Comp pqAtomicOps pqPrimIface
      [shcrKindStTy,
       embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
       .prod (PB 32) (PB 1568)]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  .bind (runAt3 (.fst .v0) .v1 .v2 (mapComp tlPrimKeyInd shcrResumePreRoC))
    (.bind (roShadowQueryC tlPrimKeyInd capRo
        (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0))
      (.bind (runAt6 (.fst .v0) (.fst (.snd .v0)) (.snd .v1) (.fst .v2) .v3 .v4
        (mapComp tlPrimKeyInd (shcrResumePostRoCH S K_on)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
