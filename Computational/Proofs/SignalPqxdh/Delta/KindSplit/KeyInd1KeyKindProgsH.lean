/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import

/-!
# Hoisted Per-Query-Kind One-Key `KeyInd` Reductions (E8 lane A1)

`RH` copies of `sigKeyInd1KeyKindAtomicProg`, `shcrKeyInd1KeyKindAtomicProg`, and
`fgKeyInd1KeyGapDhKindAtomicProg` (`KeyInd1KeyKindProgs`). They differ from the originals only in
the session (initiate/accept) legs, the `KemShCr` arms, and the `GapDh` finish: in each of these,
every `pow8` on a wire-supplied (adversary-length) key runs once per leg, outside every bounded
loop (`KeyIndHoist`, `KeyIndGapDhKH`, `KeyIndCoreKH`). Session entries store `pow8` of the peer
keys in their `sePeer*` slots, so the state types are unchanged. All other arms are reused
verbatim from `KeyInd1KeyKindProgs`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdh1KeyActiveKindStateTy gdh1KeyKindInitC gdhKindGenOpkLeg gdhKindGenSpkLeg gdhKindInitPrinLeg
  gdhKindRoArm gdhWrapDelegNoFgLeg liftSigDdhNoFgArm liftSigDdhSessArm shcr1KeyKindInitC
  sig1KeyActiveKindStTy sig1KeyKindFinishC sig1KeyKindInitC sigKindGenSpkLeg sigKindInitPrinLeg
  sigKindRoArm sigWrapGdh2NoFgLeg
)

section LegacySubBlocks

open _root_.ReductionDsl (Expr Comp Var)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle pqxdhOps B pqSigAndDdhIface pqPrimIface
  pqGapDhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT v letV bindV caseOptV isSomeE rNone
  rBundle keyIndRespTy initQTy accQTy sig1KeyStTy S1RS keyIndStateTy simTy params2Ty paramsTy
  s1Prim s1Forgery s1Fg s1Pk s1Budget s1Upd s1Base liftGdhToSigDdh gPrim wrapSim2
  smBase smUpd stPrin stSpks stUpd pa2Mk pa2SpkTarget pa2V paU paV paUp paOpkMode paSpkIdx
  peIkAPk peSecIKAsign sbMk sbSpkPk sbPqspkPk buMk u32OfNat nat2Eq
  litB takeKB lenB eCaseOpt eFind preKeyBundleTy natEq eqB eAny
  buIkB buSpkB buSpkSig buPqspkB buPqspkSig sBytes32 sRandom64
  qX25519Base qKemKeyGen qSigSign qSigDdhSign qSigVerify encEC encKEM widenEC
  qPow8 honestPeerHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp sigChalQ_dsl)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (optNatMatchesE S1ARS
  sig1KeyActiveStTy saTP saInner gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH acceptOpkGdh2ShadowBH
  acceptNoOpkGdhShadowBH)

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible] sigAndDdhOracle
end

/-- `extract1KeyActiveC` with entry wire-length guard, `pow8 ik` hoisted outside `honestPeerC`,
    and syntactic `takeKB` at verify/forgery sites. -/
@[expose] def extract1KeyActiveHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    Comp pqxdhOps pqSigAndDdhIface Δ (.opt (.prod (B 1569) (B 64))) :=
  letV (saInner (v st)) fun s =>
  let lenOk := Expr.and
    (.and (.and (.and (natEq (lenB (buIkB (v bu))) (.nat 32))
        (natEq (lenB (buSpkB (v bu))) (.nat 32)))
        (natEq (lenB (buPqspkB (v bu))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v bu))) (.nat 64)))
    (natEq (lenB (buPqspkSig (v bu))) (.nat 64))
  .ite lenOk
    (bindV (s1Prim (bindV (qPow8 (buIkB (v bu)))
        fun ikP8 => letV (s1Base (v s)) fun g => honestPeerHC S K g (v ikP8))) fun peer =>
     bindV (s1Prim (qSigVerify 33
         (.pair (s1Pk (v s))
           (.pair (encEC (takeKB 32 32 (buSpkB (v bu)))) (buSpkSig (v bu)))))) fun v1 =>
     bindV (s1Prim (qSigVerify 1569
         (.pair (s1Pk (v s))
           (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v bu)))) (buPqspkSig (v bu)))))) fun v2 =>
     .ret (eCaseOpt (s1Forgery (v s))
       (eCaseOpt (v peer) .none fun k =>
         .ite (optNatMatchesE (saTP (v st)) (v k))
           (.ite (.and (v v1) (.not (eAny K (stSpks (s1Base (v s))) fun e =>
               .and (natEq (.fst (.fst (v e))) (v k)) (eqB (sbSpkPk (.snd (v e))) (buSpkB (v bu))))))
             (.some (.pair (widenEC (encEC (takeKB 32 32 (buSpkB (v bu)))))
               (takeKB 64 64 (buSpkSig (v bu)))))
             (.ite (.and (v v2) (.not (eAny K (stSpks (s1Base (v s))) fun e =>
                 .and (natEq (.fst (.fst (v e))) (v k))
                   (eqB (sbPqspkPk (.snd (v e))) (buPqspkB (v bu))))))
               (.some (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v bu))))
                 (takeKB 64 64 (buPqspkSig (v bu)))))
               .none))
           .none)
       fun fg => .some (v fg)))
    (.ret (eCaseOpt (s1Forgery (v s)) .none fun fg => .some (v fg)))

@[expose] def sig1KeyTargetGenSpkBH (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) :
    Comp pqxdhOps pqSigAndDdhIface Δ S1RS :=
  .ite (eAny K (stSpks (s1Base (v s))) fun e => nat2Eq (.fst (v e)) (v x))
    (.ret (.pair rNone (v s))) <|
  caseOptV (eFind K (stPrin (s1Base (v s))) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (.pair rNone (v s))) fun uE =>
  .ite (natEq (s1Budget (v s)) (.nat 0)) (.ret (.pair rNone (v s))) <|
  bindV (s1Prim sBytes32) fun spkSk =>
  bindV (s1Prim (qX25519Base (v spkSk))) fun spkPk =>
  bindV (qSigDdhSign 33 (encEC (takeKB 32 32 (v spkPk)))) fun sig1 =>
  bindV (s1Prim sRandom64) fun seed =>
  bindV (s1Prim (qKemKeyGen (v seed))) fun kp =>
  bindV (qSigDdhSign 1569 (encKEM (takeKB 1568 1568 (.fst (v kp))))) fun sig2 =>
  .ret (.pair (rBundle (buMk (peIkAPk (.snd (v uE))) (u32OfNat (.snd (v x))) (v spkPk) (v sig1)
      .none (u32OfNat (.snd (v x))) (.fst (v kp)) (v sig2)))
    (s1Upd (v s)
      (fg := smUpd (s1Fg (v s))
        (base := stUpd (s1Base (v s)) (spks := .cons (.pair (v x) (sbMk (v spkSk) (v spkPk)
          (v sig1) (.snd (v kp)) (.fst (v kp)) (v sig2) (.bool false))) (stSpks (s1Base (v s))))))
      (budget := .sub (s1Budget (v s)) (.nat 1))))

@[expose] def genSpkGdh2BH (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy) :=
  .ite (eAny K (stSpks (v bSt)) fun p => nat2Eq (.fst (v p)) (v x))
    (.ret (.pair rNone (v sm)))
    (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x)))
      (.ret (.pair rNone (v sm)))
      fun ue =>
        letV (eCaseOpt (pa2SpkTarget (v pa)) (.bool false) fun sp => nat2Eq (v x) (v sp)) fun isT =>
        bindV (gPrim sBytes32) fun spkSkRaw =>
        bindV (gPrim (qX25519Base (v spkSkRaw))) fun spkPkRaw =>
        letV (.ite (v isT) (litB 32 []) (v spkSkRaw)) fun spkSk =>
        letV (.ite (v isT) (pa2V (v pa)) (v spkPkRaw)) fun spkPk =>
        bindV (gPrim sRandom64) fun rSpk =>
        bindV (gPrim (qSigSign 33 (.pair (peSecIKAsign (.snd (v ue)))
          (.pair (encEC (takeKB 32 32 (v spkPk))) (v rSpk))))) fun spkSig =>
        bindV (gPrim sRandom64) fun seed =>
        bindV (gPrim (qKemKeyGen (v seed))) fun kp =>
        bindV (gPrim sRandom64) fun rPq =>
        bindV (qSigSign 1569 (.pair (peSecIKAsign (.snd (v ue)))
          (.pair (encKEM (takeKB 1568 1568 (.fst (v kp)))) (v rPq))) |> gPrim) fun pqSig =>
        let jId := u32OfNat (.snd (v x))
        let bE := sbMk (v spkSk) (v spkPk) (v spkSig)
          (.snd (v kp)) (.fst (v kp)) (v pqSig) (.bool false)
        let buOut := buMk (peIkAPk (.snd (v ue))) jId (v spkPk) (v spkSig)
          .none jId (.fst (v kp)) (v pqSig)
        let bSt' := stUpd (v bSt) (spks := .cons (.pair (v x) bE) (stSpks (v bSt)))
        .ret (.pair (rBundle buOut) (smUpd (v sm) (base := bSt'))))

@[expose] def sigKindGenSpkLegH (K_on : Nat) :
    Comp pqxdhOps pqSigAndDdhIface [sig1KeyActiveStTy, .prod .nat .nat] S1ARS :=
  let st : Var [sig1KeyActiveStTy, .prod .nat .nat] sig1KeyActiveStTy := .zero
  let x : Var [sig1KeyActiveStTy, .prod .nat .nat] (.prod .nat .nat) := .succ .zero
  .ite (isSomeE (s1Forgery (saInner (v st)))) (.ret (.pair rNone (v st)))
    (.ite (optNatMatchesE (saTP (v st)) (.fst (v x)))
      (letV (saInner (v st)) fun s =>
       bindV (sig1KeyTargetGenSpkBH K_on s x) fun r =>
       .ret (.pair (.fst (v r)) (.pair (saTP (v st)) (.snd (v r)))))
      (letV (saInner (v st)) fun s =>
       letV (pa2Mk (litB 32 []) (s1Pk (v s)) (litB 32 []) .none (.bool false) .none .none
         (.bool false) .none (.nat 1)) fun pa =>
       letV (s1Fg (v s)) fun sm =>
       letV (smBase (v sm)) fun bSt =>
       bindV (liftGdhToSigDdh (wrapSim2 pa (genSpkGdh2BH K_on pa sm bSt x))) fun r =>
       .ret (.pair (.fst (v r)) (.pair (saTP (v st)) (s1Upd (v s) (fg := .snd (.snd (v r))))))))

@[expose] def genSpkGdhActiveBH (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy) :=
  .ite (eAny K (stSpks (v bSt)) fun p => nat2Eq (.fst (v p)) (v x))
    (.ret (.pair rNone (v sm)))
    (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x)))
      (.ret (.pair rNone (v sm)))
      fun ue =>
        letV (natEq (.len (stSpks (v bSt))) (paSpkIdx (v pa))) fun isT =>
        bindV (gPrim sBytes32) fun spkSkRaw =>
        bindV (gPrim (qX25519Base (v spkSkRaw))) fun spkPkRaw =>
        letV (.ite (v isT) (litB 32 []) (v spkSkRaw)) fun spkSk =>
        letV (.ite (v isT) (paV (v pa)) (v spkPkRaw)) fun spkPk =>
        bindV (gPrim sRandom64) fun rSpk =>
        bindV (gPrim (qSigSign 33 (.pair (peSecIKAsign (.snd (v ue)))
          (.pair (encEC (takeKB 32 32 (v spkPk))) (v rSpk))))) fun spkSig =>
        bindV (gPrim sRandom64) fun seed =>
        bindV (gPrim (qKemKeyGen (v seed))) fun kp =>
        bindV (gPrim sRandom64) fun rPq =>
        bindV (qSigSign 1569 (.pair (peSecIKAsign (.snd (v ue)))
          (.pair (encKEM (takeKB 1568 1568 (.fst (v kp)))) (v rPq))) |> gPrim) fun pqSig =>
        let jId := u32OfNat (.snd (v x))
        let bE := sbMk (v spkSk) (v spkPk) (v spkSig)
          (.snd (v kp)) (.fst (v kp)) (v pqSig) (.bool false)
        let buOut := buMk (peIkAPk (.snd (v ue))) jId (v spkPk) (v spkSig)
          .none jId (.fst (v kp)) (v pqSig)
        let bSt' := stUpd (v bSt) (spks := .cons (.pair (v x) bE) (stSpks (v bSt)))
        .ret (.pair (rBundle buOut) (smUpd (v sm) (base := bSt'))))

@[expose] def genSpk1KeyActiveGdhBH (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stA : Var Γ₁ gdh1KeyActiveStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    Comp pqxdhOps pqSigAndDdhIface Δ (.prod keyIndRespTy gdh1KeyActiveStateTy) :=
  letV (.fst (v stA)) fun st1 =>
  letV (.fst (.fst (v st1))) fun pa =>
  letV (.snd (.fst (v st1))) fun sm =>
  letV (smBase (v sm)) fun bSt =>
  letV (.snd (v st1)) fun sigB =>
  .ite (optNatMatchesE (.fst (.snd (v stA))) (.fst (v x)))
    (.ite (eAny K (stSpks (v bSt)) fun p => nat2Eq (.fst (v p)) (v x))
      (.ret (.pair rNone (v stA)))
      (caseOptV (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x)))
        (.ret (.pair rNone (v stA)))
        fun ue =>
          .ite (natEq (v sigB) (.nat 0))
            (.ret (.pair rNone (v stA)))
            (letV (natEq (.len (stSpks (v bSt))) (paSpkIdx (v pa))) fun isT =>
             bindV (liftGdhComp (gPrim sBytes32)) fun spkSkRaw =>
             bindV (liftGdhComp (gPrim (qX25519Base (v spkSkRaw)))) fun spkPkRaw =>
             letV (.ite (v isT) (litB 32 []) (v spkSkRaw)) fun spkSk =>
             letV (.ite (v isT) (paV (v pa)) (v spkPkRaw)) fun spkPk =>
             bindV (sigChalQ_dsl 33 (encEC (takeKB 32 32 (v spkPk)))) fun spkSig =>
             bindV (liftGdhComp (gPrim sRandom64)) fun seed =>
             bindV (liftGdhComp (gPrim (qKemKeyGen (v seed)))) fun kp =>
             bindV (sigChalQ_dsl 1569 (encKEM (takeKB 1568 1568 (.fst (v kp))))) fun pqSig =>
             let jId := u32OfNat (.snd (v x))
             let bE := sbMk (v spkSk) (v spkPk) (v spkSig)
               (.snd (v kp)) (.fst (v kp)) (v pqSig) (.bool false)
             let buOut := buMk (peIkAPk (.snd (v ue))) jId (v spkPk) (v spkSig)
               .none jId (.fst (v kp)) (v pqSig)
             let bSt' := stUpd (v bSt) (spks := .cons (.pair (v x) bE) (stSpks (v bSt)))
             let sm' := smUpd (v sm) (base := bSt')
             .ret (.pair (rBundle buOut)
               (.pair (.pair (.pair (v pa) sm') (.sub (v sigB) (.nat 1)))
                 (.snd (v stA)))))))
    (bindV (liftGdhComp (genSpkGdhActiveBH K pa sm bSt x)) fun res =>
     .ret (.pair (.fst (v res))
       (.pair (.pair (.pair (v pa) (.snd (v res))) (.snd (v st1))) (.snd (v stA)))))

@[expose] def gdhKindGenSpkLegH (K_on : Nat) :
    Comp pqxdhOps pqSigAndDdhIface [gdh1KeyActiveStateTy, .prod .nat .nat]
      (.prod keyIndRespTy gdh1KeyActiveStateTy) :=
  genSpk1KeyActiveGdhBH K_on
    (Γ₁ := [gdh1KeyActiveStateTy, .prod .nat .nat])
    (Γ₂ := [gdh1KeyActiveStateTy, .prod .nat .nat])
    .zero (.succ .zero)

@[expose] def sigKindInitiateSessLegH (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    Comp pqxdhOps pqSigAndDdhIface [.prod sig1KeyActiveStTy fgSessCtrTy, initQTy]
      (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)) :=
  let stSc : Var [.prod sig1KeyActiveStTy fgSessCtrTy, initQTy]
      (.prod sig1KeyActiveStTy fgSessCtrTy) := .zero
  let x : Var [.prod sig1KeyActiveStTy fgSessCtrTy, initQTy] initQTy := .succ .zero
  letV (.fst (v stSc)) fun st =>
  letV (.snd (v stSc)) fun fgSc =>
  .ite (isSomeE (s1Forgery (saInner (v st)))) (.ret (.pair rNone (v stSc)))
    (letV (.snd (.snd (v x))) fun bu =>
     bindV (extract1KeyActiveHC S f.kOn st bu) fun fg =>
     .ite (isSomeE (v fg))
       (.ret (.pair rNone
         (.pair (.pair (saTP (v st)) (s1Upd (saInner (v st)) (forgery := v fg))) (v fgSc))))
       (letV (saInner (v st)) fun s =>
        letV (pa2Mk (litB 32 []) (s1Pk (v s)) (litB 32 []) .none (.bool false) .none .none
          (.bool false) .none (.nat 1)) fun pa =>
        letV (s1Fg (v s)) fun sm =>
        letV (smBase (v sm)) fun bSt =>
        bindV (liftGdhToSigDdh (initiateGdh2ShadowBH S f pa sm bSt fgSc hasOpk x)) fun r =>
        .ret (.pair (.fst (v r))
          (.pair (.pair (saTP (v st)) (s1Upd (v s) (fg := .fst (.snd (v r)))))
            (.snd (.snd (v r)))))))

@[expose] def sigKindAcceptOpkSessLegH (S : Setup) (f : KeyIndKFuels) :
    Comp pqxdhOps pqSigAndDdhIface [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy]
      (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)) :=
  let stSc : Var [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy]
      (.prod sig1KeyActiveStTy fgSessCtrTy) := .zero
  let x : Var [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy] accQTy := .succ .zero
  letV (.fst (v stSc)) fun st =>
  letV (.snd (v stSc)) fun fgSc =>
  .ite (isSomeE (s1Forgery (saInner (v st)))) (.ret (.pair rNone (v stSc)))
    (letV (saInner (v st)) fun s =>
     letV (pa2Mk (litB 32 []) (s1Pk (v s)) (litB 32 []) .none (.bool false) .none .none
       (.bool false) .none (.nat 1)) fun pa =>
     letV (s1Fg (v s)) fun sm =>
     letV (smBase (v sm)) fun bSt =>
     bindV (liftGdhToSigDdh (acceptOpkGdh2ShadowBH S f pa sm bSt fgSc x)) fun r =>
     .ret (.pair (.fst (v r))
       (.pair (.pair (saTP (v st)) (s1Upd (v s) (fg := .fst (.snd (v r)))))
         (.snd (.snd (v r))))))

@[expose] def sigKindAcceptNoOpkSessLegH (S : Setup) (f : KeyIndKFuels) :
    Comp pqxdhOps pqSigAndDdhIface [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy]
      (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)) :=
  let stSc : Var [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy]
      (.prod sig1KeyActiveStTy fgSessCtrTy) := .zero
  let x : Var [.prod sig1KeyActiveStTy fgSessCtrTy, accQTy] accQTy := .succ .zero
  letV (.fst (v stSc)) fun st =>
  letV (.snd (v stSc)) fun fgSc =>
  .ite (isSomeE (s1Forgery (saInner (v st)))) (.ret (.pair rNone (v stSc)))
    (letV (saInner (v st)) fun s =>
     letV (s1Fg (v s)) fun sm =>
     letV (smBase (v sm)) fun bSt =>
     bindV (liftGdhToSigDdh (acceptNoOpkGdhShadowBH S f sm bSt fgSc x)) fun r =>
     .ret (.pair (.fst (v r))
       (.pair (.pair (saTP (v st)) (s1Upd (v s) (fg := .fst (.snd (v r)))))
         (.snd (.snd (v r))))))

@[expose] def gdhKindInitiateSessLegH (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    Comp pqxdhOps pqSigAndDdhIface [.prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy]
      (.prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)) :=
  let stSc : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy]
      (.prod gdh1KeyActiveStateTy fgSessCtrTy) := .zero
  let x : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy] initQTy := .succ .zero
  letV (.fst (v stSc)) fun stA =>
  letV (.snd (v stSc)) fun fgSc =>
  letV (.fst (v stA)) fun st1 =>
  letV (.fst (.fst (v st1))) fun pa =>
  letV (.snd (.fst (v st1))) fun sm =>
  letV (smBase (v sm)) fun bSt =>
  letV (.snd (.snd (v stA))) fun sendOpkCnt =>
  bindV (liftGdhComp (initiateGdhActiveShadowInnerBH S f pa sm bSt fgSc sendOpkCnt hasOpk x))
    fun res =>
  .ret (.pair (.fst (v res))
    (.pair
      (.pair (.pair (.pair (v pa) (.fst (.fst (.snd (v res))))) (.snd (v st1)))
        (.pair (.fst (.snd (v stA))) (.snd (.snd (v res)))))
      (.snd (.fst (.snd (v res))))))

@[expose] def gdhKindAcceptOpkSessLegH (S : Setup) (f : KeyIndKFuels) :
    Comp pqxdhOps pqSigAndDdhIface [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy]
      (.prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)) :=
  let stSc : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy]
      (.prod gdh1KeyActiveStateTy fgSessCtrTy) := .zero
  let x : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy] accQTy := .succ .zero
  letV (.fst (v stSc)) fun stA =>
  letV (.snd (v stSc)) fun fgSc =>
  letV (.fst (v stA)) fun st1 =>
  letV (.fst (.fst (v st1))) fun pa =>
  letV (pa2Mk (paU (v pa)) (paV (v pa)) (paUp (v pa)) .none (.bool false) .none .none
    (paOpkMode (v pa)) .none (.nat 1)) fun pa2 =>
  letV (.snd (.fst (v st1))) fun sm =>
  letV (smBase (v sm)) fun bSt =>
  bindV (liftGdhComp (acceptOpkGdh2ShadowBH S f pa2 sm bSt fgSc x)) fun res =>
  .ret (.pair (.fst (v res))
    (.pair
      (.pair (.pair (.pair (v pa) (.fst (.snd (v res)))) (.snd (v st1))) (.snd (v stA)))
      (.snd (.snd (v res)))))

@[expose] def gdhKindAcceptNoOpkSessLegH (S : Setup) (f : KeyIndKFuels) :
    Comp pqxdhOps pqSigAndDdhIface [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy]
      (.prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)) :=
  let stSc : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy]
      (.prod gdh1KeyActiveStateTy fgSessCtrTy) := .zero
  let x : Var [.prod gdh1KeyActiveStateTy fgSessCtrTy, accQTy] accQTy := .succ .zero
  letV (.fst (v stSc)) fun stA =>
  letV (.snd (v stSc)) fun fgSc =>
  letV (.fst (v stA)) fun st1 =>
  letV (.fst (.fst (v st1))) fun pa =>
  letV (.snd (.fst (v st1))) fun sm =>
  letV (smBase (v sm)) fun bSt =>
  bindV (liftGdhComp (acceptNoOpkGdhShadowBH S f sm bSt fgSc x)) fun res =>
  .ret (.pair (.fst (v res))
    (.pair
      (.pair (.pair (.pair (v pa) (.fst (.snd (v res)))) (.snd (v st1))) (.snd (v stA)))
      (.snd (.snd (v res)))))

end LegacySubBlocks

section AtomicProgs

open _root_.ReductionDsl (Ty Expr Comp CostedReduction TwoStageCostedReduction pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqKeyIndCodec pqSigAndDdhIface pqPrimIface PB)
open _root_.SignalPqxdh.Security (KeyIndCostedReductionFamily)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT keyIndRespTy pauseTy simTy isSomeE
  s1Forgery s1Fg s1Upd wrapBase2 wrapSim2 genOpkGdh2B corruptB testB revealB registerGdhB
  revealSpkB)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp mapExpr exprRename
  finSidToNatExpr tlSigDdhKeyInd tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy saTP saInner
  gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels
  shcrKindStTy atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
  dispatchKeyIndQ runAt2 shcrKindChDoneC shcrKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  shcrKindHandlePreCH shcrKindResumeCH shcrKindHandlePostCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)

@[expose] def sig1KeyKindHandleCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) sig1KeyActiveKindStTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x)))
    (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0)
      (sigKindInitiateSessLegH S f true))
    (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0)
      (sigKindInitiateSessLegH S f false))
    (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0)
      (sigKindAcceptOpkSessLegH S f))
    (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0)
      (sigKindAcceptNoOpkSessLegH S f))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid)))
    (sigKindRoArm S f)
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0
      (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x)))

@[expose] def shcr1KeyKindHandlePreCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrimIface [shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
            (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))) :=
  let f := keyIndCoreFuels S b
  shcrKindHandlePreCH true S f.M_on f.roCap

@[expose] def shcr1KeyKindResumeCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrimIface [shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  let f := keyIndCoreFuels S b
  shcrKindResumeCH S f.M_on f.roCap

@[expose] def shcr1KeyKindHandlePostCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrimIface [shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy) :=
  let f := keyIndCoreFuels S b
  shcrKindHandlePostCH true S f.M_on f.roCap

@[expose] def gdh1KeyKindHandleCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) gdh1KeyActiveKindStateTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn))
    (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0)
      (gdhKindInitiateSessLegH S f true))
    (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0)
      (gdhKindInitiateSessLegH S f false))
    (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0)
      (gdhKindAcceptOpkSessLegH S f))
    (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0)
      (gdhKindAcceptNoOpkSessLegH S f))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB f.kOn bSt sid)))
    (gdhKindRoArm S f)
    (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB f.kOn bSt x)))

@[expose] def gdh1KeyKindFinishCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, .bool] (PB 32) :=
  let f := keyIndKFuelsOfBudget S b
  runAt2 (.fst (.fst (.fst .v0))) .v1 (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))

/-- Hoisted per-query-kind one-key `GapSigEufCma` reduction over `pqAtomicOps`. -/
@[expose] def sigKeyInd1KeyKindAtomicProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      (PB 32) .unit .bool (.prod (PB 1569) (PB 64)) where
  σ := sig1KeyActiveKindStTy
  init := sig1KeyKindInitC S b
  handle := sig1KeyKindHandleCH S b
  finish := sig1KeyKindFinishC

/-- Hoisted per-query-kind one-key two-stage `KemShCr` reduction over `pqAtomicOps`. -/
@[expose] def shcrKeyInd1KeyKindAtomicProgH (S : Setup) (b : QueryBudget) :
    TwoStageCostedReduction pqAtomicOps pqPrimIface (keyIndSpec S) (pqKeyIndCodec S)
      (.prod (PB 1568) (PB 3168)) .unit .bool (PB 1568)
      (.prod (PB 32) (PB 1568)) (PB 1568) :=
  let f := keyIndCoreFuels S b
  { σ := shcrKindStTy
    π := embedTy pauseTy
    init := shcr1KeyKindInitC S b
    handlePre := shcr1KeyKindHandlePreCH S b
    chDone := shcrKindChDoneC
    resume := shcr1KeyKindResumeCH S b
    handlePost := shcr1KeyKindHandlePostCH S b
    finish := shcrKindFinishC f.M_on }

/-- Hoisted per-query-kind one-key `GapDhWithSign` reduction over `pqAtomicOps`. -/
@[expose] def fgKeyInd1KeyGapDhKindAtomicProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ := gdh1KeyActiveKindStateTy
  init := gdh1KeyKindInitC S b
  handle := gdh1KeyKindHandleCH S b
  finish := gdh1KeyKindFinishCH S b

/-- Hoisted per-query-kind creation-order `KeyIndCostedReductionFamily` (`RH`). -/
@[expose] def pqxdhKeyInd1KeyKindCostedSimsH (S : Setup) : KeyIndCostedReductionFamily S where
  sig  := sigKeyInd1KeyKindAtomicProgH S
  shcr := shcrKeyInd1KeyKindAtomicProgH S
  gdh  := fgKeyInd1KeyGapDhKindAtomicProgH S

end AtomicProgs

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
