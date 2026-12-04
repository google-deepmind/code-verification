/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh -- proof-setup: allow-public-import

/-!
# Hoisted `KeyInd` Helpers (E8 lane A1)

Variants of the `KeyIndCore`/`KeyIndGapDh` primitive-querying helpers in which no `pow8`
query on a wire-supplied (adversary-length) key occurs inside a bounded loop.

* The wire-side `pow8` values of a bundle (`ikP8`, `spkP8`, `opkP8?`) are computed once by the
  calling leg and passed in; every helper below takes them as variables.
* Session entries built by the hoisted legs store `pow8` of the peer keys in the
  `sePeerIk`/`sePeerSpk`/`sePeerOpk` slots (instead of the raw wire blobs). The only program
  readers of these slots are `partnerC` and `initDh1CandC`, which `pow8` them; their hoisted
  counterparts `partnerHC`/`initDh1CandHC` use the stored value directly.
* `pow8` of honest stored keys (`peIkAPk`, `sbSpkPk`, `oeOpkPk`, `hdIkAPk (seHdr _)`) and of the
  accept-side header key (length-checked to 32 bytes) remains per iteration: constant-size
  arguments.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh
open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyInd

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}

/-- `findHonestC` with the wire-side `pow8 ik` supplied. -/
@[expose] def findHonestHC (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ikP8 : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (.opt (.prod .nat principalEntryTy)) :=
  letV ikP8 fun p1 =>
    findMV (min K S.N_dh) (stPrin (v st)) fun e =>
      bindV (qPow8 (peIkAPk (.snd (v e)))) fun p2 =>
        .ret (eqB (v p1) (v p2))

/-- `isGameSpkC` with the wire-side `pow8 spk` supplied. -/
@[expose] def isGameSpkHC (st : Var Γ keyIndStateTy) [Ext Γ Δ] (pkP8 : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  letV pkP8 fun p2 =>
    anyMV (min K S.N_dh) (stSpks (v st)) fun e =>
      bindV (qPow8 (sbSpkPk (.snd (v e)))) fun p1 => .ret (eqB (v p1) (v p2))

/-- `isGameOpkC` with the wire-side `pow8 opk` supplied. -/
@[expose] def isGameOpkHC (st : Var Γ keyIndStateTy) [Ext Γ Δ] (pkP8 : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  letV pkP8 fun p2 =>
    anyMV (min K S.N_dh) (stOpks (v st)) fun e =>
      bindV (qPow8 (oeOpkPk (.snd (v e)))) fun p1 => .ret (eqB (v p1) (v p2))

/-- `resolveSigPkC` with `pow8 ik` supplied. -/
@[expose] def resolveSigPkHC (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) [Ext Γ Δ] [Ext Γ₁ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) : Comp pqxdhOps pqPrimIface Δ (B 32) :=
  letV ik fun ik =>
  bindV (findHonestHC S K st (v ikP8)) fun f =>
  .ret (eCaseOpt (v f) (v ik) fun e => peIkSignPk (.snd (v e)))

/-- `honestPeerC` with `pow8 ik` supplied. -/
@[expose] def honestPeerHC (st : Var Γ keyIndStateTy) [Ext Γ Δ] (ikP8 : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (.opt .nat) :=
  bindV (findHonestHC S K st ikP8) fun f =>
  .ret (eCaseOpt (v f) .none fun e =>
    .ite (.not (peCorrupted (.snd (v e)))) (.some (.fst (v e))) .none)

/-- `checkProvC` with `pow8` of the bundle's `ik`/`spk`/`opk?` supplied. -/
@[expose] def checkProvHC (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT)
    (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod .bool (.prod .bool .bool)) :=
  letV opkP8 fun opkP8 =>
  bindV (findHonestHC S K st (v ikP8)) fun f =>
  caseOptV (v f) (.ret (.pair (.bool false) (.pair (.bool false) (.bool false)))) fun kE =>
    bindV (anyMV (min K S.N_dh) (stSpks (v st)) fun e =>
      bindV (qPow8 (sbSpkPk (.snd (v e)))) fun p1 =>
      .ret (.and (natEq (.fst (.fst (v e))) (.fst (v kE))) (eqB (v p1) (v spkP8))))
    fun spkHon =>
    letV (eAny K (stSpks (v st)) fun e =>
      .and (natEq (.fst (.fst (v e))) (.fst (v kE)))
        (eqB (sbPqspkPk (.snd (v e))) (buPqspkB (v bu)))) fun pqHon =>
    bindV (caseOptV (v opkP8) (.ret (.bool false)) fun p2 =>
      anyMV (min K S.N_dh) (stOpks (v st)) fun e =>
        bindV (qPow8 (oeOpkPk (.snd (v e)))) fun p1 =>
        .ret (.and (natEq (.fst (.fst (v e))) (.fst (v kE))) (eqB (v p1) (v p2))))
    fun opkHon =>
    .ret (.pair (v spkHon) (.pair (v opkHon) (v pqHon)))

/-- `koskBundleOkPowsC` with `pow8` of the bundle's `ik`/`spk`/`opk?` supplied. -/
@[expose] def koskBundleOkPowsHC (st : Var Γ₁ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] : Comp pqxdhOps pqPrimIface Δ .bool :=
  letV pows fun pV =>
  bindV (findHonestHC S K st (v ikP8)) fun hp =>
  bindV (isGameSpkHC S K st (v spkP8)) fun gSpk =>
  bindV (caseOptV (v opkP8) (.ret (.bool true)) fun wOpk =>
    bindV (isGameOpkHC S K st (v wOpk)) fun gOpk =>
    .ret (orE (v gOpk) (isAdvPowsE K (v pV) (v wOpk)))) fun opkOk =>
  .ret (.and
    (.and (orE (isSomeE (v hp)) (isAdvPowsE K (v pV) (v ikP8)))
          (orE (v gSpk) (isAdvPowsE K (v pV) (v spkP8))))
    (v opkOk))

/-- `lookupSpkSkC` with `pow8 spk` supplied. -/
@[expose] def lookupSpkSkHC (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) : Comp pqxdhOps pqPrimIface Δ (B 32) :=
  letV (.pair pows spkP8) fun ps =>
  letV (.snd (v ps)) fun wSpk =>
  bindV (findMV (min K S.N_dh) (stSpks (v st)) fun sb =>
    bindV (qPow8 (sbSpkPk (.snd (v sb)))) fun p1 =>
    .ret (eqB (v p1) (v wSpk))) fun foundSpk =>
  .ret (eCaseOpt (v foundSpk)
    (eCaseOpt (eFind K (.fst (v ps)) fun p => eqB (.snd (v p)) (v wSpk))
      (litB 32 [])
      fun p => .fst (v p))
    fun sb => sbSpkSk (.snd (v sb)))

/-- `partnerC` for a session entry whose peer slots already hold `pow8` values. Queries `pow8`
    only on the honest `hdIkAPk (seHdr s)` and on the response entry's keys (honest, or the
    accept-side header key, which is length-checked to 32 bytes). -/
@[expose] def partnerHC (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (qPow8 (hdIkAPk (seHdr (v s)))) fun sIk =>
  bindV (qPow8 (hdIkAPk (reHdr (v r)))) fun rIk =>
  bindV (qPow8 (reRespIk (v r))) fun rResp =>
  bindV (qPow8 (reSpk (v r))) fun rSpk =>
  bindV (qPow8 (getDBytes (reOpk (v r)))) fun rOpk =>
  .ret (.and (.and (.and (.and (.and (.and
    (eqB (v sIk) (v rIk)) (eqB (sePeerIk (v s)) (v rResp))) (eqB (sePeerSpk (v s)) (v rSpk)))
    (optBytesEq (sePeerOpk (v s))
      (eCaseOpt (reOpk (v r)) .none fun _ => .some (v rOpk))))
    (eqB (hdEkAPk (seHdr (v s))) (hdEkAPk (reHdr (v r)))))
    (eqB (sePeerPqspk (v s)) (rePqspk (v r))))
    (eqB (hdKemCt (seHdr (v s))) (hdKemCt (reHdr (v r)))))

/-- `recordRespC` over hoisted (pow8-stored) session entries. -/
@[expose] def recordRespHC (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    Comp pqxdhOps pqPrimIface Δ keyIndStateTy :=
  letV p fun p => letV (.fst (v p)) fun r =>
  bindV (findMV (min K S.N_dh) (stSess (.snd (v p))) fun s => partnerHC s r) fun found =>
  bindV (caseOptV (v found) sDrKey96 fun s => .ret (seDrRand (v s))) fun dr =>
  .ret (stUpd (.snd (v p)) (resps := .cons (reUpd (v r) (drRand := v dr)) (stResps (.snd (v p)))))

end HoistHelpers

/-! ## Hoisted `pqGapDhIface` helpers -/

@[expose] def chooseRespRandHC (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) : Comp pqxdhOps pqGapDhIface Δ drKeyTy :=
  bindV (gPrim (findMV (min K S.N_dh) (stSess (v st)) fun s => partnerHC s r)) fun f =>
  caseOptV (v f) (gPrim sDrKey96) fun s => .ret (seDrRand (v s))

@[expose] def chooseInitRandHC (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) : Comp pqxdhOps pqGapDhIface Δ drKeyTy :=
  bindV (gPrim (findMV (min K S.N_sess_tot) (stResps (v st)) fun r => partnerHC s r)) fun f =>
  caseOptV (v f) (gPrim sDrKey96) fun r => .ret (reDrRand (v r))

/-- `initDh1CandC` over hoisted session entries (`sePeerSpk` already holds `pow8 spk`). -/
@[expose] def initDh1CandHC (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (B 32) (B 32))))
    (advPows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (s : Var Δ keyIndSessionEntryTy) : Comp pqxdhOps pqGapDhIface Δ (B 32) :=
  letV (sePeerSpk (v s)) fun wSpk =>
  let spkSk := lookupFromPowsE S K spkPows advPows wSpk
  gPrim (qX25519 (.pair spkSk (hdIkAPk (seHdr (v s)))))

/-- `finishAcceptGdhC` with `chooseRespRandHC` and the header's `pow8 ik` supplied (`ikP8`). -/
@[expose] def finishAcceptGdhHC (S : Setup) (K : Nat)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) :
    Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy) :=
  letV (.pair opkPkOpt (.pair opks' (.pair usedO' (.pair usedN' kyb')))) fun upd =>
  letV (.fst (v patchR)) fun dk =>
  letV (.snd (v patchR)) fun fgL' =>
  bindV (gPrim (findHonestHC S K bSt (v ikP8))) fun shOpt =>
  let sidE : Expr pqxdhOps _ sessionIdTy :=
    if hasOpk then .inr (.inr (.inl (qKJO (v x)))) else .inr (.inr (.inr (qKJO (v x))))
  letV (reMk sidE (peIkAPk (.snd (v ke))) (sbSpkPk (.snd (v be))) (.fst (v upd))
    (sbPqspkPk (.snd (v be))) (qHdr (v x)) (isSomeE (v shOpt))
    (v dk) (v dk) (.bool false) (.bool false)) fun rInit =>
  bindV (chooseRespRandHC S K bSt rInit) fun dkRand =>
  let rFinal := reUpd (v rInit) (drRand := v dkRand)
  let bSt' := stUpd (v bSt) (opks := .fst (.snd (v upd)))
    (resps := .cons rFinal (stResps (v bSt)))
    (usedO := .fst (.snd (.snd (v upd))))
    (usedN := .fst (.snd (.snd (.snd (v upd)))))
    (kyb := .snd (.snd (.snd (.snd (v upd)))))
  letV (smUpd (v sm) (base := bSt') (fgL := v fgL')) fun smV =>
  .ret (eCaseOpt (v shOpt) (.pair (rDrKey (v dk)) (v smV)) fun _ => .pair rAccFresh (v smV))

/-- `koskSenderOkPowsC` with the header's `pow8 ik` supplied (`ikP8`); no wire-side `pow8` in the
`findHonestHC` loop. -/
@[expose] def koskSenderOkPowsHC (S : Setup) (K : Nat) {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₁ (B 32)) : Comp pqxdhOps pqPrimIface Δ .bool :=
  letV pows fun pw =>
  bindV (findHonestHC S K st (v ikP8)) fun hp =>
  .ret (orE (isSomeE (v hp)) (isAdvPowsE K (v pw) (v ikP8)))

/-- The three wire-side `pow8` values of a bundle, computed once per leg. -/
@[expose] def bundleP8C {Γ : List PT} (bu : Expr pqxdhOps Γ bundleT) :
    Comp pqxdhOps pqPrimIface Γ (.prod (B 32) (.prod (B 32) (.opt (B 32)))) :=
  letV bu fun bu =>
  bindV (qPow8 (buIkB (v bu))) fun wIk =>
  bindV (qPow8 (buSpkB (v bu))) fun wSpk =>
  bindV (caseOptV (buOpkB (v bu)) (.ret .none) fun o =>
    bindV (qPow8 (.snd (v o))) fun wOpk => .ret (.some (v wOpk))) fun wOpk =>
  .ret (.pair (v wIk) (.pair (v wSpk) (v wOpk)))

end SignalPqxdh.Security.ReductionDsl.KeyInd
