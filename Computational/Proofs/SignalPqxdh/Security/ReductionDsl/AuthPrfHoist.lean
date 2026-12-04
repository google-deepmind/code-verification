/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacDsl -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Helpers for the `Auth` PRF/AEAD Reductions (E8 lane A2)

Copies of the `AuthPrf`/`AuthAead`/`AuthPrfHmac` primitive-querying helpers in which no `pow8`
query on a wire-supplied (adversary-length) key occurs inside a bounded loop.

* `findHonestHC`, `isGameSpkHC`, `isGameOpkHC`, `checkBundleProvenanceExactHC`,
  `checkBundleSpkHonIdealHC` and `spkHonIdealFromPeerHC` compute `pow8` of the wire key once,
  before the scan; each iteration queries only `pow8` of an honest stored key.
* The ideal-session writers (`finishAuthHybridSendHC`, `finishCpaHC`, `finishIntHC`) store the
  raw entry in `ahsIdealSessions`, exactly as the unhoisted writers do, and cons the pair of the
  same raw entry and the `pow8` images of its peer keys (the `iasPeerIkPk`/`iasPeerSpkPk`/
  `iasPeerOpkPk?` slots) onto a separate shadow list (`idealShadowTy`). The only program reader of
  the peer slots is `matchIdealAuthHandshakeC`; its counterpart `matchIdealHC` scans the shadow,
  compares the stored `pow8` images directly and reads every other field from the raw entry. Each
  scan site projects the found shadow entry to its raw `.fst`, so the matched entry is the one the
  unhoisted scan returns. By construction the shadow is `map (fun e => (e, p8Peers e))` of
  `ahsIdealSessions`.
* The remaining definitions are the callers with these substituted.

The pre-existing helpers and their proofs are unchanged.
-/

public section

set_option autoImplicit false



namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh
open SignalPqxdh.LegacyCosted
open SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open RoKem
open OracleSpec OracleComp

/-- The `pow8` images of an ideal session's peer slots `iasPeerIkPk`/`iasPeerSpkPk`/`iasPeerOpkPk?`. -/
abbrev p8PeerTy : PT := .prod (B 32) (.prod (B 32) (.opt (B 32)))

/-- The `p8` shadow of the ideal-session list: entry `i` pairs the raw entry `i` of
`ahsIdealSessions` with the `pow8` images of its peer slots (`p8PeerTy`). -/
abbrev idealShadowTy : PT := .list (.prod idealAuthSessionTy p8PeerTy)

/-- The `Auth` hybrid state paired with its `p8` shadow. -/
abbrev authHybridStateHTy : PT := .prod authHybridStateTy idealShadowTy

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}

/-- `findHonestC` with `pow8 ik` computed once before the scan. -/
@[expose] def findHonestHC (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (.opt (.prod .nat principalEntryTy)) :=
  bindV (queryPrim .pow8 ik) fun p1 =>
    findMV (min K S.N_dh) (asPrincipals (v st)) fun e =>
      bindV (queryPrim .pow8 (peIkAPk (.snd (v e)))) fun p2 =>
        .ret (bytesBeq 32 (v p1) (v p2))

/-- `isGameSpkC` with `pow8 pk` computed once before the scan. -/
@[expose] def isGameSpkHC (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (queryPrim .pow8 pk) fun p2 =>
    anyMV (min K S.N_dh) (asSpkBundles (v st)) fun e =>
      bindV (queryPrim .pow8 (sbSpkPk (.snd (v e)))) fun p1 => .ret (bytesBeq 32 (v p1) (v p2))

/-- `isGameOpkC` with `pow8 pk` computed once before the scan. -/
@[expose] def isGameOpkHC (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (queryPrim .pow8 pk) fun p2 =>
    anyMV (min K S.N_dh) (asOpkEntries (v st)) fun e =>
      bindV (queryPrim .pow8 (oeOpkPk (.snd (v e)))) fun p1 => .ret (bytesBeq 32 (v p1) (v p2))


/-- `koskBundleOkC` over the hoisted scans. -/
@[expose] def koskBundleOkHC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (pkbIkB (v bu))) fun f =>
  bindV (isAdvRegC K st (pkbIkB (v bu))) fun idA =>
  bindV (isGameSpkHC S K st (pkbSpkB (v bu))) fun spkG =>
  bindV (isAdvRegC K st (pkbSpkB (v bu))) fun spkA =>
  caseOptV (pkbOpkB? (v bu))
    (.ret (.and (.and (boolOr (isSomeE (v f)) (v idA)) (boolOr (v spkG) (v spkA)))
      (.bool true)))
    fun o =>
      bindV (isGameOpkHC S K st (.snd (v o))) fun opkG =>
      bindV (isAdvRegC K st (.snd (v o))) fun opkA =>
      .ret (.and (.and (boolOr (isSomeE (v f)) (v idA)) (boolOr (v spkG) (v spkA)))
        (boolOr (v opkG) (v opkA)))

/-- `resolveSigPkC` over `findHonestHC`. -/
@[expose] def resolveSigPkHC (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (B 32) :=
  letV ik fun ik =>
  bindV (findHonestHC S K st (v ik)) fun f =>
  .ret (eCaseOpt (v f) (v ik) fun e => peIkSignPk (.snd (v e)))

/-- `checkBundleProvenanceExactC` over `findHonestHC`, with `pow8` of the bundle's one-time key
computed once before the one-time-key scan. -/
@[expose] def checkBundleProvenanceExactHC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ (.prod .bool (.prod .bool .bool)) :=
  bindV (findHonestHC S K st (pkbIkB (v bu))) fun f =>
  caseOptV (v f) (.ret (.pair (.bool false) (.pair (.bool false) (.bool false)))) fun p =>
  letV (.fst (v p)) fun k =>
  letV (eAny K (asSpkBundles (v st)) fun b =>
    .and (natEq (.fst (.fst (v b))) (v k))
      (bytesBeq 32 (sbSpkPk (.snd (v b))) (pkbSpkB (v bu)))) fun spkH =>
  letV (eAny K (asSpkBundles (v st)) fun b =>
    .and (natEq (.fst (.fst (v b))) (v k))
      (bytesBeq 1568 (sbPqspkPk (.snd (v b))) (pkbPqspkB (v bu)))) fun pqspkH =>
  bindV (caseOptV (pkbOpkB? (v bu)) (.ret (.bool false)) fun o =>
    bindV (queryPrim .pow8 (.snd (v o))) fun p2 =>
    anyMV (min K S.N_dh) (asOpkEntries (v st)) fun e =>
      bindV (queryPrim .pow8 (oeOpkPk (.snd (v e)))) fun p1 =>
      .ret (.and (natEq (.fst (.fst (v e))) (v k)) (bytesBeq 32 (v p1) (v p2)))) fun opkH =>
  .ret (.pair (v spkH) (.pair (v opkH) (v pqspkH)))

/-- `checkBundleSpkHonIdealC` over `findHonestHC`, with `pow8` of the bundle's signed prekey
computed once before the scan. -/
@[expose] def checkBundleSpkHonIdealHC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (pkbIkB (v bu))) fun f =>
  caseOptV (v f) (.ret (.bool false)) fun p =>
  letV (.fst (v p)) fun k =>
  letV (.snd (v p)) fun pE =>
  bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun p2 =>
  anyMV (min K S.N_dh) (asSpkBundles (v st)) fun b =>
    bindV (queryPrim .pow8 (sbSpkPk (.snd (v b)))) fun p1 =>
    .ret (.and (natEq (.fst (.fst (v b))) (v k))
      (boolOr
        (.and (peCorrupted (v pE)) (bytesBeq 32 (v p1) (v p2)))
        (bytesBeq 32 (sbSpkPk (.snd (v b))) (pkbSpkB (v bu)))))

/-- `matchIdealAuthHandshakeC` over a shadow entry `(raw, p8 peer triple)`: the peer slots are
compared against the stored `pow8` images in `.snd`, all other fields are read from the raw `.fst`. -/
@[expose] def matchIdealHC {Γ₆ : List PT}
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy) (s : Var Γ₆ (.prod idealAuthSessionTy p8PeerTy))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (queryPrim .pow8 (hdrIkAPk (v hdr))) fun pIk1 =>
  bindV (queryPrim .pow8 (iasIkAPk (.fst (v s)))) fun pIk2 =>
  bindV (queryPrim .pow8 (v ikB)) fun pPeerIk1 =>
  bindV (queryPrim .pow8 (v spkB)) fun pSpk1 =>
  bindV (caseOptV (v opkB?)
    (caseOptV (.snd (.snd (.snd (v s)))) (.ret (.bool true)) fun _ => .ret (.bool false))
    fun pk1 => caseOptV (.snd (.snd (.snd (v s)))) (.ret (.bool false)) fun pk2 =>
      bindV (queryPrim .pow8 (v pk1)) fun q1 =>
      .ret (bytesBeq 32 (v q1) (v pk2))) fun opkOk =>
  bindV (queryPrim .pow8 (hdrEkAPk (v hdr))) fun pEk1 =>
  bindV (queryPrim .pow8 (iasEkAPk (.fst (v s)))) fun pEk2 =>
  .ret (.and
    (.and
      (.and
        (.and
          (.and
            (.and
              (bytesBeq 32 (v pIk1) (v pIk2))
              (bytesBeq 32 (v pPeerIk1) (.fst (.snd (v s)))))
            (bytesBeq 32 (v pSpk1) (.fst (.snd (.snd (v s))))))
          (v opkOk))
        (bytesBeq 32 (v pEk1) (v pEk2)))
      (bytesBeq 1568 (v pqspkB) (iasPeerPqspkPk (.fst (v s)))))
    (bytesBeq 1568 (hdrKemCt (v hdr)) (iasKemCt (.fst (v s)))))


/-- `prepareAuthHybridRecvC` with `matchIdealHC` (pow8-stored ideal sessions). -/
@[expose] def prepareAuthHybridRecvHC (opk : Bool) (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] : Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy) :=
  letV (ahsBase (v hst)) fun st =>
  .ite (asHasWonAuth (v st)) (.ret .none) <|
  letV (.snd (.snd (.snd (v x)))) fun msg =>
  letV (pkmHdr (v msg)) fun hdr =>
  letV (.pair (.fst (v x)) (.pair (.fst (.snd (v x))) (.fst (.snd (.snd (v x)))))) fun kjo =>
  .ite (.not (.and (.and (.and (.and (.and
      (u32Beq (hdrSpkId (v hdr)) (u32OfNat (.fst (.snd (v x)))))
      (u32Beq (hdrPqspkId (v hdr)) (u32OfNat (.fst (.snd (v x))))))
      (optU32Eq (hdrOpkId? (v hdr))
        (if opk then .some (u32OfNat (.fst (.snd (.snd (v x))))) else .none)))
      (natEq (bytesLen 32 (hdrIkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (hdrEkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (pkmEphAPk (v msg))) (.nat 32))))
    (.ret .none) <|
  .ite (eAny K (if opk then asUsedRecvOPK (v st) else asUsedRecvNoOPK (v st))
      fun e => nat3Eq (v e) (v kjo))
    (.ret .none) <|
  bindV (koskSenderOkC S K st (hdrIkAPk (v hdr))) fun koskOk =>
  .ite (.not (v koskOk)) (.ret .none) <|
  caseOptV (eFind K (asPrincipals (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret .none) fun kPair =>
  caseOptV (eFind K (asSpkBundles (v st)) fun e =>
      nat2Eq (.fst (v e)) (.pair (.fst (v x)) (.fst (.snd (v x)))))
    (.ret .none) fun bPair =>
  letV (.snd (v kPair)) fun kE =>
  letV (.snd (v bPair)) fun bE =>
  letV (kyberCheckE K (asUsedKyberTriples (v st)) (.pair (.fst (v x)) (.pair (hdrPqspkId (v hdr))
      (.pair (hdrSpkId (v hdr)) (hdrEkAPk (v hdr)))))) fun kc =>
  if opk then
    caseOptV (eFind K (asOpkEntries (v st)) fun e => nat3Eq (.fst (v e)) (v kjo))
      (.ret .none) fun oPair =>
    letV (.snd (v oPair)) fun oE =>
    .ite (oeConsumed (v oE)) (.ret .none) <|
    bindV (queryPrim .isCanonical (hdrEkAPk (v hdr))) fun can =>
    bindV (queryPrim .isCanonical (pkmEphAPk (v msg))) fun canE =>
    .ite (boolOr (boolOr (.not (.fst (v kc))) (.not (v can))) (.not (v canE)))
      (.ret .none) <|
    bindV (queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdrKemCt (v hdr)))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    letV (rkrMk (.fst (v x)) (.fst (.snd (v x))) (sbPqspkPk (v bE)) (sbPqspkSk (v bE))
        (hdrKemCt (v hdr)) (v ss)) fun rRec =>
    letV (ahsUpd (v hst) (recvR := .cons (v rRec) (ahsRecvKemRecs (v hst)))) fun hstDec =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrIkAPk (v hdr)))) fun dh1 =>
    bindV (queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdrEkAPk (v hdr)))) fun dh2 =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrEkAPk (v hdr)))) fun dh3 =>
    bindV (queryPrim .x25519 (.pair (oeOpkSk (v oE)) (hdrEkAPk (v hdr)))) fun dh4 =>
    letV (buildSecretsE (v dh1) (v dh2) (v dh3) (.some (v dh4)) (v ss)) fun secrets =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
    bindV (findHonestC S K st (hdrIkAPk (v hdr))) fun snd? =>
    letV (eCaseOpt (v snd?) (.bool false) fun sP => .not (peCorrupted (.snd (v sP))))
      fun isUncorr =>
    letV (peIkAPk (v kE)) fun ikBPk =>
    letV (sbSpkPk (v bE)) fun spkBPk =>
    letV (.some (oeOpkPk (v oE)) : Expr pqxdhOps _ (.opt (B 32))) fun opkBPk? =>
    letV (sbPqspkPk (v bE)) fun pqspkBPk =>
    bindV (findMV (min K S.N_dh) (v sh) fun s =>
        matchIdealHC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun m2 =>
    letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun matched? =>
    bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
        bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
        bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
        .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
    letV (.inl (.pair (v kjo) (.pair (v kE) (.pair (v bE) (.pair (v oE)
        (.pair (.snd (v kc)) (.pair (v msg) (v hstDec))))))) : Expr pqxdhOps _ recvFinishTagTy)
      fun fTag =>
    .ret (.some (.pair (v kE) (.pair (v bE) (.pair (v opkBPk?)
      (.pair (v secrets) (.pair (v dhR) (.pair (v isUncorr)
        (.pair (v matched?) (.pair (v sameEph) (.pair (v hstDec) (v fTag)))))))))))
  else
    bindV (queryPrim .isCanonical (hdrEkAPk (v hdr))) fun can =>
    bindV (queryPrim .isCanonical (pkmEphAPk (v msg))) fun canE =>
    .ite (boolOr (boolOr (.not (.fst (v kc))) (.not (v can))) (.not (v canE)))
      (.ret .none) <|
    bindV (queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdrKemCt (v hdr)))) fun ss? =>
    caseOptV (v ss?) (.ret .none) fun ss =>
    letV (rkrMk (.fst (v x)) (.fst (.snd (v x))) (sbPqspkPk (v bE)) (sbPqspkSk (v bE))
        (hdrKemCt (v hdr)) (v ss)) fun rRec =>
    letV (ahsUpd (v hst) (recvR := .cons (v rRec) (ahsRecvKemRecs (v hst)))) fun hstDec =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrIkAPk (v hdr)))) fun dh1 =>
    bindV (queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdrEkAPk (v hdr)))) fun dh2 =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrEkAPk (v hdr)))) fun dh3 =>
    letV (buildSecretsE (v dh1) (v dh2) (v dh3) .none (v ss)) fun secrets =>
    bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (pkmEphAPk (v msg)))) fun dhR =>
    bindV (findHonestC S K st (hdrIkAPk (v hdr))) fun snd? =>
    letV (eCaseOpt (v snd?) (.bool false) fun sP => .not (peCorrupted (.snd (v sP))))
      fun isUncorr =>
    letV (peIkAPk (v kE)) fun ikBPk =>
    letV (sbSpkPk (v bE)) fun spkBPk =>
    letV (.none : Expr pqxdhOps _ (.opt (B 32))) fun opkBPk? =>
    letV (sbPqspkPk (v bE)) fun pqspkBPk =>
    bindV (findMV (min K S.N_dh) (v sh) fun s =>
        matchIdealHC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun m2 =>
    letV (eCaseOpt (v m2) .none fun p => .some (.fst (v p))) fun matched? =>
    bindV (caseOptV (v matched?) (.ret (.bool false)) fun s =>
        bindV (queryPrim .pow8 (pkmEphAPk (v msg))) fun p1 =>
        bindV (queryPrim .pow8 (iasEphAPk (v s))) fun p2 =>
        .ret (bytesBeq 32 (v p1) (v p2))) fun sameEph =>
    letV (.inr (.pair (v kjo) (.pair (v kE) (.pair (v bE)
        (.pair (.snd (v kc)) (.pair (v msg) (v hstDec)))))) : Expr pqxdhOps _ recvFinishTagTy)
      fun fTag =>
    .ret (.some (.pair (v kE) (.pair (v bE) (.pair (v opkBPk?)
      (.pair (v secrets) (.pair (v dhR) (.pair (v isUncorr)
        (.pair (v matched?) (.pair (v sameEph) (.pair (v hstDec) (v fTag)))))))))))

/-- `finishAuthHybridSendC` over the hoisted provenance checks. The ideal session it records in
`ahsIdealSessions` is the raw entry of `finishAuthHybridSendC`; its `p8` copy (`pow8` of the peer
keys in the peer slots) is consed onto the shadow `sh`. -/
@[expose] def finishAuthHybridSendHC (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ (.prod RSH idealShadowTy) :=
  letV args fun a =>
  letV (ahsBase (v hst)) fun st =>
  letV (.fst (v a)) fun sid =>
  letV (.fst (.snd (v a))) fun uE =>
  letV (.fst (.snd (.snd (v a)))) fun pp =>
  letV (.fst (.snd (.snd (.snd (v a))))) fun isFresh =>
  letV (.fst (.snd (.snd (.snd (.snd (v a)))))) fun bu =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v a))))))) fun m01 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))) fun keys6 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))) fun drKey =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))))) fun rks4 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))) fun spqrSalt? =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (v a)))))))))))) fun pqMsg =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (v a))))))))))))) fun mks =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))))))))) fun ad =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))))))) fun aeadCt =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))))))))))) fun msgPlain =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))))))))) fun roC =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))))))))) fun rootC =>
  letV (.fst (v keys6)) fun ekASk =>
  letV (.fst (.snd (v keys6))) fun ekAPk =>
  letV (.fst (.snd (.snd (v keys6)))) fun ss =>
  letV (.fst (.snd (.snd (.snd (v keys6))))) fun kemCt =>
  letV (.fst (.snd (.snd (.snd (.snd (v keys6)))))) fun ephASk =>
  letV (.snd (.snd (.snd (.snd (.snd (v keys6)))))) fun ephAPk =>
  letV (.fst (v rks4)) fun rk1 =>
  letV (.fst (.snd (v rks4))) fun ck1_0 =>
  letV (.fst (.snd (.snd (v rks4)))) fun mkSeed =>
  letV (.snd (.snd (.snd (v rks4)))) fun ck1_1 =>
  letV (hdMk (peIkAPk (v uE)) (v ekAPk) (pkbSpkId (v bu)) (optFst (pkbOpkB? (v bu)))
      (pkbPqspkId (v bu)) (v kemCt)) fun hdr =>
  letV (pmMk (v hdr) (v ephAPk) (v pqMsg) (v aeadCt)) fun wireMsg =>
  bindV (checkBundleProvenanceExactHC S K st bu) fun prov =>
  bindV (checkBundleSpkHonIdealHC S K st bu) fun spkHonIdeal =>
  letV (.fst (v prov)) fun spkHon =>
  letV (.fst (.snd (v prov))) fun opkHon =>
  letV (.snd (.snd (v prov))) fun pqspkHon =>
  letV (seMk (v sid) (pkbIkB (v bu)) (pkbSpkB (v bu)) (optSnd (pkbOpkB? (v bu)))
      (pkbPqspkB (v bu)) (v spkHon) (v opkHon) (v pqspkHon) (v ekASk) (v ephASk)
      (v isFresh) (.and (v isFresh) (.not (bytesBeq authMaxMsgLen (.fst (v m01)) (.snd (v m01))))))
    fun sessE =>
  letV (eCaseOpt (v pp) (.pair (asSentOPKEvents (v st)) (asSentNoOPKEvents (v st))) fun pP =>
      eCaseOpt (pkbOpkB? (v bu))
        (.pair (asSentOPKEvents (v st))
          (.cons (snoMk (peIkAPk (v uE)) (peIkAPk (.snd (v pP))) (pkbSpkB (v bu))
            (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v msgPlain) (.bool false))
            (asSentNoOPKEvents (v st))))
        fun oP =>
          .pair
            (.cons (soMk (peIkAPk (v uE)) (peIkAPk (.snd (v pP))) (pkbSpkB (v bu))
              (.snd (v oP)) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v msgPlain) (.bool false))
              (asSentOPKEvents (v st)))
            (asSentNoOPKEvents (v st))) fun sentEvs =>
  letV (ikrMk (v sid) (pkbPqspkB (v bu)) (v kemCt) (v ss)) fun initRec =>
  letV (boolOr (v isFresh) (.and (.and (isSomeE (v pp)) (v spkHonIdeal)) (v pqspkHon)))
    fun isIdealSend =>
  bindV (queryPrim .pow8 (pkbIkB (v bu))) fun ikP8 =>
  bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun spkP8 =>
  bindV (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun o =>
    bindV (queryPrim .pow8 (.snd (v o))) fun q => .ret (.some (v q))) fun opkP8? =>
  letV (.ite (v isIdealSend)
      (.cons (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
        (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
        (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (v msgPlain) (v drKey)
        (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) (v mks)) (ahsIdealSessions (v hst)))
      (ahsIdealSessions (v hst))) fun idealS' =>
  letV (.ite (v isIdealSend)
      (.cons (.pair (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
          (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
          (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (v msgPlain) (v drKey)
          (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) (v mks))
        (.pair (v ikP8) (.pair (v spkP8) (v opkP8?)))) (v sh))
      (v sh)) fun sh' =>
  letV (ahsUpd (v hst)
      (base := stUpd (v st)
        (sess := .cons (v sessE) (asSessions (v st)))
        (usedS := .cons (v sid) (asUsedSendSessions (v st)))
        (sOE := .fst (v sentEvs)) (sNE := .snd (v sentEvs))
        (ro := v roC) (root := v rootC))
      (initR := .cons (v initRec) (ahsInitKemRecs (v hst)))
      (idealS := v idealS')) fun hst' =>
  letV (.ite (isSomeE (v pp)) (aSendFresh (v wireMsg))
      (aSendUnfresh (v drKey) (v rk1) (v ck1_1) (v wireMsg))) fun resp =>
  .ret (.pair (.pair (v resp) (v hst')) (v sh'))

/-- `finishAuthSendMkC` over `finishAuthHybridSendHC`; also returns the updated shadow. -/
@[expose] def finishAuthSendMkHC (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
    (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))) (isFresh : Expr pqxdhOps Δ .bool)
    (bu : Expr pqxdhOps Δ preKeyBundleTy) (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen)) (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
    (mks : Expr pqxdhOps Δ msgKeysTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSF idealShadowTy) :=
  letV (.pair sid (.pair uE (.pair pp (.pair isFresh (.pair bu (.pair m01
    (.pair keys6 (.pair drKey (.pair rk1 (.pair mkSeed (.pair ck1_1
      (.pair spqrSalt? (.pair pqMsg (.pair msgPlain mks)))))))))))))) fun a =>
  letV (ahsfHybrid (v fhst)) fun hst =>
  letV (ahsBase (v hst)) fun st =>
  letV (.fst (v a)) fun sid =>
  letV (.fst (.snd (v a))) fun uE =>
  letV (.fst (.snd (.snd (v a)))) fun pp =>
  letV (.fst (.snd (.snd (.snd (v a))))) fun isFresh =>
  letV (.fst (.snd (.snd (.snd (.snd (v a)))))) fun bu =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v a))))))) fun m01 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))) fun keys6 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))) fun drKey =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))))) fun rk1 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))) fun mkSeed =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (v a)))))))))))) fun ck1_1 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (v a))))))))))))) fun spqrSalt? =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (v a)))))))))))))) fun pqMsg =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))))))) fun msgPlain =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))))))))))) fun mks =>
  letV (.snd (.snd (.snd (.snd (.snd (v keys6)))))) fun ephAPk =>
  letV (firstMsgADE (peIkAPk (v uE)) (pkbIkB (v bu)) (v ephAPk) (v pqMsg)) fun ad =>
  bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
    (.pair (v mks) (.pair (v ad) (v msgPlain)))) fun aeadCt =>
  bindV (finishAuthHybridSendHC S K hst sh
    (.pair (v sid) (.pair (v uE) (.pair (v pp) (.pair (v isFresh) (.pair (v bu)
      (.pair (v m01) (.pair (v keys6)
        (.pair (v drKey) (.pair (.pair (v rk1) (.pair (litB 32 []) (.pair (v mkSeed) (v ck1_1))))
          (.pair (v spqrSalt?) (.pair (v pqMsg) (.pair (v mks)
            (.pair (v ad) (.pair (v aeadCt) (.pair (v msgPlain)
              (.pair (asRoCache (v st)) (asRootRoCache (v st))))))))))))))))))) fun out =>
  .ret (.pair (.pair (.fst (.fst (v out))) (ahsfUpd (v fhst) (hst := .snd (.fst (v out)))))
    (.snd (v out)))

/-- `prfMkStepPostC` over `finishAuthSendMkHC`; also returns the updated shadow. -/
@[expose] def prfMkStepPostHC (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod (.prod authRespTy prfMkCoreTy) idealShadowTy) :=
  caseSumV (v cont)
    (fun sCont =>
      letV (.fst (v sCont)) fun secb =>
      letV (.fst (.snd (v sCont))) fun idx =>
      letV (.fst (.snd (.snd (v sCont)))) fun fhst =>
      letV (.fst (.snd (.snd (.snd (v sCont))))) fun sid =>
      letV (.fst (.snd (.snd (.snd (.snd (v sCont)))))) fun uE =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (v sCont))))))) fun pp =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v sCont)))))))) fun isFresh =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v sCont))))))))) fun bu =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v sCont)))))))))) fun m01 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (v sCont))))))))))) fun keys6 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (v sCont)))))))))))) fun drKey =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (.snd (v sCont))))))))))))) fun rk1 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (.snd (.snd (v sCont)))))))))))))) fun ck1_1 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v sCont))))))))))))))) fun spqrSalt? =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v sCont)))))))))))))))) fun pqMsg =>
      letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v sCont)))))))))))))))) fun msgPlain =>
      bindV (finishAuthSendMkHC S K fhst sh (v sid) (v uE) (v pp) (v isFresh) (v bu) (v m01)
        (v keys6) (v drKey) (v rk1) (litB 32 []) (v ck1_1) (v spqrSalt?) (v pqMsg)
        (v msgPlain) (v mk)) fun res =>
      .ret (.pair (.pair (.fst (.fst (v res)))
        (mkcMk (v secb) (v idx) (.bool true) (.snd (.fst (v res))))) (.snd (v res))))
    (fun rCont =>
      letV (.fst (v rCont)) fun secb =>
      letV (.fst (.snd (v rCont))) fun idx =>
      letV (.fst (.snd (.snd (v rCont)))) fun sentChal =>
      letV (.fst (.snd (.snd (.snd (v rCont))))) fun msg =>
      letV (.fst (.snd (.snd (.snd (.snd (v rCont)))))) fun prep =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (v rCont))))))) fun drKey =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v rCont)))))))) fun rk1 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v rCont))))))))) fun ck1_1 =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v rCont)))))))))) fun rc' =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (v rCont))))))))))) fun cache =>
      letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (v rCont)))))))))))) fun ss' =>
      letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd
        (.snd (.snd (.snd (.snd (v rCont)))))))))))) fun ci? =>
      letV (eCaseOpt (v ci?) (v cache) fun ci =>
        .cons (.pair (.fst (v ci)) (.pair (.snd (v ci)) (v mk))) (v cache)) fun cache' =>
      bindV (finishAuthRecvMkC S K msg prep (v drKey) (v rk1) (v ck1_1) (v rc')
        (v cache') (v mk)) fun res =>
      .ret (.pair (.pair (.fst (v res))
        (mkcMk (v secb) (v idx) (v sentChal) (ahsfUpdSlots (.snd (v res)) (slots := v ss'))))
        (v sh)))

end HoistHelpers

end SignalPqxdh.Security.ReductionDsl.AuthPrf


namespace SignalPqxdh.Security.ReductionDsl.AuthAead

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh
open SignalPqxdh.LegacyCosted
open SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.ReductionDsl SignalPqxdh.Security.ReductionDsl.AuthPrf
open OracleSpec OracleComp

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}


/-- `finishCpaC`; the raw ideal session goes to `ahsIdealSessions` and its `p8` copy to the
shadow `sh`. -/
@[expose] def finishCpaHC (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSF idealShadowTy) :=
  letV (.pair fresh (.pair isIdeal (.pair p aeadCt))) fun a =>
  letV (.fst (v a)) fun fresh =>
  letV (.fst (.snd (v a))) fun isIdeal =>
  letV (.fst (.snd (.snd (v a)))) fun p =>
  letV (.snd (.snd (.snd (v a)))) fun aeadCt =>
  letV (ahsfHybrid (v fhst)) fun hst =>
  letV (ahsBase (v hst)) fun st =>
  letV (.fst (v p)) fun sid =>
  letV (.fst (.snd (v p))) fun uE =>
  letV (.fst (.snd (.snd (v p)))) fun pp =>
  letV (.fst (.snd (.snd (.snd (v p))))) fun bu =>
  letV (.fst (.snd (.snd (.snd (.snd (v p)))))) fun m01 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v p))))))) fun keys6 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (v p)))))))) fun drKey =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v p))))))))) fun rks4 =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v p)))))))))) fun spqrSalt? =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v p))))))))))) fun pqMsg =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v p)))))))))))) fun ad =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (v p))))))))))))) fun prov =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (v p)))))))))))))) fun roC =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (.snd
    (.snd (.snd (.snd (.snd (.snd (.snd (v p)))))))))))))) fun rootC =>
  letV (.fst (v keys6)) fun ekASk =>
  letV (.fst (.snd (v keys6))) fun ekAPk =>
  letV (.fst (.snd (.snd (v keys6)))) fun ss =>
  letV (.fst (.snd (.snd (.snd (v keys6))))) fun kemCt =>
  letV (.fst (.snd (.snd (.snd (.snd (v keys6)))))) fun ephASk =>
  letV (.snd (.snd (.snd (.snd (.snd (v keys6)))))) fun ephAPk =>
  letV (.fst (v rks4)) fun rk1 =>
  letV (.fst (.snd (v rks4))) fun ck1_0 =>
  letV (.fst (.snd (.snd (v rks4)))) fun mkSeed =>
  letV (.snd (.snd (.snd (v rks4)))) fun ck1_1 =>
  letV (hdMk (peIkAPk (v uE)) (v ekAPk) (pkbSpkId (v bu)) (optFst (pkbOpkB? (v bu)))
      (pkbPqspkId (v bu)) (v kemCt)) fun hdr =>
  letV (pmMk (v hdr) (v ephAPk) (v pqMsg) (v aeadCt)) fun wireMsg =>
  letV (seMk (v sid) (pkbIkB (v bu)) (pkbSpkB (v bu)) (optSnd (pkbOpkB? (v bu)))
      (pkbPqspkB (v bu)) (.fst (v prov)) (.fst (.snd (v prov))) (.snd (.snd (v prov)))
      (v ekASk) (v ephASk) (v fresh)
      (.and (v fresh) (.not (bytesBeq authMaxMsgLen (.fst (v m01)) (.snd (v m01)))))) fun sessE =>
  letV (ikrMk (v sid) (pkbPqspkB (v bu)) (v kemCt) (v ss)) fun initRec =>
  bindV (queryPrim .pow8 (pkbIkB (v bu))) fun ikP8 =>
  bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun spkP8 =>
  bindV (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun o =>
    bindV (queryPrim .pow8 (.snd (v o))) fun q => .ret (.some (v q))) fun opkP8? =>
  letV (.ite (v isIdeal)
      (.cons (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
        (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
        (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (litB authMaxMsgLen []) (v drKey)
        (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) defaultMsgKeysE) (ahsIdealSessions (v hst)))
      (ahsIdealSessions (v hst))) fun idealS' =>
  letV (.ite (v isIdeal)
      (.cons (.pair (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
          (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
          (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (litB authMaxMsgLen []) (v drKey)
          (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) defaultMsgKeysE)
        (.pair (v ikP8) (.pair (v spkP8) (v opkP8?)))) (v sh))
      (v sh)) fun sh' =>
  letV (ahsUpd (v hst)
      (base := stUpd (v st)
        (sess := .cons (v sessE) (asSessions (v st)))
        (usedS := .cons (v sid) (asUsedSendSessions (v st)))
        (ro := v roC) (root := v rootC))
      (initR := .cons (v initRec) (ahsInitKemRecs (v hst)))
      (idealS := v idealS')) fun hst' =>
  letV (.ite (isSomeE (v pp)) (aSendFresh (v wireMsg))
      (aSendUnfresh (v drKey) (v rk1) (v ck1_1) (v wireMsg))) fun resp =>
  .ret (.pair (.pair (v resp) (ahsfUpd (v fhst) (hst := v hst'))) (v sh'))

/-- `spkHonIdealFromPeerC` with `pow8` of the bundle's signed prekey computed once before the
scan. -/
@[expose] def spkHonIdealFromPeerHC (st : Var Γ₁ authStateTy)
    (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy)))
    (bu : Var Γ₃ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  caseOptV (v pp) (.ret (.bool false)) fun p =>
  letV (.fst (v p)) fun k =>
  letV (.snd (v p)) fun pE =>
  bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun p2 =>
  anyMV (min K S.N_dh) (asSpkBundles (v st)) fun b =>
    bindV (queryPrim .pow8 (sbSpkPk (.snd (v b)))) fun p1 =>
    .ret (.and (natEq (.fst (.fst (v b))) (v k))
      (boolOr
        (.and (peCorrupted (v pE)) (bytesBeq 32 (v p1) (v p2)))
        (bytesBeq 32 (sbSpkPk (.snd (v b))) (pkbSpkB (v bu)))))


/-- `cpaResumeC` over `finishCpaHC`, on the state paired with the shadow. -/
@[expose] def cpaResumeHC :
    Comp pqxdhOps pqPrimIface [.prod cpaStTy idealShadowTy, cpaPayloadTy, .opt (B authMaxWireLen)]
      (.prod authRespTy (.prod cpaStTy idealShadowTy)) :=
  letV (.fst (.var .zero) :
      Expr pqxdhOps [.prod cpaStTy idealShadowTy, cpaPayloadTy, .opt (B authMaxWireLen)] cpaStTy) fun cs =>
  letV (.snd (.var (.succ .zero)) :
      Expr pqxdhOps [cpaStTy, .prod cpaStTy idealShadowTy, cpaPayloadTy, .opt (B authMaxWireLen)]
        idealShadowTy) fun sh =>
  letV (.fst (v cs)) fun idx =>
  letV (.snd (.snd (v cs))) fun fhst =>
  bindV (finishCpaHC fhst sh (.bool true) (.bool true)
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))) :
        Expr pqxdhOps [authHybridStateFixedTy, .nat, idealShadowTy, cpaStTy,
          .prod cpaStTy idealShadowTy, cpaPayloadTy, .opt (B authMaxWireLen)] cpaPayloadTy)
      (getDBytes (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    fun r => .ret (.pair (.fst (.fst (v r)))
      (.pair (.pair (v idx) (.pair (.add (v idx) (.nat 1)) (.snd (.fst (v r))))) (.snd (v r))))

end HoistHelpers

end SignalPqxdh.Security.ReductionDsl.AuthAead


namespace SignalPqxdh.Security.ReductionDsl.AuthPrfHmac

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open SignalPqxdh.Security.ReductionDsl SignalPqxdh.Security.ReductionDsl.AuthPrf SignalPqxdh.Security.ReductionDsl.AuthAead
open OracleSpec OracleComp

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}


/-- `finishIntC`; the raw ideal session goes to `ahsIdealSessions` and its `p8` copy to the
shadow `sh`. -/
@[expose] def finishIntHC (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ intFinArgsTy) [Ext Γ₁ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.prod RSF idealShadowTy) :=
  letV a fun a =>
  letV (.fst (v a)) fun fhst =>
  letV (.fst (.snd (v a))) fun sid =>
  letV (.fst (.snd (.snd (v a)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v a))))) fun m01 =>
  letV (.fst (.snd (.snd (.snd (.snd (v a)))))) fun p =>
  letV (.fst (.snd (.snd (.snd (.snd (.snd (v a))))))) fun mks =>
  letV (.snd (.snd (.snd (.snd (.snd (.snd (v a))))))) fun aeadCt =>
  letV (ahsfHybrid (v fhst)) fun hst =>
  letV (ahsBase (v hst)) fun st =>
  letV (ipUEntry (v p)) fun uE =>
  letV (ipPeer (v p)) fun pp =>
  letV (ipFresh (v p)) fun fresh =>
  letV (ipIdeal (v p)) fun isIdeal =>
  letV (ipMsgPlain (v p)) fun msgPlain =>
  letV (ipKeys6 (v p)) fun keys6 =>
  letV (ipDrKey (v p)) fun drKey =>
  letV (ipRks4 (v p)) fun rks4 =>
  letV (ipSalt (v p)) fun spqrSalt? =>
  letV (ipPqMsg (v p)) fun pqMsg =>
  letV (ipAd (v p)) fun ad =>
  letV (ipProv (v p)) fun prov =>
  letV (ipRoC (v p)) fun roC =>
  letV (ipRootC (v p)) fun rootC =>
  letV (.fst (v keys6)) fun ekASk =>
  letV (.fst (.snd (v keys6))) fun ekAPk =>
  letV (.fst (.snd (.snd (v keys6)))) fun ss =>
  letV (.fst (.snd (.snd (.snd (v keys6))))) fun kemCt =>
  letV (.fst (.snd (.snd (.snd (.snd (v keys6)))))) fun ephASk =>
  letV (.snd (.snd (.snd (.snd (.snd (v keys6)))))) fun ephAPk =>
  letV (.fst (v rks4)) fun rk1 =>
  letV (.fst (.snd (v rks4))) fun ck1_0 =>
  letV (.fst (.snd (.snd (v rks4)))) fun mkSeed =>
  letV (.snd (.snd (.snd (v rks4)))) fun ck1_1 =>
  letV (hdMk (peIkAPk (v uE)) (v ekAPk) (pkbSpkId (v bu)) (optFst (pkbOpkB? (v bu)))
      (pkbPqspkId (v bu)) (v kemCt)) fun hdr =>
  letV (pmMk (v hdr) (v ephAPk) (v pqMsg) (v aeadCt)) fun wireMsg =>
  letV (seMk (v sid) (pkbIkB (v bu)) (pkbSpkB (v bu)) (optSnd (pkbOpkB? (v bu)))
      (pkbPqspkB (v bu)) (.fst (v prov)) (.fst (.snd (v prov))) (.snd (.snd (v prov)))
      (v ekASk) (v ephASk) (v fresh)
      (.and (v fresh) (.not (bytesBeq authMaxMsgLen (.fst (v m01)) (.snd (v m01)))))) fun sessE =>
  letV (ikrMk (v sid) (pkbPqspkB (v bu)) (v kemCt) (v ss)) fun initRec =>
  bindV (queryPrim .pow8 (pkbIkB (v bu))) fun ikP8 =>
  bindV (queryPrim .pow8 (pkbSpkB (v bu))) fun spkP8 =>
  bindV (caseOptV (pkbOpkB? (v bu)) (.ret .none) fun o =>
    bindV (queryPrim .pow8 (.snd (v o))) fun q => .ret (.some (v q))) fun opkP8? =>
  letV (.ite (v isIdeal)
      (.cons (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
        (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
        (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (v msgPlain) (v drKey)
        (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) (v mks)) (ahsIdealSessions (v hst)))
      (ahsIdealSessions (v hst))) fun idealS' =>
  letV (.ite (v isIdeal)
      (.cons (.pair (iasMk (v sid) (peIkAPk (v uE)) (pkbIkB (v bu)) (pkbSpkB (v bu))
          (optSnd (pkbOpkB? (v bu))) (v ekAPk) (pkbPqspkB (v bu)) (v kemCt) (v ephAPk)
          (v spqrSalt?) (v pqMsg) (v ad) (v aeadCt) (v msgPlain) (v drKey)
          (v rk1) (v ck1_0) (v mkSeed) (v ck1_1) (v mks))
        (.pair (v ikP8) (.pair (v spkP8) (v opkP8?)))) (v sh))
      (v sh)) fun sh' =>
  letV (ahsUpd (v hst)
      (base := stUpd (v st)
        (sess := .cons (v sessE) (asSessions (v st)))
        (usedS := .cons (v sid) (asUsedSendSessions (v st)))
        (ro := v roC) (root := v rootC))
      (initR := .cons (v initRec) (ahsInitKemRecs (v hst)))
      (idealS := v idealS')) fun hst' =>
  letV (.ite (isSomeE (v pp)) (aSendFresh (v wireMsg))
      (aSendUnfresh (v drKey) (v rk1) (v ck1_1) (v wireMsg))) fun resp =>
  .ret (.pair (.pair (v resp) (ahsfUpd (v fhst) (hst := v hst'))) (v sh'))

/-- `hmPreTy` with the shadow returned next to a finished result. -/
abbrev hmPreHTy : PT := .sum (.prod hmResTy idealShadowTy) (.prod hmSendContTy (.opt (B 32)))

/-- `hmSendTailC` over `finishIntHC`; a finished result carries the updated shadow. -/
@[expose] def hmSendTailHC (opk : Bool) (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy) (p : Var Γ₅ intPrepTy) (sh : Var Γ₆ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    Comp pqxdhOps pqPrimIface Δ hmPreHTy :=
  letV (sendSidE opk (v x)) fun sid =>
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  letV (.snd (.snd (.snd (v x)))) fun m01 =>
  letV (ipAd (v p)) fun ad =>
  letV (ipMsgPlain (v p)) fun msgPlain =>
  .ite (ipIdeal (v p))
    (bindV (hmEncPreIdC K (.pair (v jt) (.pair (initKeyIdE S (v sid)) (.pair (v ad)
        (.pair (v msgPlain) (v mst)))))) fun e =>
     caseSumV (v e)
       (fun l =>
         bindV (finishIntHC sh (.pair (v fhst) (.pair (v sid) (.pair (v bu) (.pair (v m01)
             (.pair (v p) (.pair defaultMsgKeysE (getDBytes (.fst (v l)))))))))) fun r =>
         .ret (.inl (.pair (.pair (.fst (v r)) (.snd (v l))) (.snd (v r)))))
       (fun c => .ret (.inr (.pair (.pair (v sid) (.pair (v bu) (.pair (v m01) (.pair (v p)
         (.pair (v fhst) (.fst (v c))))))) (.snd (v c))))))
    (bindV (queryPrim (.deriveMsgKeys 32)
         (.pair (.fst (.snd (.snd (ipRks4 (v p))))) (ipSalt (v p))))
       fun mk =>
     bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) (.pair (v mk) (.pair (v ad) (v msgPlain)))) fun ct =>
     bindV (finishIntHC sh (.pair (v fhst) (.pair (v sid) (.pair (v bu) (.pair (v m01)
         (.pair (v p) (.pair (v mk) (v ct)))))))) fun r =>
     .ret (.inl (.pair (.pair (.fst (v r)) (v mst)) (.snd (v r)))))

/-- `hmPostC` over `finishIntHC`; also returns the updated shadow. -/
@[expose] def hmPostHC (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32)))
    [Ext Γ₁ Δ] : Comp pqxdhOps pqPrimIface Δ (.prod hmResTy idealShadowTy) :=
  letV a fun a =>
  letV (.fst (v a)) fun c =>
  letV (.snd (v a)) fun t =>
  letV (.fst (v c)) fun sid =>
  letV (.fst (.snd (v c))) fun bu =>
  letV (.fst (.snd (.snd (v c)))) fun m01 =>
  letV (.fst (.snd (.snd (.snd (v c))))) fun p =>
  letV (.fst (.snd (.snd (.snd (.snd (v c)))))) fun fhst =>
  letV (.snd (.snd (.snd (.snd (.snd (v c)))))) fun enc =>
  bindV (encPostC K (.pair (v enc) (v t))) fun ep =>
  bindV (finishIntHC sh (.pair (v fhst) (.pair (v sid) (.pair (v bu) (.pair (v m01)
      (.pair (v p) (.pair defaultMsgKeysE (getDBytes (.fst (v ep)))))))))) fun r =>
  .ret (.pair (.pair (.fst (v r)) (.snd (v ep))) (.snd (v r)))

end HoistHelpers

end SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
