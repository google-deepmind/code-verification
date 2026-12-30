/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HndlInSec
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Active Creation-Order Native `pqAtomicOps` HNDL Reductions (`ActiveProgs`)

Untrusted, proof-side only (`std3` axioms only). Defines the two activity-bounded, native
`pqAtomicOps` straight-line reductions for standard-model post-quantum HNDL PQXDH key
indistinguishability, parameterized by `(roMode allowRevealDh hybridCheck : Bool)` so one shared
codebase closes all three headline games simultaneously:

* **`KeyInd1KeyHndl`:** `(roMode = false, allowRevealDh = true, hybridCheck = false)`
* **`KeyInd1KeyHybrid` HNDL half:** `(roMode = true, allowRevealDh = false, hybridCheck = true)`
* **`CompCli` HNDL handshake:** `(roMode = true, allowRevealDh = true, hybridCheck = false)`

Key structural properties enforced by construction:
1. **Native `pqMFOpB` + `tightWidths`:** every pure op satisfies `pqMFOpB o = true` and every
   primitive query tag lies directly in `CanonKemCcaTag tightWidths` / `CanonHkdfPrfTag tightWidths`
   (`sigSign 1569`, `sigVerify 1569`, `hkdfDerive96 192`) with zero canonicalizer wrapper needed.
2. **Pre-cached `pow8` & O(1) inner loops:** every stored key caches its `P.pow8` value on
   insertion, every wire `P.pow8` runs once outside all loops, `finish` issues **0** primitive
   queries, and every `pbytesEq` inside a loop places the honest fixed-size key in the 2nd slot
   (so `pqSz` is O(1) independent of adversary wire length `n`).
3. **Unconditional active caps & counter guards:** every kind-0 query checks `onCnt < activeMOn S b`,
   enforcing `principals.length + spkBundles.length + opkEntries.length + sessions.length ≤ min M_on S.N_dh`
   (so `.dhSecretsResp` unconditionally fits `hndlKeyIndAnsBound S b n`) and guarding challenger
   oracles via `remChal` (so `q_dec ≤ hndlKemDecQueryBudget S b` and `q_prf ≤ hndlHkdfPrfQueryBudget S b`
   hold unconditionally on every run).
4. **Creation-order eager KEM slots + single-pass `firstSlotBelow` (`foldrB`):** `genSPK` creates
   `activeMSend S b` slots in reverse order (`revSlots`), and `Expr.foldrB` finds the minimal
   matching `sIdx` in one pass with zero list reversal and zero `hasCtCollision` requirement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs

open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Expr PB PU32 BV256
  FinT Ty UniformSamplerTag Var bundleT drKeyT hdrT keyIndCodec keyIndQT keyIndRT pqAtomicOps
  pqAtomicSig pqKeyIndCodec sidT bits)
open _root_.SignalPqxdh (Bytes F_X25519 QueryBudget Setup TAG_EC_DJB TAG_KYBER_1024
  keyIndSpec kyberCtLen kyberPkLen)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hkdfPrfSpec kemCcaSpec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (CanonHkdfPrfTag CanonKemCcaTag)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats compKS compKSB compKSB_dispatchKeyIndQ
  compKSB_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag tightWidths)

/-! ## §1. Active Query-Budget Capacities & State Types -/

/-- Effective online query cap `min b.q_on b.q_total`. -/
@[expose] def activeMOn (_S : Setup) (b : QueryBudget) : ℕ := min b.q_on b.q_total

/-- Active principal count cap `min (activeMOn S b) S.N_id`. -/
@[expose] def activeMId (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_id

/-- Active PQSPK bundle count cap `min (activeMOn S b) S.N_spk_tot`. -/
@[expose] def activeMSpk (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_spk_tot

/-- Active OPK entry count cap `min (activeMOn S b) S.N_opk_tot`. -/
@[expose] def activeMOpk (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_opk_tot

/-- Active initiator session count cap `min (activeMOn S b) S.N_send_tot`. -/
@[expose] def activeMSend (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_send_tot

/-- Active responder session count cap `min (activeMOn S b) S.N_recv_tot` (`= hndlKemDecQueryBudget`). -/
@[expose] def activeMRecv (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_recv_tot

/-- Active total session count cap `min (activeMOn S b) S.N_sess_tot`. -/
@[expose] def activeMSess (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_sess_tot

/-- Active DH key count cap `min (activeMOn S b) S.N_dh`. -/
@[expose] def activeMDh (S : Setup) (b : QueryBudget) : ℕ := min (activeMOn S b) S.N_dh

/-- Principal entry: `(secIKA0, (ikAPk, (ikAPkP8, corrupted)))` (single-scalar 1-key mode). -/
@[expose, reducible] def prinEntryT : Ty pqAtomicSig :=
  .prod (PB 32) (.prod (PB 32) (.prod (PB 32) .bool))

/-- Pre-sampled KEM encapsulation slot: `(sIdx, (ct, (ss0, randSs)))`. -/
@[expose, reducible] def kemSlotT : Ty pqAtomicSig :=
  .prod .nat (.prod (PB 1568) (.prod (PB 32) (PB 32)))

/-- PQSPK bundle entry: `((bIdx, (spkSk, (spkPk, spkPkP8))), (pqspkSk, (pqspkPk, (revealed, revSlots))))`. -/
@[expose, reducible] def spkEntryT : Ty pqAtomicSig :=
  .prod
    (.prod .nat (.prod (PB 32) (.prod (PB 32) (PB 32))))
    (.prod (PB 3168) (.prod (PB 1568) (.prod .bool (.list kemSlotT))))

/-- OPK entry: `(opkSk, (opkPk, (opkPkP8, consumed)))`. -/
@[expose, reducible] def opkEntryT : Ty pqAtomicSig :=
  .prod (PB 32) (.prod (PB 32) (.prod (PB 32) .bool))

/-- Initiator session flags: `(sid, (fresh, (spkHon, (opkHon, (pqspkHon, (tested, revealed))))))`. -/
@[expose, reducible] def initFlagsT (S : Setup) : Ty pqAtomicSig :=
  .prod (sidT S) (.prod .bool (.prod .bool (.prod .bool (.prod .bool (.prod .bool .bool)))))

/-- Cached partner keys (all `pow8` pre-computed):
`(ikAPkP8, (peerIkPkP8, (peerSpkPkP8, (peerOpkPkP8?, (ekAPk, (peerPqspkPk, kemCt))))))`. -/
@[expose, reducible] def partnerKeysT : Ty pqAtomicSig :=
  .prod (PB 32) (.prod (PB 32) (.prod (PB 32) (.prod (.opt (PB 32))
    (.prod (PB 32) (.prod (PB 1568) (PB 1568))))))

/-- Initiator session entry: `(flags, (partnerKeys, (ekASk, (drKeyReal, drKeyRand))))`. -/
@[expose, reducible] def initSessT (S : Setup) : Ty pqAtomicSig :=
  .prod (initFlagsT S) (.prod partnerKeysT (.prod (PB 32) (.prod drKeyT drKeyT)))

/-- Responder session flags: `(sid, (senderHonest, (tested, revealed)))`. -/
@[expose, reducible] def respFlagsT (S : Setup) : Ty pqAtomicSig :=
  .prod (sidT S) (.prod .bool (.prod .bool .bool))

/-- Responder session entry: `(flags, (partnerKeys, (drKeyReal, drKeyRand)))`. -/
@[expose, reducible] def respSessT (S : Setup) : Ty pqAtomicSig :=
  .prod (respFlagsT S) (.prod partnerKeysT (.prod drKeyT drKeyT))

/-- Replay triple `(k, (pqspkId, (spkId, ekAPk)))`. -/
@[expose, reducible] def seenTripleT : Ty pqAtomicSig :=
  .prod .nat (.prod PU32 (.prod PU32 (PB 32)))

/-- HKDF-PRF lazy random-function cache entry: `((bIdx, sIdx), ((dh1, (dh2, (dh3, dh4?))), dk))`. -/
@[expose, reducible] def prfCacheEntryT : Ty pqAtomicSig :=
  .prod (.prod .nat .nat)
    (.prod (.prod (PB 32) (.prod (PB 32) (.prod (PB 32) (.opt (PB 32))))) drKeyT)

/-- KEM IND-CCA2 input triple `(pkStar, (ctStar, ssStar))`. -/
@[expose, reducible] def kemChalInT : Ty pqAtomicSig :=
  .prod (PB 1568) (.prod (PB 1568) (PB 32))

/-- Key registries group: `(principals, (spkBundles, (opkEntries, advKeysP8)))`. -/
@[expose, reducible] def keysGroupT : Ty pqAtomicSig :=
  .prod (.list (.prod .nat prinEntryT))
    (.prod (.list (.prod (.prod .nat .nat) spkEntryT))
      (.prod (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))
        (.list (PB 32))))

/-- Sessions group: `(sessions, respSessions)`. -/
@[expose, reducible] def sessGroupT (S : Setup) : Ty pqAtomicSig :=
  .prod (.list (initSessT S)) (.list (respSessT S))

/-- Replay group: `(usedRecvOPK, (usedRecvNoOPK, seenKyberBaseKeys))`. -/
@[expose, reducible] def replayGroupT : Ty pqAtomicSig :=
  .prod (.list (.prod .nat (.prod .nat .nat)))
    (.prod (.list (.prod .nat (.prod .nat .nat))) (.list seenTripleT))

/-- Counters tuple: `(onCnt, (spkCnt, (sendCnt, (recvCnt, remChal))))`. -/
@[expose, reducible] def ctrsT : Ty pqAtomicSig :=
  .prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))

/-- Hybrid control group: `(secb, (bStar, (sStar, (chalIn, (ctrs, prfCache)))))`. -/
@[expose, reducible] def ctrlGroupT : Ty pqAtomicSig :=
  .prod .bool (.prod .nat (.prod .nat (.prod kemChalInT (.prod ctrsT (.list prfCacheEntryT)))))

/-- Unified HNDL reduction state: `((keysGroup, sessGroup), (replayGroup, ctrlGroup))`. -/
@[expose, reducible] def hndlStateT (S : Setup) : Ty pqAtomicSig :=
  .prod (.prod keysGroupT (sessGroupT S)) (.prod replayGroupT ctrlGroupT)

/-! ## §2. Context Weakening & Named-Binder Helpers (`HExt`, `bindV`, `letV`, `caseOptV`) -/

/-- Context suffix extension for zero-boilerplate de Bruijn weakening in `pqAtomicOps`. -/
class HExt (Γ Δ : List (Ty pqAtomicSig)) where
  wk : {τ : Ty pqAtomicSig} → Var Γ τ → Var Δ τ

instance (priority := high) HExt.refl {Γ : List (Ty pqAtomicSig)} : HExt Γ Γ := ⟨fun x => x⟩
instance HExt.step {Γ Δ : List (Ty pqAtomicSig)} {σ : Ty pqAtomicSig} [h : HExt Γ Δ] :
    HExt Γ (σ :: Δ) :=
  ⟨fun x => .succ (h.wk x)⟩

/-- Lift a variable from outer context `Γ` into extended context `Δ` as a `Var`. -/
@[expose] def wkV {Γ Δ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} [h : HExt Γ Δ]
    (x : Var Γ τ) : Var Δ τ :=
  h.wk x

/-- Lift a variable from outer context `Γ` into extended context `Δ`. -/
@[expose] def hv {Γ Δ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} [h : HExt Γ Δ]
    (x : Var Γ τ) : Expr pqAtomicOps Δ τ :=
  .var (h.wk x)

/-- Weaken an `Expr` across one additional binder. -/
@[expose] def wkE {Γ : List (Ty pqAtomicSig)} {σ τ : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ τ) : Expr pqAtomicOps (σ :: Γ) τ :=
  exprRename (fun v => .succ v) e

/-- Named monadic bind combinator. -/
@[expose] def bindV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
    (m : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂ :=
  .bind m (k .zero)

/-- Named pure `let` binding inside `Comp`. -/
@[expose] def letV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂ :=
  .bind (.ret e) (k .zero)

/-- Named `caseOpt` combinator inside `Comp`. -/
@[expose] def caseOptV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
    (o : Expr pqAtomicOps Γ (.opt τ₁))
    (kn : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂ :=
  .caseOpt o kn (ks .zero)

/-! ## §3. Pure `Expr` Building Blocks (0 Primitive Queries, 100% `pqMFOpB`) -/

section PureExprs

variable {Γ : List (Ty pqAtomicSig)}

@[expose] def eOr (a b : Expr pqAtomicOps Γ .bool) : Expr pqAtomicOps Γ .bool :=
  .ite a (.bool true) b

@[expose] def eBoolEq (a b : Expr pqAtomicOps Γ .bool) : Expr pqAtomicOps Γ .bool :=
  .ite a b (.not b)

@[expose] def eNat2Eq (a b : Expr pqAtomicOps Γ (.prod .nat .nat)) : Expr pqAtomicOps Γ .bool :=
  .and (.eqN (.fst a) (.fst b)) (.eqN (.snd a) (.snd b))

@[expose] def eNat3Eq (a b : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) :
    Expr pqAtomicOps Γ .bool :=
  .and (.eqN (.fst a) (.fst b)) (eNat2Eq (.snd a) (.snd b))

@[expose] def pqOp (o : AtomicPureOp) (e : Expr pqAtomicOps Γ (o.dom 0 Empty)) :
    Expr pqAtomicOps Γ (o.cod 0 Empty) :=
  .op (O := pqAtomicOps) o e

@[expose] def eFinVal {n : ℕ} (x : Expr pqAtomicOps Γ (FinT n)) : Expr pqAtomicOps Γ .nat :=
  pqOp (.finVal n) x

@[expose] def ePbEq (m n : ℕ+) (a : Expr pqAtomicOps Γ (PB m)) (b : Expr pqAtomicOps Γ (PB n)) :
    Expr pqAtomicOps Γ .bool :=
  pqOp (.pbytesEq m n) (.pair a b)

@[expose] def ePbLen (m : ℕ+) (a : Expr pqAtomicOps Γ (PB m)) : Expr pqAtomicOps Γ .nat :=
  pqOp (.pbytesLen m) a

@[expose] def eU32Eq (a b : Expr pqAtomicOps Γ PU32) : Expr pqAtomicOps Γ .bool :=
  pqOp .pu32Eq (.pair a b)

@[expose] def eU32OfNat (n : Expr pqAtomicOps Γ .nat) : Expr pqAtomicOps Γ PU32 :=
  pqOp .pu32OfNat n

@[expose] def eOptPb32Eq (a b : Expr pqAtomicOps Γ (.opt (PB 32))) : Expr pqAtomicOps Γ .bool :=
  .caseOpt a
    (.caseOpt b (.bool true) (.bool false))
    (.caseOpt (wkE b) (.bool false) (ePbEq 32 32 (.var (.succ .zero)) (.var .zero)))

@[expose] def eOptU32Eq (a b : Expr pqAtomicOps Γ (.opt PU32)) : Expr pqAtomicOps Γ .bool :=
  .caseOpt a
    (.caseOpt b (.bool true) (.bool false))
    (.caseOpt (wkE b) (.bool false) (eU32Eq (.var (.succ .zero)) (.var .zero)))

@[expose] def eZero32 : Expr pqAtomicOps Γ (PB 32) :=
  pqOp (.pbytesLit 32 (List.replicate 32 0)) .unit

@[expose] def eFX25519 : Expr pqAtomicOps Γ (PB 32) :=
  pqOp (.pbytesLit 32 F_X25519) .unit

@[expose] def eEmptyPb (m : ℕ+) : Expr pqAtomicOps Γ (PB m) :=
  pqOp (.pbytesLit m []) .unit

@[expose] def eEncodeEC1569 (pk : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ (PB 1569) :=
  pqOp (.pbytesWiden 33 1536) (pqOp (.pbytesCons TAG_EC_DJB 32) pk)

@[expose] def eEncodeKEM1569 (pk : Expr pqAtomicOps Γ (PB 1568)) : Expr pqAtomicOps Γ (PB 1569) :=
  pqOp (.pbytesCons TAG_KYBER_1024 1568) pk

@[expose] def eBuildSecrets3 (dh1 dh2 dh3 ss : Expr pqAtomicOps Γ (PB 32)) :
    Expr pqAtomicOps Γ (PB 192) :=
  pqOp (.pbytesWiden 160 32)
    (pqOp (.pbytesCat 128 32)
      (.pair
        (pqOp (.pbytesCat 96 32)
          (.pair
            (pqOp (.pbytesCat 64 32)
              (.pair (pqOp (.pbytesCat 32 32) (.pair eFX25519 dh1)) dh2))
            dh3))
        ss))

@[expose] def eBuildSecrets4 (dh1 dh2 dh3 dh4 ss : Expr pqAtomicOps Γ (PB 32)) :
    Expr pqAtomicOps Γ (PB 192) :=
  pqOp (.pbytesCat 160 32)
    (.pair
      (pqOp (.pbytesCat 128 32)
        (.pair
          (pqOp (.pbytesCat 96 32)
            (.pair
              (pqOp (.pbytesCat 64 32)
                (.pair (pqOp (.pbytesCat 32 32) (.pair eFX25519 dh1)) dh2))
              dh3))
          dh4))
      ss)

/-- Equality on `sidT S`. -/
@[expose] def eSidEq (S : Setup) (a b : Expr pqAtomicOps Γ (sidT S)) :
    Expr pqAtomicOps Γ .bool :=
  .caseSum a
    (.caseSum (wkE b)
      (.and (pqOp (.finEq S.N_id) (.pair (.fst (.var (.succ .zero))) (.fst (.var .zero))))
            (pqOp (.finEq S.N_send_opk) (.pair (.snd (.var (.succ .zero))) (.snd (.var .zero)))))
      (.bool false))
    (.caseSum (.var .zero)
      (.caseSum (wkE (wkE b)) (.bool false)
        (.caseSum (.var .zero)
          (.and (pqOp (.finEq S.N_id) (.pair (.fst (.var (.succ (.succ .zero)))) (.fst (.var .zero))))
                (pqOp (.finEq S.N_send_no_opk) (.pair (.snd (.var (.succ (.succ .zero)))) (.snd (.var .zero)))))
          (.bool false)))
      (.caseSum (.var .zero)
        (.caseSum (wkE (wkE (wkE b))) (.bool false)
          (.caseSum (.var .zero) (.bool false)
            (.caseSum (.var .zero)
              (.and (pqOp (.finEq S.N_id) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.var .zero))))
                (.and (pqOp (.finEq S.N_recv) (.pair (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (.fst (.snd (.var .zero)))))
                      (pqOp (.finEq S.N_opk) (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.snd (.snd (.var .zero)))))))
              (.bool false))))
        (.caseSum (wkE (wkE (wkE b))) (.bool false)
          (.caseSum (.var .zero) (.bool false)
            (.caseSum (.var .zero) (.bool false)
              (.and (pqOp (.finEq S.N_id) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.var .zero))))
                (.and (pqOp (.finEq S.N_recv) (.pair (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (.fst (.snd (.var .zero)))))
                      (pqOp (.finEq S.N_no_opk) (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (.snd (.snd (.var .zero))))))))))))

-- KeyIndResponse constructors (`keyIndRT`)
@[expose] def rNone : Expr pqAtomicOps Γ keyIndRT := .inl .unit
@[expose] def rInitPrin (ik s : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inl (.pair ik s))
@[expose] def rPk (pk : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inl pk))
@[expose] def rCorr (ik s : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inl (.pair ik s))))
@[expose] def rBundle (bu : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inl bu))))
@[expose] def rHdr (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inl h)))))
@[expose] def rInitUnfresh (dk : Expr pqAtomicOps Γ drKeyT) (h : Expr pqAtomicOps Γ hdrT) :
    Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.pair dk h)))))))
@[expose] def rAcceptFresh : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .unit)))))))
@[expose] def rDrKey (dk : Expr pqAtomicOps Γ drKeyT) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk))))))))
@[expose] def rDhSecrets (l1 l2 l3 l4 : Expr pqAtomicOps Γ (.list (PB 32))) :
    Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.pair l1 (.pair l2 (.pair l3 l4))))))))))))
@[expose] def rSpkSk (sk : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ keyIndRT :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk)))))))))

-- Bundle projections (`bundleT`)
@[expose] def buIkB (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (PB 32) := .fst b
@[expose] def buSpkId (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ PU32 := .fst (.snd b)
@[expose] def buSpkB (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd b))
@[expose] def buSpkSig (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (PB 64) :=
  .fst (.snd (.snd (.snd b)))
@[expose] def buOpkB? (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (.opt (.prod PU32 (PB 32))) :=
  .fst (.snd (.snd (.snd (.snd b))))
@[expose] def buPqspkId (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ PU32 :=
  .fst (.snd (.snd (.snd (.snd (.snd b)))))
@[expose] def buPqspkB (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (PB 1568) :=
  .fst (.snd (.snd (.snd (.snd (.snd (.snd b))))))
@[expose] def buPqspkSig (b : Expr pqAtomicOps Γ bundleT) : Expr pqAtomicOps Γ (PB 64) :=
  .snd (.snd (.snd (.snd (.snd (.snd (.snd b))))))

-- Header projections (`hdrT`)
@[expose] def hdIkAPk (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ (PB 32) := .fst h
@[expose] def hdEkAPk (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd h)
@[expose] def hdSpkId (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ PU32 := .fst (.snd (.snd h))
@[expose] def hdOpkId? (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ (.opt PU32) :=
  .fst (.snd (.snd (.snd h)))
@[expose] def hdPqspkId (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ PU32 :=
  .fst (.snd (.snd (.snd (.snd h))))
@[expose] def hdKemCt (h : Expr pqAtomicOps Γ hdrT) : Expr pqAtomicOps Γ (PB 1568) :=
  .snd (.snd (.snd (.snd (.snd h))))

-- State projections (`hndlStateT S`)
@[expose] def stKeys {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ keysGroupT :=
  .fst (.fst st)
@[expose] def stSess {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ (sessGroupT S) :=
  .snd (.fst st)
@[expose] def stReplay {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ replayGroupT :=
  .fst (.snd st)
@[expose] def stCtrl {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ ctrlGroupT :=
  .snd (.snd st)

@[expose] def stPrins {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)) := .fst (stKeys st)
@[expose] def stSpks {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)) := .fst (.snd (stKeys st))
@[expose] def stOpks {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)) :=
  .fst (.snd (.snd (stKeys st)))
@[expose] def stAdv {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (PB 32)) := .snd (.snd (.snd (stKeys st)))

@[expose] def stInitSess {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (initSessT S)) := .fst (stSess st)
@[expose] def stRespSess {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (respSessT S)) := .snd (stSess st)

@[expose] def stUsedOpk {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod .nat (.prod .nat .nat))) := .fst (stReplay st)
@[expose] def stUsedNoOpk {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod .nat (.prod .nat .nat))) := .fst (.snd (stReplay st))
@[expose] def stSeenTriples {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list seenTripleT) := .snd (.snd (stReplay st))

@[expose] def stSecb {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .bool := .fst (stCtrl st)
@[expose] def stBStar {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat := .fst (.snd (stCtrl st))
@[expose] def stSStar {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat := .fst (.snd (.snd (stCtrl st)))
@[expose] def stChalIn {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ kemChalInT :=
  .fst (.snd (.snd (.snd (stCtrl st))))
@[expose] def stCtrs {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ ctrsT :=
  .fst (.snd (.snd (.snd (.snd (stCtrl st)))))
@[expose] def stPrfCache {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list prfCacheEntryT) :=
  .snd (.snd (.snd (.snd (.snd (stCtrl st)))))

@[expose] def stOnCnt {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat := .fst (stCtrs st)
@[expose] def stSpkCnt {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat := .fst (.snd (stCtrs st))
@[expose] def stSendCnt {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat := .fst (.snd (.snd (stCtrs st)))
@[expose] def stRecvCnt {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat :=
  .fst (.snd (.snd (.snd (stCtrs st))))
@[expose] def stRemChal {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ .nat :=
  .snd (.snd (.snd (.snd (stCtrs st))))

@[expose] def mkState {S : Setup}
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (adv : Expr pqAtomicOps Γ (.list (PB 32)))
    (initS : Expr pqAtomicOps Γ (.list (initSessT S)))
    (respS : Expr pqAtomicOps Γ (.list (respSessT S)))
    (uOpk uNoOpk : Expr pqAtomicOps Γ (.list (.prod .nat (.prod .nat .nat))))
    (seen : Expr pqAtomicOps Γ (.list seenTripleT))
    (secb : Expr pqAtomicOps Γ .bool)
    (bStar sStar : Expr pqAtomicOps Γ .nat)
    (chalIn : Expr pqAtomicOps Γ kemChalInT)
    (onCnt spkCnt sendCnt recvCnt remChal : Expr pqAtomicOps Γ .nat)
    (prfCache : Expr pqAtomicOps Γ (.list prfCacheEntryT)) :
    Expr pqAtomicOps Γ (hndlStateT S) :=
  .pair
    (.pair (.pair prins (.pair spks (.pair opks adv))) (.pair initS respS))
    (.pair (.pair uOpk (.pair uNoOpk seen))
      (.pair secb (.pair bStar (.pair sStar (.pair chalIn
        (.pair (.pair onCnt (.pair spkCnt (.pair sendCnt (.pair recvCnt remChal)))) prfCache))))))

@[expose] def incOnCtrl (ctrl : Expr pqAtomicOps Γ ctrlGroupT) : Expr pqAtomicOps Γ ctrlGroupT :=
  .letE ctrl <|
  .letE (.fst (.snd (.snd (.snd (.snd (.var .zero)))))) <|
  .pair (.fst (.var (.succ .zero)))
    (.pair (.fst (.snd (.var (.succ .zero))))
      (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
        (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
          (.pair
            (.pair (.add (.fst (.var .zero)) (.nat 1)) (.snd (.var .zero)))
            (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))))))

@[expose] def incOnState {S : Setup} (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (hndlStateT S) :=
  .pair (.fst st) (.pair (stReplay st) (incOnCtrl (stCtrl st)))

-- Record field projections
@[expose] def peSec (e : Expr pqAtomicOps Γ prinEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst e
@[expose] def peIk (e : Expr pqAtomicOps Γ prinEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd e)
@[expose] def peIkP8 (e : Expr pqAtomicOps Γ prinEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd e))
@[expose] def peCorr (e : Expr pqAtomicOps Γ prinEntryT) : Expr pqAtomicOps Γ .bool := .snd (.snd (.snd e))

@[expose] def seBIdx (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ .nat := .fst (.fst e)
@[expose] def seSpkSk (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.fst e))
@[expose] def seSpkPk (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd (.fst e)))
@[expose] def seSpkPkP8 (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (PB 32) := .snd (.snd (.snd (.fst e)))
@[expose] def sePqSk (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (PB 3168) := .fst (.snd e)
@[expose] def sePqPk (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (PB 1568) := .fst (.snd (.snd e))
@[expose] def seRev (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ .bool := .fst (.snd (.snd (.snd e)))
@[expose] def seSlots (e : Expr pqAtomicOps Γ spkEntryT) : Expr pqAtomicOps Γ (.list kemSlotT) := .snd (.snd (.snd (.snd e)))

@[expose] def oeOpkSk (e : Expr pqAtomicOps Γ opkEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst e
@[expose] def oeOpkPk (e : Expr pqAtomicOps Γ opkEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd e)
@[expose] def oeOpkPkP8 (e : Expr pqAtomicOps Γ opkEntryT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd e))
@[expose] def oeCons (e : Expr pqAtomicOps Γ opkEntryT) : Expr pqAtomicOps Γ .bool := .snd (.snd (.snd e))

@[expose] def ksSIdx (e : Expr pqAtomicOps Γ kemSlotT) : Expr pqAtomicOps Γ .nat := .fst e
@[expose] def ksCt (e : Expr pqAtomicOps Γ kemSlotT) : Expr pqAtomicOps Γ (PB 1568) := .fst (.snd e)
@[expose] def ksSs0 (e : Expr pqAtomicOps Γ kemSlotT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd e))
@[expose] def ksRandSs (e : Expr pqAtomicOps Γ kemSlotT) : Expr pqAtomicOps Γ (PB 32) := .snd (.snd (.snd e))

@[expose] def isSid {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ (sidT S) := .fst (.fst e)
@[expose] def isFresh {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool := .fst (.snd (.fst e))
@[expose] def isSpkHon {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool := .fst (.snd (.snd (.fst e)))
@[expose] def isOpkHon {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool :=
  .fst (.snd (.snd (.snd (.fst e))))
@[expose] def isPqHon {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool :=
  .fst (.snd (.snd (.snd (.snd (.fst e)))))
@[expose] def isTested {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool :=
  .fst (.snd (.snd (.snd (.snd (.snd (.fst e))))))
@[expose] def isRev {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ .bool :=
  .snd (.snd (.snd (.snd (.snd (.snd (.fst e))))))
@[expose] def isPKeys {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ partnerKeysT := .fst (.snd e)
@[expose] def isEkSk {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd e))
@[expose] def isDkReal {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ drKeyT := .fst (.snd (.snd (.snd e)))
@[expose] def isDkRand {S : Setup} (e : Expr pqAtomicOps Γ (initSessT S)) : Expr pqAtomicOps Γ drKeyT := .snd (.snd (.snd (.snd e)))

@[expose] def rsSid {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ (sidT S) := .fst (.fst e)
@[expose] def rsSenderHon {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ .bool := .fst (.snd (.fst e))
@[expose] def rsTested {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ .bool := .fst (.snd (.snd (.fst e)))
@[expose] def rsRev {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ .bool := .snd (.snd (.snd (.fst e)))
@[expose] def rsPKeys {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ partnerKeysT := .fst (.snd e)
@[expose] def rsDkReal {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ drKeyT := .fst (.snd (.snd e))
@[expose] def rsDkRand {S : Setup} (e : Expr pqAtomicOps Γ (respSessT S)) : Expr pqAtomicOps Γ drKeyT := .snd (.snd (.snd e))

@[expose] def pkIkAP8 (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 32) := .fst p
@[expose] def pkPeerIkP8 (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd p)
@[expose] def pkSpkP8 (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd p))
@[expose] def pkOpkP8? (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (.opt (PB 32)) := .fst (.snd (.snd (.snd p)))
@[expose] def pkEkA (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 32) := .fst (.snd (.snd (.snd (.snd p))))
@[expose] def pkPqspk (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 1568) :=
  .fst (.snd (.snd (.snd (.snd (.snd p)))))
@[expose] def pkKemCt (p : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ (PB 1568) :=
  .snd (.snd (.snd (.snd (.snd (.snd p)))))

/-- Partner equality between two `partnerKeysT` values (all `pow8` already cached). -/
@[expose] def ePartnerKeysEq (a b : Expr pqAtomicOps Γ partnerKeysT) : Expr pqAtomicOps Γ .bool :=
  .and (ePbEq 32 32 (pkIkAP8 a) (pkIkAP8 b))
  (.and (ePbEq 32 32 (pkPeerIkP8 a) (pkPeerIkP8 b))
  (.and (ePbEq 32 32 (pkSpkP8 a) (pkSpkP8 b))
  (.and (eOptPb32Eq (pkOpkP8? a) (pkOpkP8? b))
  (.and (ePbEq 32 32 (pkEkA a) (pkEkA b))
  (.and (ePbEq 1568 1568 (pkPqspk a) (pkPqspk b))
        (ePbEq 1568 1568 (pkKemCt a) (pkKemCt b)))))))

/-- Lookup honest principal by cached `pow8` (honest entry's `peIkP8` in 2nd slot of `pbytesEq`). -/
@[expose] def eFindHonestPrin (M_id : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8 : Expr pqAtomicOps Γ (PB 32)) :
    Expr pqAtomicOps Γ (.opt (.prod .nat prinEntryT)) :=
  .findB M_id prins (ePbEq 32 32 (wkE pkP8) (peIkP8 (.snd (.var .zero))))

/-- Uncorrupted honest principal lookup by cached `pow8`. -/
@[expose] def eIsHonestUncorrupted (M_id : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (pkP8 : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ .bool :=
  .caseOpt (eFindHonestPrin M_id prins pkP8) (.bool false) (.not (peCorr (.snd (.var .zero))))

/-- Resolve signing public key (in 1-key mode, `ikSignPk = ikAPk`, falling back to `ikB` itself). -/
@[expose] def eResolveSigPk (M_id : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (ikB ikBP8 : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ (PB 32) :=
  .caseOpt (eFindHonestPrin M_id prins ikBP8) ikB (peIk (.snd (.var .zero)))

/-- Whether `pkP8` matches an adversarial registered key (`advKeys` stores `pow8` values). -/
@[expose] def eIsAdvReg (M_on : ℕ)
    (adv : Expr pqAtomicOps Γ (.list (PB 32)))
    (pkP8 : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ .bool :=
  .anyB M_on adv (ePbEq 32 32 (wkE pkP8) (.var .zero))

/-- Role-strict KOSK check on a bundle using pre-computed `pow8` values. -/
@[expose] def eKoskBundleOk (M_id M_spk M_opk M_on : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (adv : Expr pqAtomicOps Γ (.list (PB 32)))
    (ikBP8 spkBP8 : Expr pqAtomicOps Γ (PB 32))
    (opkBP8? : Expr pqAtomicOps Γ (.opt (PB 32))) : Expr pqAtomicOps Γ .bool :=
  let ikOk := eOr (.caseOpt (eFindHonestPrin M_id prins ikBP8) (.bool false) (.bool true))
    (eIsAdvReg M_on adv ikBP8)
  let spkOk := eOr (.anyB M_spk spks (ePbEq 32 32 (wkE spkBP8) (seSpkPkP8 (.snd (.var .zero)))))
    (eIsAdvReg M_on adv spkBP8)
  let opkOk := .caseOpt opkBP8? (.bool true)
    (eOr (.anyB M_opk (wkE opks) (ePbEq 32 32 (.var (.succ .zero)) (oeOpkPkP8 (.snd (.var .zero)))))
      (eIsAdvReg M_on (wkE adv) (.var .zero)))
  .and ikOk (.and spkOk opkOk)

/-- Role-strict KOSK check on responder sender identity key using pre-computed `pow8`. -/
@[expose] def eKoskSenderOk (M_id M_on : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (adv : Expr pqAtomicOps Γ (.list (PB 32)))
    (ikAP8 : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ .bool :=
  eOr (.caseOpt (eFindHonestPrin M_id prins ikAP8) (.bool false) (.bool true))
    (eIsAdvReg M_on adv ikAP8)

/-- Bundle provenance `(spkHon, (opkHon, pqspkHon))` using pre-computed `pow8` values. -/
@[expose] def eCheckBundleProv (M_id M_spk M_opk : ℕ)
    (prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT)))
    (spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (opks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT)))
    (ikBP8 spkBP8 : Expr pqAtomicOps Γ (PB 32))
    (opkBP8? : Expr pqAtomicOps Γ (.opt (PB 32)))
    (pqspkB : Expr pqAtomicOps Γ (PB 1568)) :
    Expr pqAtomicOps Γ (.prod .bool (.prod .bool .bool)) :=
  .caseOpt (eFindHonestPrin M_id prins ikBP8)
    (.pair (.bool false) (.pair (.bool false) (.bool false)))
    (.letE (.fst (.var .zero)) <|
      let spkH := .anyB M_spk (wkE (wkE spks))
        (.and (.eqN (.fst (.fst (.var .zero))) (.var (.succ .zero)))
              (ePbEq 32 32 (wkE (wkE (wkE spkBP8))) (seSpkPkP8 (.snd (.var .zero)))))
      let pqH := .anyB M_spk (wkE (wkE spks))
        (.and (.eqN (.fst (.fst (.var .zero))) (.var (.succ .zero)))
              (ePbEq 1568 1568 (wkE (wkE (wkE pqspkB))) (sePqPk (.snd (.var .zero)))))
      let opkH := .caseOpt (wkE (wkE opkBP8?)) (.bool false)
        (.anyB M_opk (wkE (wkE (wkE opks)))
          (.and (.eqN (.fst (.fst (.var .zero))) (.var (.succ (.succ .zero))))
                (ePbEq 32 32 (.var (.succ .zero)) (oeOpkPkP8 (.snd (.var .zero))))))
      .pair spkH (.pair opkH pqH))

/-- Whether `pkP8` matches a revealed honest SPK. -/
@[expose] def eIsSpkRevealed (M_spk : ℕ)
    (spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT)))
    (pkP8 : Expr pqAtomicOps Γ (PB 32)) : Expr pqAtomicOps Γ .bool :=
  .anyB M_spk spks
    (.and (seRev (.snd (.var .zero))) (ePbEq 32 32 (wkE pkP8) (seSpkPkP8 (.snd (.var .zero)))))

/-- Single-pass `foldrB` over reverse-ordered `revSlots` returning the **smallest `sIdx`** slot
with `bIdx * M_send + sIdx < kCutoff` and `ct == slot.ct` (honest `slot.ct` in 2nd slot of `pbytesEq`). -/
@[expose] def eFirstSlotBelow (M_send : ℕ)
    (revSlots : Expr pqAtomicOps Γ (.list kemSlotT))
    (bIdx kCutoff : Expr pqAtomicOps Γ .nat)
    (ct : Expr pqAtomicOps Γ (PB 1568)) : Expr pqAtomicOps Γ (.opt kemSlotT) :=
  .foldrB M_send revSlots .none
    (.caseOpt (.var (.succ .zero))
      (.ite (.and (.lt (.add (.mulK M_send (wkE (wkE bIdx))) (ksSIdx (.var .zero)))
                       (wkE (wkE kCutoff)))
                  (ePbEq 1568 1568 (wkE (wkE ct)) (ksCt (.var .zero))))
        (.some (.var .zero))
        .none)
      (.some (.var .zero)))

/-- Single-pass `foldrB` over `revSlots` returning the smallest `sIdx` slot with `ct == slot.ct`. -/
@[expose] def eFirstSlot (M_send : ℕ)
    (revSlots : Expr pqAtomicOps Γ (.list kemSlotT))
    (ct : Expr pqAtomicOps Γ (PB 1568)) : Expr pqAtomicOps Γ (.opt kemSlotT) :=
  .foldrB M_send revSlots .none
    (.caseOpt (.var (.succ .zero))
      (.ite (ePbEq 1568 1568 (wkE (wkE ct)) (ksCt (.var .zero)))
        (.some (.var .zero))
        .none)
      (.some (.var .zero)))

/-- Lookup in `prfCache` for `((bIdx, sIdx), (dh1, dh2, dh3, dh4?))`. -/
@[expose] def eFindPrfCache (M_sess : ℕ)
    (cache : Expr pqAtomicOps Γ (.list prfCacheEntryT))
    (bIdx sIdx : Expr pqAtomicOps Γ .nat)
    (dh1 dh2 dh3 : Expr pqAtomicOps Γ (PB 32))
    (dh4? : Expr pqAtomicOps Γ (.opt (PB 32))) : Expr pqAtomicOps Γ (.opt drKeyT) :=
  .caseOpt
    (.findB M_sess cache
      (.and (eNat2Eq (.fst (.var .zero)) (.pair (wkE bIdx) (wkE sIdx)))
        (.letE (.fst (.snd (.var .zero)))
          (.and (ePbEq 32 32 (wkE (wkE dh1)) (.fst (.var .zero)))
          (.and (ePbEq 32 32 (wkE (wkE dh2)) (.fst (.snd (.var .zero))))
          (.and (ePbEq 32 32 (wkE (wkE dh3)) (.fst (.snd (.snd (.var .zero)))))
                (eOptPb32Eq (wkE (wkE dh4?)) (.snd (.snd (.snd (.var .zero)))))))))))
    .none
    (.some (.snd (.snd (.var .zero))))

/-- Post-game freshness check (`useRo = false` HNDL or `useRo = true` classical, 0 prim queries!). -/
@[expose] def eAllTestedCleanMode (S : Setup) (b : QueryBudget) (useRo : Bool)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  let M_id := activeMId S b
  let M_spk := activeMSpk S b
  let M_send := activeMSend S b
  let M_recv := activeMRecv S b
  let initOk := .not (.anyB M_send (stInitSess st)
    (.and (isTested (.var .zero))
      (.not
        (.letE (wkE st) <|
          let s : Expr pqAtomicOps _ (initSessT S) := .var (.succ .zero)
          let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
          let corrClause :=
            if useRo then
              .and (isFresh s)
                (eOr (eIsHonestUncorrupted M_id (stPrins st') (pkPeerIkP8 (isPKeys s)))
                  (eOr (.and (isSpkHon s) (.not (eIsSpkRevealed M_spk (stSpks st') (pkSpkP8 (isPKeys s)))))
                       (isOpkHon s)))
            else
              .and (isFresh s) (isPqHon s)
          .and corrClause
            (.and (.not (isRev s))
              (.not (.anyB M_recv (stRespSess st')
                (.and (ePartnerKeysEq (isPKeys (wkE s)) (rsPKeys (.var .zero)))
                  (.not (.and (rsSenderHon (.var .zero)) (.not (rsRev (.var .zero)))))))))))))
  let respOk := .not (.anyB M_recv (stRespSess st)
    (.and (rsTested (.var .zero))
      (.not
        (.letE (wkE st) <|
          let r : Expr pqAtomicOps _ (respSessT S) := .var (.succ .zero)
          let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
          let hasPart := .anyB M_send (stInitSess st')
            (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE r)))
          let allPartOk := .not (.anyB M_send (stInitSess st')
            (.and (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE r)))
              (.not
                (let s : Expr pqAtomicOps _ (initSessT S) := .var .zero
                 let st'' := wkE st'
                 let corrClause :=
                   if useRo then
                     .and (isFresh s)
                       (eOr (eIsHonestUncorrupted M_id (stPrins st'') (pkPeerIkP8 (isPKeys s)))
                         (eOr (.and (isSpkHon s) (.not (eIsSpkRevealed M_spk (stSpks st'') (pkSpkP8 (isPKeys s)))))
                              (isOpkHon s)))
                   else
                     .and (isFresh s) (isPqHon s)
                 .and (.not (isRev s)) corrClause))))
          let unpartOk :=
            if useRo then
              .and (eIsHonestUncorrupted M_id (stPrins st') (pkIkAP8 (rsPKeys r)))
                   (.not (eIsSpkRevealed M_spk (stSpks st') (pkSpkP8 (rsPKeys r))))
            else
              .bool false
          .and (.not (rsRev r))
            (.and (rsSenderHon r)
              (.ite hasPart allPartOk unpartOk))))))
  .and initOk respOk

/-- Combined post-game freshness check (`hybridCheck = false` ⇒ HNDL only; `true` ⇒ classical ∧ HNDL). -/
@[expose] def eAllTestedClean (S : Setup) (b : QueryBudget) (hybridCheck : Bool)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  if hybridCheck then
    .and (eAllTestedCleanMode S b true st) (eAllTestedCleanMode S b false st)
  else
    eAllTestedCleanMode S b false st

end PureExprs

/-! ## §4. Shared Monadic Primitives & Common Arms (Polymorphic over `ChallengerOracle`) -/

section SharedArms

variable {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}

@[expose] def qPrim (g : _root_.ReductionDsl.PTag)
    (e : Expr pqAtomicOps Γ g.dom) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ g.cod :=
  .query (I := pqAuthChalIface C) (.inl (.inl g)) e

@[expose] def sampBool : Comp pqAtomicOps (pqAuthChalIface C) Γ .bool :=
  .sample (I := pqAuthChalIface C) UniformSamplerTag.bool .unit

@[expose] def sampBytes32 : Comp pqAtomicOps (pqAuthChalIface C) Γ (PB 32) :=
  bindV (.sample (I := pqAuthChalIface C) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit) fun bv =>
  .ret (pqOp .bv256ToPbytes32 (hv bv))

@[expose] def sampRandom64 : Comp pqAtomicOps (pqAuthChalIface C) Γ (PB 64) :=
  bindV sampBytes32 fun b1 =>
  bindV sampBytes32 fun b2 =>
  .ret (pqOp (.pbytesCat 32 32) (.pair (hv b1) (hv b2)))

@[expose] def sampDRKey96 : Comp pqAtomicOps (pqAuthChalIface C) Γ drKeyT :=
  bindV sampBytes32 fun k1 =>
  bindV sampBytes32 fun k2 =>
  bindV sampBytes32 fun k3 =>
  .ret (.pair (hv k1) (.pair (hv k2) (hv k3)))

@[expose] def sampIndex (N : ℕ) : Comp pqAtomicOps (pqAuthChalIface C) Γ .nat :=
  .sample (I := pqAuthChalIface C) (UniformSamplerTag.index N) .unit

/-- Common `finish` phase (0 prim queries, 1 coin flip when freshness fails). -/
@[expose] def hndlFinishC (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, .bool] .bool :=
  .ite (eAllTestedClean S b hybridCheck (.var .zero))
    (.ret (eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))))
    sampBool

/-- Guard any kind-0 arm with `onCnt < M_on`. -/
@[expose] def guardOnline (S : Setup) (b : QueryBudget) {qT : Ty pqAtomicSig}
    (body : Var [qT, hndlStateT S, keyIndQT S] qT →
            Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
              (.prod keyIndRT (hndlStateT S))) :
    Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  let qv : Var [qT, hndlStateT S, keyIndQT S] qT := .zero
  let stv : Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) := .succ .zero
  .ite (.lt (stOnCnt (hv stv)) (.nat (activeMOn S b)))
    (body qv stv)
    (.ret (.pair rNone (hv stv)))

/-- Arm 0: `.initPrin u` (1-key single-scalar identity, caches `pow8`, guards `onCnt` & `M_id`). -/
@[expose] def initPrinArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C) [FinT S.N_id, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun u st =>
  .ite (eOr (.anyB (activeMId S b) (stPrins (hv st)) (.eqN (.fst (.var .zero)) (wkE (eFinVal (hv u)))))
            (.not (.lt (.len (stPrins (hv st))) (.nat (activeMId S b)))))
    (.ret (.pair rNone (incOnState (hv st)))) <|
  bindV sampBytes32 fun sk =>
  bindV (qPrim .x25519Base (hv sk)) fun ik =>
  bindV (qPrim .pow8 (hv ik)) fun p8 =>
  let entry := Expr.pair (hv sk) (.pair (hv ik) (.pair (hv p8) (.bool false)))
  let st' := mkState (.cons (.pair (eFinVal (hv u)) entry) (stPrins (hv st)))
    (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
    (stInitSess (hv st)) (stRespSess (hv st))
    (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
    (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
    (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
    (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
  .ret (.pair (rInitPrin (hv ik) (hv ik)) st')

/-- Arm 1: `.corruptIK u`. -/
@[expose] def corruptIKArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C) [FinT S.N_id, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun u st =>
  caseOptV (.findB (activeMId S b) (stPrins (hv st)) (.eqN (.fst (.var .zero)) (wkE (eFinVal (hv u)))))
    (.ret (.pair rNone (incOnState (hv st)))) fun hit =>
  let prins' := Expr.mapB (activeMId S b) (stPrins (hv st))
    (.ite (.eqN (.fst (.var .zero)) (wkE (eFinVal (hv u))))
      (.pair (.fst (.var .zero))
        (.pair (peSec (.snd (.var .zero)))
          (.pair (peIk (.snd (.var .zero)))
            (.pair (peIkP8 (.snd (.var .zero))) (.bool true)))))
      (.var .zero))
  let st' := mkState prins' (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
    (stInitSess (hv st)) (stRespSess (hv st))
    (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
    (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
    (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
    (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
  .ret (.pair (rCorr (peSec (.snd (hv hit))) (peSec (.snd (hv hit)))) st')

/-- Arm 3: `.genOPK u j o`. -/
@[expose] def genOPKArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C)
      [.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)), hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun q st =>
  let key3 := Expr.pair (eFinVal (.fst (hv q)))
    (.pair (eFinVal (.fst (.snd (hv q)))) (eFinVal (.snd (.snd (hv q)))))
  .ite (eOr (.anyB (activeMOpk S b) (stOpks (hv st)) (eNat3Eq (.fst (.var .zero)) (wkE key3)))
            (.not (.lt (.len (stOpks (hv st))) (.nat (activeMOpk S b)))))
    (.ret (.pair rNone (incOnState (hv st)))) <|
  bindV sampBytes32 fun sk =>
  bindV (qPrim .x25519Base (hv sk)) fun pk =>
  bindV (qPrim .pow8 (hv pk)) fun p8 =>
  let k3 := Expr.pair (eFinVal (.fst (hv q)))
    (.pair (eFinVal (.fst (.snd (hv q)))) (eFinVal (.snd (.snd (hv q)))))
  let entry := Expr.pair (hv sk) (.pair (hv pk) (.pair (hv p8) (.bool false)))
  let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (.cons (.pair k3 entry) (stOpks (hv st)))
    (stAdv (hv st)) (stInitSess (hv st)) (stRespSess (hv st))
    (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
    (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
    (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
    (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
  .ret (.pair (rPk (hv pk)) st')

/-- Arm 8: `.testSession sid`. -/
@[expose] def testSessionArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C) [sidT S, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun sid st =>
  caseOptV (.findB (activeMSend S b) (stInitSess (hv st)) (eSidEq S (isSid (.var .zero)) (wkE (hv sid))))
    (caseOptV (.findB (activeMRecv S b) (stRespSess (hv st)) (eSidEq S (rsSid (.var .zero)) (wkE (hv sid))))
      (.ret (.pair rNone (incOnState (hv st)))) fun r =>
      .ite (.and (rsSenderHon (hv r)) (.and (.not (rsTested (hv r))) (.not (rsRev (hv r)))))
        (let resp' := Expr.mapB (activeMRecv S b) (stRespSess (hv st))
           (.ite (eSidEq S (rsSid (.var .zero)) (wkE (hv sid)))
             (.pair (.pair (rsSid (.var .zero))
                      (.pair (rsSenderHon (.var .zero)) (.pair (.bool true) (rsRev (.var .zero)))))
                    (.snd (.var .zero)))
             (.var .zero))
         let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
           (stInitSess (hv st)) resp' (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
           (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
           (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
           (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
         .ret (.pair (rDrKey (.ite (stSecb (hv st)) (rsDkReal (hv r)) (rsDkRand (hv r)))) st'))
        (.ret (.pair rNone (incOnState (hv st))))) fun e =>
    .ite (.and (isFresh (hv e)) (.and (.not (isTested (hv e))) (.not (isRev (hv e)))))
      (let init' := Expr.mapB (activeMSend S b) (stInitSess (hv st))
         (.ite (eSidEq S (isSid (.var .zero)) (wkE (hv sid)))
           (.pair (.pair (isSid (.var .zero))
                    (.pair (isFresh (.var .zero))
                      (.pair (isSpkHon (.var .zero))
                        (.pair (isOpkHon (.var .zero))
                          (.pair (isPqHon (.var .zero)) (.pair (.bool true) (isRev (.var .zero))))))))
                  (.snd (.var .zero)))
           (.var .zero))
       let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
         init' (stRespSess (hv st)) (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
         (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
         (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
         (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
       .ret (.pair (rDrKey (.ite (stSecb (hv st)) (isDkReal (hv e)) (isDkRand (hv e)))) st'))
      (.ret (.pair rNone (incOnState (hv st))))

/-- Arm 9 (kind 1!): `.roQuery secrets` (`roMode = false` ⇒ `.noneResp`; `true` ⇒ `hkdfDerive96 192`).
Does NOT touch `onCnt` and has 0 loops. -/
@[expose] def roQueryArm (S : Setup) (roMode : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C) [PB 192, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  let sec : Var [PB 192, hndlStateT S, keyIndQT S] (PB 192) := .zero
  let st : Var [PB 192, hndlStateT S, keyIndQT S] (hndlStateT S) := .succ .zero
  if roMode then
    bindV (qPrim (.hkdfDerive96 192) (hv sec)) fun dk =>
    .ret (.pair (rDrKey (hv dk)) (hv st))
  else
    .ret (.pair rNone (hv st))

/-- Arm 10: `.revealDhSecrets`. -/
@[expose] def revealDhSecretsArm (S : Setup) (b : QueryBudget) (allowRevealDh : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C) [.unit, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun _ st =>
  if allowRevealDh then
    let l1 := Expr.mapB (activeMId S b) (stPrins (hv st)) (peSec (.snd (.var .zero)))
    let l2 := Expr.mapB (activeMSpk S b) (stSpks (hv st)) (seSpkSk (.snd (.var .zero)))
    let l3 := Expr.mapB (activeMOpk S b) (stOpks (hv st)) (oeOpkSk (.snd (.var .zero)))
    let l4 := Expr.mapB (activeMSend S b) (stInitSess (hv st)) (isEkSk (.var .zero))
    .ret (.pair (rDhSecrets l1 l2 l3 l4) (incOnState (hv st)))
  else
    .ret (.pair rNone (incOnState (hv st)))

/-- Arm 11: `.revealSessionKey sid`. -/
@[expose] def revealSessionKeyArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C) [sidT S, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun sid st =>
  caseOptV (.findB (activeMSend S b) (stInitSess (hv st)) (eSidEq S (isSid (.var .zero)) (wkE (hv sid))))
    (caseOptV (.findB (activeMRecv S b) (stRespSess (hv st)) (eSidEq S (rsSid (.var .zero)) (wkE (hv sid))))
      (.ret (.pair rNone (incOnState (hv st)))) fun r =>
      .ite (rsTested (hv r)) (.ret (.pair rNone (incOnState (hv st)))) <|
      let resp' := Expr.mapB (activeMRecv S b) (stRespSess (hv st))
        (.ite (eSidEq S (rsSid (.var .zero)) (wkE (hv sid)))
          (.pair (.pair (rsSid (.var .zero))
                   (.pair (rsSenderHon (.var .zero)) (.pair (rsTested (.var .zero)) (.bool true))))
                 (.snd (.var .zero)))
          (.var .zero))
      let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
        (stInitSess (hv st)) resp' (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
        (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
        (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
        (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
      .ret (.pair (rDrKey (rsDkReal (hv r))) st')) fun e =>
    .ite (isTested (hv e)) (.ret (.pair rNone (incOnState (hv st)))) <|
    let init' := Expr.mapB (activeMSend S b) (stInitSess (hv st))
      (.ite (eSidEq S (isSid (.var .zero)) (wkE (hv sid)))
        (.pair (.pair (isSid (.var .zero))
                 (.pair (isFresh (.var .zero))
                   (.pair (isSpkHon (.var .zero))
                     (.pair (isOpkHon (.var .zero))
                       (.pair (isPqHon (.var .zero)) (.pair (isTested (.var .zero)) (.bool true)))))))
               (.snd (.var .zero)))
        (.var .zero))
    let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
      init' (stRespSess (hv st)) (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
      (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
      (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
      (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
    .ret (.pair (rDrKey (isDkReal (hv e))) st')

/-- Arm 12: `.registerKey sk` (checks `sk.length == 32`, caches `pow8 (x25519Base sk)`). -/
@[expose] def registerKeyArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C) [PB 32, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun sk st =>
  .ite (.eqN (ePbLen 32 (hv sk)) (.nat 32))
    (bindV (qPrim .x25519Base (hv sk)) fun pk =>
     bindV (qPrim .pow8 (hv pk)) fun p8 =>
     let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st))
       (.cons (hv p8) (stAdv (hv st)))
       (stInitSess (hv st)) (stRespSess (hv st))
       (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
       (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
       (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
       (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
     .ret (.pair (rPk (hv pk)) st'))
    (.ret (.pair rNone (incOnState (hv st))))

/-- Arm 13: `.revealSpkSk u j`. -/
@[expose] def revealSpkSkArm (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps (pqAuthChalIface C)
      [.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun q st =>
  let k2 := Expr.pair (eFinVal (.fst (hv q))) (eFinVal (.snd (hv q)))
  caseOptV (.findB (activeMSpk S b) (stSpks (hv st)) (eNat2Eq (.fst (.var .zero)) (wkE k2)))
    (.ret (.pair rNone (incOnState (hv st)))) fun hit =>
  let k2' := Expr.pair (eFinVal (.fst (hv q))) (eFinVal (.snd (hv q)))
  let spks' := Expr.mapB (activeMSpk S b) (stSpks (hv st))
    (.ite (eNat2Eq (.fst (.var .zero)) (wkE k2'))
      (.pair (.fst (.var .zero))
        (.pair (.fst (.snd (.var .zero)))
          (.pair (sePqSk (.snd (.var .zero)))
            (.pair (sePqPk (.snd (.var .zero)))
              (.pair (.bool true) (seSlots (.snd (.var .zero))))))))
      (.var .zero))
  let st' := mkState (stPrins (hv st)) spks' (stOpks (hv st)) (stAdv (hv st))
    (stInitSess (hv st)) (stRespSess (hv st))
    (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
    (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
    (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
    (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
  .ret (.pair (rSpkSk (seSpkSk (.snd (hv hit)))) st')

/-- Helper: generate `M_send` eager KEM encapsulation slots for a normal bundle (`pqPk` in scope). -/
@[expose] def genNormalSlotsC (M_send : ℕ) {Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pqPk : Var Γ₀ (PB 1568)) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ (.list kemSlotT) :=
  bindV (.iter M_send (.pair (.nat 0) .nil) <|
    let acc : Var (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) := .zero
    bindV sampBytes32 fun coins =>
    bindV sampBytes32 fun randSs =>
    bindV (qPrim .kemEncaps (.pair (hv pqPk) (hv coins))) fun enc? =>
    let nextIdx := Expr.add (.fst (hv acc)) (.nat 1)
    caseOptV (hv enc?)
      (.ret (.pair nextIdx (.snd (hv acc)))) fun p =>
      .ret (.pair (wkE nextIdx)
        (.cons (.pair (.fst (hv acc))
          (.pair (.snd (hv p)) (.pair (.fst (hv p)) (hv randSs))))
          (.snd (hv acc))))) fun res =>
  .ret (.snd (hv res))

/-- Helper: generate `M_send` eager KEM slots for the challenge bundle `bIdx = bStar`, embedding
`(ctStar, ssStar)` at `sIdx = sStar` and encapsulating normally at all `sIdx ≠ sStar`. -/
@[expose] def genChalSlotsC (M_send : ℕ) {Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ (.list kemSlotT) :=
  bindV (.iter M_send (.pair (.nat 0) .nil) <|
    let acc : Var (.prod .nat (.list kemSlotT) :: Γ) (.prod .nat (.list kemSlotT)) := .zero
    let nextIdx := Expr.add (.fst (hv acc)) (.nat 1)
    .ite (.eqN (.fst (hv acc)) (hv sStar))
      (.ret (.pair nextIdx
        (.cons (.pair (.fst (hv acc))
          (.pair (hv ctStar) (.pair (hv ssStar) (hv ssStar))))
          (.snd (hv acc)))))
      (bindV sampBytes32 fun coins =>
       bindV sampBytes32 fun randSs =>
       bindV (qPrim .kemEncaps (.pair (hv pkStar) (hv coins))) fun enc? =>
       caseOptV (hv enc?)
         (.ret (.pair (.add (.fst (hv acc)) (.nat 1)) (.snd (hv acc)))) fun p =>
         .ret (.pair (.add (.fst (hv acc)) (.nat 1))
           (.cons (.pair (.fst (hv acc))
             (.pair (.snd (hv p)) (.pair (.fst (hv p)) (hv randSs))))
             (.snd (hv acc)))))) fun res =>
  .ret (.snd (hv res))

/-- Shared `genSPK` arm parameterized by `embedChal : Bool` (`true` for `KemIndCca`, `false` for `HkdfPrf`). -/
@[expose] def genSpkArm (S : Setup) (b : QueryBudget) (embedChal : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C)
      [.prod (FinT S.N_id) (FinT S.N_recv), hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun q st =>
  let k2 := Expr.pair (eFinVal (.fst (hv q))) (eFinVal (.snd (hv q)))
  .ite (eOr (.anyB (activeMSpk S b) (stSpks (hv st)) (eNat2Eq (.fst (.var .zero)) (wkE k2)))
            (.not (.lt (stSpkCnt (hv st)) (.nat (activeMSpk S b)))))
    (.ret (.pair rNone (incOnState (hv st)))) <|
  caseOptV (.findB (activeMId S b) (stPrins (hv st)) (.eqN (.fst (.var .zero)) (wkE (eFinVal (.fst (hv q))))))
    (.ret (.pair rNone (incOnState (hv st)))) fun uPair =>
  bindV sampBytes32 fun spkSk =>
  bindV (qPrim .x25519Base (hv spkSk)) fun spkPk =>
  bindV (qPrim .pow8 (hv spkPk)) fun spkP8 =>
  bindV sampRandom64 fun rSpk =>
  bindV (qPrim (.sigSign 1569)
    (.pair (peSec (.snd (hv uPair))) (.pair (eEncodeEC1569 (hv spkPk)) (hv rSpk)))) fun spkSig =>
  let genKem : Comp pqAtomicOps (pqAuthChalIface C) _ (.prod (PB 1568) (.prod (PB 3168) (.list kemSlotT))) :=
    if embedChal then
      .ite (.eqN (stSpkCnt (hv st)) (stBStar (hv st)))
        (letV (.fst (stChalIn (hv st))) fun pkStar =>
         letV (.fst (.snd (stChalIn (hv st)))) fun ctStar =>
         letV (.snd (.snd (stChalIn (hv st)))) fun ssStar =>
         letV (stSStar (hv st)) fun sStar =>
         bindV (genChalSlotsC (activeMSend S b) (wkV pkStar) (wkV ctStar) (wkV ssStar) sStar) fun slots =>
         .ret (.pair (hv pkStar) (.pair (eEmptyPb 3168) (hv slots))))
        (bindV sampRandom64 fun seed =>
         bindV (qPrim .kemKeyGen (hv seed)) fun kp =>
         letV (.fst (hv kp)) fun pqPk =>
         bindV (genNormalSlotsC (activeMSend S b) pqPk) fun slots =>
         .ret (.pair (hv pqPk) (.pair (.snd (hv kp)) (hv slots))))
    else
      bindV sampRandom64 fun seed =>
      bindV (qPrim .kemKeyGen (hv seed)) fun kp =>
      letV (.fst (hv kp)) fun pqPk =>
      bindV (genNormalSlotsC (activeMSend S b) pqPk) fun slots =>
      .ret (.pair (hv pqPk) (.pair (.snd (hv kp)) (hv slots)))
  bindV genKem fun kemTriple =>
  bindV sampRandom64 fun rPq =>
  bindV (qPrim (.sigSign 1569)
    (.pair (peSec (.snd (hv uPair))) (.pair (eEncodeKEM1569 (.fst (hv kemTriple))) (hv rPq)))) fun pqSig =>
  let uVal := eFinVal (.fst (hv q))
  let jVal := eFinVal (.snd (hv q))
  let pqPk := Expr.fst (hv kemTriple)
  let pqSk := Expr.fst (.snd (hv kemTriple))
  let slots := Expr.snd (.snd (hv kemTriple))
  let bEntry : Expr pqAtomicOps _ spkEntryT :=
    .pair (.pair (stSpkCnt (hv st)) (.pair (hv spkSk) (.pair (hv spkPk) (hv spkP8))))
      (.pair pqSk (.pair pqPk (.pair (.bool false) slots)))
  let st' := mkState (stPrins (hv st)) (.cons (.pair (.pair uVal jVal) bEntry) (stSpks (hv st)))
    (stOpks (hv st)) (stAdv (hv st)) (stInitSess (hv st)) (stRespSess (hv st))
    (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
    (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
    (.add (stOnCnt (hv st)) (.nat 1)) (.add (stSpkCnt (hv st)) (.nat 1))
    (stSendCnt (hv st)) (stRecvCnt (hv st)) (stRemChal (hv st)) (stPrfCache (hv st))
  let buOut : Expr pqAtomicOps _ bundleT :=
    .pair (peIk (.snd (hv uPair)))
      (.pair (eU32OfNat jVal)
        (.pair (hv spkPk)
          (.pair (hv spkSig)
            (.pair .none
              (.pair (eU32OfNat jVal)
                (.pair pqPk (hv pqSig)))))))
  .ret (.pair (rBundle buOut) st')

/-- Helper: derive `drKey` from `(dh1, dh2, dh3, dh4?, ss)` via `PTag.hkdfDerive96 192`. -/
@[expose] def deriveRealHkdfC {Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) :
    Comp pqAtomicOps (pqAuthChalIface C) Γ drKeyT :=
  caseOptV (hv dh4?)
    (qPrim (.hkdfDerive96 192) (eBuildSecrets3 (hv dh1) (hv dh2) (hv dh3) (hv ss))) fun dh4 =>
    qPrim (.hkdfDerive96 192) (eBuildSecrets4 (hv dh1) (hv dh2) (hv dh3) (hv dh4) (hv ss))

/-- Shared `initiate` core: runs all checks, hoisted `pow8`s, `sigVerify`s, DH computations,
delegates `(kemCt, drKeyReal, remChal', prfCache')` to `kdfPlug`, and records the initiator session. -/
@[expose] def initiateCoreC (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getU : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getBu : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT)
    (kdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) →
        (bu : Var Δ bundleT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) →
        (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))) :
    Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun q st =>
  letV (mkSid (hv q)) fun sid =>
  letV (getBu (hv q)) fun bu =>
  let opkModeOk : Expr pqAtomicOps _ .bool :=
    if isOpk then .caseOpt (buOpkB? (hv bu)) (.bool false) (.bool true)
    else .caseOpt (buOpkB? (hv bu)) (.bool true) (.bool false)
  let lenOk : Expr pqAtomicOps _ .bool :=
    .and (.eqN (ePbLen 32 (buIkB (hv bu))) (.nat 32))
    (.and (.eqN (ePbLen 32 (buSpkB (hv bu))) (.nat 32))
    (.and (.eqN (ePbLen 1568 (buPqspkB (hv bu))) (.nat kyberPkLen))
          (.caseOpt (buOpkB? (hv bu)) (.bool true) (.eqN (ePbLen 32 (.snd (.var .zero))) (.nat 32)))))
  .ite (.and opkModeOk
        (.and lenOk
        (.and (.lt (stSendCnt (hv st)) (.nat (activeMSend S b)))
              (.not (.anyB (activeMSend S b) (stInitSess (hv st))
                (eSidEq S (isSid (.var .zero)) (wkE (hv sid))))))))
    (caseOptV (.findB (activeMId S b) (stPrins (hv st))
        (.eqN (.fst (.var .zero)) (wkE (eFinVal (getU (hv q))))))
      (.ret (.pair rNone (incOnState (hv st)))) fun uPair =>
     bindV (qPrim .pow8 (buIkB (hv bu))) fun ikBP8 =>
     bindV (qPrim .pow8 (buSpkB (hv bu))) fun spkBP8 =>
     bindV (caseOptV (buOpkB? (hv bu)) (.ret .none) fun op =>
       bindV (qPrim .pow8 (.snd (hv op))) fun p8 => .ret (.some (hv p8))) fun opkBP8? =>
     .ite (eKoskBundleOk (activeMId S b) (activeMSpk S b) (activeMOpk S b) (activeMOn S b)
         (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
         (hv ikBP8) (hv spkBP8) (hv opkBP8?))
       (letV (eResolveSigPk (activeMId S b) (stPrins (hv st)) (buIkB (hv bu)) (hv ikBP8)) fun sigPkB =>
        bindV (qPrim (.sigVerify 1569)
          (.pair (hv sigPkB) (.pair (eEncodeEC1569 (buSpkB (hv bu))) (buSpkSig (hv bu))))) fun v1 =>
        bindV (qPrim (.sigVerify 1569)
          (.pair (hv sigPkB) (.pair (eEncodeKEM1569 (buPqspkB (hv bu))) (buPqspkSig (hv bu))))) fun v2 =>
        .ite (.and (hv v1) (hv v2))
          (bindV sampBytes32 fun ekASk =>
           bindV (qPrim .x25519Base (hv ekASk)) fun ekAPk =>
           bindV (qPrim .x25519 (.pair (peSec (.snd (hv uPair))) (buSpkB (hv bu)))) fun dh1 =>
           bindV (qPrim .x25519 (.pair (hv ekASk) (buIkB (hv bu)))) fun dh2 =>
           bindV (qPrim .x25519 (.pair (hv ekASk) (buSpkB (hv bu)))) fun dh3 =>
           bindV (caseOptV (buOpkB? (hv bu)) (.ret .none) fun op =>
             bindV (qPrim .x25519 (.pair (hv ekASk) (.snd (hv op)))) fun d4 => .ret (.some (hv d4))) fun dh4? =>
           bindV (kdfPlug (wkV st) (wkV bu) (wkV dh1) (wkV dh2) (wkV dh3) dh4?) fun res? =>
           caseOptV (hv res?)
             (.ret (.pair rNone (incOnState (hv st)))) fun res =>
           letV (.fst (hv res)) fun kemCt =>
           letV (.fst (.snd (hv res))) fun drKeyReal =>
           letV (.fst (.snd (.snd (hv res)))) fun remChal' =>
           letV (.snd (.snd (.snd (hv res)))) fun prfCache' =>
           letV (.pair (peIkP8 (.snd (hv uPair)))
                  (.pair (hv ikBP8)
                    (.pair (hv spkBP8)
                      (.pair (hv opkBP8?)
                        (.pair (hv ekAPk)
                          (.pair (buPqspkB (hv bu)) (hv kemCt))))))) fun pKeys =>
           bindV (caseOptV (.findB (activeMRecv S b) (stRespSess (hv st))
                    (ePartnerKeysEq (wkE (hv pKeys)) (rsPKeys (.var .zero))))
                    sampDRKey96 fun rHit => .ret (rsDkRand (hv rHit))) fun drKeyRand =>
           letV (eIsHonestUncorrupted (activeMId S b) (stPrins (hv st)) (hv ikBP8)) fun fresh =>
           letV (eCheckBundleProv (activeMId S b) (activeMSpk S b) (activeMOpk S b)
                  (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st))
                  (hv ikBP8) (hv spkBP8) (hv opkBP8?) (buPqspkB (hv bu))) fun prov =>
           let sessEntry : Expr pqAtomicOps _ (initSessT S) :=
             .pair
               (.pair (hv sid)
                 (.pair (hv fresh)
                   (.pair (.fst (hv prov))
                     (.pair (.fst (.snd (hv prov)))
                       (.pair (.snd (.snd (hv prov))) (.pair (.bool false) (.bool false)))))))
               (.pair (hv pKeys) (.pair (hv ekASk) (.pair (hv drKeyReal) (hv drKeyRand))))
           let st' := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
             (.cons sessEntry (stInitSess (hv st))) (stRespSess (hv st))
             (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
             (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
             (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (.add (stSendCnt (hv st)) (.nat 1))
             (stRecvCnt (hv st)) (hv remChal') (hv prfCache')
           let opkId? : Expr pqAtomicOps _ (.opt PU32) :=
             .caseOpt (buOpkB? (hv bu)) .none (.some (.fst (.var .zero)))
           let hdrOut : Expr pqAtomicOps _ hdrT :=
             .pair (peIk (.snd (hv uPair)))
               (.pair (hv ekAPk)
                 (.pair (buSpkId (hv bu))
                   (.pair opkId?
                     (.pair (buPqspkId (hv bu)) (hv kemCt)))))
           .ret (.pair
             (.caseOpt (eFindHonestPrin (activeMId S b) (stPrins (hv st)) (hv ikBP8))
               (rInitUnfresh (hv drKeyReal) hdrOut)
               (rHdr (wkE hdrOut)))
             st'))
          (.ret (.pair rNone (incOnState (hv st)))))
       (.ret (.pair rNone (incOnState (hv st)))))
    (.ret (.pair rNone (incOnState (hv st))))

/-- Shared `accept` core: runs all header/replay/KOSK/canonical/non-zero-DH pre-checks, delegates
decapsulation + KDF to `decKdfPlug` (which returns `(Option drKeyT, (remChal', prfCache'))` so even
a `none` decapsulation answer preserves the decremented `remChal'`), and records the responder. -/
@[expose] def acceptCoreC (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getK : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getJ : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
    (getOL : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT)
    (decKdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) →
        (bEntry : Var Δ spkEntryT) →
        (hdr : Var Δ hdrT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) →
        (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))) :
    Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
      (.prod keyIndRT (hndlStateT S)) :=
  guardOnline S b fun q st =>
  letV (mkSid (hv q)) fun sid =>
  letV (eFinVal (getK (hv q))) fun kVal =>
  letV (eFinVal (getJ (hv q))) fun jVal =>
  letV (getOL (hv q)) fun olVal =>
  letV (getHdr (hv q)) fun hdr =>
  let opkIdOk : Expr pqAtomicOps _ .bool :=
    if isOpk then eOptU32Eq (hdOpkId? (hv hdr)) (.some (eU32OfNat (hv olVal)))
    else eOptU32Eq (hdOpkId? (hv hdr)) .none
  let hdrOk : Expr pqAtomicOps _ .bool :=
    .and (eU32Eq (hdSpkId (hv hdr)) (eU32OfNat (hv jVal)))
    (.and (eU32Eq (hdPqspkId (hv hdr)) (eU32OfNat (hv jVal)))
    (.and opkIdOk
    (.and (.eqN (ePbLen 32 (hdIkAPk (hv hdr))) (.nat 32))
    (.and (.eqN (ePbLen 32 (hdEkAPk (hv hdr))) (.nat 32))
    (.and (.eqN (ePbLen 1568 (hdKemCt (hv hdr))) (.nat kyberCtLen))
          (.lt (stRecvCnt (hv st)) (.nat (activeMRecv S b))))))))
  let k3 := Expr.pair (hv kVal) (.pair (hv jVal) (hv olVal))
  let usedOk : Expr pqAtomicOps _ .bool :=
    if isOpk then .not (.anyB (activeMRecv S b) (stUsedOpk (hv st)) (eNat3Eq (.var .zero) (wkE k3)))
    else .not (.anyB (activeMRecv S b) (stUsedNoOpk (hv st)) (eNat3Eq (.var .zero) (wkE k3)))
  .ite (.and hdrOk usedOk)
    (bindV (qPrim .pow8 (hdIkAPk (hv hdr))) fun ikAP8 =>
     .ite (eKoskSenderOk (activeMId S b) (activeMOn S b) (stPrins (hv st)) (stAdv (hv st)) (hv ikAP8))
       (caseOptV (.findB (activeMId S b) (stPrins (hv st)) (.eqN (.fst (.var .zero)) (wkE (hv kVal))))
          (.ret (.pair rNone (incOnState (hv st)))) fun kPair =>
        caseOptV (.findB (activeMSpk S b) (stSpks (hv st))
            (eNat2Eq (.fst (.var .zero)) (.pair (wkE (hv kVal)) (wkE (hv jVal)))))
          (.ret (.pair rNone (incOnState (hv st)))) fun bPair =>
        letV (.snd (hv bPair)) fun bEntry =>
        let opkLookup : Expr pqAtomicOps _ (.opt opkEntryT) :=
          if isOpk then
            .caseOpt (.findB (activeMOpk S b) (stOpks (hv st))
              (eNat3Eq (.fst (.var .zero))
                (.pair (wkE (hv kVal)) (.pair (wkE (hv jVal)) (wkE (hv olVal))))))
              .none
              (.ite (oeCons (.snd (.var .zero))) .none (.some (.snd (.var .zero))))
          else
            .some (.pair (eEmptyPb 32) (.pair (eEmptyPb 32) (.pair (eEmptyPb 32) (.bool false))))
        caseOptV opkLookup (.ret (.pair rNone (incOnState (hv st)))) fun oEntry =>
        let replayOk : Expr pqAtomicOps _ .bool :=
          .not (.anyB (activeMRecv S b) (stSeenTriples (hv st))
            (.and (.eqN (.fst (.var .zero)) (wkE (hv kVal)))
            (.and (eU32Eq (.fst (.snd (.var .zero))) (wkE (hdPqspkId (hv hdr))))
            (.and (eU32Eq (.fst (.snd (.snd (.var .zero)))) (wkE (hdSpkId (hv hdr))))
                  (ePbEq 32 32 (wkE (hdEkAPk (hv hdr))) (.snd (.snd (.snd (.var .zero)))))))))
        .ite replayOk
          (bindV (qPrim .isCanonical (hdEkAPk (hv hdr))) fun isCan =>
           .ite (hv isCan)
             (bindV (qPrim .x25519 (.pair (seSpkSk (hv bEntry)) (hdIkAPk (hv hdr)))) fun dh1 =>
              bindV (qPrim .x25519 (.pair (peSec (.snd (hv kPair))) (hdEkAPk (hv hdr)))) fun dh2 =>
              bindV (qPrim .x25519 (.pair (seSpkSk (hv bEntry)) (hdEkAPk (hv hdr)))) fun dh3 =>
              bindV (if isOpk then
                       bindV (qPrim .x25519 (.pair (oeOpkSk (hv oEntry)) (hdEkAPk (hv hdr)))) fun d4 =>
                       .ret (.some (hv d4))
                     else .ret .none) fun dh4? =>
              let dhOk : Expr pqAtomicOps _ .bool :=
                .and (.not (ePbEq 32 32 (hv dh1) eZero32))
                (.and (.not (ePbEq 32 32 (hv dh2) eZero32))
                (.and (.not (ePbEq 32 32 (hv dh3) eZero32))
                      (.caseOpt (hv dh4?) (.bool true) (.not (ePbEq 32 32 (.var .zero) eZero32)))))
              .ite dhOk
                (bindV (decKdfPlug (wkV st) (wkV bEntry) (wkV hdr) (wkV dh1) (wkV dh2) (wkV dh3) dh4?) fun decRes =>
                 letV (.fst (.snd (hv decRes))) fun remChal' =>
                 letV (.snd (.snd (hv decRes))) fun prfCache' =>
                 caseOptV (.fst (hv decRes))
                   (let stFail := mkState (stPrins (hv st)) (stSpks (hv st)) (stOpks (hv st)) (stAdv (hv st))
                      (stInitSess (hv st)) (stRespSess (hv st))
                      (stUsedOpk (hv st)) (stUsedNoOpk (hv st)) (stSeenTriples (hv st))
                      (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
                      (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
                      (stRecvCnt (hv st)) (hv remChal') (hv prfCache')
                    .ret (.pair rNone stFail)) fun dk =>
                 let opkP8? : Expr pqAtomicOps _ (.opt (PB 32)) :=
                   if isOpk then .some (oeOpkPkP8 (hv oEntry)) else .none
                 letV (.pair (hv ikAP8)
                        (.pair (peIkP8 (.snd (hv kPair)))
                          (.pair (seSpkPkP8 (hv bEntry))
                            (.pair opkP8?
                              (.pair (hdEkAPk (hv hdr))
                                (.pair (sePqPk (hv bEntry)) (hdKemCt (hv hdr)))))))) fun pKeys =>
                 bindV (caseOptV (.findB (activeMSend S b) (stInitSess (hv st))
                          (ePartnerKeysEq (isPKeys (.var .zero)) (wkE (hv pKeys))))
                          sampDRKey96 fun sHit => .ret (isDkRand (hv sHit))) fun drKeyRand =>
                 letV (.caseOpt (eFindHonestPrin (activeMId S b) (stPrins (hv st)) (hv ikAP8))
                        (.bool false) (.bool true)) fun senderHon =>
                 let respEntry : Expr pqAtomicOps _ (respSessT S) :=
                   .pair (.pair (hv sid) (.pair (hv senderHon) (.pair (.bool false) (.bool false))))
                     (.pair (hv pKeys) (.pair (hv dk) (hv drKeyRand)))
                 let opks' :=
                   if isOpk then
                     Expr.mapB (activeMOpk S b) (stOpks (hv st))
                       (.ite (eNat3Eq (.fst (.var .zero))
                           (.pair (wkE (hv kVal)) (.pair (wkE (hv jVal)) (wkE (hv olVal)))))
                         (.pair (.fst (.var .zero))
                           (.pair (oeOpkSk (.snd (.var .zero)))
                             (.pair (oeOpkPk (.snd (.var .zero)))
                               (.pair (oeOpkPkP8 (.snd (.var .zero))) (.bool true)))))
                         (.var .zero))
                   else stOpks (hv st)
                 let k3' := Expr.pair (hv kVal) (.pair (hv jVal) (hv olVal))
                 let uOpk' := if isOpk then .cons k3' (stUsedOpk (hv st)) else stUsedOpk (hv st)
                 let uNoOpk' := if isOpk then stUsedNoOpk (hv st) else .cons k3' (stUsedNoOpk (hv st))
                 let triple' : Expr pqAtomicOps _ seenTripleT :=
                   .pair (hv kVal) (.pair (hdPqspkId (hv hdr)) (.pair (hdSpkId (hv hdr)) (hdEkAPk (hv hdr))))
                 let st' := mkState (stPrins (hv st)) (stSpks (hv st)) opks' (stAdv (hv st))
                   (stInitSess (hv st)) (.cons respEntry (stRespSess (hv st)))
                   uOpk' uNoOpk' (.cons triple' (stSeenTriples (hv st)))
                   (stSecb (hv st)) (stBStar (hv st)) (stSStar (hv st)) (stChalIn (hv st))
                   (.add (stOnCnt (hv st)) (.nat 1)) (stSpkCnt (hv st)) (stSendCnt (hv st))
                   (.add (stRecvCnt (hv st)) (.nat 1)) (hv remChal') (hv prfCache')
                 .ret (.pair (.ite (hv senderHon) rAcceptFresh (rDrKey (hv dk))) st'))
                (.ret (.pair rNone (incOnState (hv st)))))
             (.ret (.pair rNone (incOnState (hv st)))))
          (.ret (.pair rNone (incOnState (hv st)))))
       (.ret (.pair rNone (incOnState (hv st)))))
    (.ret (.pair rNone (incOnState (hv st))))

end SharedArms

/-! ## §5. Active KEM IND-CCA2 Reduction (`hndlKemCcaActiveRed`) -/

section KemCcaRed

/-- `init` phase for `hndlKemCcaActiveRed`: samples `(secb, bStar, sStar)`, stores `(pkStar, ctStar, ssStar)`,
and initializes `remChal := hndlKemDecQueryBudget S b`. -/
@[expose] def hndlKemCcaInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqKemCcaIface [kemChalInT] (.prod .unit (hndlStateT S)) :=
  let chal : Var [kemChalInT] kemChalInT := .zero
  bindV sampBool fun secb =>
  bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
  bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
  let st0 := mkState (S := S) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    (hv secb) (hv bStar) (hv sStar) (hv chal)
    (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat (hndlKemDecQueryBudget S b)) .nil
  .ret (.pair .unit st0)

/-- KEM-CCA initiate KDF plug: embeds `firstSlotBelow (bStar * M_send + sStar + 1)` on honest bundles. -/
@[expose] def kemCcaInitPlug (S : Setup) (b : QueryBudget)
    {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ bundleT)
    (dh1 dh2 dh3 : Var Δ (PB 32)) (dh4? : Var Δ (.opt (PB 32))) :
    Comp pqAtomicOps pqKemCcaIface Δ
      (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))) :=
  caseOptV (.findB (activeMSpk S b) (stSpks (hv st))
      (ePbEq 1568 1568 (wkE (buPqspkB (hv bu))) (sePqPk (.snd (.var .zero)))))
    (bindV sampBytes32 fun coins =>
     bindV (qPrim .kemEncaps (.pair (buPqspkB (hv bu)) (hv coins))) fun enc? =>
     caseOptV (hv enc?) (.ret .none) fun p =>
     letV (.fst (hv p)) fun ss =>
     bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
     .ret (.some (.pair (.snd (hv p)) (.pair (hv dk) (.pair (stRemChal (hv st)) (stPrfCache (hv st)))))))
    fun bHit =>
    letV (.snd (hv bHit)) fun bE =>
    caseOptV (.findB (activeMSend S b) (seSlots (hv bE)) (.eqN (ksSIdx (.var .zero)) (wkE (stSendCnt (hv st)))))
      (.ret .none) fun slot =>
    letV (ksCt (hv slot)) fun ct =>
    let kCutoff : Expr pqAtomicOps _ .nat :=
      .add (.add (.mulK (activeMSend S b) (stBStar (hv st))) (stSStar (hv st))) (.nat 1)
    letV (.caseOpt (eFirstSlotBelow (activeMSend S b) (seSlots (hv bE)) (seBIdx (hv bE)) kCutoff (hv ct))
           (ksSs0 (hv slot)) (ksRandSs (.var .zero))) fun ss =>
    bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
    .ret (.some (.pair (hv ct) (.pair (hv dk) (.pair (stRemChal (hv st)) (stPrfCache (hv st))))))

/-- KEM-CCA accept decapsulation + KDF plug: routes non-replaced ciphertexts on `bStar` through the
challenger decapsulation oracle `.inr ()` (guarded by `remChal > 0`). -/
@[expose] def kemCcaDecPlug (S : Setup) (b : QueryBudget)
    {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bEntry : Var Δ spkEntryT) (hdr : Var Δ hdrT)
    (dh1 dh2 dh3 : Var Δ (PB 32)) (dh4? : Var Δ (.opt (PB 32))) :
    Comp pqAtomicOps pqKemCcaIface Δ
      (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))) :=
  let kCutoff : Expr pqAtomicOps Δ .nat :=
    .add (.add (.mulK (activeMSend S b) (stBStar (hv st))) (stSStar (hv st))) (.nat 1)
  caseOptV (eFirstSlotBelow (activeMSend S b) (seSlots (hv bEntry)) (seBIdx (hv bEntry)) kCutoff (hdKemCt (hv hdr)))
    (.ite (.eqN (seBIdx (hv bEntry)) (stBStar (hv st)))
      (.ite (.lt (.nat 0) (stRemChal (hv st)))
        (letV (.sub (stRemChal (hv st)) (.nat 1)) fun rem' =>
         bindV (.query (I := pqKemCcaIface) (.inr ()) (hdKemCt (hv hdr))) fun ss? =>
         caseOptV (hv ss?)
           (.ret (.pair .none (.pair (hv rem') (stPrfCache (hv st))))) fun ss =>
         bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
         .ret (.pair (.some (hv dk)) (.pair (hv rem') (stPrfCache (hv st)))))
        (.ret (.pair .none (.pair (stRemChal (hv st)) (stPrfCache (hv st))))))
      (bindV (qPrim .kemDecaps (.pair (sePqSk (hv bEntry)) (hdKemCt (hv hdr)))) fun ss? =>
       caseOptV (hv ss?)
         (.ret (.pair .none (.pair (stRemChal (hv st)) (stPrfCache (hv st))))) fun ss =>
       bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
       .ret (.pair (.some (hv dk)) (.pair (stRemChal (hv st)) (stPrfCache (hv st)))))) fun slotHit =>
  letV (ksRandSs (hv slotHit)) fun ss =>
  bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
  .ret (.pair (.some (hv dk)) (.pair (stRemChal (hv st)) (stPrfCache (hv st))))

/-- `handle` phase for `hndlKemCcaActiveRed`. -/
@[expose] def hndlKemCcaHandleC (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    Comp pqAtomicOps pqKemCcaIface [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b)
    (corruptIKArm S b)
    (genSpkArm S b true)
    (genOPKArm S b)
    (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
      (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b))
    (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
      (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b))
    (acceptCoreC S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b))
    (acceptCoreC S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b))
    (testSessionArm S b)
    (roQueryArm S roMode)
    (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b)
    (registerKeyArm S b)
    (revealSpkSkArm S b)

/-- **Active creation-order native `pqAtomicOps` KEM IND-CCA2 reduction (`hndlKemCcaActiveRed`).** -/
@[expose] def hndlKemCcaActiveRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqKemCcaIface (keyIndSpec S) (pqKeyIndCodec S)
      kemChalInT .unit .bool .bool where
  σ := hndlStateT S
  init := hndlKemCcaInitC S b
  handle := hndlKemCcaHandleC S b roMode allowRevealDh
  finish := hndlFinishC S b hybridCheck

end KemCcaRed

/-! ## §6. Active Standard-Model HKDF-PRF Reduction (`hndlHkdfPrfActiveRed`) -/

section HkdfPrfRed

/-- `init` phase for `hndlHkdfPrfActiveRed`: samples `(secb, bStar, sStar)` and initializes
`remChal := hndlHkdfPrfQueryBudget S b`. -/
@[expose] def hndlHkdfPrfInitC (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqHkdfPrfIface [.unit] (.prod .unit (hndlStateT S)) :=
  bindV sampBool fun secb =>
  bindV (sampIndex (max (activeMSpk S b) 1)) fun bStar =>
  bindV (sampIndex (max (activeMSend S b) 1)) fun sStar =>
  let dummyChal : Expr pqAtomicOps _ kemChalInT :=
    .pair (eEmptyPb 1568) (.pair (eEmptyPb 1568) (eEmptyPb 32))
  let st0 := mkState (S := S) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    (hv secb) (hv bStar) (hv sStar) dummyChal
    (.nat 0) (.nat 0) (.nat 0) (.nat 0) (.nat (hndlHkdfPrfQueryBudget S b)) .nil
  .ret (.pair .unit st0)

/-- Evaluates the HKDF-PRF hybrid step for honest slot `(bIdx, sMin, randSs)` and DH inputs
`(dh1, dh2, dh3, dh4?)`:
- `pairIdx < kStar` ⇒ lazy random function in `prfCache`
- `pairIdx == kStar` ⇒ challenger `hkdfPrf` oracle (guarded by `remChal > 0`)
- `pairIdx > kStar` ⇒ concrete `P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs)` -/
@[expose] def evalSlotKdfPrfC (S : Setup) (b : QueryBudget)
    {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S))
    (bIdx sMin : Var Δ .nat) (randSs dh1 dh2 dh3 : Var Δ (PB 32))
    (dh4? : Var Δ (.opt (PB 32))) :
    Comp pqAtomicOps pqHkdfPrfIface Δ
      (.prod drKeyT (.prod .nat (.list prfCacheEntryT))) :=
  let pairIdx : Expr pqAtomicOps Δ .nat := .add (.mulK (activeMSend S b) (hv bIdx)) (hv sMin)
  let kStar : Expr pqAtomicOps Δ .nat := .add (.mulK (activeMSend S b) (stBStar (hv st))) (stSStar (hv st))
  .ite (.lt pairIdx kStar)
    (caseOptV (eFindPrfCache (activeMSess S b) (stPrfCache (hv st))
        (hv bIdx) (hv sMin) (hv dh1) (hv dh2) (hv dh3) (hv dh4?))
      (bindV sampDRKey96 fun dk =>
       let entry : Expr pqAtomicOps _ prfCacheEntryT :=
         .pair (.pair (hv bIdx) (hv sMin))
           (.pair (.pair (hv dh1) (.pair (hv dh2) (.pair (hv dh3) (hv dh4?)))) (hv dk))
       .ret (.pair (hv dk) (.pair (stRemChal (hv st)) (.cons entry (stPrfCache (hv st))))))
      fun hit =>
      .ret (.pair (hv hit) (.pair (stRemChal (hv st)) (stPrfCache (hv st)))))
    (.ite (.eqN pairIdx kStar)
      (.ite (.lt (.nat 0) (stRemChal (hv st)))
        (letV (.sub (stRemChal (hv st)) (.nat 1)) fun rem' =>
         bindV (caseOptV (hv dh4?)
           (.query (I := pqHkdfPrfIface) (.inr false)
             (.pair (pqOp .pbytesToBv256 (hv dh1))
               (.pair (pqOp .pbytesToBv256 (hv dh2)) (pqOp .pbytesToBv256 (hv dh3)))))
           fun dh4 =>
           .query (I := pqHkdfPrfIface) (.inr true)
             (.pair (pqOp .pbytesToBv256 (hv dh1))
               (.pair (pqOp .pbytesToBv256 (hv dh2))
                 (.pair (pqOp .pbytesToBv256 (hv dh3)) (pqOp .pbytesToBv256 (hv dh4)))))) fun dk =>
         .ret (.pair (hv dk) (.pair (hv rem') (stPrfCache (hv st)))))
        (bindV (deriveRealHkdfC dh1 dh2 dh3 randSs dh4?) fun dk =>
         .ret (.pair (hv dk) (.pair (stRemChal (hv st)) (stPrfCache (hv st))))))
      (bindV (deriveRealHkdfC dh1 dh2 dh3 randSs dh4?) fun dk =>
       .ret (.pair (hv dk) (.pair (stRemChal (hv st)) (stPrfCache (hv st))))))

/-- HKDF-PRF initiate KDF plug: routes honest bundles through `eFirstSlot` + `evalSlotKdfPrfC`. -/
@[expose] def hkdfPrfInitPlug (S : Setup) (b : QueryBudget)
    {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ bundleT)
    (dh1 dh2 dh3 : Var Δ (PB 32)) (dh4? : Var Δ (.opt (PB 32))) :
    Comp pqAtomicOps pqHkdfPrfIface Δ
      (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))) :=
  caseOptV (.findB (activeMSpk S b) (stSpks (hv st))
      (ePbEq 1568 1568 (wkE (buPqspkB (hv bu))) (sePqPk (.snd (.var .zero)))))
    (bindV sampBytes32 fun coins =>
     bindV (qPrim .kemEncaps (.pair (buPqspkB (hv bu)) (hv coins))) fun enc? =>
     caseOptV (hv enc?) (.ret .none) fun p =>
     letV (.fst (hv p)) fun ss =>
     bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
     .ret (.some (.pair (.snd (hv p)) (.pair (hv dk) (.pair (stRemChal (hv st)) (stPrfCache (hv st)))))))
    fun bHit =>
    letV (.snd (hv bHit)) fun bE =>
    caseOptV (.findB (activeMSend S b) (seSlots (hv bE)) (.eqN (ksSIdx (.var .zero)) (wkE (stSendCnt (hv st)))))
      (.ret .none) fun slot =>
    letV (ksCt (hv slot)) fun ct =>
    caseOptV (eFirstSlot (activeMSend S b) (seSlots (hv bE)) (hv ct))
      (.ret .none) fun slotMin =>
    letV (seBIdx (hv bE)) fun bIdx =>
    letV (ksSIdx (hv slotMin)) fun sMin =>
    letV (ksRandSs (hv slotMin)) fun randSs =>
    bindV (evalSlotKdfPrfC S b (wkV st) (wkV bIdx) (wkV sMin) randSs (wkV dh1) (wkV dh2) (wkV dh3) (wkV dh4?)) fun res =>
    .ret (.some (.pair (hv ct) (hv res)))

/-- HKDF-PRF accept decapsulation + KDF plug: routes matching ciphertexts through `eFirstSlot` +
`evalSlotKdfPrfC` and non-matching ciphertexts through `kemDecaps` + `hkdfDerive96`. -/
@[expose] def hkdfPrfDecPlug (S : Setup) (b : QueryBudget)
    {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bEntry : Var Δ spkEntryT) (hdr : Var Δ hdrT)
    (dh1 dh2 dh3 : Var Δ (PB 32)) (dh4? : Var Δ (.opt (PB 32))) :
    Comp pqAtomicOps pqHkdfPrfIface Δ
      (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))) :=
  caseOptV (eFirstSlot (activeMSend S b) (seSlots (hv bEntry)) (hdKemCt (hv hdr)))
    (bindV (qPrim .kemDecaps (.pair (sePqSk (hv bEntry)) (hdKemCt (hv hdr)))) fun ss? =>
     caseOptV (hv ss?)
       (.ret (.pair .none (.pair (stRemChal (hv st)) (stPrfCache (hv st))))) fun ss =>
     bindV (deriveRealHkdfC (wkV dh1) (wkV dh2) (wkV dh3) ss (wkV dh4?)) fun dk =>
     .ret (.pair (.some (hv dk)) (.pair (stRemChal (hv st)) (stPrfCache (hv st))))) fun slotMin =>
  letV (seBIdx (hv bEntry)) fun bIdx =>
  letV (ksSIdx (hv slotMin)) fun sMin =>
  letV (ksRandSs (hv slotMin)) fun randSs =>
  bindV (evalSlotKdfPrfC S b (wkV st) (wkV bIdx) (wkV sMin) randSs (wkV dh1) (wkV dh2) (wkV dh3) (wkV dh4?)) fun res =>
  .ret (.pair (.some (.fst (hv res))) (.snd (hv res)))

/-- `handle` phase for `hndlHkdfPrfActiveRed`. -/
@[expose] def hndlHkdfPrfHandleC (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    Comp pqAtomicOps pqHkdfPrfIface [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b)
    (corruptIKArm S b)
    (genSpkArm S b false)
    (genOPKArm S b)
    (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
      (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b))
    (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
      (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b))
    (acceptCoreC S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b))
    (acceptCoreC S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
      (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b))
    (testSessionArm S b)
    (roQueryArm S roMode)
    (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b)
    (registerKeyArm S b)
    (revealSpkSkArm S b)

/-- **Active creation-order native `pqAtomicOps` standard-model HKDF-PRF reduction (`hndlHkdfPrfActiveRed`).** -/
@[expose] def hndlHkdfPrfActiveRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqHkdfPrfIface (keyIndSpec S) (pqKeyIndCodec S)
      .unit .unit .bool .bool where
  σ := hndlStateT S
  init := hndlHkdfPrfInitC S b
  handle := hndlHkdfPrfHandleC S b roMode allowRevealDh
  finish := hndlFinishC S b hybridCheck

end HkdfPrfRed

/-! ## §7. Static Compilation Certificates (`redOpsB`, `RedQueriesIn`, `compKSB`, `compLitW`) -/

section StaticCerts

open OracleSpec
open _root_.ReductionDsl (Iface Ops Sig)

/-! ### 7.1. Single-pass combined static checker (`opsB` + `QueriesIn` + `compKSB`) -/

private theorem exprOpsB_rename (p : AtomicPureOp → Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprOpsB p (exprRename ξ e) = exprOpsB p e := by
  induction e <;> intro Δ ξ <;> simp only [exprRename, exprOpsB, *]

private theorem compOpsB_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : AtomicPureOp → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compOpsB p (compRename ξ c) = compOpsB p c := by
  induction c <;> intro Δ ξ <;> simp only [compRename, compOpsB, exprOpsB_rename, *]

private theorem compOpsB_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : AtomicPureOp → Bool) (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprOpsB p qE = true)
    (h1 : compOpsB p a1 = true) (h2 : compOpsB p a2 = true)
    (h3 : compOpsB p a3 = true) (h4 : compOpsB p a4 = true)
    (h5 : compOpsB p a5 = true) (h6 : compOpsB p a6 = true)
    (h7 : compOpsB p a7 = true) (h8 : compOpsB p a8 = true)
    (h9 : compOpsB p a9 = true) (h10 : compOpsB p a10 = true)
    (h11 : compOpsB p a11 = true) (h12 : compOpsB p a12 = true)
    (h13 : compOpsB p a13 = true) (h14 : compOpsB p a14 = true) :
    compOpsB p (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp only [dispatchKeyIndQ, compOpsB, exprOpsB, Expr.v0, compOpsB_rename,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, Bool.and_self]

@[expose] def compQueriesInB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => u g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQueriesInB u c && compQueriesInB u k
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => compQueriesInB u body

private theorem queriesIn_of_compQueriesInB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (U : I.Tag → Prop) (u : I.Tag → Bool) (hu : ∀ g, u g = true → U g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t)
    (h : compQueriesInB u cm = true) : QueriesIn U cm := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g _ => exact hu g h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesInB, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem compQueriesInB_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQueriesInB u (compRename ξ c) = compQueriesInB u c := by
  induction c <;> intro Δ ξ <;> simp only [compRename, compQueriesInB, *]

private theorem compQueriesInB_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (h1 : compQueriesInB u a1 = true) (h2 : compQueriesInB u a2 = true)
    (h3 : compQueriesInB u a3 = true) (h4 : compQueriesInB u a4 = true)
    (h5 : compQueriesInB u a5 = true) (h6 : compQueriesInB u a6 = true)
    (h7 : compQueriesInB u a7 = true) (h8 : compQueriesInB u a8 = true)
    (h9 : compQueriesInB u a9 = true) (h10 : compQueriesInB u a10 = true)
    (h11 : compQueriesInB u a11 = true) (h12 : compQueriesInB u a12 = true)
    (h13 : compQueriesInB u a13 = true) (h14 : compQueriesInB u a14 = true) :
    compQueriesInB u (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp only [dispatchKeyIndQ, compQueriesInB, compQueriesInB_rename,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, Bool.and_self]

@[expose] def canonAuthPTagTightB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) => m == tightWidths.sig
  | .inl (.sigVerify m) => m == tightWidths.sig
  | .inl (.hkdfDerive96 m) => m == tightWidths.hkdf
  | _ => false

private theorem canonAuthPTag_of_B (t : AuthPTag) (h : canonAuthPTagTightB t = true) :
    CanonAuthPTag tightWidths t := by
  rcases t with t | t
  · cases t <;> simp [canonAuthPTagTightB, CanonAuthPTag] at h ⊢ <;> exact h
  · simp [canonAuthPTagTightB] at h

@[expose] def canonChalTagB (C : ChallengerOracle) : (pqAuthChalIface C).Tag → Bool
  | .inl t => canonAuthPTagTightB t
  | .inr _ => true

private theorem canonKemCcaTag_of_B (g : pqKemCcaIface.Tag)
    (h : canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle g = true) :
    CanonKemCcaTag tightWidths g := by
  rcases g with t | ⟨⟩
  · exact canonAuthPTag_of_B t h
  · trivial

private theorem canonHkdfPrfTag_of_B (g : pqHkdfPrfIface.Tag)
    (h : canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle g = true) :
    CanonHkdfPrfTag tightWidths g := by
  rcases g with t | _
  · exact canonAuthPTag_of_B t h
  · trivial

/-- Single-pass `Expr` static certificate: `(exprOpsB pqMFOpB e, exprKS e)`. -/
private def exprCert : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool × KStats
  | _, _, .var _ => (true, ⟨1, 6, 0, 0, 0⟩)
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => (true, ⟨1, 4, 0, 0, 0⟩)
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oa && ob, ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 10, 0, 0, sa.opW + sb.opW⟩)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      let (oa, sa) := exprCert a; (oa, ⟨1 + sa.nodes, sa.len + 8, 0, 0, sa.opW⟩)
  | _, _, .lt a b =>
      let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oa && ob, ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 11, 0, 0, sa.opW + sb.opW⟩)
  | _, _, .eqN a b =>
      let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oa && ob, ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 15, 0, 0, sa.opW + sb.opW⟩)
  | _, _, .ite c a b =>
      let (oc, sc) := exprCert c; let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oc && (oa && ob), ⟨1 + sc.nodes + sa.nodes + sb.nodes, sc.len + sa.len + sb.len + 6, 0, 0,
        sc.opW + sa.opW + sb.opW⟩)
  | _, _, .pair a b =>
      let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oa && ob, ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 18, 0, 0, sa.opW + sb.opW⟩)
  | _, _, .fst a | _, _, .snd a =>
      let (oa, sa) := exprCert a; (oa, ⟨1 + sa.nodes, sa.len + 9, 0, 0, sa.opW⟩)
  | _, _, .inl a | _, _, .inr a | _, _, .some a =>
      let (oa, sa) := exprCert a; (oa, ⟨1 + sa.nodes, sa.len + 16, 0, 0, sa.opW⟩)
  | _, _, .caseOpt e n s =>
      let (oe, se) := exprCert e; let (on_, sn) := exprCert n; let (os, ss) := exprCert s
      (oe && (on_ && os), ⟨1 + se.nodes + sn.nodes + ss.nodes, se.len + sn.len + ss.len + 21, 0, 0,
        se.opW + sn.opW + ss.opW⟩)
  | _, _, .caseSum e l r =>
      let (oe, se) := exprCert e; let (ol, sl) := exprCert l; let (or_, sr) := exprCert r
      (oe && (ol && or_), ⟨1 + se.nodes + sl.nodes + sr.nodes, se.len + sl.len + sr.len + 39, 0, 0,
        se.opW + sl.opW + sr.opW⟩)
  | _, _, .letE x b =>
      let (ox, sx) := exprCert x; let (ob, sb) := exprCert b
      (ox && ob, ⟨1 + sx.nodes + sb.nodes, sx.len + sb.len + 6, 0, 0, sx.opW + sb.opW⟩)
  | _, _, .op o a =>
      let (oa, sa) := exprCert a
      (pqMFOpB o && oa,
       ⟨1 + sa.nodes,
        sa.len + (if Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op o then 48 else 98),
        0, 0, 1954 + sa.opW⟩)
  | _, _, .nil => (true, ⟨1, 11, 0, 0, 0⟩)
  | _, _, .cons x l =>
      let (ox, sx) := exprCert x; let (ol, sl) := exprCert l
      (ox && ol, ⟨1 + sx.nodes + sl.nodes, sx.len + sl.len + 28, 0, 0, sx.opW + sl.opW⟩)
  | _, _, .len l => let (ol, sl) := exprCert l; (ol, ⟨1 + sl.nodes, sl.len + 5, 0, 0, sl.opW⟩)
  | _, _, .take n l =>
      let (on_, sn) := exprCert n; let (ol, sl) := exprCert l
      (on_ && ol, ⟨1 + sn.nodes + sl.nodes, sn.len + sl.len + 19, 0, 0, sn.opW + sl.opW⟩)
  | _, _, .appendL _ a b =>
      let (oa, sa) := exprCert a; let (ob, sb) := exprCert b
      (oa && ob, ⟨1 + sa.nodes + sb.nodes, sa.len + sb.len + 37, 0, 0, sa.opW + sb.opW⟩)
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q =>
      let (ol, sl) := exprCert l; let (oq, sq) := exprCert q
      (ol && oq, ⟨1 + sl.nodes + sq.nodes, sl.len + sq.len + 98, 0, 0, sl.opW + sq.opW⟩)
  | _, _, .foldrB _ l z f =>
      let (ol, sl) := exprCert l; let (oz, sz) := exprCert z; let (of_, sf) := exprCert f
      (ol && (oz && of_), ⟨1 + sl.nodes + sz.nodes + sf.nodes, sl.len + sz.len + sf.len + 98, 0, 0,
        sl.opW + sz.opW + sf.opW⟩)
  | _, _, .tconst a => let (oa, sa) := exprCert a; (oa, ⟨1 + sa.nodes, sa.len + 13, 0, 0, sa.opW⟩)
  | _, _, .tget m i =>
      let (om, sm) := exprCert m; let (oi, si) := exprCert i
      (om && oi, ⟨1 + sm.nodes + si.nodes, sm.len + si.len + 26, 0, 0, sm.opW + si.opW⟩)
  | _, _, .tset m i a =>
      let (om, sm) := exprCert m; let (oi, si) := exprCert i; let (oa, sa) := exprCert a
      (om && (oi && oa), ⟨1 + sm.nodes + si.nodes + sa.nodes, sm.len + si.len + sa.len + 52, 0, 0,
        sm.opW + si.opW + sa.opW⟩)

/-- Single-pass `Comp` static certificate: `(compOpsB pqMFOpB c, compQueriesInB u c, compKS c)`. -/
private def compCert {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps I Γ t → Bool × Bool × KStats
  | _, _, .ret e =>
      let (oe, se) := exprCert e; (oe, true, ⟨1 + se.nodes, se.len, 0, 0, se.opW⟩)
  | _, _, .bind c k =>
      let (oc, qc, sc) := compCert u c; let (ok, qk, sk) := compCert u k
      (oc && ok, qc && qk, ⟨1 + sc.nodes + sk.nodes, sc.len + sk.len + 6,
        sc.samps + sk.samps, sc.qrys + sk.qrys, sc.opW + sk.opW⟩)
  | _, _, .ite b c d =>
      let (ob, sb) := exprCert b; let (oc, qc, sc) := compCert u c; let (od, qd, sd) := compCert u d
      (ob && (oc && od), qc && qd, ⟨1 + sb.nodes + sc.nodes + sd.nodes,
        sb.len + sc.len + sd.len + 6, sc.samps + sd.samps, sc.qrys + sd.qrys,
        sb.opW + sc.opW + sd.opW⟩)
  | _, _, .caseOpt e n s =>
      let (oe, se) := exprCert e; let (on_, qn, sn) := compCert u n; let (os, qs, ss) := compCert u s
      (oe && (on_ && os), qn && qs, ⟨1 + se.nodes + sn.nodes + ss.nodes,
        se.len + sn.len + ss.len + 21, sn.samps + ss.samps, sn.qrys + ss.qrys,
        se.opW + sn.opW + ss.opW⟩)
  | _, _, .caseSum e l r =>
      let (oe, se) := exprCert e; let (ol, ql, sl) := compCert u l; let (or_, qr, sr) := compCert u r
      (oe && (ol && or_), ql && qr, ⟨1 + se.nodes + sl.nodes + sr.nodes,
        se.len + sl.len + sr.len + 39, sl.samps + sr.samps, sl.qrys + sr.qrys,
        se.opW + sl.opW + sr.opW⟩)
  | _, _, .sample _ e =>
      let (oe, se) := exprCert e; (oe, true, ⟨1 + se.nodes, se.len + 47, 1, 0, se.opW⟩)
  | _, _, .query g e =>
      let (oe, se) := exprCert e; (oe, u g, ⟨1 + se.nodes, se.len + 725, 0, 1, se.opW⟩)
  | _, _, .iter _ e b =>
      let (oe, se) := exprCert e; let (ob, qb, sb) := compCert u b
      (oe && ob, qb, ⟨1 + se.nodes + sb.nodes, se.len + sb.len + 28, sb.samps, sb.qrys,
        se.opW + sb.opW⟩)
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      let (oe, se) := exprCert e; let (ob, qb, sb) := compCert u b
      (oe && ob, qb, ⟨1 + se.nodes + sb.nodes, se.len + sb.len + 52, sb.samps, sb.qrys,
        se.opW + sb.opW⟩)
  | _, _, .consumeFirstM _ l p mk =>
      let (ol, sl) := exprCert l; let (op_, qp, sp) := compCert u p; let (om, sm) := exprCert mk
      (ol && (op_ && om), qp, ⟨1 + sl.nodes + sp.nodes + sm.nodes,
        sl.len + sp.len + sm.len + 104, sp.samps, sp.qrys, sl.opW + sp.opW + sm.opW⟩)
  | _, _, .foldM _ l z f =>
      let (ol, sl) := exprCert l; let (oz, sz) := exprCert z; let (of_, qf, sf) := compCert u f
      (ol && (oz && of_), qf, ⟨1 + sl.nodes + sz.nodes + sf.nodes,
        sl.len + sz.len + sf.len + 47, sf.samps, sf.qrys, sl.opW + sz.opW + sf.opW⟩)

private theorem exprCert_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    exprCert e = (exprOpsB pqMFOpB e, Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.exprKS e) := by
  induction e <;>
    simp only [exprCert, exprOpsB, Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.exprKS, *]

private theorem compCert_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    compCert u c = (compOpsB pqMFOpB c, compQueriesInB u c, compKS c) := by
  induction c <;>
    simp only [compCert, compOpsB, compQueriesInB, compKS, exprCert_eq, *]

private def fastLe (a b : ℕ) : Bool := Nat.beq (a - b) 0

private theorem fastLe_eq_ble (a b : ℕ) : fastLe a b = Nat.ble a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastLe, Nat.beq_eq, Nat.ble_eq]
  exact Nat.sub_eq_zero_iff_le

private def fastKStatsLeB (a b : KStats) : Bool :=
  fastLe a.nodes b.nodes && fastLe a.len b.len &&
    fastLe a.samps b.samps && fastLe a.qrys b.qrys && fastLe a.opW b.opW

private theorem kStats_leB_of_fast {a b : KStats} (h : fastKStatsLeB a b = true) : a.leB b = true := by
  simpa only [fastKStatsLeB, KStats.leB, fastLe_eq_ble] using h

private def compCertB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (u : I.Tag → Bool) (B : KStats) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : Bool :=
  let (o, q, s) := compCert u c
  o && q && fastKStatsLeB s B

private theorem unpack_compCertB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {u : I.Tag → Bool} {B : KStats} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} (h : compCertB u B c = true) :
    compOpsB pqMFOpB c = true ∧ compQueriesInB u c = true ∧ compKSB B c = true := by
  simp only [compCertB, compCert_eq, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, kStats_leB_of_fast h.2⟩

private theorem exprCert_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    exprCert (exprRename ξ e) = exprCert e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | and _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [exprRename, exprCert, iha, ihb]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
      simp only [exprRename, exprCert, iha]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [exprRename, exprCert, ihc, iha, ihb]

private def EC (n l o : ℕ) (r : Bool × KStats) : Prop :=
  r.1 = true ∧ r.2.nodes ≤ n ∧ r.2.len ≤ l ∧ r.2.opW ≤ o

private def CC (n l s q o : ℕ) (r : Bool × Bool × KStats) : Prop :=
  r.1 = true ∧ r.2.1 = true ∧ r.2.2.nodes ≤ n ∧ r.2.2.len ≤ l ∧
    r.2.2.samps ≤ s ∧ r.2.2.qrys ≤ q ∧ r.2.2.opW ≤ o

private theorem cc_to_certB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {u : I.Tag → Bool} {B : KStats} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {n l s q o : ℕ}
    (h : CC n l s q o (compCert u c))
    (hn : n ≤ B.nodes := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (hl : l ≤ B.len := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (hs : s ≤ B.samps := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (hq : q ≤ B.qrys := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (ho : o ≤ B.opW := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega) :
    compCertB u B c = true := by
  dsimp only [compCertB]
  rcases hc : compCert u c with ⟨op, qr, ks⟩
  rw [hc] at h; dsimp only [CC] at h
  simp only [h.1, h.2.1, fastKStatsLeB, fastLe_eq_ble, Bool.true_and, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨⟨h.2.2.1.trans hn, h.2.2.2.1.trans hl⟩, h.2.2.2.2.1.trans hs⟩, h.2.2.2.2.2.1.trans hq⟩,
    h.2.2.2.2.2.2.trans ho⟩

private theorem ec_mono {n1 l1 o1 n2 l2 o2 : ℕ} {r : Bool × KStats}
    (h : EC n1 l1 o1 r)
    (hn : n1 ≤ n2 := by (try dsimp only [exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (hl : l1 ≤ l2 := by (try dsimp only [exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega)
    (ho : o1 ≤ o2 := by (try dsimp only [exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> omega) :
    EC n2 l2 o2 r :=
  ⟨h.1, h.2.1.trans hn, h.2.2.1.trans hl, h.2.2.2.trans ho⟩

private theorem cc_mono {n1 l1 s1 q1 o1 n2 l2 s2 q2 o2 : ℕ} {r : Bool × Bool × KStats}
    (h : CC n1 l1 s1 q1 o1 r)
    (hn : n1 ≤ n2 := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> first | omega | decide)
    (hl : l1 ≤ l2 := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> first | omega | decide)
    (hs : s1 ≤ s2 := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> first | omega | decide)
    (hq : q1 ≤ q2 := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> first | omega | decide)
    (ho : o1 ≤ o2 := by (try dsimp only [compCert, exprCert, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try split_ifs) <;> first | omega | decide) :
    CC n2 l2 s2 q2 o2 r :=
  ⟨h.1, h.2.1, h.2.2.1.trans hn, h.2.2.2.1.trans hl, h.2.2.2.2.1.trans hs,
   h.2.2.2.2.2.1.trans hq, h.2.2.2.2.2.2.trans ho⟩

private theorem ec_of_eq {n l o : ℕ} {r : Bool × KStats}
    (h : r = (true, ⟨n, l, 0, 0, o⟩)) : EC n l o r := by
  rw [h]; exact ⟨rfl, le_rfl, le_rfl, le_rfl⟩

private theorem ec_wkE {Γ : List (Ty pqAtomicSig)} {σ τ : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ τ}
    {n l o : ℕ} (h : EC n l o (exprCert e)) : EC n l o (exprCert (wkE (σ := σ) e)) := by
  simpa only [wkE, exprCert_rename] using h

private theorem ec_add {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .nat}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 10) (oa + ob) (exprCert (.add a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_sub {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .nat}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 10) (oa + ob) (exprCert (.sub a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_and {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .bool}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 10) (oa + ob) (exprCert (.and a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_mulK {Γ : List (Ty pqAtomicSig)} {k : ℕ} {a : Expr pqAtomicOps Γ .nat}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 8) oa (exprCert (.mulK k a)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 8, ha.2.2.2⟩
private theorem ec_not {Γ : List (Ty pqAtomicSig)} {a : Expr pqAtomicOps Γ .bool}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 8) oa (exprCert (.not a)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 8, ha.2.2.2⟩
private theorem ec_lt {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .nat}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 11) (oa + ob) (exprCert (.lt a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_eqN {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .nat}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 15) (oa + ob) (exprCert (.eqN a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_ite {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Expr pqAtomicOps Γ .bool} {a b : Expr pqAtomicOps Γ t}
    {nc lc oc na la oa nb lb ob : ℕ}
    (hc : EC nc lc oc (exprCert c)) (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + nc + na + nb) (lc + la + lb + 6) (oc + oa + ob) (exprCert (.ite c a b)) := by
  dsimp only [exprCert]; rcases h0 : exprCert c with ⟨_, _⟩; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h0] at hc; rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at hc ha hb ⊢
  exact ⟨by rw [hc.1, ha.1, hb.1]; rfl, by omega, by omega, by omega⟩
private theorem ec_pair {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {a : Expr pqAtomicOps Γ t} {b : Expr pqAtomicOps Γ u}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + na + nb) (la + lb + 18) (oa + ob) (exprCert (.pair a b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at ha; rw [h2] at hb; dsimp only [EC] at ha hb ⊢
  exact ⟨by rw [ha.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add ha.2.2.2 hb.2.2.2⟩
private theorem ec_fst {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {a : Expr pqAtomicOps Γ (.prod t u)}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 9) oa (exprCert (.fst a)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 9, ha.2.2.2⟩
private theorem ec_snd {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {a : Expr pqAtomicOps Γ (.prod t u)}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 9) oa (exprCert (.snd a)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 9, ha.2.2.2⟩
private theorem ec_inl {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {a : Expr pqAtomicOps Γ t}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 16) oa (exprCert (.inl a : Expr pqAtomicOps Γ (.sum t u))) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 16, ha.2.2.2⟩
private theorem ec_inr {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {a : Expr pqAtomicOps Γ u}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 16) oa (exprCert (.inr a : Expr pqAtomicOps Γ (.sum t u))) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 16, ha.2.2.2⟩
private theorem ec_some {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {a : Expr pqAtomicOps Γ t}
    {na la oa : ℕ} (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + 16) oa (exprCert (.some a)) := by
  dsimp only [exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨ha.1, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 16, ha.2.2.2⟩
private theorem ec_caseOpt {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt t)} {n_ : Expr pqAtomicOps Γ u} {s : Expr pqAtomicOps (t :: Γ) u}
    {ne le oe nn ln on_ ns ls os : ℕ}
    (he : EC ne le oe (exprCert e)) (hn : EC nn ln on_ (exprCert n_)) (hs : EC ns ls os (exprCert s)) :
    EC (1 + ne + nn + ns) (le + ln + ls + 21) (oe + on_ + os) (exprCert (.caseOpt e n_ s)) := by
  dsimp only [exprCert]; rcases h0 : exprCert e with ⟨_, _⟩; rcases h1 : exprCert n_ with ⟨_, _⟩; rcases h2 : exprCert s with ⟨_, _⟩
  rw [h0] at he; rw [h1] at hn; rw [h2] at hs; dsimp only [EC] at he hn hs ⊢
  exact ⟨by rw [he.1, hn.1, hs.1]; rfl, by omega, by omega, by omega⟩
private theorem ec_caseSum {Γ : List (Ty pqAtomicSig)} {t u v : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum t u)} {l : Expr pqAtomicOps (t :: Γ) v} {r : Expr pqAtomicOps (u :: Γ) v}
    {ne le oe nl ll ol nr lr or_ : ℕ}
    (he : EC ne le oe (exprCert e)) (hl : EC nl ll ol (exprCert l)) (hr : EC nr lr or_ (exprCert r)) :
    EC (1 + ne + nl + nr) (le + ll + lr + 39) (oe + ol + or_) (exprCert (.caseSum e l r)) := by
  dsimp only [exprCert]; rcases h0 : exprCert e with ⟨_, _⟩; rcases h1 : exprCert l with ⟨_, _⟩; rcases h2 : exprCert r with ⟨_, _⟩
  rw [h0] at he; rw [h1] at hl; rw [h2] at hr; dsimp only [EC] at he hl hr ⊢
  exact ⟨by rw [he.1, hl.1, hr.1]; rfl, by omega, by omega, by omega⟩
private theorem ec_letE {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {x : Expr pqAtomicOps Γ t} {b : Expr pqAtomicOps (t :: Γ) u}
    {nx lx ox nb lb ob : ℕ} (hx : EC nx lx ox (exprCert x)) (hb : EC nb lb ob (exprCert b)) :
    EC (1 + nx + nb) (lx + lb + 6) (ox + ob) (exprCert (.letE x b)) := by
  dsimp only [exprCert]; rcases h1 : exprCert x with ⟨_, _⟩; rcases h2 : exprCert b with ⟨_, _⟩
  rw [h1] at hx; rw [h2] at hb; dsimp only [EC] at hx hb ⊢
  exact ⟨by rw [hx.1, hb.1]; rfl, by omega, by omega, Nat.add_le_add hx.2.2.2 hb.2.2.2⟩
private theorem ec_op {Γ : List (Ty pqAtomicSig)} {o : AtomicPureOp} {a : Expr pqAtomicOps Γ (o.dom 0 Empty)}
    {na la oa : ℕ} (ho : pqMFOpB o = true) (ha : EC na la oa (exprCert a)) :
    EC (1 + na) (la + (if Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op o then 48 else 98))
      (1954 + oa) (exprCert (pqOp o a)) := by
  dsimp only [pqOp, exprCert]; rcases h1 : exprCert a with ⟨_, _⟩
  rw [h1] at ha; dsimp only [EC] at ha ⊢
  exact ⟨by rw [ho, ha.1]; rfl, Nat.add_le_add_left ha.2.1 1, Nat.add_le_add_right ha.2.2.1 _,
    Nat.add_le_add_left ha.2.2.2 1954⟩
private theorem ec_cons {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {x : Expr pqAtomicOps Γ t} {l : Expr pqAtomicOps Γ (.list t)}
    {nx lx ox nl ll ol : ℕ} (hx : EC nx lx ox (exprCert x)) (hl : EC nl ll ol (exprCert l)) :
    EC (1 + nx + nl) (lx + ll + 28) (ox + ol) (exprCert (.cons x l)) := by
  dsimp only [exprCert]; rcases h1 : exprCert x with ⟨_, _⟩; rcases h2 : exprCert l with ⟨_, _⟩
  rw [h1] at hx; rw [h2] at hl; dsimp only [EC] at hx hl ⊢
  exact ⟨by rw [hx.1, hl.1]; rfl, by omega, by omega, Nat.add_le_add hx.2.2.2 hl.2.2.2⟩
private theorem ec_findB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {M : ℕ}
    {l : Expr pqAtomicOps Γ (.list t)} {q : Expr pqAtomicOps (t :: Γ) .bool}
    {nl ll ol nq lq oq : ℕ} (hl : EC nl ll ol (exprCert l)) (hq : EC nq lq oq (exprCert q)) :
    EC (1 + nl + nq) (ll + lq + 98) (ol + oq) (exprCert (.findB M l q)) := by
  dsimp only [exprCert]; rcases h1 : exprCert l with ⟨_, _⟩; rcases h2 : exprCert q with ⟨_, _⟩
  rw [h1] at hl; rw [h2] at hq; dsimp only [EC] at hl hq ⊢
  exact ⟨by rw [hl.1, hq.1]; rfl, by omega, by omega, Nat.add_le_add hl.2.2.2 hq.2.2.2⟩
private theorem ec_anyB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {M : ℕ}
    {l : Expr pqAtomicOps Γ (.list t)} {q : Expr pqAtomicOps (t :: Γ) .bool}
    {nl ll ol nq lq oq : ℕ} (hl : EC nl ll ol (exprCert l)) (hq : EC nq lq oq (exprCert q)) :
    EC (1 + nl + nq) (ll + lq + 98) (ol + oq) (exprCert (.anyB M l q)) := by
  dsimp only [exprCert]; rcases h1 : exprCert l with ⟨_, _⟩; rcases h2 : exprCert q with ⟨_, _⟩
  rw [h1] at hl; rw [h2] at hq; dsimp only [EC] at hl hq ⊢
  exact ⟨by rw [hl.1, hq.1]; rfl, by omega, by omega, Nat.add_le_add hl.2.2.2 hq.2.2.2⟩
private theorem ec_mapB {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {M : ℕ}
    {l : Expr pqAtomicOps Γ (.list t)} {f : Expr pqAtomicOps (t :: Γ) u}
    {nl ll ol nf lf of_ : ℕ} (hl : EC nl ll ol (exprCert l)) (hf : EC nf lf of_ (exprCert f)) :
    EC (1 + nl + nf) (ll + lf + 98) (ol + of_) (exprCert (.mapB M l f)) := by
  dsimp only [exprCert]; rcases h1 : exprCert l with ⟨_, _⟩; rcases h2 : exprCert f with ⟨_, _⟩
  rw [h1] at hl; rw [h2] at hf; dsimp only [EC] at hl hf ⊢
  exact ⟨by rw [hl.1, hf.1]; rfl, by omega, by omega, Nat.add_le_add hl.2.2.2 hf.2.2.2⟩
private theorem ec_foldrB {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig} {M : ℕ}
    {l : Expr pqAtomicOps Γ (.list t)} {z : Expr pqAtomicOps Γ u} {f : Expr pqAtomicOps (t :: u :: Γ) u}
    {nl ll ol nz lz oz nf lf of_ : ℕ}
    (hl : EC nl ll ol (exprCert l)) (hz : EC nz lz oz (exprCert z)) (hf : EC nf lf of_ (exprCert f)) :
    EC (1 + nl + nz + nf) (ll + lz + lf + 98) (ol + oz + of_) (exprCert (.foldrB M l z f)) := by
  dsimp only [exprCert]; rcases h0 : exprCert l with ⟨_, _⟩; rcases h1 : exprCert z with ⟨_, _⟩; rcases h2 : exprCert f with ⟨_, _⟩
  rw [h0] at hl; rw [h1] at hz; rw [h2] at hf; dsimp only [EC] at hl hz hf ⊢
  exact ⟨by rw [hl.1, hz.1, hf.1]; rfl, by omega, by omega, by omega⟩
private theorem ec_if {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (b : Bool)
    {e1 e2 : Expr pqAtomicOps Γ t} {n1 l1 o1 n2 l2 o2 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert e1)) (h2 : EC n2 l2 o2 (exprCert e2)) :
    EC (if b then n1 else n2) (if b then l1 else l2) (if b then o1 else o2) (exprCert (if b then e1 else e2)) := by
  cases b <;> assumption

private theorem ec_eOr {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ .bool}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + nb + 2) (la + lb + 10) (oa + ob) (exprCert (eOr a b)) :=
  ec_mono <| ec_ite ha (ec_of_eq (r := exprCert (.bool true)) rfl) hb
private theorem ec_ePbEq {Γ : List (Ty pqAtomicSig)} {m n : ℕ+}
    {a : Expr pqAtomicOps Γ (PB m)} {b : Expr pqAtomicOps Γ (PB n)}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + nb + 2) (la + lb + 66) (oa + ob + 1954) (exprCert (ePbEq m n a b)) :=
  ec_mono <| ec_op (o := .pbytesEq m n) rfl (ec_pair ha hb)
private theorem ec_eU32Eq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ PU32}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + nb + 2) (la + lb + 66) (oa + ob + 1954) (exprCert (eU32Eq a b)) :=
  ec_mono <| ec_op (o := .pu32Eq) rfl (ec_pair ha hb)
private theorem ec_eOptPb32Eq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ (.opt (PB 32))}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + 2 * nb + 10) (la + 2 * lb + 153) (oa + 2 * ob + 1954) (exprCert (eOptPb32Eq a b)) :=
  ec_mono <|
    ec_caseOpt ha (ec_caseOpt hb (ec_of_eq rfl) (ec_of_eq rfl))
      (ec_caseOpt (ec_wkE hb) (ec_of_eq rfl) (ec_of_eq rfl))
private theorem ec_eOptU32Eq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ (.opt PU32)}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + 2 * nb + 10) (la + 2 * lb + 153) (oa + 2 * ob + 1954) (exprCert (eOptU32Eq a b)) :=
  ec_mono <|
    ec_caseOpt ha (ec_caseOpt hb (ec_of_eq rfl) (ec_of_eq rfl))
      (ec_caseOpt (ec_wkE hb) (ec_of_eq rfl) (ec_of_eq rfl))
private theorem ec_eNat2Eq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ (.prod .nat .nat)}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (2 * na + 2 * nb + 7) (2 * la + 2 * lb + 76) (2 * oa + 2 * ob) (exprCert (eNat2Eq a b)) :=
  ec_mono <| ec_and (ec_eqN (ec_fst ha) (ec_fst hb)) (ec_eqN (ec_snd ha) (ec_snd hb))
private theorem ec_eNat3Eq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (3 * na + 3 * nb + 15) (3 * la + 3 * lb + 155) (3 * oa + 3 * ob) (exprCert (eNat3Eq a b)) :=
  ec_mono <| ec_and (ec_eqN (ec_fst ha) (ec_fst hb)) (ec_eNat2Eq (ec_snd ha) (ec_snd hb))
private theorem ec_eSidEq {Γ : List (Ty pqAtomicSig)} (S : Setup) {a b : Expr pqAtomicOps Γ (sidT S)}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (na + 4 * nb + 102) (la + 4 * lb + 1638) (oa + 4 * ob + 19540) (exprCert (eSidEq S a b)) :=
  ec_mono <|
    ec_caseSum ha
      (ec_caseSum (ec_wkE hb) (ec_of_eq rfl) (ec_of_eq rfl))
      (ec_caseSum (ec_of_eq rfl)
        (ec_caseSum (ec_wkE (ec_wkE hb)) (ec_of_eq rfl) (ec_caseSum (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)))
        (ec_caseSum (ec_of_eq rfl)
          (ec_caseSum (ec_wkE (ec_wkE (ec_wkE hb))) (ec_of_eq rfl)
            (ec_caseSum (ec_of_eq rfl) (ec_of_eq rfl) (ec_caseSum (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))))
          (ec_caseSum (ec_wkE (ec_wkE (ec_wkE hb))) (ec_of_eq rfl)
            (ec_caseSum (ec_of_eq rfl) (ec_of_eq rfl) (ec_caseSum (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))))))
private theorem ec_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {a b : Expr pqAtomicOps Γ partnerKeysT}
    {na la oa nb lb ob : ℕ} (ha : EC na la oa (exprCert a)) (hb : EC nb lb ob (exprCert b)) :
    EC (7 * na + 8 * nb + 86) (7 * la + 8 * lb + 1131) (7 * oa + 8 * ob + 13678)
      (exprCert (ePartnerKeysEq a b)) :=
  ec_mono <|
    ec_and (ec_ePbEq (ec_fst ha) (ec_fst hb))
    (ec_and (ec_ePbEq (ec_fst (ec_snd ha)) (ec_fst (ec_snd hb)))
    (ec_and (ec_ePbEq (ec_fst (ec_snd (ec_snd ha))) (ec_fst (ec_snd (ec_snd hb))))
    (ec_and (ec_eOptPb32Eq (ec_fst (ec_snd (ec_snd (ec_snd ha)))) (ec_fst (ec_snd (ec_snd (ec_snd hb)))))
    (ec_and (ec_ePbEq (ec_fst (ec_snd (ec_snd (ec_snd (ec_snd ha))))) (ec_fst (ec_snd (ec_snd (ec_snd (ec_snd hb))))))
    (ec_and (ec_ePbEq (ec_fst (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd ha)))))) (ec_fst (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd hb)))))))
            (ec_ePbEq (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd ha)))))) (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd (ec_snd hb))))))))))))
private theorem ec_eFindHonestPrin {Γ : List (Ty pqAtomicSig)} {M_id : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))} {pkP8 : Expr pqAtomicOps Γ (PB 32)}
    {np lp op nk lk ok : ℕ} (hp : EC np lp op (exprCert prins)) (hk : EC nk lk ok (exprCert pkP8)) :
    EC (np + nk + 8) (lp + lk + 206) (op + ok + 1954) (exprCert (eFindHonestPrin M_id prins pkP8)) :=
  ec_mono <| ec_findB (M := M_id) hp (ec_ePbEq (ec_wkE hk) (ec_of_eq rfl))
private theorem ec_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {M_id : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))} {pkP8 : Expr pqAtomicOps Γ (PB 32)}
    {np lp op nk lk ok : ℕ} (hp : EC np lp op (exprCert prins)) (hk : EC nk lk ok (exprCert pkP8)) :
    EC (np + nk + 16) (lp + lk + 281) (op + ok + 1954) (exprCert (eIsHonestUncorrupted M_id prins pkP8)) :=
  ec_mono <| ec_caseOpt (ec_eFindHonestPrin (M_id := M_id) hp hk) (ec_of_eq rfl) (ec_of_eq rfl)
private theorem ec_eResolveSigPk {Γ : List (Ty pqAtomicSig)} {M_id : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))} {ikB ikBP8 : Expr pqAtomicOps Γ (PB 32)}
    {np lp op ni li oi nk lk ok : ℕ}
    (hp : EC np lp op (exprCert prins)) (hi : EC ni li oi (exprCert ikB)) (hk : EC nk lk ok (exprCert ikBP8)) :
    EC (np + ni + nk + 13) (lp + li + lk + 260) (op + oi + ok + 1954)
      (exprCert (eResolveSigPk M_id prins ikB ikBP8)) :=
  ec_mono <| ec_caseOpt (ec_eFindHonestPrin (M_id := M_id) hp hk) hi (ec_of_eq rfl)
private theorem ec_eIsAdvReg {Γ : List (Ty pqAtomicSig)} {M_on : ℕ}
    {adv : Expr pqAtomicOps Γ (.list (PB 32))} {pkP8 : Expr pqAtomicOps Γ (PB 32)}
    {na la oa nk lk ok : ℕ} (ha : EC na la oa (exprCert adv)) (hk : EC nk lk ok (exprCert pkP8)) :
    EC (na + nk + 4) (la + lk + 170) (oa + ok + 1954) (exprCert (eIsAdvReg M_on adv pkP8)) :=
  ec_mono <| ec_anyB (M := M_on) ha (ec_ePbEq (ec_wkE hk) (ec_of_eq rfl))
private theorem ec_eIsSpkRevealed {Γ : List (Ty pqAtomicSig)} {M_spk : ℕ}
    {spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT))} {pkP8 : Expr pqAtomicOps Γ (PB 32)}
    {ns ls os nk lk ok : ℕ} (hs : EC ns ls os (exprCert spks)) (hk : EC nk lk ok (exprCert pkP8)) :
    EC (ns + nk + 16) (ls + lk + 276) (os + ok + 1954) (exprCert (eIsSpkRevealed M_spk spks pkP8)) :=
  ec_mono <| ec_anyB (M := M_spk) hs (ec_and (ec_of_eq rfl) (ec_ePbEq (ec_wkE hk) (ec_of_eq rfl)))
private theorem ec_eKoskBundleOk {Γ : List (Ty pqAtomicSig)} {M_id M_spk M_opk M_on : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))}
    {spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT))}
    {opks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))}
    {adv : Expr pqAtomicOps Γ (.list (PB 32))}
    {ikBP8 spkBP8 : Expr pqAtomicOps Γ (PB 32)}
    {opkBP8? : Expr pqAtomicOps Γ (.opt (PB 32))}
    {n1 l1 o1 n2 l2 o2 n3 l3 o3 n4 l4 o4 n5 l5 o5 n6 l6 o6 n7 l7 o7 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert prins)) (h2 : EC n2 l2 o2 (exprCert spks))
    (h3 : EC n3 l3 o3 (exprCert opks)) (h4 : EC n4 l4 o4 (exprCert adv))
    (h5 : EC n5 l5 o5 (exprCert ikBP8)) (h6 : EC n6 l6 o6 (exprCert spkBP8))
    (h7 : EC n7 l7 o7 (exprCert opkBP8?)) :
    EC (n1 + n2 + n3 + 3 * n4 + 2 * n5 + 2 * n6 + n7 + 52)
       (l1 + l2 + l3 + 3 * l4 + 2 * l5 + 2 * l6 + l7 + 1253)
       (o1 + o2 + o3 + 3 * o4 + 2 * o5 + 2 * o6 + o7 + 11724)
       (exprCert (eKoskBundleOk M_id M_spk M_opk M_on prins spks opks adv ikBP8 spkBP8 opkBP8?)) :=
  ec_mono <|
    ec_and (ec_eOr (ec_caseOpt (ec_eFindHonestPrin (M_id := M_id) h1 h5) (ec_of_eq rfl) (ec_of_eq rfl))
                   (ec_eIsAdvReg (M_on := M_on) h4 h5))
      (ec_and (ec_eOr (ec_anyB (M := M_spk) h2 (ec_ePbEq (ec_wkE h6) (ec_of_eq rfl)))
                      (ec_eIsAdvReg (M_on := M_on) h4 h6))
        (ec_caseOpt h7 (ec_of_eq rfl)
          (ec_eOr (ec_anyB (M := M_opk) (ec_wkE h3) (ec_of_eq rfl))
                  (ec_eIsAdvReg (M_on := M_on) (ec_wkE h4) (ec_of_eq rfl)))))
private theorem ec_eKoskSenderOk {Γ : List (Ty pqAtomicSig)} {M_id M_on : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))}
    {adv : Expr pqAtomicOps Γ (.list (PB 32))}
    {ikAP8 : Expr pqAtomicOps Γ (PB 32)} {n1 l1 o1 n2 l2 o2 n3 l3 o3 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert prins)) (h2 : EC n2 l2 o2 (exprCert adv)) (h3 : EC n3 l3 o3 (exprCert ikAP8)) :
    EC (n1 + n2 + 2 * n3 + 17) (l1 + l2 + 2 * l3 + 415) (o1 + o2 + 2 * o3 + 3908)
      (exprCert (eKoskSenderOk M_id M_on prins adv ikAP8)) :=
  ec_mono <|
    ec_eOr (ec_caseOpt (ec_eFindHonestPrin (M_id := M_id) h1 h3) (ec_of_eq rfl) (ec_of_eq rfl))
      (ec_eIsAdvReg (M_on := M_on) h2 h3)
private theorem ec_eCheckBundleProv {Γ : List (Ty pqAtomicSig)} {M_id M_spk M_opk : ℕ}
    {prins : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))}
    {spks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT))}
    {opks : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))}
    {ikBP8 spkBP8 : Expr pqAtomicOps Γ (PB 32)}
    {opkBP8? : Expr pqAtomicOps Γ (.opt (PB 32))}
    {pqspkB : Expr pqAtomicOps Γ (PB 1568)}
    {n1 l1 o1 n2 l2 o2 n3 l3 o3 n4 l4 o4 n5 l5 o5 n6 l6 o6 n7 l7 o7 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert prins)) (h2 : EC n2 l2 o2 (exprCert spks))
    (h3 : EC n3 l3 o3 (exprCert opks)) (h4 : EC n4 l4 o4 (exprCert ikBP8))
    (h5 : EC n5 l5 o5 (exprCert spkBP8)) (h6 : EC n6 l6 o6 (exprCert opkBP8?))
    (h7 : EC n7 l7 o7 (exprCert pqspkB)) :
    EC (n1 + 2 * n2 + n3 + n4 + n5 + n6 + n7 + 65)
       (l1 + 2 * l2 + l3 + l4 + l5 + l6 + l7 + 1155)
       (o1 + 2 * o2 + o3 + o4 + o5 + o6 + o7 + 7816)
       (exprCert (eCheckBundleProv M_id M_spk M_opk prins spks opks ikBP8 spkBP8 opkBP8? pqspkB)) :=
  ec_mono <|
    ec_caseOpt (ec_eFindHonestPrin (M_id := M_id) h1 h4) (ec_of_eq rfl)
      (ec_letE (ec_of_eq rfl)
        (ec_pair (ec_anyB (M := M_spk) (ec_wkE (ec_wkE h2)) (ec_and (ec_of_eq rfl) (ec_ePbEq (ec_wkE (ec_wkE (ec_wkE h5))) (ec_of_eq rfl))))
          (ec_pair (ec_caseOpt (ec_wkE (ec_wkE h6)) (ec_of_eq rfl) (ec_anyB (M := M_opk) (ec_wkE (ec_wkE (ec_wkE h3))) (ec_of_eq rfl)))
            (ec_anyB (M := M_spk) (ec_wkE (ec_wkE h2)) (ec_and (ec_of_eq rfl) (ec_ePbEq (ec_wkE (ec_wkE (ec_wkE h7))) (ec_of_eq rfl)))))))
private theorem ec_eFirstSlotBelow {Γ : List (Ty pqAtomicSig)} {M_send : ℕ}
    {revSlots : Expr pqAtomicOps Γ (.list kemSlotT)}
    {bIdx kCutoff : Expr pqAtomicOps Γ .nat}
    {ct : Expr pqAtomicOps Γ (PB 1568)} {n1 l1 o1 n2 l2 o2 n3 l3 o3 n4 l4 o4 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert revSlots)) (h2 : EC n2 l2 o2 (exprCert bIdx))
    (h3 : EC n3 l3 o3 (exprCert kCutoff)) (h4 : EC n4 l4 o4 (exprCert ct)) :
    EC (n1 + n2 + n3 + n4 + 21) (l1 + l2 + l3 + l4 + 327) (o1 + o2 + o3 + o4 + 1954)
      (exprCert (eFirstSlotBelow M_send revSlots bIdx kCutoff ct)) :=
  ec_mono <|
    ec_foldrB (M := M_send) h1 (ec_of_eq rfl)
      (ec_caseOpt (ec_of_eq rfl)
        (ec_ite (ec_and (ec_lt (ec_add (ec_mulK (ec_wkE (ec_wkE h2))) (ec_of_eq rfl)) (ec_wkE (ec_wkE h3)))
                        (ec_ePbEq (ec_wkE (ec_wkE h4)) (ec_of_eq rfl)))
          (ec_of_eq rfl) (ec_of_eq rfl))
        (ec_of_eq rfl))
private theorem ec_eFirstSlot {Γ : List (Ty pqAtomicSig)} {M_send : ℕ}
    {revSlots : Expr pqAtomicOps Γ (.list kemSlotT)}
    {ct : Expr pqAtomicOps Γ (PB 1568)} {n1 l1 o1 n2 l2 o2 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert revSlots)) (h2 : EC n2 l2 o2 (exprCert ct)) :
    EC (n1 + n2 + 15) (l1 + l2 + 273) (o1 + o2 + 1954) (exprCert (eFirstSlot M_send revSlots ct)) :=
  ec_mono <|
    ec_foldrB (M := M_send) h1 (ec_of_eq rfl)
      (ec_caseOpt (ec_of_eq rfl)
        (ec_ite (ec_ePbEq (ec_wkE (ec_wkE h2)) (ec_of_eq rfl)) (ec_of_eq rfl) (ec_of_eq rfl))
        (ec_of_eq rfl))
private theorem ec_eFindPrfCache {Γ : List (Ty pqAtomicSig)} {M_sess : ℕ}
    {cache : Expr pqAtomicOps Γ (.list prfCacheEntryT)}
    {bIdx sIdx : Expr pqAtomicOps Γ .nat}
    {dh1 dh2 dh3 : Expr pqAtomicOps Γ (PB 32)}
    {dh4? : Expr pqAtomicOps Γ (.opt (PB 32))}
    {n0 l0 o0 n1 l1 o1 n2 l2 o2 n3 l3 o3 n4 l4 o4 n5 l5 o5 n6 l6 o6 : ℕ}
    (h0 : EC n0 l0 o0 (exprCert cache)) (h1 : EC n1 l1 o1 (exprCert bIdx)) (h2 : EC n2 l2 o2 (exprCert sIdx))
    (h3 : EC n3 l3 o3 (exprCert dh1)) (h4 : EC n4 l4 o4 (exprCert dh2))
    (h5 : EC n5 l5 o5 (exprCert dh3)) (h6 : EC n6 l6 o6 (exprCert dh4?)) :
    EC (n0 + 2 * n1 + 2 * n2 + n3 + n4 + n5 + n6 + 61)
       (l0 + 2 * l1 + 2 * l2 + l3 + l4 + l5 + l6 + 864)
       (o0 + 2 * o1 + 2 * o2 + o3 + o4 + o5 + o6 + 7816)
       (exprCert (eFindPrfCache M_sess cache bIdx sIdx dh1 dh2 dh3 dh4?)) :=
  ec_mono <|
    ec_caseOpt
      (ec_findB (M := M_sess) h0
        (ec_and (ec_eNat2Eq (ec_of_eq rfl) (ec_pair (ec_wkE h1) (ec_wkE h2)))
          (ec_letE (ec_of_eq rfl)
            (ec_and (ec_ePbEq (ec_wkE (ec_wkE h3)) (ec_of_eq rfl))
            (ec_and (ec_ePbEq (ec_wkE (ec_wkE h4)) (ec_of_eq rfl))
            (ec_and (ec_ePbEq (ec_wkE (ec_wkE h5)) (ec_of_eq rfl))
                    (ec_eOptPb32Eq (ec_wkE (ec_wkE h6)) (ec_of_eq rfl))))))))
      (ec_of_eq rfl) (ec_of_eq rfl)
private theorem ec_eAllTestedCleanMode (S : Setup) (b : QueryBudget) (useRo : Bool)
    {Γ : List (Ty pqAtomicSig)} {st : Expr pqAtomicOps Γ (hndlStateT S)}
    {ns ls os : ℕ} (hst : EC ns ls os (exprCert st)) :
    EC (if useRo then 4 * ns + 750 else 4 * ns + 520)
       (if useRo then 4 * ls + 8600 else 4 * ls + 6100)
       (if useRo then 4 * os + 53000 else 4 * os + 42000)
       (exprCert (eAllTestedCleanMode S b useRo st)) :=
  ec_mono <|
    ec_and
      (ec_not (ec_anyB (ec_fst (ec_snd (ec_fst hst)))
        (ec_and (ec_of_eq rfl) (ec_not (ec_letE (ec_wkE hst)
          (ec_and
            (ec_if useRo
              (ec_and (ec_of_eq rfl) (ec_eOr (ec_eIsHonestUncorrupted (ec_of_eq rfl) (ec_of_eq rfl))
                (ec_eOr (ec_and (ec_of_eq rfl) (ec_not (ec_eIsSpkRevealed (ec_of_eq rfl) (ec_of_eq rfl)))) (ec_of_eq rfl))))
              (ec_of_eq rfl))
            (ec_and (ec_of_eq rfl) (ec_not (ec_anyB (ec_of_eq rfl)
              (ec_and (ec_ePartnerKeysEq (ec_fst (ec_snd (ec_wkE (ec_of_eq rfl)))) (ec_of_eq rfl)) (ec_of_eq rfl)))))))))))
      (ec_not (ec_anyB (ec_snd (ec_snd (ec_fst hst)))
        (ec_and (ec_of_eq rfl) (ec_not (ec_letE (ec_wkE hst)
          (ec_and (ec_of_eq rfl) (ec_and (ec_of_eq rfl)
            (ec_ite
              (ec_anyB (ec_of_eq rfl) (ec_ePartnerKeysEq (ec_of_eq rfl) (ec_fst (ec_snd (ec_wkE (ec_of_eq rfl))))))
              (ec_not (ec_anyB (ec_of_eq rfl)
                (ec_and (ec_ePartnerKeysEq (ec_of_eq rfl) (ec_fst (ec_snd (ec_wkE (ec_of_eq rfl)))))
                  (ec_not (ec_and (ec_of_eq rfl)
                    (ec_if useRo
                      (ec_and (ec_of_eq rfl) (ec_eOr (ec_eIsHonestUncorrupted (ec_fst (ec_fst (ec_fst (ec_wkE (ec_of_eq rfl))))) (ec_of_eq rfl))
                        (ec_eOr (ec_and (ec_of_eq rfl) (ec_not (ec_eIsSpkRevealed (ec_fst (ec_snd (ec_fst (ec_fst (ec_wkE (ec_of_eq rfl)))))) (ec_of_eq rfl)))) (ec_of_eq rfl))))
                      (ec_of_eq rfl)))))))
              (ec_if useRo
                (ec_and (ec_eIsHonestUncorrupted (ec_of_eq rfl) (ec_of_eq rfl))
                        (ec_not (ec_eIsSpkRevealed (ec_of_eq rfl) (ec_of_eq rfl))))
                (ec_of_eq rfl))))))))))
private theorem ec_mkState {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {a1 : Expr pqAtomicOps Γ (.list (.prod .nat prinEntryT))}
    {a2 : Expr pqAtomicOps Γ (.list (.prod (.prod .nat .nat) spkEntryT))}
    {a3 : Expr pqAtomicOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryT))}
    {a4 : Expr pqAtomicOps Γ (.list (PB 32))}
    {a5 : Expr pqAtomicOps Γ (.list (initSessT S))}
    {a6 : Expr pqAtomicOps Γ (.list (respSessT S))}
    {a7 a8 : Expr pqAtomicOps Γ (.list (.prod .nat (.prod .nat .nat)))}
    {a9 : Expr pqAtomicOps Γ (.list seenTripleT)}
    {a10 : Expr pqAtomicOps Γ .bool}
    {a11 a12 : Expr pqAtomicOps Γ .nat}
    {a13 : Expr pqAtomicOps Γ kemChalInT}
    {a14 a15 a16 a17 a18 : Expr pqAtomicOps Γ .nat}
    {a19 : Expr pqAtomicOps Γ (.list prfCacheEntryT)}
    {n1 l1 o1 n2 l2 o2 n3 l3 o3 n4 l4 o4 n5 l5 o5 n6 l6 o6 n7 l7 o7 n8 l8 o8 n9 l9 o9
     n10 l10 o10 n11 l11 o11 n12 l12 o12 n13 l13 o13 n14 l14 o14 n15 l15 o15 n16 l16 o16
     n17 l17 o17 n18 l18 o18 n19 l19 o19 : ℕ}
    (h1 : EC n1 l1 o1 (exprCert a1)) (h2 : EC n2 l2 o2 (exprCert a2)) (h3 : EC n3 l3 o3 (exprCert a3))
    (h4 : EC n4 l4 o4 (exprCert a4)) (h5 : EC n5 l5 o5 (exprCert a5)) (h6 : EC n6 l6 o6 (exprCert a6))
    (h7 : EC n7 l7 o7 (exprCert a7)) (h8 : EC n8 l8 o8 (exprCert a8)) (h9 : EC n9 l9 o9 (exprCert a9))
    (h10 : EC n10 l10 o10 (exprCert a10)) (h11 : EC n11 l11 o11 (exprCert a11)) (h12 : EC n12 l12 o12 (exprCert a12))
    (h13 : EC n13 l13 o13 (exprCert a13)) (h14 : EC n14 l14 o14 (exprCert a14)) (h15 : EC n15 l15 o15 (exprCert a15))
    (h16 : EC n16 l16 o16 (exprCert a16)) (h17 : EC n17 l17 o17 (exprCert a17)) (h18 : EC n18 l18 o18 (exprCert a18))
    (h19 : EC n19 l19 o19 (exprCert a19)) :
    EC (n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15 + n16 + n17 + n18 + n19 + 18)
       (l1 + l2 + l3 + l4 + l5 + l6 + l7 + l8 + l9 + l10 + l11 + l12 + l13 + l14 + l15 + l16 + l17 + l18 + l19 + 324)
       (o1 + o2 + o3 + o4 + o5 + o6 + o7 + o8 + o9 + o10 + o11 + o12 + o13 + o14 + o15 + o16 + o17 + o18 + o19)
       (exprCert (mkState (S := S) (Γ := Γ) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19)) :=
  ec_mono <|
    ec_pair (ec_pair (ec_pair h1 (ec_pair h2 (ec_pair h3 h4))) (ec_pair h5 h6))
      (ec_pair (ec_pair h7 (ec_pair h8 h9))
        (ec_pair h10 (ec_pair h11 (ec_pair h12 (ec_pair h13
          (ec_pair (ec_pair h14 (ec_pair h15 (ec_pair h16 (ec_pair h17 h18)))) h19))))))

private theorem cc_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t}
    {n l o : ℕ} (he : EC n l o (exprCert e)) :
    CC (1 + n) l 0 0 o (compCert u (.ret e)) := by
  dsimp only [compCert]; rcases h1 : exprCert e with ⟨_, _⟩
  rw [h1] at he; dsimp only [EC] at he; dsimp only [CC]
  exact ⟨he.1, rfl, Nat.add_le_add_left he.2.1 1, he.2.2.1, le_rfl, le_rfl, he.2.2.2⟩
private theorem cc_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t v : Ty pqAtomicSig}
    {m : Comp pqAtomicOps I Γ t} {k : Comp pqAtomicOps I (t :: Γ) v}
    {n1 l1 s1 q1 o1 n2 l2 s2 q2 o2 : ℕ}
    (hm : CC n1 l1 s1 q1 o1 (compCert u m)) (hk : CC n2 l2 s2 q2 o2 (compCert u k)) :
    CC (1 + n1 + n2) (l1 + l2 + 6) (s1 + s2) (q1 + q2) (o1 + o2) (compCert u (.bind m k)) := by
  dsimp only [compCert]; rcases h1 : compCert u m with ⟨_, _, _⟩; rcases h2 : compCert u k with ⟨_, _, _⟩
  rw [h1] at hm; rw [h2] at hk; dsimp only [CC] at hm hk ⊢
  exact ⟨by rw [hm.1, hk.1]; rfl, by rw [hm.2.1, hk.2.1]; rfl, by omega, by omega,
    Nat.add_le_add hm.2.2.2.2.1 hk.2.2.2.2.1, Nat.add_le_add hm.2.2.2.2.2.1 hk.2.2.2.2.2.1,
    Nat.add_le_add hm.2.2.2.2.2.2 hk.2.2.2.2.2.2⟩
private theorem cc_let {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t v : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {k : Comp pqAtomicOps I (t :: Γ) v}
    {ne le oe nk lk sk qk ok : ℕ}
    (he : EC ne le oe (exprCert e)) (hk : CC nk lk sk qk ok (compCert u k)) :
    CC (1 + (1 + ne) + nk) (le + lk + 6) (0 + sk) (0 + qk) (oe + ok) (compCert u (.bind (.ret e) k)) :=
  cc_bind (cc_ret he) hk
private theorem cc_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    {nb lb ob nc lc sc qc oc nd ld sd qd od : ℕ}
    (hb : EC nb lb ob (exprCert b)) (hc : CC nc lc sc qc oc (compCert u c)) (hd : CC nd ld sd qd od (compCert u d)) :
    CC (1 + nb + nc + nd) (lb + lc + ld + 6) (sc + sd) (qc + qd) (ob + oc + od) (compCert u (.ite b c d)) := by
  dsimp only [compCert]; rcases h0 : exprCert b with ⟨_, _⟩; rcases h1 : compCert u c with ⟨_, _, _⟩; rcases h2 : compCert u d with ⟨_, _, _⟩
  rw [h0] at hb; rw [h1] at hc; rw [h2] at hd; dsimp only [EC] at hb; dsimp only [CC] at hc hd ⊢
  exact ⟨by rw [hb.1, hc.1, hd.1]; rfl, by rw [hc.2.1, hd.2.1]; rfl, by omega, by omega,
    Nat.add_le_add hc.2.2.2.2.1 hd.2.2.2.2.1, Nat.add_le_add hc.2.2.2.2.2.1 hd.2.2.2.2.2.1, by omega⟩
private theorem cc_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t v : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt t)} {n_ : Comp pqAtomicOps I Γ v} {s : Comp pqAtomicOps I (t :: Γ) v}
    {ne le oe nn ln sn qn on_ ns ls ss qs os : ℕ}
    (he : EC ne le oe (exprCert e)) (hn : CC nn ln sn qn on_ (compCert u n_)) (hs : CC ns ls ss qs os (compCert u s)) :
    CC (1 + ne + nn + ns) (le + ln + ls + 21) (sn + ss) (qn + qs) (oe + on_ + os) (compCert u (.caseOpt e n_ s)) := by
  dsimp only [compCert]; rcases h0 : exprCert e with ⟨_, _⟩; rcases h1 : compCert u n_ with ⟨_, _, _⟩; rcases h2 : compCert u s with ⟨_, _, _⟩
  rw [h0] at he; rw [h1] at hn; rw [h2] at hs; dsimp only [EC] at he; dsimp only [CC] at hn hs ⊢
  exact ⟨by rw [he.1, hn.1, hs.1]; rfl, by rw [hn.2.1, hs.2.1]; rfl, by omega, by omega,
    Nat.add_le_add hn.2.2.2.2.1 hs.2.2.2.2.1, Nat.add_le_add hn.2.2.2.2.2.1 hs.2.2.2.2.2.1, by omega⟩
private theorem cc_sample {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {s : I.smp.Samp} {e : Expr pqAtomicOps Γ (I.smp.sDom s)}
    {n l o : ℕ} (he : EC n l o (exprCert e)) :
    CC (1 + n) (l + 47) 1 0 o (compCert u (.sample s e)) := by
  dsimp only [compCert]; rcases h1 : exprCert e with ⟨_, _⟩
  rw [h1] at he; dsimp only [EC] at he; dsimp only [CC]
  exact ⟨he.1, rfl, Nat.add_le_add_left he.2.1 1, Nat.add_le_add_right he.2.2.1 47, le_rfl, le_rfl, he.2.2.2⟩
private theorem cc_query {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {g : I.Tag} {e : Expr pqAtomicOps Γ (I.dom g)}
    {n l o : ℕ} (hg : u g = true) (he : EC n l o (exprCert e)) :
    CC (1 + n) (l + 725) 0 1 o (compCert u (.query g e)) := by
  dsimp only [compCert]; rcases h1 : exprCert e with ⟨_, _⟩
  rw [h1] at he; dsimp only [EC] at he; dsimp only [CC]
  exact ⟨he.1, hg, Nat.add_le_add_left he.2.1 1, Nat.add_le_add_right he.2.2.1 725, le_rfl, le_rfl, he.2.2.2⟩
private theorem cc_qPrim {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} {g : _root_.ReductionDsl.PTag}
    {e : Expr pqAtomicOps Γ g.dom} {n l o : ℕ}
    (hg : canonAuthPTagTightB (.inl g) = true) (he : EC n l o (exprCert e)) :
    CC (1 + n) (l + 725) 0 1 o (compCert (canonChalTagB C) (qPrim g e)) :=
  cc_query (u := canonChalTagB C) hg he
private theorem cc_iter {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {M : ℕ}
    {e : Expr pqAtomicOps Γ t} {b : Comp pqAtomicOps I (t :: Γ) t}
    {ne le oe nb lb sb qb ob : ℕ}
    (he : EC ne le oe (exprCert e)) (hb : CC nb lb sb qb ob (compCert u b)) :
    CC (1 + ne + nb) (le + lb + 28) sb qb (oe + ob) (compCert u (.iter M e b)) := by
  dsimp only [compCert]; rcases h0 : exprCert e with ⟨_, _⟩; rcases h1 : compCert u b with ⟨_, _, _⟩
  rw [h0] at he; rw [h1] at hb; dsimp only [EC] at he; dsimp only [CC] at hb ⊢
  exact ⟨by rw [he.1, hb.1]; rfl, hb.2.1, by omega, by omega, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    Nat.add_le_add he.2.2.2 hb.2.2.2.2.2.2⟩
private theorem cc_if {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {u : I.Tag → Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (b : Bool) {c1 c2 : Comp pqAtomicOps I Γ t}
    {n1 l1 s1 q1 o1 n2 l2 s2 q2 o2 : ℕ}
    (h1 : CC n1 l1 s1 q1 o1 (compCert u c1)) (h2 : CC n2 l2 s2 q2 o2 (compCert u c2)) :
    CC (if b then n1 else n2) (if b then l1 else l2) (if b then s1 else s2) (if b then q1 else q2)
      (if b then o1 else o2) (compCert u (if b then c1 else c2)) := by
  cases b <;> assumption

private theorem cc_guardOnline {C : ChallengerOracle} {S : Setup} {b : QueryBudget} {qT : Ty pqAtomicSig}
    {body : Var [qT, hndlStateT S, keyIndQT S] qT →
            Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
              (.prod keyIndRT (hndlStateT S))}
    {n l s q o : ℕ} (hb : CC n l s q o (compCert (canonChalTagB C) (body .zero (.succ .zero)))) :
    CC (n + 17) (l + 143) s q o (compCert (canonChalTagB C) (guardOnline (C := C) S b body)) :=
  cc_mono <| cc_ite (ec_of_eq rfl) hb (cc_ret (ec_of_eq rfl))
private theorem cc_ret_incOn {C : ChallengerOracle} {S : Setup} {Γ Γ₀ : List (Ty pqAtomicSig)}
    [HExt Γ₀ Γ] {st : Var Γ₀ (hndlStateT S)} :
    CC 54 517 0 0 0 (compCert (canonChalTagB C) (.ret (.pair rNone (incOnState (hv (Δ := Γ) st))))) := by
  dsimp only [CC, compCert, exprCert, rNone, incOnState, incOnCtrl, stCtrl, mkState,
    stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess, stUsedOpk, stUsedNoOpk,
    stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stPrfCache, stSess, stKeys, stReplay,
    stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal, hv]
  exact ⟨rfl, rfl, by decide, by decide, le_rfl, le_rfl, le_rfl⟩
private theorem cc_sampBytes32 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} :
    CC 6 161 1 0 1954 (compCert (canonChalTagB C) (sampBytes32 (Γ := Γ))) :=
  cc_mono <| cc_bind (cc_sample (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl))
private theorem cc_sampRandom64 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} :
    CC 19 462 2 0 5862 (compCert (canonChalTagB C) (sampRandom64 (Γ := Γ))) :=
  cc_mono <| cc_bind cc_sampBytes32 (cc_bind cc_sampBytes32 (cc_ret (ec_of_eq rfl)))
private theorem cc_sampDRKey96 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} :
    CC 27 555 3 0 5862 (compCert (canonChalTagB C) (sampDRKey96 (Γ := Γ))) :=
  cc_mono <| cc_bind cc_sampBytes32 (cc_bind cc_sampBytes32 (cc_bind cc_sampBytes32 (cc_ret (ec_of_eq rfl))))
private theorem cc_deriveRealHkdfC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) :
    CC 36 2827 0 2 23448 (compCert (canonChalTagB C) (deriveRealHkdfC (Γ := Γ) dh1 dh2 dh3 ss dh4?)) :=
  cc_mono <| cc_caseOpt (ec_of_eq rfl) (cc_qPrim rfl (ec_of_eq rfl)) (cc_qPrim rfl (ec_of_eq rfl))
private theorem cc_genNormalSlotsC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (M_send : ℕ) (pqPk : Var Γ₀ (PB 1568)) :
    CC 56 1461 2 1 3908 (compCert (canonChalTagB C) (genNormalSlotsC (Γ := Γ) M_send pqPk)) :=
  cc_mono <|
    cc_bind
      (cc_iter (M := M_send) (ec_of_eq rfl)
        (cc_bind cc_sampBytes32 <| cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
         cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl))
           (cc_ret (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_of_eq rfl)))))
      (cc_ret (ec_of_eq rfl))
private theorem cc_genChalSlotsC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    (M_send : ℕ) (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat) :
    CC 78 1680 2 1 3908 (compCert (canonChalTagB C) (genChalSlotsC (Γ := Γ) M_send pkStar ctStar ssStar sStar)) :=
  cc_mono <|
    cc_bind
      (cc_iter (M := M_send) (ec_of_eq rfl)
        (cc_ite (ec_of_eq rfl) (cc_ret (ec_of_eq rfl))
          (cc_bind cc_sampBytes32 <| cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
           cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)))))
      (cc_ret (ec_of_eq rfl))

private theorem cc_genSpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (embedChal : Bool) :
    CC (if embedChal then 750 else 600) (if embedChal then 15000 else 12500)
       (if embedChal then 11 else 9) (if embedChal then 7 else 6) (if embedChal then 58000 else 52000)
       (compCert (canonChalTagB C) (genSpkArm (C := C) S b embedChal)) :=
  cc_mono <|
  cc_guardOnline (C := C) (S := S) (b := b) <|
  cc_ite (ec_eOr (ec_anyB (ec_of_eq rfl) (ec_eNat2Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) (ec_of_eq rfl))
    cc_ret_incOn <|
  cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
  cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
  cc_bind cc_sampRandom64 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
  cc_bind
    (cc_if embedChal
      (cc_ite (ec_of_eq rfl)
        (cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <|
         cc_bind (cc_genChalSlotsC (activeMSend S b) _ _ _ _) (cc_ret (ec_of_eq rfl)))
        (cc_bind cc_sampRandom64 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_let (ec_of_eq rfl) <|
         cc_bind (cc_genNormalSlotsC (activeMSend S b) _) (cc_ret (ec_of_eq rfl))))
      (cc_bind cc_sampRandom64 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_let (ec_of_eq rfl) <|
       cc_bind (cc_genNormalSlotsC (activeMSend S b) _) (cc_ret (ec_of_eq rfl)))) <|
  cc_bind cc_sampRandom64 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
  cc_ret (ec_pair (ec_of_eq rfl)
    (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
      (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
      (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
      (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cc_initiateCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (isOpk : Bool)
    {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S)}
    {getU : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getBu : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT}
    {nSid lSid oSid nU lU oU nBu lBu oBu nP lP sP qP oP : ℕ}
    (hSid : ∀ {Δ} {v : Var Δ qT}, EC nSid lSid oSid (exprCert (mkSid (.var v))))
    (hU : ∀ {Δ} {v : Var Δ qT}, EC nU lU oU (exprCert (getU (.var v))))
    (hBu : ∀ {Δ} {v : Var Δ qT}, EC nBu lBu oBu (exprCert (getBu (.var v))))
    {kdfPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) →
      Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))}
    (hPlug : ∀ {Δ} st bu d1 d2 d3 d4?, CC nP lP sP qP oP (compCert (canonChalTagB C) (kdfPlug (Δ := Δ) st bu d1 d2 d3 d4?))) :
    CC (nSid + nU + nBu + nP + 1310) (lSid + lU + lBu + lP + 23200) (sP + 4) (qP + 10)
       (oSid + oU + oBu + oP + 82068)
       (compCert (canonChalTagB C) (initiateCoreC (C := C) S b isOpk mkSid getU getBu kdfPlug)) :=
  cc_mono <|
  cc_guardOnline (C := C) (S := S) (b := b) <|
  cc_let hSid <| cc_let hBu <|
  cc_ite
    (ec_and (ec_if isOpk (ec_of_eq rfl) (ec_of_eq rfl))
      (ec_and (ec_of_eq rfl)
        (ec_and (ec_of_eq rfl) (ec_not (ec_anyB (ec_of_eq rfl) (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))))))))
    (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_op (o := .finVal _) rfl hU)))) cc_ret_incOn <|
     cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
     cc_bind (cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)))) <|
     cc_ite (ec_eKoskBundleOk (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))
       (cc_let (ec_eResolveSigPk (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)) <|
        cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
        cc_ite (ec_of_eq rfl)
          (cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
           cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
           cc_bind (cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)))) <|
           cc_bind (hPlug _ _ _ _ _ _) <|
           cc_caseOpt (ec_of_eq rfl) cc_ret_incOn <|
           cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <|
           cc_let (ec_of_eq rfl) <|
           cc_bind (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_ePartnerKeysEq (ec_wkE (ec_of_eq rfl)) (ec_of_eq rfl)))
             cc_sampDRKey96 (cc_ret (ec_of_eq rfl))) <|
           cc_let (ec_eIsHonestUncorrupted (ec_of_eq rfl) (ec_of_eq rfl)) <|
           cc_let (ec_eCheckBundleProv (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)) <|
           cc_ret (ec_pair
             (ec_caseOpt (ec_eFindHonestPrin (ec_of_eq rfl) (ec_of_eq rfl)) (ec_of_eq rfl)
               (ec_inr (ec_inr (ec_inr (ec_inr (ec_inr (ec_inl (ec_wkE (ec_of_eq rfl)))))))))
             (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
               (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
               (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
               (ec_of_eq rfl) (ec_of_eq rfl))))
          cc_ret_incOn)
       cc_ret_incOn)
    cc_ret_incOn

private theorem cc_acceptCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (isOpk : Bool)
    {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S)}
    {getK : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getJ : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv)}
    {getOL : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat}
    {getHdr : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT}
    {nSid lSid oSid nK lK oK nJ lJ oJ nOL lOL oOL nH lH oH nP lP sP qP oP : ℕ}
    (hSid : ∀ {Δ} {v : Var Δ qT}, EC nSid lSid oSid (exprCert (mkSid (.var v))))
    (hK : ∀ {Δ} {v : Var Δ qT}, EC nK lK oK (exprCert (getK (.var v))))
    (hJ : ∀ {Δ} {v : Var Δ qT}, EC nJ lJ oJ (exprCert (getJ (.var v))))
    (hOL : ∀ {Δ} {v : Var Δ qT}, EC nOL lOL oOL (exprCert (getOL (.var v))))
    (hHdr : ∀ {Δ} {v : Var Δ qT}, EC nH lH oH (exprCert (getHdr (.var v))))
    {decKdfPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))}
    (hPlug : ∀ {Δ} st bE hdr d1 d2 d3 d4?, CC nP lP sP qP oP (compCert (canonChalTagB C) (decKdfPlug (Δ := Δ) st bE hdr d1 d2 d3 d4?))) :
    CC (nSid + nK + nJ + nOL + nH + nP + if isOpk then 1460 else 1360)
       (lSid + lK + lJ + lOL + lH + lP + if isOpk then 21200 else 19400)
       (sP + 3) (qP + if isOpk then 6 else 5)
       (oSid + oK + oJ + oOL + oH + oP + if isOpk then 70344 else 72298)
       (compCert (canonChalTagB C) (acceptCoreC (C := C) S b isOpk mkSid getK getJ getOL getHdr decKdfPlug)) :=
  cc_mono <|
  cc_guardOnline (C := C) (S := S) (b := b) <|
  cc_let hSid <| cc_let (ec_op (o := .finVal _) rfl hK) <| cc_let (ec_op (o := .finVal _) rfl hJ) <|
  cc_let hOL <| cc_let hHdr <|
  cc_ite
    (ec_and
      (ec_and (ec_of_eq rfl) (ec_and (ec_of_eq rfl)
        (ec_and (ec_if isOpk (ec_eOptU32Eq (ec_of_eq rfl) (ec_of_eq rfl)) (ec_eOptU32Eq (ec_of_eq rfl) (ec_of_eq rfl)))
          (ec_of_eq rfl))))
      (ec_if isOpk
        (ec_not (ec_anyB (ec_of_eq rfl) (ec_eNat3Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))))
        (ec_not (ec_anyB (ec_of_eq rfl) (ec_eNat3Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))))))
    (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
     cc_ite (ec_eKoskSenderOk (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))
       (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
        cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eNat2Eq (ec_of_eq rfl) (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_wkE (ec_of_eq rfl)))))
          cc_ret_incOn <|
        cc_let (ec_of_eq rfl) <|
        cc_caseOpt
          (ec_if isOpk
            (ec_caseOpt (ec_findB (ec_of_eq rfl) (ec_eNat3Eq (ec_of_eq rfl)
              (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_wkE (ec_of_eq rfl))))))
              (ec_of_eq rfl) (ec_of_eq rfl))
            (ec_of_eq rfl))
          cc_ret_incOn <|
        cc_ite
          (ec_not (ec_anyB (ec_of_eq rfl)
            (ec_and (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))
            (ec_and (ec_eU32Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))
            (ec_and (ec_eU32Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))
                    (ec_ePbEq (ec_wkE (ec_of_eq rfl)) (ec_of_eq rfl)))))))
          (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
           cc_ite (ec_of_eq rfl)
             (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
              cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
              cc_bind (cc_if isOpk (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl))) (cc_ret (ec_of_eq rfl))) <|
              cc_ite (ec_of_eq rfl)
                (cc_bind (hPlug _ _ _ _ _ _ _) <|
                 cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <|
                 cc_caseOpt (ec_of_eq rfl)
                   (cc_ret (ec_pair (ec_of_eq rfl)
                     (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
                       (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
                       (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
                       (ec_of_eq rfl) (ec_of_eq rfl)))) <|
                 cc_let (ec_pair (ec_of_eq rfl) (ec_pair (ec_of_eq rfl) (ec_pair (ec_of_eq rfl)
                   (ec_pair (ec_if isOpk (ec_of_eq rfl) (ec_of_eq rfl)) (ec_of_eq rfl))))) <|
                 cc_bind (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_ePartnerKeysEq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))))
                   cc_sampDRKey96 (cc_ret (ec_of_eq rfl))) <|
                 cc_let (ec_caseOpt (ec_eFindHonestPrin (ec_of_eq rfl) (ec_of_eq rfl)) (ec_of_eq rfl) (ec_of_eq rfl)) <|
                 cc_ret (ec_pair (ec_of_eq rfl)
                   (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl)
                     (ec_if isOpk
                       (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eNat3Eq (ec_of_eq rfl)
                         (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_pair (ec_wkE (ec_of_eq rfl)) (ec_wkE (ec_of_eq rfl)))))
                         (ec_of_eq rfl) (ec_of_eq rfl)))
                       (ec_of_eq rfl))
                     (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
                     (ec_if isOpk (ec_of_eq rfl) (ec_of_eq rfl))
                     (ec_if isOpk (ec_of_eq rfl) (ec_of_eq rfl))
                     (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
                     (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))))
                cc_ret_incOn)
             cc_ret_incOn)
          cc_ret_incOn)
       cc_ret_incOn)
    cc_ret_incOn

private theorem cc_kemCcaInitPlug (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    CC 280 9000 1 5 52758
      (compCert (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
        (kemCcaInitPlug S b st bu d1 d2 d3 d4?)) :=
  cc_mono <|
  cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_ePbEq (ec_wkE (ec_of_eq rfl)) (ec_of_eq rfl)))
    (cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
     cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) <| cc_let (ec_of_eq rfl) <|
     cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl))) <|
  cc_let (ec_of_eq rfl) <|
  cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) (cc_ret (ec_of_eq rfl)) <|
  cc_let (ec_of_eq rfl) <|
  cc_let (ec_caseOpt (ec_eFirstSlotBelow (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)) (ec_of_eq rfl) (ec_of_eq rfl)) <|
  cc_bind (cc_deriveRealHkdfC (C := Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle) _ _ _ _ _) (cc_ret (ec_of_eq rfl))

private theorem cc_kemCcaDecPlug (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bE : Var Δ spkEntryT) (hdr : Var Δ hdrT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    CC 360 12600 0 8 72298
      (compCert (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
        (kemCcaDecPlug S b st bE hdr d1 d2 d3 d4?)) :=
  cc_mono <|
  cc_caseOpt (ec_eFirstSlotBelow (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))
    (cc_ite (ec_of_eq rfl)
      (cc_ite (ec_of_eq rfl)
        (cc_let (ec_of_eq rfl) <| cc_bind (cc_query (u := canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle) rfl (ec_of_eq rfl)) <|
         cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) <|
         cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl)))
        (cc_ret (ec_of_eq rfl)))
      (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) <|
       cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl)))) <|
  cc_let (ec_of_eq rfl) <|
  cc_bind (cc_deriveRealHkdfC (C := Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle) _ _ _ _ _) (cc_ret (ec_of_eq rfl))

private theorem cc_evalSlotKdfPrfC (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bIdx sMin : Var Δ .nat)
    (randSs d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    CC 425 11260 3 6 74252
      (compCert (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
        (evalSlotKdfPrfC S b st bIdx sMin randSs d1 d2 d3 d4?)) :=
  cc_mono <|
  cc_ite (ec_of_eq rfl)
    (cc_caseOpt (ec_eFindPrfCache (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))
      (cc_bind cc_sampDRKey96 (cc_ret (ec_of_eq rfl))) (cc_ret (ec_of_eq rfl))) <|
  cc_ite (ec_of_eq rfl)
    (cc_ite (ec_of_eq rfl)
      (cc_let (ec_of_eq rfl) <|
       cc_bind (cc_caseOpt (ec_of_eq rfl)
         (cc_query (u := canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle) rfl (ec_of_eq rfl))
         (cc_query (u := canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle) rfl (ec_of_eq rfl)))
         (cc_ret (ec_of_eq rfl)))
      (cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl))))
    (cc_bind (cc_deriveRealHkdfC (C := Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle) _ _ _ _ _) (cc_ret (ec_of_eq rfl)))

private theorem cc_hkdfPrfInitPlug (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    CC 655 17060 4 9 103562
      (compCert (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
        (hkdfPrfInitPlug S b st bu d1 d2 d3 d4?)) :=
  cc_mono <|
  cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_ePbEq (ec_wkE (ec_of_eq rfl)) (ec_of_eq rfl)))
    (cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
     cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) <| cc_let (ec_of_eq rfl) <|
     cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl))) <|
  cc_let (ec_of_eq rfl) <|
  cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) (cc_ret (ec_of_eq rfl)) <|
  cc_let (ec_of_eq rfl) <|
  cc_caseOpt (ec_eFirstSlot (ec_of_eq rfl) (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)) <|
  cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <|
  cc_bind (cc_evalSlotKdfPrfC S b _ _ _ _ _ _ _ _) (cc_ret (ec_of_eq rfl))

private theorem cc_hkdfPrfDecPlug (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bE : Var Δ spkEntryT) (hdr : Var Δ hdrT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    CC 595 15960 3 9 99654
      (compCert (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
        (hkdfPrfDecPlug S b st bE hdr d1 d2 d3 d4?)) :=
  cc_mono <|
  cc_caseOpt (ec_eFirstSlot (ec_of_eq rfl) (ec_of_eq rfl))
    (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_caseOpt (ec_of_eq rfl) (cc_ret (ec_of_eq rfl)) <|
     cc_bind (cc_deriveRealHkdfC _ _ _ _ _) (cc_ret (ec_of_eq rfl))) <|
  cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <| cc_let (ec_of_eq rfl) <|
  cc_bind (cc_evalSlotKdfPrfC S b _ _ _ _ _ _ _ _) (cc_ret (ec_of_eq rfl))

/-! ### 7.2. Single-pass per-arm certificates (compositional, zero `kernel_rfl`) -/

private theorem cert_shared_0 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨280, 4500, 1, 2, 6000⟩ (initPrinArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_ite (ec_eOr (ec_anyB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) (ec_of_eq rfl))
      cc_ret_incOn <|
    cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
    cc_ret (ec_pair (ec_of_eq rfl)
      (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cert_shared_1 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨280, 3100, 0, 0, 4000⟩ (corruptIKArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
    cc_ret (ec_pair (ec_of_eq rfl)
      (ec_mkState (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eqN (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cert_shared_3 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨350, 6100, 1, 2, 26000⟩ (genOPKArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_ite (ec_eOr (ec_anyB (ec_of_eq rfl) (ec_eNat3Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) (ec_of_eq rfl))
      cc_ret_incOn <|
    cc_bind cc_sampBytes32 <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
    cc_ret (ec_pair (ec_of_eq rfl)
      (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cert_shared_8 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨1100, 13600, 0, 0, 79000⟩ (testSessionArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))))
      (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
        cc_ite (ec_of_eq rfl)
          (cc_ret (ec_pair (ec_of_eq rfl)
            (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
              (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
              (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
              (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl))))
          cc_ret_incOn) <|
    cc_ite (ec_of_eq rfl)
      (cc_ret (ec_pair (ec_of_eq rfl)
        (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
          (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
          (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
          (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
          (ec_of_eq rfl) (ec_of_eq rfl))))
      cc_ret_incOn

private theorem cert_shared_9 {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    compCertB (canonChalTagB C) ⟨20, 1000, 0, 1, 0⟩ (roQueryArm (C := C) S roMode) = true := by
  cases roMode
  · exact cc_to_certB (cc_ret (ec_of_eq rfl))
  · exact cc_to_certB (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)))

private theorem cert_shared_10 {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (allowRevealDh : Bool) :
    compCertB (canonChalTagB C) ⟨130, 1600, 0, 0, 0⟩
      (revealDhSecretsArm (C := C) S b allowRevealDh) = true := by
  cases allowRevealDh
  · exact cc_to_certB (cc_guardOnline cc_ret_incOn)
  · exact cc_to_certB (cc_guardOnline (cc_ret (ec_of_eq rfl)))

private theorem cert_shared_11 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨1060, 13200, 0, 0, 79000⟩
      (revealSessionKeyArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))))
      (cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
        cc_ite (ec_of_eq rfl) cc_ret_incOn <|
        cc_ret (ec_pair (ec_of_eq rfl)
          (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
            (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
            (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
            (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)))) <|
    cc_ite (ec_of_eq rfl) cc_ret_incOn <|
    cc_ret (ec_pair (ec_of_eq rfl)
      (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eSidEq S (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cert_shared_12 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨250, 3900, 0, 2, 2000⟩ (registerKeyArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_ite (ec_of_eq rfl)
      (cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <| cc_bind (cc_qPrim rfl (ec_of_eq rfl)) <|
        cc_ret (ec_pair (ec_of_eq rfl)
          (ec_mkState (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
            (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
            (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
            (ec_of_eq rfl) (ec_of_eq rfl))))
      cc_ret_incOn

private theorem cert_shared_13 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB C) ⟨340, 4200, 0, 0, 16000⟩ (revealSpkSkArm (C := C) S b) = true :=
  cc_to_certB <| cc_guardOnline <|
    cc_caseOpt (ec_findB (ec_of_eq rfl) (ec_eNat2Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl)))) cc_ret_incOn <|
    cc_ret (ec_pair (ec_of_eq rfl)
      (ec_mkState (ec_of_eq rfl)
        (ec_mapB (ec_of_eq rfl) (ec_ite (ec_eNat2Eq (ec_of_eq rfl) (ec_wkE (ec_of_eq rfl))) (ec_of_eq rfl) (ec_of_eq rfl)))
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)
        (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl)))

private theorem cert_finish {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compCertB (canonChalTagB C) ⟨1300, 15000, 1, 0, 96000⟩
      (hndlFinishC (C := C) S b hybridCheck) = true := by
  cases hybridCheck
  · exact cc_to_certB (cc_ite (ec_eAllTestedCleanMode S b false (ec_of_eq rfl)) (cc_ret (ec_of_eq rfl)) (cc_sample (ec_of_eq rfl)))
  · exact cc_to_certB (cc_ite (ec_and (ec_eAllTestedCleanMode S b true (ec_of_eq rfl)) (ec_eAllTestedCleanMode S b false (ec_of_eq rfl)))
      (cc_ret (ec_of_eq rfl)) (cc_sample (ec_of_eq rfl)))

private theorem cert_cca_init (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨60, 750, 4, 0, 1000⟩ (hndlKemCcaInitC S b) = true :=
  cc_to_certB <| cc_bind (cc_sample (ec_of_eq rfl)) <| cc_bind (cc_sample (ec_of_eq rfl)) <|
    cc_bind (cc_sample (ec_of_eq rfl)) <| cc_ret (ec_of_eq rfl)

private theorem cert_cca_2 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨750, 15000, 11, 7, 58000⟩ (genSpkArm S b true) = true :=
  cc_to_certB (cc_genSpkArm S b true)

private theorem cert_cca_4 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨1610, 32400, 5, 15, 136000⟩
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b)) = true :=
  cc_to_certB (cc_initiateCoreC S b true (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_kemCcaInitPlug S b))

private theorem cert_cca_5 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨1610, 32400, 5, 15, 136000⟩
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b)) = true :=
  cc_to_certB (cc_initiateCoreC S b false (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_kemCcaInitPlug S b))

private theorem cert_cca_6 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨1850, 34300, 3, 14, 146000⟩
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b)) = true :=
  cc_to_certB (cc_acceptCoreC S b true (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_kemCcaDecPlug S b))

private theorem cert_cca_7 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      ⟨1750, 32500, 3, 13, 148000⟩
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b)) = true :=
  cc_to_certB (cc_acceptCoreC S b false (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_kemCcaDecPlug S b))

private theorem cert_prf_init (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨70, 1100, 4, 0, 6500⟩ (hndlHkdfPrfInitC S b) = true :=
  cc_to_certB <| cc_bind (cc_sample (ec_of_eq rfl)) <| cc_bind (cc_sample (ec_of_eq rfl)) <|
    cc_bind (cc_sample (ec_of_eq rfl)) <| cc_ret (ec_of_eq rfl)

private theorem cert_prf_2 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨600, 12500, 9, 6, 52000⟩ (genSpkArm S b false) = true :=
  cc_to_certB (cc_genSpkArm S b false)

private theorem cert_prf_4 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨1985, 40450, 8, 19, 188000⟩
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b)) = true :=
  cc_to_certB (cc_initiateCoreC S b true (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_hkdfPrfInitPlug S b))

private theorem cert_prf_5 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨1985, 40450, 8, 19, 188000⟩
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b)) = true :=
  cc_to_certB (cc_initiateCoreC S b false (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_hkdfPrfInitPlug S b))

private theorem cert_prf_6 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨2085, 37600, 6, 15, 174000⟩
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b)) = true :=
  cc_to_certB (cc_acceptCoreC S b true (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_hkdfPrfDecPlug S b))

private theorem cert_prf_7 (S : Setup) (b : QueryBudget) :
    compCertB (canonChalTagB Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      ⟨1985, 35800, 6, 14, 176000⟩
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b)) = true :=
  cc_to_certB (cc_acceptCoreC S b false (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (ec_of_eq rfl) (cc_hkdfPrfDecPlug S b))

/-! ### 7.3. Exported `redOpsB`, `RedQueriesIn`, and `compKSB` theorems -/

theorem hndlKemCcaActiveRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck) = true := by
  simp only [redOpsB, hndlKemCcaActiveRed, Bool.and_eq_true]
  refine ⟨(unpack_compCertB (cert_cca_init S b)).1, ?_,
    (unpack_compCertB (cert_finish S b hybridCheck)).1⟩
  exact compOpsB_dispatchKeyIndQ pqMFOpB S rfl
    (unpack_compCertB (cert_shared_0 S b)).1 (unpack_compCertB (cert_shared_1 S b)).1
    (unpack_compCertB (cert_cca_2 S b)).1 (unpack_compCertB (cert_shared_3 S b)).1
    (unpack_compCertB (cert_cca_4 S b)).1 (unpack_compCertB (cert_cca_5 S b)).1
    (unpack_compCertB (cert_cca_6 S b)).1 (unpack_compCertB (cert_cca_7 S b)).1
    (unpack_compCertB (cert_shared_8 S b)).1 (unpack_compCertB (cert_shared_9 S roMode)).1
    (unpack_compCertB (cert_shared_10 S b allowRevealDh)).1
    (unpack_compCertB (cert_shared_11 S b)).1 (unpack_compCertB (cert_shared_12 S b)).1
    (unpack_compCertB (cert_shared_13 S b)).1

theorem hndlHkdfPrfActiveRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck) = true := by
  simp only [redOpsB, hndlHkdfPrfActiveRed, Bool.and_eq_true]
  refine ⟨(unpack_compCertB (cert_prf_init S b)).1, ?_,
    (unpack_compCertB (cert_finish S b hybridCheck)).1⟩
  exact compOpsB_dispatchKeyIndQ pqMFOpB S rfl
    (unpack_compCertB (cert_shared_0 S b)).1 (unpack_compCertB (cert_shared_1 S b)).1
    (unpack_compCertB (cert_prf_2 S b)).1 (unpack_compCertB (cert_shared_3 S b)).1
    (unpack_compCertB (cert_prf_4 S b)).1 (unpack_compCertB (cert_prf_5 S b)).1
    (unpack_compCertB (cert_prf_6 S b)).1 (unpack_compCertB (cert_prf_7 S b)).1
    (unpack_compCertB (cert_shared_8 S b)).1 (unpack_compCertB (cert_shared_9 S roMode)).1
    (unpack_compCertB (cert_shared_10 S b allowRevealDh)).1
    (unpack_compCertB (cert_shared_11 S b)).1 (unpack_compCertB (cert_shared_12 S b)).1
    (unpack_compCertB (cert_shared_13 S b)).1

theorem hndlKemCcaActiveRed_queriesIn (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (CanonKemCcaTag tightWidths)
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck) where
  init := queriesIn_of_compQueriesInB _ _ canonKemCcaTag_of_B _
    (unpack_compCertB (cert_cca_init S b)).2.1
  handle := queriesIn_of_compQueriesInB _ _ canonKemCcaTag_of_B _ <|
    compQueriesInB_dispatchKeyIndQ _ S
      (unpack_compCertB (cert_shared_0 S b)).2.1 (unpack_compCertB (cert_shared_1 S b)).2.1
      (unpack_compCertB (cert_cca_2 S b)).2.1 (unpack_compCertB (cert_shared_3 S b)).2.1
      (unpack_compCertB (cert_cca_4 S b)).2.1 (unpack_compCertB (cert_cca_5 S b)).2.1
      (unpack_compCertB (cert_cca_6 S b)).2.1 (unpack_compCertB (cert_cca_7 S b)).2.1
      (unpack_compCertB (cert_shared_8 S b)).2.1 (unpack_compCertB (cert_shared_9 S roMode)).2.1
      (unpack_compCertB (cert_shared_10 S b allowRevealDh)).2.1
      (unpack_compCertB (cert_shared_11 S b)).2.1 (unpack_compCertB (cert_shared_12 S b)).2.1
      (unpack_compCertB (cert_shared_13 S b)).2.1
  finish := queriesIn_of_compQueriesInB _ _ canonKemCcaTag_of_B _
    (unpack_compCertB (cert_finish S b hybridCheck)).2.1

theorem hndlHkdfPrfActiveRed_queriesIn (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (CanonHkdfPrfTag tightWidths)
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck) where
  init := queriesIn_of_compQueriesInB _ _ canonHkdfPrfTag_of_B _
    (unpack_compCertB (cert_prf_init S b)).2.1
  handle := queriesIn_of_compQueriesInB _ _ canonHkdfPrfTag_of_B _ <|
    compQueriesInB_dispatchKeyIndQ _ S
      (unpack_compCertB (cert_shared_0 S b)).2.1 (unpack_compCertB (cert_shared_1 S b)).2.1
      (unpack_compCertB (cert_prf_2 S b)).2.1 (unpack_compCertB (cert_shared_3 S b)).2.1
      (unpack_compCertB (cert_prf_4 S b)).2.1 (unpack_compCertB (cert_prf_5 S b)).2.1
      (unpack_compCertB (cert_prf_6 S b)).2.1 (unpack_compCertB (cert_prf_7 S b)).2.1
      (unpack_compCertB (cert_shared_8 S b)).2.1 (unpack_compCertB (cert_shared_9 S roMode)).2.1
      (unpack_compCertB (cert_shared_10 S b allowRevealDh)).2.1
      (unpack_compCertB (cert_shared_11 S b)).2.1 (unpack_compCertB (cert_shared_12 S b)).2.1
      (unpack_compCertB (cert_shared_13 S b)).2.1
  finish := queriesIn_of_compQueriesInB _ _ canonHkdfPrfTag_of_B _
    (unpack_compCertB (cert_finish S b hybridCheck)).2.1

theorem hndlKemCcaActiveRed_init_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨60, 750, 4, 0, 1000⟩
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).init = true :=
  (unpack_compCertB (cert_cca_init S b)).2.2

theorem hndlKemCcaActiveRed_handle_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨11500, 200000, 32, 75, 860000⟩
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).handle = true := by
  show compKSB _ (hndlKemCcaHandleC S b roMode allowRevealDh) = true
  refine compKSB_mono (B := KStats.dispatch14
      ⟨280, 4500, 1, 2, 6000⟩ ⟨280, 3100, 0, 0, 4000⟩ ⟨750, 15000, 11, 7, 58000⟩
      ⟨350, 6100, 1, 2, 26000⟩ ⟨1610, 32400, 5, 15, 136000⟩ ⟨1610, 32400, 5, 15, 136000⟩
      ⟨1850, 34300, 3, 14, 146000⟩ ⟨1750, 32500, 3, 13, 148000⟩ ⟨1100, 13600, 0, 0, 79000⟩
      ⟨20, 1000, 0, 1, 0⟩ ⟨130, 1600, 0, 0, 0⟩ ⟨1060, 13200, 0, 0, 79000⟩
      ⟨250, 3900, 0, 2, 2000⟩ ⟨340, 4200, 0, 0, 16000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  exact compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (unpack_compCertB (cert_shared_0 S b)).2.2 (unpack_compCertB (cert_shared_1 S b)).2.2
    (unpack_compCertB (cert_cca_2 S b)).2.2 (unpack_compCertB (cert_shared_3 S b)).2.2
    (unpack_compCertB (cert_cca_4 S b)).2.2 (unpack_compCertB (cert_cca_5 S b)).2.2
    (unpack_compCertB (cert_cca_6 S b)).2.2 (unpack_compCertB (cert_cca_7 S b)).2.2
    (unpack_compCertB (cert_shared_8 S b)).2.2 (unpack_compCertB (cert_shared_9 S roMode)).2.2
    (unpack_compCertB (cert_shared_10 S b allowRevealDh)).2.2
    (unpack_compCertB (cert_shared_11 S b)).2.2 (unpack_compCertB (cert_shared_12 S b)).2.2
    (unpack_compCertB (cert_shared_13 S b)).2.2

theorem hndlKemCcaActiveRed_finish_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨1300, 15000, 1, 0, 96000⟩
      (hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck).finish = true :=
  (unpack_compCertB (cert_finish S b hybridCheck)).2.2

theorem hndlHkdfPrfActiveRed_init_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨70, 1100, 4, 0, 6500⟩
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init = true :=
  (unpack_compCertB (cert_prf_init S b)).2.2

theorem hndlHkdfPrfActiveRed_handle_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨12500, 220000, 42, 84, 1020000⟩
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).handle = true := by
  show compKSB _ (hndlHkdfPrfHandleC S b roMode allowRevealDh) = true
  refine compKSB_mono (B := KStats.dispatch14
      ⟨280, 4500, 1, 2, 6000⟩ ⟨280, 3100, 0, 0, 4000⟩ ⟨600, 12500, 9, 6, 52000⟩
      ⟨350, 6100, 1, 2, 26000⟩ ⟨1985, 40450, 8, 19, 188000⟩ ⟨1985, 40450, 8, 19, 188000⟩
      ⟨2085, 37600, 6, 15, 174000⟩ ⟨1985, 35800, 6, 14, 176000⟩ ⟨1100, 13600, 0, 0, 79000⟩
      ⟨20, 1000, 0, 1, 0⟩ ⟨130, 1600, 0, 0, 0⟩ ⟨1060, 13200, 0, 0, 79000⟩
      ⟨250, 3900, 0, 2, 2000⟩ ⟨340, 4200, 0, 0, 16000⟩)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ ?_
  exact compKSB_dispatchKeyIndQ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (unpack_compCertB (cert_shared_0 S b)).2.2 (unpack_compCertB (cert_shared_1 S b)).2.2
    (unpack_compCertB (cert_prf_2 S b)).2.2 (unpack_compCertB (cert_shared_3 S b)).2.2
    (unpack_compCertB (cert_prf_4 S b)).2.2 (unpack_compCertB (cert_prf_5 S b)).2.2
    (unpack_compCertB (cert_prf_6 S b)).2.2 (unpack_compCertB (cert_prf_7 S b)).2.2
    (unpack_compCertB (cert_shared_8 S b)).2.2 (unpack_compCertB (cert_shared_9 S roMode)).2.2
    (unpack_compCertB (cert_shared_10 S b allowRevealDh)).2.2
    (unpack_compCertB (cert_shared_11 S b)).2.2 (unpack_compCertB (cert_shared_12 S b)).2.2
    (unpack_compCertB (cert_shared_13 S b)).2.2

theorem hndlHkdfPrfActiveRed_finish_ksb (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    compKSB ⟨1300, 15000, 1, 0, 96000⟩
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).finish = true :=
  (unpack_compCertB (cert_finish S b hybridCheck)).2.2

/-! ### 7.4. Literal wide-bit envelope (`compLitW` via `exprConstsLe` / `compConstsLe`) -/

@[expose] def exprConstsLe {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat k => k ≤ M
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k ≤ M ∧ exprConstsLe M a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .op _ a | _, _, .len a | _, _, .tconst a => exprConstsLe M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprConstsLe M a ∧ exprConstsLe M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ exprConstsLe M a ∧ exprConstsLe M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprConstsLe M a ∧ exprConstsLe M b ∧ exprConstsLe M c
  | _, _, .foldrB K a b c =>
      K ≤ M ∧ exprConstsLe M a ∧ exprConstsLe M b ∧ exprConstsLe M c

@[expose] def compConstsLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (M : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprConstsLe M e
  | _, _, .bind c k => compConstsLe M c ∧ compConstsLe M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprConstsLe M b ∧ compConstsLe M c ∧ compConstsLe M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ exprConstsLe M e ∧ compConstsLe M body
  | _, _, .consumeFirstM K l p mk =>
      K ≤ M ∧ exprConstsLe M l ∧ compConstsLe M p ∧ exprConstsLe M mk
  | _, _, .foldM K l z f =>
      K ≤ M ∧ exprConstsLe M l ∧ exprConstsLe M z ∧ compConstsLe M f

theorem exprLitW_le_of_constsLe {S : Sig} {O : Ops S} {M : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprConstsLe M e) :
    exprLitW e ≤ exprNodes e * (2 * bits M + 2) := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [exprLitW]
  | nat k =>
      have hk := bits_mono h
      simp only [exprLitW, exprNodes, Nat.one_mul]; omega
  | mulK k a ih | divK k a ih | modK k a ih =>
      have hk := bits_mono h.1; have ha := ih h.2
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | op _ a ih
  | len a ih | tconst a ih =>
      have ha := ih h
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      have ha := iha h.1; have hb := ihb h.2
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega
  | appendL K a b iha ihb | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
      have hK := bits_mono h.1; have ha := iha h.2.1; have hb := ihb h.2.2
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | tset a b c iha ihb ihc =>
      have ha := iha h.1; have hb := ihb h.2.1; have hc := ihc h.2.2
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega
  | foldrB K a b c iha ihb ihc =>
      have hK := bits_mono h.1; have ha := iha h.2.1; have hb := ihb h.2.2.1; have hc := ihc h.2.2.2
      simp only [exprLitW, exprNodes, Nat.add_mul, Nat.one_mul]; omega

theorem compLitW_le_of_constsLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {M : ℕ} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (h : compConstsLe M c) :
    compLitW c ≤ compNodes c * (2 * bits M + 2) := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have he := exprLitW_le_of_constsLe e h
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega
  | bind c k ihc ihk =>
      have hc := ihc h.1; have hk := ihk h.2
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      have hb := exprLitW_le_of_constsLe b h.1; have hc := ihc h.2.1; have hd := ihd h.2.2
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega
  | iter K e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
      have hK := bits_mono h.1; have he := exprLitW_le_of_constsLe e h.2.1; have hb := ih h.2.2
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega
  | consumeFirstM K l p mk ih =>
      have hK := bits_mono h.1; have hl := exprLitW_le_of_constsLe l h.2.1
      have hp := ih h.2.2.1; have hm := exprLitW_le_of_constsLe mk h.2.2.2
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega
  | foldM K l z f ih =>
      have hK := bits_mono h.1; have hl := exprLitW_le_of_constsLe l h.2.1
      have hz := exprLitW_le_of_constsLe z h.2.2.1; have hf := ih h.2.2.2
      simp only [compLitW, compNodes, Nat.add_mul, Nat.one_mul]; omega

private theorem exprConstsLe_rename (M : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprConstsLe M (exprRename ξ e) ↔ exprConstsLe M e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprConstsLe, *]

private theorem compConstsLe_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compConstsLe M (compRename ξ c) ↔ compConstsLe M c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compConstsLe, exprConstsLe_rename, *]

private theorem compConstsLe_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprConstsLe M qE)
    (h1 : compConstsLe M a1) (h2 : compConstsLe M a2)
    (h3 : compConstsLe M a3) (h4 : compConstsLe M a4)
    (h5 : compConstsLe M a5) (h6 : compConstsLe M a6)
    (h7 : compConstsLe M a7) (h8 : compConstsLe M a8)
    (h9 : compConstsLe M a9) (h10 : compConstsLe M a10)
    (h11 : compConstsLe M a11) (h12 : compConstsLe M a12)
    (h13 : compConstsLe M a13) (h14 : compConstsLe M a14) :
    compConstsLe M (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) := by
  simp only [dispatchKeyIndQ, compConstsLe, exprConstsLe, Expr.v0, compConstsLe_rename]
  exact ⟨hq, h1, trivial, h2, trivial, h3, trivial, h4, trivial, h5, trivial, h6, trivial, h7,
    trivial, h8, trivial, h9, trivial, h10, trivial, h11, trivial, h12, trivial, h13, h14⟩

/-- Shared upper bound on every numeric AST constant inside both HNDL active reductions. -/
@[expose] def hndlMaxConst (S : Setup) (b : QueryBudget) : ℕ :=
  max 1568 (2 * activeMOn S b)

private theorem activeM_le_hndlMaxConst (S : Setup) (b : QueryBudget) :
    0 ≤ hndlMaxConst S b ∧ 1 ≤ hndlMaxConst S b ∧ 32 ≤ hndlMaxConst S b ∧
    kyberPkLen ≤ hndlMaxConst S b ∧ kyberCtLen ≤ hndlMaxConst S b ∧
    activeMOn S b ≤ hndlMaxConst S b ∧ activeMId S b ≤ hndlMaxConst S b ∧
    activeMSpk S b ≤ hndlMaxConst S b ∧ activeMOpk S b ≤ hndlMaxConst S b ∧
    activeMSend S b ≤ hndlMaxConst S b ∧ activeMRecv S b ≤ hndlMaxConst S b ∧
    activeMSess S b ≤ hndlMaxConst S b ∧
    hndlKemDecQueryBudget S b ≤ hndlMaxConst S b ∧
    hndlHkdfPrfQueryBudget S b ≤ hndlMaxConst S b := by
  simp only [hndlMaxConst, activeMOn, activeMId, activeMSpk, activeMOpk, activeMSend, activeMRecv,
    activeMSess, hndlKemDecQueryBudget, hndlHkdfPrfQueryBudget, kyberPkLen, kyberCtLen]
  omega

private theorem cl_wkE {M : ℕ} {Γ : List (Ty pqAtomicSig)} {σ τ : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ τ} (h : exprConstsLe M e) : exprConstsLe M (wkE (σ := σ) e) :=
  (exprConstsLe_rename M e _).mpr h

private theorem cl_bind {C : ChallengerOracle} {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {m : Comp pqAtomicOps (pqAuthChalIface C) Γ t}
    {k : Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u}
    (hm : compConstsLe M m) (hk : compConstsLe M k) : compConstsLe M (.bind m k) := ⟨hm, hk⟩

private theorem cl_let {C : ChallengerOracle} {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t}
    {k : Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u}
    (he : exprConstsLe M e) (hk : compConstsLe M k) : compConstsLe M (.bind (.ret e) k) := ⟨he, hk⟩

private theorem cl_ite {C : ChallengerOracle} {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps (pqAuthChalIface C) Γ t}
    (hb : exprConstsLe M b) (hc : compConstsLe M c) (hd : compConstsLe M d) :
    compConstsLe M (.ite b c d) := ⟨hb, hc, hd⟩

private theorem cl_caseOpt {C : ChallengerOracle} {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt t)}
    {n : Comp pqAtomicOps (pqAuthChalIface C) Γ u}
    {s : Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u}
    (he : exprConstsLe M e) (hn : compConstsLe M n) (hs : compConstsLe M s) :
    compConstsLe M (.caseOpt e n s) := ⟨he, hn, hs⟩

private theorem cl_guardOnline {C : ChallengerOracle} {S : Setup} {b : QueryBudget} {M : ℕ}
    {qT : Ty pqAtomicSig}
    {body : Var [qT, hndlStateT S, keyIndQT S] qT →
            Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
              (.prod keyIndRT (hndlStateT S))}
    (hOn : activeMOn S b ≤ M) (hb : compConstsLe M (body .zero (.succ .zero))) :
    compConstsLe M (guardOnline (C := C) S b body) :=
  ⟨⟨trivial, hOn⟩, hb, trivial, trivial⟩

private theorem cl_incOnState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    {st : Expr pqAtomicOps Γ (hndlStateT S)} (h1 : 1 ≤ M) (hst : exprConstsLe M st) :
    exprConstsLe M (incOnState st) :=
  ⟨hst, hst, hst, trivial, trivial, trivial, trivial, trivial, ⟨⟨trivial, h1⟩, trivial⟩, trivial⟩

private theorem cl_ret_incOn {C : ChallengerOracle} {S : Setup} {Γ Γ₀ : List (Ty pqAtomicSig)}
    [HExt Γ₀ Γ] {M : ℕ} {st : Var Γ₀ (hndlStateT S)} (h1 : 1 ≤ M) :
    compConstsLe M (.ret (I := pqAuthChalIface C) (.pair rNone (incOnState (hv (Δ := Γ) st)))) :=
  ⟨trivial, cl_incOnState h1 trivial⟩

private theorem cl_mkState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19}
    (h1 : exprConstsLe M a1) (h2 : exprConstsLe M a2) (h3 : exprConstsLe M a3) (h4 : exprConstsLe M a4)
    (h5 : exprConstsLe M a5) (h6 : exprConstsLe M a6) (h7 : exprConstsLe M a7) (h8 : exprConstsLe M a8)
    (h9 : exprConstsLe M a9) (h10 : exprConstsLe M a10) (h11 : exprConstsLe M a11) (h12 : exprConstsLe M a12)
    (h13 : exprConstsLe M a13) (h14 : exprConstsLe M a14) (h15 : exprConstsLe M a15) (h16 : exprConstsLe M a16)
    (h17 : exprConstsLe M a17) (h18 : exprConstsLe M a18) (h19 : exprConstsLe M a19) :
    exprConstsLe M (mkState (S := S) (Γ := Γ) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19) :=
  ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, ⟨h7, h8, h9⟩, h10, h11, h12, h13, ⟨h14, h15, h16, h17, h18⟩, h19⟩

private theorem cl_eSidEq {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    {a b : Expr pqAtomicOps Γ (sidT S)} (ha : exprConstsLe M a) (hb : exprConstsLe M b) :
    exprConstsLe M (eSidEq S a b) :=
  ⟨ha, ⟨cl_wkE hb, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩, trivial,
    ⟨cl_wkE (cl_wkE hb), trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩, trivial,
    ⟨cl_wkE (cl_wkE (cl_wkE hb)), trivial, trivial, trivial, trivial,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩,
    ⟨cl_wkE (cl_wkE (cl_wkE hb)), trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩⟩

private theorem cl_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    {a b : Expr pqAtomicOps Γ partnerKeysT} (ha : exprConstsLe M a) (hb : exprConstsLe M b) :
    exprConstsLe M (ePartnerKeysEq a b) :=
  ⟨⟨ha, hb⟩, ⟨ha, hb⟩, ⟨ha, hb⟩, ⟨ha, ⟨hb, trivial, trivial⟩, cl_wkE hb, trivial, trivial, trivial⟩,
    ⟨ha, hb⟩, ⟨ha, hb⟩, ha, hb⟩

private theorem cl_eFindHonestPrin {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    {prins pkP8} (hId : M_id ≤ M) (hp : exprConstsLe M prins) (hk : exprConstsLe M pkP8) :
    exprConstsLe M (eFindHonestPrin (Γ := Γ) M_id prins pkP8) :=
  ⟨hId, hp, cl_wkE hk, trivial⟩

private theorem cl_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    {prins pkP8} (hId : M_id ≤ M) (hp : exprConstsLe M prins) (hk : exprConstsLe M pkP8) :
    exprConstsLe M (eIsHonestUncorrupted (Γ := Γ) M_id prins pkP8) :=
  ⟨cl_eFindHonestPrin hId hp hk, trivial, trivial⟩

private theorem cl_eResolveSigPk {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    {prins ikB ikBP8} (hId : M_id ≤ M) (hp : exprConstsLe M prins) (hik : exprConstsLe M ikB)
    (hp8 : exprConstsLe M ikBP8) :
    exprConstsLe M (eResolveSigPk (Γ := Γ) M_id prins ikB ikBP8) :=
  ⟨cl_eFindHonestPrin hId hp hp8, hik, trivial⟩

private theorem cl_eIsAdvReg {Γ : List (Ty pqAtomicSig)} {M M_on : ℕ}
    {adv pkP8} (hOn : M_on ≤ M) (ha : exprConstsLe M adv) (hk : exprConstsLe M pkP8) :
    exprConstsLe M (eIsAdvReg (Γ := Γ) M_on adv pkP8) :=
  ⟨hOn, ha, cl_wkE hk, trivial⟩

private theorem cl_eIsSpkRevealed {Γ : List (Ty pqAtomicSig)} {M M_spk : ℕ}
    {spks pkP8} (hSpk : M_spk ≤ M) (hs : exprConstsLe M spks) (hk : exprConstsLe M pkP8) :
    exprConstsLe M (eIsSpkRevealed (Γ := Γ) M_spk spks pkP8) :=
  ⟨hSpk, hs, trivial, cl_wkE hk, trivial⟩

private theorem cl_eKoskBundleOk {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk M_on : ℕ}
    {prins spks opks adv ikBP8 spkBP8 opkBP8?}
    (hId : M_id ≤ M) (hSpk : M_spk ≤ M) (hOpk : M_opk ≤ M) (hOn : M_on ≤ M)
    (hp : exprConstsLe M prins) (hs : exprConstsLe M spks) (ho : exprConstsLe M opks)
    (ha : exprConstsLe M adv) (h1 : exprConstsLe M ikBP8) (h2 : exprConstsLe M spkBP8)
    (h3 : exprConstsLe M opkBP8?) :
    exprConstsLe M (eKoskBundleOk (Γ := Γ) M_id M_spk M_opk M_on prins spks opks adv ikBP8 spkBP8 opkBP8?) :=
  ⟨⟨⟨cl_eFindHonestPrin hId hp h1, trivial, trivial⟩, trivial, cl_eIsAdvReg hOn ha h1⟩,
    ⟨⟨⟨hSpk, hs, cl_wkE h2, trivial⟩, trivial, cl_eIsAdvReg hOn ha h2⟩,
      h3, trivial, ⟨hOpk, cl_wkE ho, trivial, trivial⟩, trivial, cl_eIsAdvReg hOn (cl_wkE ha) trivial⟩⟩

private theorem cl_eKoskSenderOk {Γ : List (Ty pqAtomicSig)} {M M_id M_on : ℕ}
    {prins adv ikAP8} (hId : M_id ≤ M) (hOn : M_on ≤ M)
    (hp : exprConstsLe M prins) (ha : exprConstsLe M adv) (hk : exprConstsLe M ikAP8) :
    exprConstsLe M (eKoskSenderOk (Γ := Γ) M_id M_on prins adv ikAP8) :=
  ⟨⟨cl_eFindHonestPrin hId hp hk, trivial, trivial⟩, trivial, cl_eIsAdvReg hOn ha hk⟩

private theorem cl_eCheckBundleProv {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk : ℕ}
    {prins spks opks ikBP8 spkBP8 opkBP8? pqspkB}
    (hId : M_id ≤ M) (hSpk : M_spk ≤ M) (hOpk : M_opk ≤ M)
    (hp : exprConstsLe M prins) (hs : exprConstsLe M spks) (ho : exprConstsLe M opks)
    (h1 : exprConstsLe M ikBP8) (h2 : exprConstsLe M spkBP8) (h3 : exprConstsLe M opkBP8?)
    (h4 : exprConstsLe M pqspkB) :
    exprConstsLe M (eCheckBundleProv (Γ := Γ) M_id M_spk M_opk prins spks opks ikBP8 spkBP8 opkBP8? pqspkB) :=
  ⟨cl_eFindHonestPrin hId hp h1, ⟨trivial, trivial, trivial⟩, trivial,
    ⟨hSpk, cl_wkE (cl_wkE hs), ⟨trivial, trivial⟩, cl_wkE (cl_wkE (cl_wkE h2)), trivial⟩,
    ⟨cl_wkE (cl_wkE h3), trivial, hOpk, cl_wkE (cl_wkE (cl_wkE ho)), ⟨trivial, trivial⟩, trivial, trivial⟩,
    hSpk, cl_wkE (cl_wkE hs), ⟨trivial, trivial⟩, cl_wkE (cl_wkE (cl_wkE h4)), trivial⟩

private theorem cl_eFirstSlotBelow {Γ : List (Ty pqAtomicSig)} {M M_send : ℕ}
    {revSlots bIdx kCutoff ct} (hS : M_send ≤ M) (h1 : exprConstsLe M revSlots)
    (h2 : exprConstsLe M bIdx) (h3 : exprConstsLe M kCutoff) (h4 : exprConstsLe M ct) :
    exprConstsLe M (eFirstSlotBelow (Γ := Γ) M_send revSlots bIdx kCutoff ct) :=
  ⟨hS, h1, trivial, trivial,
    ⟨⟨⟨⟨⟨hS, cl_wkE (cl_wkE h2)⟩, trivial⟩, cl_wkE (cl_wkE h3)⟩, cl_wkE (cl_wkE h4), trivial⟩,
      trivial, trivial⟩,
    trivial⟩

private theorem cl_eFirstSlot {Γ : List (Ty pqAtomicSig)} {M M_send : ℕ}
    {revSlots ct} (hS : M_send ≤ M) (h1 : exprConstsLe M revSlots) (h2 : exprConstsLe M ct) :
    exprConstsLe M (eFirstSlot (Γ := Γ) M_send revSlots ct) :=
  ⟨hS, h1, trivial, trivial, ⟨⟨cl_wkE (cl_wkE h2), trivial⟩, trivial, trivial⟩, trivial⟩

private theorem cl_eFindPrfCache {Γ : List (Ty pqAtomicSig)} {M M_sess : ℕ}
    {cache bIdx sIdx dh1 dh2 dh3 dh4?} (hS : M_sess ≤ M) (h0 : exprConstsLe M cache)
    (h1 : exprConstsLe M bIdx) (h2 : exprConstsLe M sIdx) (h3 : exprConstsLe M dh1)
    (h4 : exprConstsLe M dh2) (h5 : exprConstsLe M dh3) (h6 : exprConstsLe M dh4?) :
    exprConstsLe M (eFindPrfCache (Γ := Γ) M_sess cache bIdx sIdx dh1 dh2 dh3 dh4?) :=
  ⟨⟨hS, h0, ⟨⟨⟨trivial, cl_wkE h1, cl_wkE h2⟩, trivial, cl_wkE h1, cl_wkE h2⟩, trivial,
    ⟨cl_wkE (cl_wkE h3), trivial⟩, ⟨cl_wkE (cl_wkE h4), trivial⟩, ⟨cl_wkE (cl_wkE h5), trivial⟩,
    cl_wkE (cl_wkE h6), ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩⟩, trivial, trivial⟩

private theorem exprConstsLe_eAllTestedCleanMode (S : Setup) (b : QueryBudget) (useRo : Bool)
    {Γ : List (Ty pqAtomicSig)} (st : Expr pqAtomicOps Γ (hndlStateT S))
    (hst : exprConstsLe (hndlMaxConst S b) st) :
    exprConstsLe (hndlMaxConst S b) (eAllTestedCleanMode S b useRo st) := by
  obtain ⟨_, _, _, _, _, _, hId, hSpk, _, hSend, hRecv, _, _, _⟩ := activeM_le_hndlMaxConst S b
  have hCorr : ∀ {Δ} {s : Expr pqAtomicOps Δ (initSessT S)} {st' : Expr pqAtomicOps Δ (hndlStateT S)},
      exprConstsLe (hndlMaxConst S b) st' → exprConstsLe (hndlMaxConst S b) s →
      exprConstsLe (hndlMaxConst S b)
        (if useRo then
           .and (isFresh s)
             (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins st') (pkPeerIkP8 (isPKeys s)))
               (eOr (.and (isSpkHon s) (.not (eIsSpkRevealed (activeMSpk S b) (stSpks st') (pkSpkP8 (isPKeys s)))))
                    (isOpkHon s)))
         else .and (isFresh s) (isPqHon s)) := by
    intro Δ s st' hst' hs; cases useRo
    · exact ⟨hs, hs⟩
    · exact ⟨hs, cl_eIsHonestUncorrupted hId hst' hs, trivial, ⟨hs, cl_eIsSpkRevealed hSpk hst' hs⟩, trivial, hs⟩
  exact ⟨⟨hSend, hst, trivial, cl_wkE hst, hCorr trivial trivial, trivial, hRecv, trivial,
      cl_ePartnerKeysEq (cl_wkE trivial) trivial, trivial, trivial⟩,
    ⟨hRecv, hst, trivial, cl_wkE hst, trivial, trivial,
      ⟨hSend, trivial, cl_ePartnerKeysEq trivial (cl_wkE trivial)⟩,
      ⟨hSend, trivial, cl_ePartnerKeysEq trivial (cl_wkE trivial), trivial, hCorr (cl_wkE trivial) trivial⟩,
      by cases useRo
         · exact trivial
         · exact ⟨cl_eIsHonestUncorrupted hId trivial trivial, cl_eIsSpkRevealed hSpk trivial trivial⟩⟩⟩

private theorem compConstsLe_hndlFinishC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compConstsLe (hndlMaxConst S b) (hndlFinishC (C := C) S b hybridCheck) := by
  refine cl_ite ?_ ⟨trivial, trivial, trivial⟩ trivial
  cases hybridCheck
  · exact exprConstsLe_eAllTestedCleanMode S b false _ trivial
  · exact ⟨exprConstsLe_eAllTestedCleanMode S b true _ trivial,
      exprConstsLe_eAllTestedCleanMode S b false _ trivial⟩

private theorem compConstsLe_sampBytes32 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compConstsLe M (sampBytes32 (C := C) (Γ := Γ)) := ⟨trivial, trivial⟩

private theorem compConstsLe_sampRandom64 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compConstsLe M (sampRandom64 (C := C) (Γ := Γ)) :=
  ⟨compConstsLe_sampBytes32 M, compConstsLe_sampBytes32 M, trivial, trivial⟩

private theorem compConstsLe_sampDRKey96 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compConstsLe M (sampDRKey96 (C := C) (Γ := Γ)) :=
  ⟨compConstsLe_sampBytes32 M, compConstsLe_sampBytes32 M, compConstsLe_sampBytes32 M, trivial, trivial, trivial⟩

private theorem cl_deriveRealHkdfC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    {M : ℕ} (dh1 dh2 dh3 ss : Var Γ₀ (PB 32)) (dh4? : Var Γ₀ (.opt (PB 32))) :
    compConstsLe M (deriveRealHkdfC (C := C) (Γ := Γ) dh1 dh2 dh3 ss dh4?) :=
  cl_caseOpt trivial
    ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩
    ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem cl_genNormalSlotsC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    {M M_send : ℕ} (hSend : M_send ≤ M) (h0 : 0 ≤ M) (h1 : 1 ≤ M) (pqPk : Var Γ₀ (PB 1568)) :
    compConstsLe M (genNormalSlotsC (C := C) (Γ := Γ) M_send pqPk) :=
  cl_bind
    ⟨hSend, ⟨h0, trivial⟩,
      cl_bind (compConstsLe_sampBytes32 M) <| cl_bind (compConstsLe_sampBytes32 M) <|
      cl_bind ⟨trivial, trivial⟩ <|
      cl_caseOpt trivial ⟨⟨trivial, h1⟩, trivial⟩
        ⟨cl_wkE ⟨trivial, h1⟩, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩⟩
    trivial

private theorem cl_genChalSlotsC {C : ChallengerOracle} {Γ Γ₀ : List (Ty pqAtomicSig)} [HExt Γ₀ Γ]
    {M M_send : ℕ} (hSend : M_send ≤ M) (h0 : 0 ≤ M) (h1 : 1 ≤ M)
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat) :
    compConstsLe M (genChalSlotsC (C := C) (Γ := Γ) M_send pkStar ctStar ssStar sStar) :=
  cl_bind
    ⟨hSend, ⟨h0, trivial⟩,
      cl_ite ⟨trivial, trivial⟩
        ⟨⟨trivial, h1⟩, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
        (cl_bind (compConstsLe_sampBytes32 M) <| cl_bind (compConstsLe_sampBytes32 M) <|
         cl_bind ⟨trivial, trivial⟩ <|
         cl_caseOpt trivial ⟨⟨trivial, h1⟩, trivial⟩
           ⟨⟨trivial, h1⟩, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩)⟩
    trivial

private theorem compConstsLe_shared_arms {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compConstsLe (hndlMaxConst S b) (initPrinArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (corruptIKArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (genOPKArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (testSessionArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (roQueryArm (C := C) S roMode) ∧
    compConstsLe (hndlMaxConst S b) (revealDhSecretsArm (C := C) S b allowRevealDh) ∧
    compConstsLe (hndlMaxConst S b) (revealSessionKeyArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (registerKeyArm (C := C) S b) ∧
    compConstsLe (hndlMaxConst S b) (revealSpkSkArm (C := C) S b) := by
  obtain ⟨_, h1, h32, _, _, hOn, hId, hSpk, hOpk, hSend, hRecv, _, _, _⟩ := activeM_le_hndlMaxConst S b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- initPrinArm
    exact cl_guardOnline hOn <|
      cl_ite ⟨⟨hId, trivial, trivial, cl_wkE trivial⟩, trivial, trivial, hId⟩ (cl_ret_incOn h1) <|
      cl_bind (compConstsLe_sampBytes32 _) <| cl_bind trivial <| cl_bind trivial <|
      ⟨⟨trivial, trivial⟩, cl_mkState ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
  · -- corruptIKArm
    exact cl_guardOnline hOn <|
      cl_caseOpt ⟨hId, trivial, trivial, cl_wkE trivial⟩ (cl_ret_incOn h1) <|
      ⟨⟨trivial, trivial⟩, cl_mkState ⟨hId, trivial, ⟨trivial, cl_wkE trivial⟩, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
  · -- genOPKArm
    exact cl_guardOnline hOn <|
      cl_ite ⟨⟨hOpk, trivial, ⟨trivial, cl_wkE ⟨trivial, trivial, trivial⟩⟩,
          ⟨trivial, cl_wkE ⟨trivial, trivial, trivial⟩⟩, trivial, cl_wkE ⟨trivial, trivial, trivial⟩⟩,
        trivial, trivial, hOpk⟩ (cl_ret_incOn h1) <|
      cl_bind (compConstsLe_sampBytes32 _) <| cl_bind trivial <| cl_bind trivial <|
      ⟨trivial, cl_mkState trivial trivial ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
  · -- testSessionArm
    exact cl_guardOnline hOn <|
      cl_caseOpt ⟨hSend, trivial, cl_eSidEq trivial (cl_wkE trivial)⟩
        (cl_caseOpt ⟨hRecv, trivial, cl_eSidEq trivial (cl_wkE trivial)⟩ (cl_ret_incOn h1) <|
          cl_ite ⟨trivial, trivial, trivial⟩
            ⟨⟨trivial, trivial, trivial⟩, cl_mkState trivial trivial trivial trivial trivial
              ⟨hRecv, trivial, cl_eSidEq trivial (cl_wkE trivial), ⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩
              trivial trivial trivial trivial trivial trivial trivial
              ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
            (cl_ret_incOn h1)) <|
      cl_ite ⟨trivial, trivial, trivial⟩
        ⟨⟨trivial, trivial, trivial⟩, cl_mkState trivial trivial trivial trivial
          ⟨hSend, trivial, cl_eSidEq trivial (cl_wkE trivial),
            ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩
          trivial trivial trivial trivial trivial trivial trivial trivial
          ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
        (cl_ret_incOn h1)
  · -- roQueryArm
    cases roMode
    · exact ⟨trivial, trivial⟩
    · exact cl_bind trivial ⟨trivial, trivial⟩
  · -- revealDhSecretsArm
    refine cl_guardOnline hOn ?_
    cases allowRevealDh
    · exact cl_ret_incOn h1
    · exact ⟨⟨⟨hId, trivial, trivial⟩, ⟨hSpk, trivial, trivial⟩, ⟨hOpk, trivial, trivial⟩, ⟨hSend, trivial, trivial⟩⟩,
        cl_incOnState h1 trivial⟩
  · -- revealSessionKeyArm
    exact cl_guardOnline hOn <|
      cl_caseOpt ⟨hSend, trivial, cl_eSidEq trivial (cl_wkE trivial)⟩
        (cl_caseOpt ⟨hRecv, trivial, cl_eSidEq trivial (cl_wkE trivial)⟩ (cl_ret_incOn h1) <|
          cl_ite trivial (cl_ret_incOn h1) <|
          ⟨trivial, cl_mkState trivial trivial trivial trivial trivial
            ⟨hRecv, trivial, cl_eSidEq trivial (cl_wkE trivial), ⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩
            trivial trivial trivial trivial trivial trivial trivial
            ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩) <|
      cl_ite trivial (cl_ret_incOn h1) <|
      ⟨trivial, cl_mkState trivial trivial trivial trivial
        ⟨hSend, trivial, cl_eSidEq trivial (cl_wkE trivial),
          ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩
  · -- registerKeyArm
    exact cl_guardOnline hOn <|
      cl_ite ⟨trivial, h32⟩
        (cl_bind trivial <| cl_bind trivial <|
          ⟨trivial, cl_mkState trivial trivial trivial ⟨trivial, trivial⟩
            trivial trivial trivial trivial trivial trivial trivial trivial trivial
            ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩)
        (cl_ret_incOn h1)
  · -- revealSpkSkArm
    exact cl_guardOnline hOn <|
      cl_caseOpt ⟨hSpk, trivial, ⟨trivial, cl_wkE ⟨trivial, trivial⟩⟩, trivial, cl_wkE ⟨trivial, trivial⟩⟩
        (cl_ret_incOn h1) <|
      ⟨trivial, cl_mkState trivial
        ⟨hSpk, trivial, ⟨⟨trivial, cl_wkE ⟨trivial, trivial⟩⟩, trivial, cl_wkE ⟨trivial, trivial⟩⟩,
          ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩

private theorem compConstsLe_genSpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (embedChal : Bool) :
    compConstsLe (hndlMaxConst S b) (genSpkArm (C := C) S b embedChal) := by
  obtain ⟨h0, h1, _, _, _, hOn, hId, hSpk, _, hSend, _, _, _, _⟩ := activeM_le_hndlMaxConst S b
  exact cl_guardOnline hOn <|
    cl_ite ⟨⟨hSpk, trivial, ⟨trivial, cl_wkE ⟨trivial, trivial⟩⟩, trivial, cl_wkE ⟨trivial, trivial⟩⟩,
      trivial, trivial, hSpk⟩ (cl_ret_incOn h1) <|
    cl_caseOpt ⟨hId, trivial, trivial, cl_wkE trivial⟩ (cl_ret_incOn h1) <|
    cl_bind (compConstsLe_sampBytes32 _) <| cl_bind trivial <| cl_bind trivial <|
    cl_bind (compConstsLe_sampRandom64 _) <| cl_bind ⟨trivial, trivial, trivial⟩ <|
    cl_bind (by
      cases embedChal
      · exact cl_bind (compConstsLe_sampRandom64 _) <| cl_bind trivial <| cl_let trivial <|
          cl_bind (cl_genNormalSlotsC hSend h0 h1 _) ⟨trivial, trivial, trivial⟩
      · exact cl_ite ⟨trivial, trivial⟩
          (cl_let trivial <| cl_let trivial <| cl_let trivial <| cl_let trivial <|
            cl_bind (cl_genChalSlotsC hSend h0 h1 _ _ _ _) ⟨trivial, trivial, trivial⟩)
          (cl_bind (compConstsLe_sampRandom64 _) <| cl_bind trivial <| cl_let trivial <|
            cl_bind (cl_genNormalSlotsC hSend h0 h1 _) ⟨trivial, trivial, trivial⟩)) <|
    cl_bind (compConstsLe_sampRandom64 _) <| cl_bind ⟨trivial, trivial, trivial⟩ <|
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      cl_mkState trivial
        ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩, trivial⟩
        trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial trivial
        ⟨trivial, h1⟩ ⟨trivial, h1⟩ trivial trivial trivial trivial⟩

private theorem compConstsLe_initiateCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getU : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getBu : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT)
    (hSid : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (mkSid e))
    (hU : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getU e))
    (hBu : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getBu e))
    (kdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) → (bu : Var Δ bundleT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) → (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (hPlug : ∀ {Δ} st bu dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (kdfPlug (Δ := Δ) st bu dh1 dh2 dh3 dh4?)) :
    compConstsLe (hndlMaxConst S b) (initiateCoreC (C := C) S b isOpk mkSid getU getBu kdfPlug) := by
  obtain ⟨_, h1, h32, hPk, _, hOn, hId, hSpk, hOpk, hSend, hRecv, _, _, _⟩ := activeM_le_hndlMaxConst S b
  have hOpkMode : ∀ {Δ} (bu : Var Δ bundleT),
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then Expr.caseOpt (buOpkB? (hv (Δ := Δ) bu)) (.bool false) (.bool true)
         else .caseOpt (buOpkB? (hv (Δ := Δ) bu)) (.bool true) (.bool false)) := by
    intro _ _; cases isOpk <;> exact ⟨trivial, trivial, trivial⟩
  exact cl_guardOnline hOn <|
    cl_let (hSid trivial) <| cl_let (hBu trivial) <|
    cl_ite ⟨hOpkMode _, ⟨⟨trivial, h32⟩, ⟨trivial, h32⟩, ⟨trivial, hPk⟩, trivial, trivial, trivial, h32⟩,
        ⟨trivial, hSend⟩, hSend, trivial, cl_eSidEq trivial (cl_wkE trivial)⟩
      (cl_caseOpt ⟨hId, trivial, trivial, cl_wkE (hU trivial)⟩ (cl_ret_incOn h1) <|
       cl_bind trivial <| cl_bind trivial <|
       cl_bind (cl_caseOpt trivial trivial (cl_bind trivial trivial)) <|
       cl_ite (cl_eKoskBundleOk hId hSpk hOpk hOn trivial trivial trivial trivial trivial trivial trivial)
         (cl_let (cl_eResolveSigPk hId trivial trivial trivial) <|
          cl_bind ⟨trivial, trivial, trivial⟩ <| cl_bind ⟨trivial, trivial, trivial⟩ <|
          cl_ite ⟨trivial, trivial⟩
            (cl_bind (compConstsLe_sampBytes32 _) <| cl_bind trivial <|
             cl_bind ⟨trivial, trivial⟩ <| cl_bind ⟨trivial, trivial⟩ <| cl_bind ⟨trivial, trivial⟩ <|
             cl_bind (cl_caseOpt trivial trivial (cl_bind ⟨trivial, trivial⟩ trivial)) <|
             cl_bind (hPlug _ _ _ _ _ _) <|
             cl_caseOpt trivial (cl_ret_incOn h1) <|
             cl_let trivial <| cl_let trivial <| cl_let trivial <| cl_let trivial <|
             cl_let ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ <|
             cl_bind (cl_caseOpt ⟨hRecv, trivial, cl_ePartnerKeysEq (cl_wkE trivial) trivial⟩
               (compConstsLe_sampDRKey96 _) trivial) <|
             cl_let (cl_eIsHonestUncorrupted hId trivial trivial) <|
             cl_let (cl_eCheckBundleProv hId hSpk hOpk trivial trivial trivial trivial trivial trivial trivial) <|
             ⟨⟨cl_eFindHonestPrin hId trivial trivial,
                ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial⟩,
                cl_wkE ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial⟩⟩,
              cl_mkState trivial trivial trivial trivial
                ⟨⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
                  trivial, trivial, trivial, trivial⟩, trivial⟩
                trivial trivial trivial trivial trivial trivial trivial trivial
                ⟨trivial, h1⟩ trivial ⟨trivial, h1⟩ trivial trivial trivial⟩)
            (cl_ret_incOn h1))
         (cl_ret_incOn h1))
      (cl_ret_incOn h1)

private theorem compConstsLe_acceptCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getK : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getJ : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
    (getOL : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT)
    (hSid : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (mkSid e))
    (hK : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getK e))
    (hJ : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getJ e))
    (hOL : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getOL e))
    (hHdr : ∀ {Δ} {e : Expr pqAtomicOps Δ qT}, exprConstsLe (hndlMaxConst S b) e →
      exprConstsLe (hndlMaxConst S b) (getHdr e))
    (decKdfPlug :
      ∀ {Δ : List (Ty pqAtomicSig)},
        (st : Var Δ (hndlStateT S)) → (bEntry : Var Δ spkEntryT) → (hdr : Var Δ hdrT) →
        (dh1 dh2 dh3 : Var Δ (PB 32)) → (dh4? : Var Δ (.opt (PB 32))) →
        Comp pqAtomicOps (pqAuthChalIface C) Δ
          (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))))
    (hPlug : ∀ {Δ} st bEntry hdr dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (decKdfPlug (Δ := Δ) st bEntry hdr dh1 dh2 dh3 dh4?)) :
    compConstsLe (hndlMaxConst S b)
      (acceptCoreC (C := C) S b isOpk mkSid getK getJ getOL getHdr decKdfPlug) := by
  obtain ⟨_, h1, h32, _, hCt, hOn, hId, hSpk, hOpk, hSend, hRecv, _, _, _⟩ := activeM_le_hndlMaxConst S b
  have hOpkIdOk : ∀ {Δ} (hdr : Var Δ hdrT) (olVal : Var Δ .nat),
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then eOptU32Eq (hdOpkId? (hv (Δ := Δ) hdr)) (.some (eU32OfNat (hv (Δ := Δ) olVal)))
         else eOptU32Eq (hdOpkId? (hv (Δ := Δ) hdr)) .none) := by
    intro _ _ _; cases isOpk <;> exact ⟨trivial, ⟨trivial, trivial, trivial⟩, cl_wkE trivial, trivial, trivial, trivial⟩
  have hUsedOk : ∀ {Δ} (st : Var Δ (hndlStateT S)) (k3 : Expr pqAtomicOps Δ (.prod .nat (.prod .nat .nat))),
      exprConstsLe (hndlMaxConst S b) k3 →
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then .not (.anyB (activeMRecv S b) (stUsedOpk (hv (Δ := Δ) st)) (eNat3Eq (.var .zero) (wkE k3)))
         else .not (.anyB (activeMRecv S b) (stUsedNoOpk (hv (Δ := Δ) st)) (eNat3Eq (.var .zero) (wkE k3)))) := by
    intro _ _ _ hk; cases isOpk <;> exact ⟨hRecv, trivial, ⟨trivial, cl_wkE hk⟩, ⟨trivial, cl_wkE hk⟩, trivial, cl_wkE hk⟩
  have hOpkLk : ∀ {Δ} (st : Var Δ (hndlStateT S)) (kVal jVal olVal : Var Δ .nat),
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then
           Expr.caseOpt (.findB (activeMOpk S b) (stOpks (hv (Δ := Δ) st))
             (eNat3Eq (.fst (.var .zero))
               (.pair (wkE (hv (Δ := Δ) kVal)) (.pair (wkE (hv (Δ := Δ) jVal)) (wkE (hv (Δ := Δ) olVal))))))
             .none (.ite (oeCons (.snd (.var .zero))) .none (.some (.snd (.var .zero))))
         else .some (.pair (eEmptyPb 32) (.pair (eEmptyPb 32) (.pair (eEmptyPb 32) (.bool false))))) := by
    intro _ _ _ _ _; cases isOpk
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · exact ⟨⟨hOpk, trivial, ⟨trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩,
        ⟨trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩,
        trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩, trivial, trivial, trivial, trivial⟩
  have hDh4 : ∀ {Δ} (oEntry : Var Δ opkEntryT) (hdr : Var Δ hdrT),
      compConstsLe (hndlMaxConst S b)
        (if isOpk then
           bindV (C := C) (qPrim .x25519 (.pair (oeOpkSk (hv (Δ := Δ) oEntry)) (hdEkAPk (hv (Δ := Δ) hdr)))) fun d4 =>
             .ret (.some (hv d4))
         else .ret .none) := by
    intro _ _ _; cases isOpk
    · exact trivial
    · exact cl_bind ⟨trivial, trivial⟩ trivial
  have hOpkP8 : ∀ {Δ} (oEntry : Var Δ opkEntryT),
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then Expr.some (oeOpkPkP8 (hv (Δ := Δ) oEntry)) else .none) := by
    intro _ _; cases isOpk <;> exact trivial
  have hOpks' : ∀ {Δ} (st : Var Δ (hndlStateT S)) (kVal jVal olVal : Var Δ .nat),
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then
           Expr.mapB (activeMOpk S b) (stOpks (hv (Δ := Δ) st))
             (.ite (eNat3Eq (.fst (.var .zero))
                 (.pair (wkE (hv (Δ := Δ) kVal)) (.pair (wkE (hv (Δ := Δ) jVal)) (wkE (hv (Δ := Δ) olVal)))))
               (.pair (.fst (.var .zero))
                 (.pair (oeOpkSk (.snd (.var .zero)))
                   (.pair (oeOpkPk (.snd (.var .zero)))
                     (.pair (oeOpkPkP8 (.snd (.var .zero))) (.bool true)))))
               (.var .zero))
         else stOpks (hv (Δ := Δ) st)) := by
    intro _ _ _ _ _; cases isOpk
    · exact trivial
    · exact ⟨hOpk, trivial, ⟨⟨trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩,
        ⟨trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩,
        trivial, cl_wkE trivial, cl_wkE trivial, cl_wkE trivial⟩,
        ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
  have hUOpk' : ∀ {Δ} (st : Var Δ (hndlStateT S)) (k3' : Expr pqAtomicOps Δ (.prod .nat (.prod .nat .nat))),
      exprConstsLe (hndlMaxConst S b) k3' →
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then .cons k3' (stUsedOpk (hv (Δ := Δ) st)) else stUsedOpk (hv (Δ := Δ) st)) := by
    intro _ _ _ hk; cases isOpk
    · exact trivial
    · exact ⟨hk, trivial⟩
  have hUNoOpk' : ∀ {Δ} (st : Var Δ (hndlStateT S)) (k3' : Expr pqAtomicOps Δ (.prod .nat (.prod .nat .nat))),
      exprConstsLe (hndlMaxConst S b) k3' →
      exprConstsLe (hndlMaxConst S b)
        (if isOpk then stUsedNoOpk (hv (Δ := Δ) st) else .cons k3' (stUsedNoOpk (hv (Δ := Δ) st))) := by
    intro _ _ _ hk; cases isOpk
    · exact ⟨hk, trivial⟩
    · exact trivial
  exact cl_guardOnline hOn <|
    cl_let (hSid trivial) <| cl_let (hK trivial) <| cl_let (hJ trivial) <| cl_let (hOL trivial) <| cl_let (hHdr trivial) <|
    cl_ite ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hOpkIdOk _ _, ⟨trivial, h32⟩, ⟨trivial, h32⟩, ⟨trivial, hCt⟩, trivial, hRecv⟩,
        hUsedOk _ _ ⟨trivial, trivial, trivial⟩⟩
      (cl_bind trivial <|
       cl_ite (cl_eKoskSenderOk hId hOn trivial trivial trivial)
         (cl_caseOpt ⟨hId, trivial, trivial, cl_wkE trivial⟩ (cl_ret_incOn h1) <|
          cl_caseOpt ⟨hSpk, trivial, ⟨trivial, cl_wkE trivial, cl_wkE trivial⟩, trivial, cl_wkE trivial, cl_wkE trivial⟩
            (cl_ret_incOn h1) <|
          cl_let trivial <|
          cl_caseOpt (hOpkLk _ _ _ _) (cl_ret_incOn h1) <|
          cl_ite ⟨hRecv, trivial, ⟨trivial, cl_wkE trivial⟩, ⟨trivial, cl_wkE trivial⟩, ⟨trivial, cl_wkE trivial⟩,
              cl_wkE trivial, trivial⟩
            (cl_bind trivial <|
             cl_ite trivial
               (cl_bind ⟨trivial, trivial⟩ <| cl_bind ⟨trivial, trivial⟩ <| cl_bind ⟨trivial, trivial⟩ <|
                cl_bind (hDh4 _ _) <|
                cl_ite ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
                  (cl_bind (hPlug _ _ _ _ _ _ _) <|
                   cl_let trivial <| cl_let trivial <|
                   cl_caseOpt trivial
                     ⟨trivial, cl_mkState trivial trivial trivial trivial trivial trivial trivial trivial trivial
                       trivial trivial trivial trivial ⟨trivial, h1⟩ trivial trivial trivial trivial trivial⟩ <|
                   cl_let ⟨trivial, trivial, trivial, hOpkP8 _, trivial, trivial, trivial⟩ <|
                   cl_bind (cl_caseOpt ⟨hSend, trivial, cl_ePartnerKeysEq trivial (cl_wkE trivial)⟩
                     (compConstsLe_sampDRKey96 _) trivial) <|
                   cl_let ⟨cl_eFindHonestPrin hId trivial trivial, trivial, trivial⟩ <|
                   ⟨⟨trivial, trivial, trivial⟩,
                    cl_mkState trivial trivial (hOpks' _ _ _ _) trivial trivial
                      ⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩
                      (hUOpk' _ _ ⟨trivial, trivial, trivial⟩) (hUNoOpk' _ _ ⟨trivial, trivial, trivial⟩)
                      ⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩
                      trivial trivial trivial trivial
                      ⟨trivial, h1⟩ trivial trivial ⟨trivial, h1⟩ trivial trivial⟩)
                  (cl_ret_incOn h1))
               (cl_ret_incOn h1))
            (cl_ret_incOn h1))
         (cl_ret_incOn h1))
      (cl_ret_incOn h1)

theorem hndlKemCcaActiveRed_constsLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaActiveRed S b roMode allowRevealDh hybridCheck
    compConstsLe (hndlMaxConst S b) R.init ∧
    compConstsLe (hndlMaxConst S b) R.handle ∧
    compConstsLe (hndlMaxConst S b) R.finish := by
  obtain ⟨h0, h1, _, _, _, _, _, hSpk, _, hSend, _, _, hKemQ, _⟩ := activeM_le_hndlMaxConst S b
  obtain ⟨hA0, hA1, hA3, hA8, hA9, hA10, hA11, hA12, hA13⟩ :=
    compConstsLe_shared_arms (C := Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.kemCcaOracle)
      S b roMode allowRevealDh
  have hInitPlug : ∀ {Δ} st bu dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (kemCcaInitPlug S b (Δ := Δ) st bu dh1 dh2 dh3 dh4?) := fun _ _ _ _ _ _ =>
    cl_caseOpt ⟨hSpk, trivial, cl_wkE trivial, trivial⟩
      (cl_bind (compConstsLe_sampBytes32 _) <| cl_bind ⟨trivial, trivial⟩ <|
       cl_caseOpt trivial trivial <| cl_let trivial <|
       cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial, trivial⟩) <|
    cl_let trivial <|
    cl_caseOpt ⟨hSend, trivial, trivial, cl_wkE trivial⟩ trivial <|
    cl_let trivial <|
    cl_let ⟨cl_eFirstSlotBelow hSend trivial trivial ⟨⟨⟨hSend, trivial⟩, trivial⟩, h1⟩ trivial, trivial, trivial⟩ <|
    cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial, trivial⟩
  have hDecPlug : ∀ {Δ} st bEntry hdr dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (kemCcaDecPlug S b (Δ := Δ) st bEntry hdr dh1 dh2 dh3 dh4?) := fun _ _ _ _ _ _ _ =>
    cl_caseOpt (cl_eFirstSlotBelow hSend trivial trivial ⟨⟨⟨hSend, trivial⟩, trivial⟩, h1⟩ trivial)
      (cl_ite ⟨trivial, trivial⟩
        (cl_ite ⟨h0, trivial⟩
          (cl_let ⟨trivial, h1⟩ <| cl_bind trivial <|
           cl_caseOpt trivial ⟨trivial, trivial, trivial⟩ <|
           cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩)
          ⟨trivial, trivial, trivial⟩)
        (cl_bind ⟨trivial, trivial⟩ <|
         cl_caseOpt trivial ⟨trivial, trivial, trivial⟩ <|
         cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩)) <|
    cl_let trivial <|
    cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩
  refine ⟨?_, ?_, compConstsLe_hndlFinishC S b hybridCheck⟩
  · exact cl_bind trivial <| cl_bind trivial <| cl_bind trivial <|
      ⟨trivial, cl_mkState trivial trivial trivial trivial trivial trivial trivial trivial trivial
        trivial trivial trivial trivial h0 h0 h0 h0 hKemQ trivial⟩
  · dsimp only [hndlKemCcaActiveRed, hndlKemCcaHandleC]
    refine compConstsLe_dispatchKeyIndQ (hndlMaxConst S b) S trivial
      hA0 hA1 (compConstsLe_genSpkArm S b true) hA3 ?_ ?_ ?_ ?_
      hA8 hA9 hA10 hA11 hA12 hA13
    · refine compConstsLe_initiateCoreC S b true _ _ _ ?_ ?_ ?_ _ hInitPlug
      · exact fun h => ⟨h, h⟩
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_initiateCoreC S b false _ _ _ ?_ ?_ ?_ _ hInitPlug
      · exact fun h => ⟨h, h⟩
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_acceptCoreC S b true _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ hDecPlug
      · exact fun h => ⟨h, h, h⟩
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_acceptCoreC S b false _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ hDecPlug
      · exact fun h => ⟨h, h, h⟩
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h

theorem hndlHkdfPrfActiveRed_constsLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck
    compConstsLe (hndlMaxConst S b) R.init ∧
    compConstsLe (hndlMaxConst S b) R.handle ∧
    compConstsLe (hndlMaxConst S b) R.finish := by
  obtain ⟨h0, h1, _, _, _, _, _, hSpk, _, hSend, _, hSess, _, hPrfQ⟩ := activeM_le_hndlMaxConst S b
  obtain ⟨hA0, hA1, hA3, hA8, hA9, hA10, hA11, hA12, hA13⟩ :=
    compConstsLe_shared_arms (C := Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.hkdfPrfOracle)
      S b roMode allowRevealDh
  have hEvalSlot : ∀ {Δ} st bIdx sMin randSs dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b)
        (evalSlotKdfPrfC S b (Δ := Δ) st bIdx sMin randSs dh1 dh2 dh3 dh4?) := fun _ _ _ _ _ _ _ _ =>
    cl_ite ⟨⟨⟨hSend, trivial⟩, trivial⟩, ⟨hSend, trivial⟩, trivial⟩
      (cl_caseOpt (cl_eFindPrfCache hSess trivial trivial trivial trivial trivial trivial trivial)
        (cl_bind (compConstsLe_sampDRKey96 _) <|
         ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial⟩)
        ⟨trivial, trivial, trivial⟩) <|
    cl_ite ⟨⟨⟨hSend, trivial⟩, trivial⟩, ⟨hSend, trivial⟩, trivial⟩
      (cl_ite ⟨h0, trivial⟩
        (cl_let ⟨trivial, h1⟩ <|
         cl_bind (cl_caseOpt trivial ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩)
           ⟨trivial, trivial, trivial⟩)
        (cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩))
      (cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩)
  have hInitPlug : ∀ {Δ} st bu dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (hkdfPrfInitPlug S b (Δ := Δ) st bu dh1 dh2 dh3 dh4?) := fun _ _ _ _ _ _ =>
    cl_caseOpt ⟨hSpk, trivial, cl_wkE trivial, trivial⟩
      (cl_bind (compConstsLe_sampBytes32 _) <| cl_bind ⟨trivial, trivial⟩ <|
       cl_caseOpt trivial trivial <| cl_let trivial <|
       cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial, trivial⟩) <|
    cl_let trivial <|
    cl_caseOpt ⟨hSend, trivial, trivial, cl_wkE trivial⟩ trivial <|
    cl_let trivial <|
    cl_caseOpt (cl_eFirstSlot hSend trivial trivial) trivial <|
    cl_let trivial <| cl_let trivial <| cl_let trivial <|
    cl_bind (hEvalSlot _ _ _ _ _ _ _ _) ⟨trivial, trivial⟩
  have hDecPlug : ∀ {Δ} st bEntry hdr dh1 dh2 dh3 dh4?,
      compConstsLe (hndlMaxConst S b) (hkdfPrfDecPlug S b (Δ := Δ) st bEntry hdr dh1 dh2 dh3 dh4?) := fun _ _ _ _ _ _ _ =>
    cl_caseOpt (cl_eFirstSlot hSend trivial trivial)
      (cl_bind ⟨trivial, trivial⟩ <|
       cl_caseOpt trivial ⟨trivial, trivial, trivial⟩ <|
       cl_bind (cl_deriveRealHkdfC _ _ _ _ _) ⟨trivial, trivial, trivial⟩) <|
    cl_let trivial <| cl_let trivial <| cl_let trivial <|
    cl_bind (hEvalSlot _ _ _ _ _ _ _ _) ⟨trivial, trivial⟩
  refine ⟨?_, ?_, compConstsLe_hndlFinishC S b hybridCheck⟩
  · exact cl_bind trivial <| cl_bind trivial <| cl_bind trivial <|
      ⟨trivial, cl_mkState trivial trivial trivial trivial trivial trivial trivial trivial trivial
        trivial trivial trivial ⟨trivial, trivial, trivial⟩ h0 h0 h0 h0 hPrfQ trivial⟩
  · dsimp only [hndlHkdfPrfActiveRed, hndlHkdfPrfHandleC]
    refine compConstsLe_dispatchKeyIndQ (hndlMaxConst S b) S trivial
      hA0 hA1 (compConstsLe_genSpkArm S b false) hA3 ?_ ?_ ?_ ?_
      hA8 hA9 hA10 hA11 hA12 hA13
    · refine compConstsLe_initiateCoreC S b true _ _ _ ?_ ?_ ?_ _ hInitPlug
      · exact fun h => ⟨h, h⟩
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_initiateCoreC S b false _ _ _ ?_ ?_ ?_ _ hInitPlug
      · exact fun h => ⟨h, h⟩
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_acceptCoreC S b true _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ hDecPlug
      · exact fun h => ⟨h, h, h⟩
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
    · refine compConstsLe_acceptCoreC S b false _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ hDecPlug
      · exact fun h => ⟨h, h, h⟩
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h
      · exact fun h => h

end StaticCerts

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs
