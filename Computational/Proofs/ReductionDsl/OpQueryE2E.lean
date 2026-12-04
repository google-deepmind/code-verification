/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySess
public import Computational.Specifications.Assumptions.Assumptions

/-!
# Op-as-query table for the E2E / CLI composition operations (untrusted)

The composition reductions (`redsHalted`) run over `atomicE2EOps`, which adds the PQXDH handshake
primitives `atomicPqxdhOps P` to the adapter, point and session primitive tables. Under option C
the handshake primitives are the trusted `primSpec` oracle (answered by `primImpl P`) and the
session primitives are `sessPrimSpec`. This file gives:

* `pqxdhTbl pp`: every `AtomicPqxdhOp` as one `primSpec` query through an arbitrary single-query
  embedding `pp : TEmbed primSpec T'`, decoded by the same `take`-truncation as
  `AtomicPqxdhOp.eval`;
* `PrimDetP P pp ans` (`ans` answers every embedded `primSpec` query by `primAns P`) and
  `pqxdhTbl_ok`;
* `e2eTbl pe pp` matching `atomicE2EOps` and `e2eTbl_ok` from `PrimDet` (session primitives,
  `OpQuerySess`) and `PrimDetP`.
-/

@[expose] public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQueryE2E

open OracleSpec OracleComp
open _root_.ReductionDsl SessionPrim
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA
open Computational.Proofs.ReductionDsl.OpQuery
open Computational.Proofs.ReductionDsl.OpQuerySess
open SignalPqxdh (PrimQuery primSpec)

/-- The deterministic answer of `primImpl P` to `q`. -/
def primAns (P : SignalPqxdh.Primitives) : (q : PrimQuery) → primSpec q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

theorem primImpl_eq_pure_primAns (P : SignalPqxdh.Primitives) (q : PrimQuery) :
    SignalPqxdh.primImpl P q = pure (primAns P q) := by
  cases q <;> rfl

section Pqxdh

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'} (pp : TEmbed primSpec T')

/-- The `primSpec` query of a PQXDH op. -/
def pqxdhQ : (o : AtomicPqxdhOp) → (AtomicPqxdhOp.dom ℓ Pt o).denote → PrimQuery
  | .x25519, (sk, pk) => .x25519 sk pk
  | .x25519Base, sk => .x25519Base sk
  | .pow8, pk => .pow8 pk
  | .isCanonical, pk => .isCanonical pk
  | .sigPkGen, sk => .sigPkGen sk
  | .sigSign, (sk, (msg, rnd)) => .sigSign sk msg rnd
  | .sigVerify, (pk, (msg, sig)) => .sigVerify pk msg sig
  | .kemKeyGen, seed => .kemKeyGen seed
  | .kemEncaps, (pk, coins) => .kemEncaps pk coins
  | .kemDecaps, (sk, ct) => .kemDecaps sk ct
  | .hkdfDerive96, ikm => .hkdfDerive96 ikm

/-- Decoding of the `primSpec` answer of a PQXDH op (the truncations of `AtomicPqxdhOp.eval`). -/
def pqxdhDec : (o : AtomicPqxdhOp) → (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) →
    primSpec (pqxdhQ ℓ Pt o x) → (AtomicPqxdhOp.cod ℓ Pt o).denote
  | .x25519, (_, _), a => a.take 32
  | .x25519Base, _, a => a.take 32
  | .pow8, _, a => a.take 32
  | .isCanonical, _, a => a
  | .sigPkGen, _, a => a.take 32
  | .sigSign, (_, (_, _)), a => a.take 64
  | .sigVerify, (_, (_, _)), a => a
  | .kemKeyGen, _, a => let (pk, sk) := a; (pk.take 1568, sk.take 3168)
  | .kemEncaps, (_, _), a => a.map fun (ss, ct) => (ss.take 32, ct.take 1568)
  | .kemDecaps, (_, _), a => a.map (·.take 32)
  | .hkdfDerive96, _, a => (a.rootKey.take 32, (a.chainKey.take 32, a.pqrKey.take 32))

theorem pqxdh_bridge (P : SignalPqxdh.Primitives) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    pqxdhDec ℓ Pt o x (primAns P (pqxdhQ ℓ Pt o x)) = AtomicPqxdhOp.eval ℓ Pt P o x := by
  cases o <;> rfl

/-- PQXDH handshake ops as `primSpec` queries through `pp`. -/
def pqxdhTbl (P : SignalPqxdh.Primitives) : OpQTbl (atomicPqxdhOps ℓ Pt P) T' := fun o =>
  some { q := fun x => pp.emb (pqxdhQ ℓ Pt o x)
         dec := fun x a => pqxdhDec ℓ Pt o x (pp.cast (pqxdhQ ℓ Pt o x) a) }

/-- `ans` answers every `primSpec` query (through `pp`) by `primAns P`. -/
def PrimDetP {ι : Type} {T : OracleSpec ι} (P : SignalPqxdh.Primitives)
    (ans : QueryImpl T' (OracleComp T)) : Prop :=
  ∀ q : PrimQuery, pp.cast q <$> ans (pp.emb q) = pure (primAns P q)

variable {ℓ Pt pp}

theorem PrimDetP.map {ι : Type} {T : OracleSpec ι} {P : SignalPqxdh.Primitives}
    {ans : QueryImpl T' (OracleComp T)} (hP : PrimDetP pp P ans) {β : Type} (q : PrimQuery)
    (f : primSpec q → β) :
    (fun a => f (pp.cast q a)) <$> ans (pp.emb q) = pure (f (primAns P q)) := by
  rw [show (fun a => f (pp.cast q a)) = f ∘ pp.cast q from rfl, comp_map, hP q, map_pure]

theorem pqxdhTbl_ok {ι : Type} {T : OracleSpec ι} {P : SignalPqxdh.Primitives}
    {ans : QueryImpl T' (OracleComp T)} (hP : PrimDetP pp P ans) :
    TblOK (atomicPqxdhOps ℓ Pt P) (pqxdhTbl ℓ Pt pp P) ans := by
  intro o e he x
  simp only [pqxdhTbl, Option.some.injEq] at he
  subst he
  exact (hP.map _ _).trans (congrArg pure (pqxdh_bridge ℓ Pt P o x))

end Pqxdh

/-! ## The composed E2E table -/

section E2E

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'}
  (pe : TEmbed (sessPrimSpec ℓ Pt) T') (pp : TEmbed primSpec T')

/-- Table on `atomicE2EOps`: pure ops stay ops; every primitive op becomes one query. -/
def e2eTbl (P : SignalPqxdh.Primitives) (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpQTbl (atomicE2EOps ℓ P C K decT encT) T' :=
  OpQTbl.sum (adapterTbl ℓ Pt pe decT encT)
    (OpQTbl.sum (OpQTbl.sum (ptEncTbl ℓ Pt pe encT) (ptDecTbl ℓ Pt pe decT))
      (OpQTbl.sum (symTbl ℓ Pt pe C)
        (OpQTbl.sum (spqrTbl ℓ Pt pe C K) (pqxdhTbl ℓ Pt pp P))))

variable {ℓ Pt pe pp}

theorem e2eTbl_ok [DecidableEq Pt] [Zero Pt] {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : LibsignalSpqrV1.MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {ans : QueryImpl T' (OracleComp T)}
    (hS : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) (hP : PrimDetP pp P ans) :
    TblOK (atomicE2EOps ℓ P C K decT encT) (e2eTbl ℓ Pt pe pp P C K decT encT) ans :=
  (adapterTbl_ok hS).sum (((ptEncTbl_ok hS).sum (ptDecTbl_ok hS)).sum
    ((symTbl_ok hS).sum ((spqrTbl_ok hS).sum (pqxdhTbl_ok hP))))

end E2E

end Computational.Proofs.ReductionDsl.OpQueryE2E
