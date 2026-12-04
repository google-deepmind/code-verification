/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySess
public import Computational.Proofs.ReductionDsl.OpQueryWire

/-!
# Concrete primitive bijections onto `sessPrimSpec` (untrusted)

`PrimBij` instances for `P = sessPrimSpec ℓ Pt`, with the tables built through
`TEmbed.primL (sessPrimSpec ℓ Pt) W` and no sampler table (the macro-free samplers are coin-only):

* `sessPrimBij`: `O = atomicSessionOps` with `sessTbl`. Every `SessOp` except `samplePt` is a
  tabled op, and `samplePt` is the single rest tag (`sampRest`).

Combined with `WireBij.lift`, a `WireBij W I` gives a `WireBij (sessPrimSpec ℓ Pt + W)` of the
lifted interface, i.e. its compile wire is the trusted `unifSpec + (sessPrimSpec ℓ Pt + W)`.

The per-constructor isomorphisms `symInv`/`symOutInv` (and `grp`, `spqr`) invert the identity
casts `symIn`/`symOut` of `OpQuerySess`.
-/

@[expose] public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuerySess

open OracleSpec OracleComp
open _root_.ReductionDsl SessionPrim
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA
open Computational.Proofs.ReductionDsl.OpQuery

section Iso

variable (ℓ : ℕ) (Pt : Type)

def symInv : (o : AtomicSymOp) → symDom ℓ o → (AtomicSymOp.dom ℓ Pt o).denote := by
  intro o; cases o <;> exact id
def symOutInv : (o : AtomicSymOp) → (AtomicSymOp.cod ℓ Pt o).denote → symCod ℓ o := by
  intro o; cases o <;> exact id
def grpInv : (o : AtomicGroupOp) → grpDom Pt o → (AtomicGroupOp.dom ℓ Pt o).denote := by
  intro o; cases o <;> exact id
def grpOutInv : (o : AtomicGroupOp) → (AtomicGroupOp.cod ℓ Pt o).denote → grpCod Pt o := by
  intro o; cases o <;> exact id
def spqrInv : (o : AtomicSpqrKemOp) → spqrDom o → (AtomicSpqrKemOp.dom ℓ Pt o).denote := by
  intro o; cases o <;> exact id
def spqrOutInv : (o : AtomicSpqrKemOp) → (AtomicSpqrKemOp.cod ℓ Pt o).denote → spqrCod o := by
  intro o; cases o <;> exact id

theorem symIn_symInv (o : AtomicSymOp) (x : symDom ℓ o) : symIn ℓ Pt o (symInv ℓ Pt o x) = x := by
  cases o <;> rfl
theorem symInv_symIn (o : AtomicSymOp) (x : (AtomicSymOp.dom ℓ Pt o).denote) :
    symInv ℓ Pt o (symIn ℓ Pt o x) = x := by
  cases o <;> rfl
theorem symOut_symOutInv (o : AtomicSymOp) (b : (AtomicSymOp.cod ℓ Pt o).denote) :
    symOut ℓ Pt o (symOutInv ℓ Pt o b) = b := by
  cases o <;> rfl
theorem symOutInv_symOut (o : AtomicSymOp) (a : symCod ℓ o) :
    symOutInv ℓ Pt o (symOut ℓ Pt o a) = a := by
  cases o <;> rfl

theorem grpIn_grpInv (o : AtomicGroupOp) (x : grpDom Pt o) : grpIn ℓ Pt o (grpInv ℓ Pt o x) = x := by
  cases o <;> rfl
theorem grpInv_grpIn (o : AtomicGroupOp) (x : (AtomicGroupOp.dom ℓ Pt o).denote) :
    grpInv ℓ Pt o (grpIn ℓ Pt o x) = x := by
  cases o <;> rfl
theorem grpOut_grpOutInv (o : AtomicGroupOp) (b : (AtomicGroupOp.cod ℓ Pt o).denote) :
    grpOut ℓ Pt o (grpOutInv ℓ Pt o b) = b := by
  cases o <;> rfl
theorem grpOutInv_grpOut (o : AtomicGroupOp) (a : grpCod Pt o) :
    grpOutInv ℓ Pt o (grpOut ℓ Pt o a) = a := by
  cases o <;> rfl

theorem spqrIn_spqrInv (o : AtomicSpqrKemOp) (x : spqrDom o) :
    spqrIn ℓ Pt o (spqrInv ℓ Pt o x) = x := by
  cases o <;> rfl
theorem spqrInv_spqrIn (o : AtomicSpqrKemOp) (x : (AtomicSpqrKemOp.dom ℓ Pt o).denote) :
    spqrInv ℓ Pt o (spqrIn ℓ Pt o x) = x := by
  cases o <;> rfl
theorem spqrOut_spqrOutInv (o : AtomicSpqrKemOp) (b : (AtomicSpqrKemOp.cod ℓ Pt o).denote) :
    spqrOut ℓ Pt o (spqrOutInv ℓ Pt o b) = b := by
  cases o <;> rfl
theorem spqrOutInv_spqrOut (o : AtomicSpqrKemOp) (a : spqrCod o) :
    spqrOutInv ℓ Pt o (spqrOut ℓ Pt o a) = a := by
  cases o <;> rfl

end Iso

section Bij

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)

/-- The empty sampler table (no sampler becomes a query). -/
def noStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) :
    SampQTbl I T' := fun _ => none

/-- The `samplePt` primitive as a rest tag. -/
def sampRest : RestQ (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) where
  R := Unit
  dom _ := .unit
  cod _ := PtT
  q _ _ := .inr (.inl ⟨.samplePt, ()⟩)
  dec _ _ a := a
  cost _ := 1

variable [DecidableEq Pt] [Zero Pt] (C : Crypto) (K : LibsignalSpqrV1.MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

/-- `sessTbl` through the middle embedding. -/
abbrev sessTblL : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  sessTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam

/-- The lifted session interface. -/
abbrev sessIface : Iface (atomicSig ℓ Pt) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  liftIface (sessPrimSpec ℓ Pt) I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl I)
    (sampRest ℓ Pt W)

/-- Primitive tags of the lifted session interface. -/
abbrev SessPT : Type :=
  PrimTag I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl I) (sampRest ℓ Pt W)

/-- Query of a primitive tag. -/
def sessToP : (g : SessPT ℓ Pt W C K Dh encPt encT decT lam I) →
    ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).dom (ptag g)).denote → SessPrimQuery ℓ Pt
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, x => ⟨.ptEnc, x⟩
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, x => ⟨.sym o, symIn ℓ Pt o x⟩
  | .inl ⟨.inl (.inl (.inr o)), _⟩, x => ⟨.grp o, grpIn ℓ Pt o x⟩
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, x => ⟨.ptDec, x⟩
  | .inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, x => ⟨.curve .decEncCheck, x⟩
  | .inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, x => ⟨.curve .checkRatchetKeyOnCurve, x⟩
  | .inl ⟨.inr o, _⟩, x => ⟨.spqr o, spqrIn ℓ Pt o x⟩
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr ()), _ => ⟨.samplePt, ()⟩

/-- Primitive tag of a query. -/
def sessOfP : SessPrimQuery ℓ Pt → Σ g : SessPT ℓ Pt W C K Dh encPt encT decT lam I,
    ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).dom (ptag g)).denote
  | ⟨.sym o, x⟩ => ⟨.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩, symInv ℓ Pt o x⟩
  | ⟨.grp o, x⟩ => ⟨.inl ⟨.inl (.inl (.inr o)), rfl⟩, grpInv ℓ Pt o x⟩
  | ⟨.spqr o, x⟩ => ⟨.inl ⟨.inr o, rfl⟩, spqrInv ℓ Pt o x⟩
  | ⟨.ptEnc, x⟩ => ⟨.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩, x⟩
  | ⟨.ptDec, x⟩ => ⟨.inl ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩, x⟩
  | ⟨.curve .decEncCheck, x⟩ => ⟨.inl ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩, x⟩
  | ⟨.curve .checkRatchetKeyOnCurve, x⟩ =>
    ⟨.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩, x⟩
  | ⟨.samplePt, _⟩ => ⟨.inr (.inr ()), ()⟩

/-- Answer decoding of a primitive tag. -/
def sessAnsBack : (g : SessPT ℓ Pt W C K Dh encPt encT decT lam I) →
    (x : ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).dom (ptag g)).denote) →
    sessPrimSpec ℓ Pt (sessToP ℓ Pt W C K Dh encPt encT decT lam I g x) →
    ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).cod (ptag g)).denote
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOut ℓ Pt o a
  | .inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOut ℓ Pt o a
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | .inl ⟨.inr o, _⟩, _ => fun a => spqrOut ℓ Pt o a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr ()), _ => fun a => a

/-- Answer encoding of a primitive tag. -/
def sessAnsFwd : (g : SessPT ℓ Pt W C K Dh encPt encT decT lam I) →
    (x : ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).dom (ptag g)).denote) →
    ((sessIface ℓ Pt W C K Dh encPt encT decT lam I).cod (ptag g)).denote →
    sessPrimSpec ℓ Pt (sessToP ℓ Pt W C K Dh encPt encT decT lam I g x)
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩, _ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩, _ => fun a => symOutInv ℓ Pt o a
  | .inl ⟨.inl (.inl (.inr o)), _⟩, _ => fun a => grpOutInv ℓ Pt o a
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩, _ => fun a => a
  | .inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩, _ => fun a => a
  | .inl ⟨.inr o, _⟩, _ => fun a => spqrOutInv ℓ Pt o a
  | .inr (.inl ⟨_, h⟩), _ => nomatch h
  | .inr (.inr ()), _ => fun a => a

set_option hygiene false in
/-- Splits a session primitive tag into its constructor cases. -/
local macro "sess_split" : tactic =>
  `(tactic| rintro (⟨(((p | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨s, h⟩ | ⟨⟩))

/-- **Session primitive bijection**: the primitive tags of the lifted session interface are in
bijection with `sessPrimSpec ℓ Pt`. -/
def sessPrimBij : PrimBij (sessPrimSpec ℓ Pt) I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (noStbl I) (sampRest ℓ Pt W) where
  toP := sessToP ℓ Pt W C K Dh encPt encT decT lam I
  enc_eq := by
    sess_split <;> intro x
    all_goals first | rfl | nomatch h
  ofP := sessOfP ℓ Pt W C K Dh encPt encT decT lam I
  ofP_toP := by
    sess_split <;> intro x
    all_goals first
      | rfl
      | exact congrArg (Sigma.mk _) (symInv_symIn ℓ Pt o x)
      | exact congrArg (Sigma.mk _) (grpInv_grpIn ℓ Pt o x)
      | exact congrArg (Sigma.mk _) (spqrInv_spqrIn ℓ Pt o x)
      | nomatch h
  toP_ofP := by
    rintro ⟨(o | o | o | _ | _ | (_ | _) | _), x⟩
    · exact congrArg (Sigma.mk _) (symIn_symInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (grpIn_grpInv ℓ Pt o x)
    · exact congrArg (Sigma.mk _) (spqrIn_spqrInv ℓ Pt o x)
    all_goals rfl
  ansBack := sessAnsBack ℓ Pt W C K Dh encPt encT decT lam I
  dec_heq := by
    sess_split <;> intro x
    all_goals first | exact HEq.rfl | nomatch h
  ansFwd := sessAnsFwd ℓ Pt W C K Dh encPt encT decT lam I
  back_fwd := by
    sess_split <;> intro x b
    all_goals first
      | rfl
      | exact symOut_symOutInv ℓ Pt o b
      | exact grpOut_grpOutInv ℓ Pt o b
      | exact spqrOut_spqrOutInv ℓ Pt o b
      | nomatch h
  fwd_back := by
    sess_split <;> intro x a
    all_goals first
      | rfl
      | exact symOutInv_symOut ℓ Pt o a
      | exact grpOutInv_grpOut ℓ Pt o a
      | exact spqrOutInv_spqrOut ℓ Pt o a
      | nomatch h

/-- **Session wire bijection**: a `W`-bijection of `I` lifts to a
`(sessPrimSpec ℓ Pt + W)`-bijection of the lifted session interface. -/
def sessWireBij (hI : WireBij W I) :
    WireBij (sessPrimSpec ℓ Pt + W) (sessIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  WireBij.lift (sessPrimBij ℓ Pt W C K Dh encPt encT decT lam I) hI

end Bij

end Computational.Proofs.ReductionDsl.OpQuerySess
