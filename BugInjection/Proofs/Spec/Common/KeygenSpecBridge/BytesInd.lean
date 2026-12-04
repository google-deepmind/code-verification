/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Composed `DY.Bytes` Structural Induction, Depth, and Injective Zero-Byte Tagging

Shared structural machinery used by both `TermProj` (Block 1–3 forward/backward projection) and
`CleanLift` (Block 4 `+Δ` order-preserving embedding):
1. `composedBytes_ind`: exhaustive 23-constructor structural induction principle over the 12-theory
   `DY.Libsignal.Composed` term algebra;
2. `termDepth`: positive structural depth (`≥ 1`) on `DY.Bytes` with exact constructor equations;
3. `zeroPad`, `zeroList`, `zeroTree`, and `tagTerm`: injective zero-length `Concat`/`Literal`
   encodings with `gamma = []` (or `v` for `tagTerm`), `Bytes.length = 0` (or `v.length`),
   unconditional `AttackerKnows`, and guaranteed disjointness from every term of depth `≤ M`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics gamma gamma' litOf ofByteArray spqrHeaded)
open DY.Libsignal.TripleRatchet (parseTrSignalMsg)

/-! ## 1. Exhaustive 23-Constructor Structural Induction on `DY.Bytes` -/

section IndProof
unseal DY.Bytes

private theorem container_pack_eq_top {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (v : F DY.Bytes) :
    DY.ALaCarte.Container.pack DY.BytesF
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) v) =
      DY.ALaCarte.Container.pack F v := by
  have h1 := DY.ALaCarte.Container.view_pack_cross F DY.BytesF v
  have h2 := DY.ALaCarte.Container.pack_view DY.BytesF (DY.ALaCarte.Container.pack F v)
  rw [h1] at h2
  exact h2

private theorem composedBytes_ind_aux {P : DY.Bytes → Prop}
    (hRand : ∀ x : DY.Random.Random DY.Bytes, P x.pack)
    (hLit : ∀ x : DY.Literal.Literal.SubF DY.Bytes, P x.pack)
    (hConcat : ∀ x : DY.Concat.Concat.SubF DY.Bytes, P x.lhs → P x.rhs → P x.pack)
    (hDhPk : ∀ x : DY.DiffieHellman.DhPk.SubF DY.Bytes, P x.sk → P x.pack)
    (hDh : ∀ x : DY.DiffieHellman.Dh.SubF DY.Bytes, P x.pk → P x.sk → P x.pack)
    (hKdf : ∀ x : DY.KdfExtract.KdfExtract.SubF DY.Bytes, P x.salt → P x.ikm → P x.pack)
    (hSym : ∀ x : DY.SymEnc.Enc.SubF DY.Bytes, P x.key → P x.iv → P x.msg → P x.pack)
    (hTrunc : ∀ x : DY.Trunc.Trunc8.SubF DY.Bytes, P x.input → P x.pack)
    (hVar : ∀ x : DY.X25519.Variant.SubF DY.Bytes, P x.key → P x.pack)
    (hKemPk : ∀ x : DY.PQKem.Pk.SubF DY.Bytes, P x.sk → P x.pack)
    (hKemEncap : ∀ x : DY.PQKem.Encap.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemSS : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemRej : ∀ x : DY.PQKem.RejKey.SubF DY.Bytes, P x.sk → P x.cipher → P x.pack)
    (hVk : ∀ x : DY.Signature.Vk.SubF DY.Bytes, P x.sk → P x.pack)
    (hSign : ∀ x : DY.Signature.Sign.SubF DY.Bytes, P x.sk → P x.nonce → P x.msg → P x.pack)
    (hSpqrInit : ∀ x : DY.Spqr.InitState.SubF DY.Bytes, P x.authKey → P x.params → P x.pack)
    (hSpqrSendSt : ∀ x : DY.Spqr.SendState.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendKey : ∀ x : DY.Spqr.SendKey.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendMsg : ∀ x : DY.Spqr.SendMsg.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrRecvSt : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrRecvKey : ∀ x : DY.Spqr.RecvKey.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrChainKey : ∀ x : DY.Spqr.ChainKey.SubF DY.Bytes,
      P x.authKey → P x.params → P x.idx → P x.pack)
    (hTrWire : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.senderRatchetKey → P x.ciphertext → P x.pqRatchet → P x.pack)
    (t : DY.Bytes) : P t := by
  let pRand : DY.ALaCarte.Container.PartialFunDep DY.Random.Random P :=
    fun x _ => DY.BytesView.pack_eq_container_pack x ▸ hRand x
  let pLit0 : DY.ALaCarte.Container.PartialFunDep DY.Literal.Literal.SubF P :=
    fun x _ => DY.BytesView.pack_eq_container_pack x ▸ hLit x
  let pConcat0 : DY.ALaCarte.Container.PartialFunDep DY.Concat.Concat.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hConcat x
        (ih x.lhs (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.rhs (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pDh0 : DY.ALaCarte.Container.PartialFunDep DY.DiffieHellman.DhPk.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hDhPk x (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pDh1 : DY.ALaCarte.Container.PartialFunDep DY.DiffieHellman.Dh.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hDh x
        (ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pKdf0 : DY.ALaCarte.Container.PartialFunDep DY.KdfExtract.KdfExtract.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hKdf x
        (ih x.salt (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.ikm (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSym0 : DY.ALaCarte.Container.PartialFunDep DY.SymEnc.Enc.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSym x
        (ih x.key (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.iv (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.msg (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pTrunc0 : DY.ALaCarte.Container.PartialFunDep DY.Trunc.Trunc8.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hTrunc x (ih x.input (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pVar0 : DY.ALaCarte.Container.PartialFunDep DY.X25519.Variant.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hVar x (ih x.key (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pKem0 : DY.ALaCarte.Container.PartialFunDep DY.PQKem.Pk.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hKemPk x (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pKem1 : DY.ALaCarte.Container.PartialFunDep DY.PQKem.Encap.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hKemEncap x
        (ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.entropy (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pKem2 : DY.ALaCarte.Container.PartialFunDep DY.PQKem.SharedSecret.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hKemSS x
        (ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.entropy (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pKem3 : DY.ALaCarte.Container.PartialFunDep DY.PQKem.RejKey.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hKemRej x
        (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.cipher (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSig0 : DY.ALaCarte.Container.PartialFunDep DY.Signature.Vk.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hVk x (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSig1 : DY.ALaCarte.Container.PartialFunDep DY.Signature.Sign.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSign x
        (ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.nonce (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.msg (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr0 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.InitState.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrInit x
        (ih x.authKey (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.params (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr1 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.SendState.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrSendSt x
        (ih x.st (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.coins (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr2 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.SendKey.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrSendKey x
        (ih x.st (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.coins (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr3 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.SendMsg.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrSendMsg x
        (ih x.st (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.coins (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr4 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.RecvState.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrRecvSt x
        (ih x.st (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.msg (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr5 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.RecvKey.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrRecvKey x
        (ih x.st (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
        (ih x.msg (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pSpqr6 : DY.ALaCarte.Container.PartialFunDep DY.Spqr.ChainKey.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hSpqrChainKey x
        (ih x.authKey (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.params (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.idx (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pTrWire0 : DY.ALaCarte.Container.PartialFunDep DY.TrWire.TrWireMsg.SubF P :=
    fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      hTrWire x
        (ih x.senderRatchetKey (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.ciphertext (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega))
        (ih x.pqRatchet (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]))
  let pAll : DY.ALaCarte.Container.PartialFunDep DY.BytesF P := fun x ih =>
    match x with
    | ⟨⟨0, _⟩, val⟩ => (container_pack_eq_top (F := DY.Random.Random) val).symm ▸ pRand val ih
    | ⟨⟨1, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Literal.Literal.SubF) v).symm ▸ pLit0 v ih
    | ⟨⟨2, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Concat.Concat.SubF) v).symm ▸ pConcat0 v ih
    | ⟨⟨3, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.DiffieHellman.DhPk.SubF) v).symm ▸ pDh0 v ih
    | ⟨⟨3, _⟩, ⟨⟨1, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.DiffieHellman.Dh.SubF) v).symm ▸ pDh1 v ih
    | ⟨⟨4, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.KdfExtract.KdfExtract.SubF) v).symm ▸ pKdf0 v ih
    | ⟨⟨5, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.SymEnc.Enc.SubF) v).symm ▸ pSym0 v ih
    | ⟨⟨6, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Trunc.Trunc8.SubF) v).symm ▸ pTrunc0 v ih
    | ⟨⟨7, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.X25519.Variant.SubF) v).symm ▸ pVar0 v ih
    | ⟨⟨8, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.PQKem.Pk.SubF) v).symm ▸ pKem0 v ih
    | ⟨⟨8, _⟩, ⟨⟨1, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.PQKem.Encap.SubF) v).symm ▸ pKem1 v ih
    | ⟨⟨8, _⟩, ⟨⟨2, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.PQKem.SharedSecret.SubF) v).symm ▸ pKem2 v ih
    | ⟨⟨8, _⟩, ⟨⟨3, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.PQKem.RejKey.SubF) v).symm ▸ pKem3 v ih
    | ⟨⟨9, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Signature.Vk.SubF) v).symm ▸ pSig0 v ih
    | ⟨⟨9, _⟩, ⟨⟨1, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Signature.Sign.SubF) v).symm ▸ pSig1 v ih
    | ⟨⟨10, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.InitState.SubF) v).symm ▸ pSpqr0 v ih
    | ⟨⟨10, _⟩, ⟨⟨1, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.SendState.SubF) v).symm ▸ pSpqr1 v ih
    | ⟨⟨10, _⟩, ⟨⟨2, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.SendKey.SubF) v).symm ▸ pSpqr2 v ih
    | ⟨⟨10, _⟩, ⟨⟨3, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.SendMsg.SubF) v).symm ▸ pSpqr3 v ih
    | ⟨⟨10, _⟩, ⟨⟨4, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.RecvState.SubF) v).symm ▸ pSpqr4 v ih
    | ⟨⟨10, _⟩, ⟨⟨5, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.RecvKey.SubF) v).symm ▸ pSpqr5 v ih
    | ⟨⟨10, _⟩, ⟨⟨6, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.Spqr.ChainKey.SubF) v).symm ▸ pSpqr6 v ih
    | ⟨⟨11, _⟩, ⟨⟨0, _⟩, v⟩⟩ => (container_pack_eq_top (F := DY.TrWire.TrWireMsg.SubF) v).symm ▸ pTrWire0 v ih
  exact DY.ALaCarte.Container.rec (motive := P) pAll t

end IndProof

/-- Exhaustive 23-constructor structural induction principle over the 12-theory
`DY.Libsignal.Composed` term algebra. -/
theorem composedBytes_ind {P : DY.Bytes → Prop}
    (hRand : ∀ x : DY.Random.Random DY.Bytes, P x.pack)
    (hLit : ∀ x : DY.Literal.Literal.SubF DY.Bytes, P x.pack)
    (hConcat : ∀ x : DY.Concat.Concat.SubF DY.Bytes, P x.lhs → P x.rhs → P x.pack)
    (hDhPk : ∀ x : DY.DiffieHellman.DhPk.SubF DY.Bytes, P x.sk → P x.pack)
    (hDh : ∀ x : DY.DiffieHellman.Dh.SubF DY.Bytes, P x.pk → P x.sk → P x.pack)
    (hKdf : ∀ x : DY.KdfExtract.KdfExtract.SubF DY.Bytes, P x.salt → P x.ikm → P x.pack)
    (hSym : ∀ x : DY.SymEnc.Enc.SubF DY.Bytes, P x.key → P x.iv → P x.msg → P x.pack)
    (hTrunc : ∀ x : DY.Trunc.Trunc8.SubF DY.Bytes, P x.input → P x.pack)
    (hVar : ∀ x : DY.X25519.Variant.SubF DY.Bytes, P x.key → P x.pack)
    (hKemPk : ∀ x : DY.PQKem.Pk.SubF DY.Bytes, P x.sk → P x.pack)
    (hKemEncap : ∀ x : DY.PQKem.Encap.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemSS : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemRej : ∀ x : DY.PQKem.RejKey.SubF DY.Bytes, P x.sk → P x.cipher → P x.pack)
    (hVk : ∀ x : DY.Signature.Vk.SubF DY.Bytes, P x.sk → P x.pack)
    (hSign : ∀ x : DY.Signature.Sign.SubF DY.Bytes, P x.sk → P x.nonce → P x.msg → P x.pack)
    (hSpqrInit : ∀ x : DY.Spqr.InitState.SubF DY.Bytes, P x.authKey → P x.params → P x.pack)
    (hSpqrSendSt : ∀ x : DY.Spqr.SendState.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendKey : ∀ x : DY.Spqr.SendKey.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendMsg : ∀ x : DY.Spqr.SendMsg.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrRecvSt : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrRecvKey : ∀ x : DY.Spqr.RecvKey.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrChainKey : ∀ x : DY.Spqr.ChainKey.SubF DY.Bytes,
      P x.authKey → P x.params → P x.idx → P x.pack)
    (hTrWire : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.senderRatchetKey → P x.ciphertext → P x.pqRatchet → P x.pack)
    (t : DY.Bytes) : P t :=
  composedBytes_ind_aux hRand hLit hConcat hDhPk hDh hKdf hSym hTrunc hVar hKemPk hKemEncap
    hKemSS hKemRej hVk hSign hSpqrInit hSpqrSendSt hSpqrSendKey hSpqrSendMsg hSpqrRecvSt
    hSpqrRecvKey hSpqrChainKey hTrWire t

/-! ## 2. Structural Depth (`termDepth : DY.Bytes → Nat`) -/

private def depthRand : DY.Bytes.PartialFunction DY.Random.Random Nat := fun _ _ => 1
private def depthLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Nat := fun _ _ => 1
private def depthConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Nat :=
  fun x rec => 1 + max (rec x.lhs) (rec x.rhs)
private def depthDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Nat :=
  fun x rec => 1 + rec x.sk
private def depthDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Nat :=
  fun x rec => 1 + max (rec x.pk) (rec x.sk)
private def depthKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Nat :=
  fun x rec => 1 + max (rec x.salt) (rec x.ikm)
private def depthSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Nat :=
  fun x rec => 1 + max (rec x.key) (max (rec x.iv) (rec x.msg))
private def depthTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Nat :=
  fun x rec => 1 + rec x.input
private def depthVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Nat :=
  fun x rec => 1 + rec x.key
private def depthKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Nat :=
  fun x rec => 1 + rec x.sk
private def depthKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Nat :=
  fun x rec => 1 + max (rec x.pk) (rec x.entropy)
private def depthKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Nat :=
  fun x rec => 1 + max (rec x.pk) (rec x.entropy)
private def depthKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Nat :=
  fun x rec => 1 + max (rec x.sk) (rec x.cipher)
private def depthVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Nat :=
  fun x rec => 1 + rec x.sk
private def depthSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Nat :=
  fun x rec => 1 + max (rec x.sk) (max (rec x.nonce) (rec x.msg))
private def depthSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Nat :=
  fun x rec => 1 + max (rec x.authKey) (rec x.params)
private def depthSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Nat :=
  fun x rec => 1 + max (rec x.st) (rec x.coins)
private def depthSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Nat :=
  fun x rec => 1 + max (rec x.st) (rec x.coins)
private def depthSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Nat :=
  fun x rec => 1 + max (rec x.st) (rec x.coins)
private def depthSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Nat :=
  fun x rec => 1 + max (rec x.st) (rec x.msg)
private def depthSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Nat :=
  fun x rec => 1 + max (rec x.st) (rec x.msg)
private def depthSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Nat :=
  fun x rec => 1 + max (rec x.authKey) (max (rec x.params) (rec x.idx))
private def depthTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Nat :=
  fun x rec => 1 + max (rec x.senderRatchetKey) (max (rec x.ciphertext) (rec x.pqRatchet))

private abbrev depthLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Nat
  | 0 => depthLit
private abbrev depthConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Nat
  | 0 => depthConcat
private abbrev depthDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Nat
  | 0 => depthDhPk
  | 1 => depthDh
private abbrev depthKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Nat
  | 0 => depthKdf
private abbrev depthSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Nat
  | 0 => depthSym
private abbrev depthTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Nat
  | 0 => depthTrunc
private abbrev depthVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Nat
  | 0 => depthVar
private abbrev depthKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Nat
  | 0 => depthKemPk
  | 1 => depthKemEncap
  | 2 => depthKemSS
  | 3 => depthKemRej
private abbrev depthSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Nat
  | 0 => depthVk
  | 1 => depthSign
private abbrev depthSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Nat
  | 0 => depthSpqrInit
  | 1 => depthSpqrSendSt
  | 2 => depthSpqrSendKey
  | 3 => depthSpqrSendMsg
  | 4 => depthSpqrRecvSt
  | 5 => depthSpqrRecvKey
  | 6 => depthSpqrChainKey
private abbrev depthTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Nat
  | 0 => depthTrWire

private abbrev depthAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Nat
  | 0 => depthRand
  | 1 => DY.Bytes.PartialFunction.combine depthLitFuns
  | 2 => DY.Bytes.PartialFunction.combine depthConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine depthDhFuns
  | 4 => DY.Bytes.PartialFunction.combine depthKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine depthSymFuns
  | 6 => DY.Bytes.PartialFunction.combine depthTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine depthVarFuns
  | 8 => DY.Bytes.PartialFunction.combine depthKemFuns
  | 9 => DY.Bytes.PartialFunction.combine depthSigFuns
  | 10 => DY.Bytes.PartialFunction.combine depthSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine depthTrWireFuns

private abbrev depthFn : DY.Bytes.Function Nat := DY.Bytes.PartialFunction.combine depthAllFuns

/-- Positive structural depth (`≥ 1`) of a composed `DY.Bytes` term. -/
def termDepth (t : DY.Bytes) : Nat := t.rec depthFn

section DepthUnfold
unseal DY.Bytes

private theorem rec_eq_depthFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Nat) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf depthFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [depthFn, depthAllFuns, depthLitFuns, depthConcatFuns,
        depthDhFuns, depthKdfFuns, depthSymFuns, depthTruncFuns, depthVarFuns, depthKemFuns,
        depthSigFuns, depthSpqrFuns, depthTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    termDepth (DY.BytesView.pack x) = pf x (fun y _ => termDepth y) :=
  @DY.Bytes.rec_eq _ F _ _ Nat pf depthFn hsub x

theorem termDepth_rand (x : DY.Random.Random DY.Bytes) : termDepth x.pack = 1 :=
  rec_eq_depthFn depthRand x

theorem termDepth_lit (x : DY.Literal.Literal.SubF DY.Bytes) : termDepth x.pack = 1 :=
  rec_eq_depthFn depthLit x

theorem termDepth_concat (l r : DY.Bytes) :
    termDepth (DY.Concat.concat l r) = 1 + max (termDepth l) (termDepth r) :=
  rec_eq_depthFn depthConcat { lhs := l, rhs := r }

theorem termDepth_dhPk (s : DY.Bytes) :
    termDepth (DY.DiffieHellman.dhPk s) = 1 + termDepth s :=
  rec_eq_depthFn depthDhPk { sk := s }

theorem termDepth_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.pk) (termDepth x.sk) :=
  rec_eq_depthFn depthDh x

theorem termDepth_kdf (s i : DY.Bytes) :
    termDepth (DY.KdfExtract.kdfExtract s i) = 1 + max (termDepth s) (termDepth i) :=
  rec_eq_depthFn depthKdf { salt := s, ikm := i }

theorem termDepth_sym (k i m : DY.Bytes) :
    termDepth (DY.SymEnc.symEnc k i m) = 1 + max (termDepth k) (max (termDepth i) (termDepth m)) :=
  rec_eq_depthFn depthSym { key := k, iv := i, msg := m }

theorem termDepth_trunc (a : DY.Bytes) :
    termDepth (DY.Trunc.trunc8 a) = 1 + termDepth a :=
  rec_eq_depthFn depthTrunc { input := a }

theorem termDepth_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    termDepth x.pack = 1 + termDepth x.key :=
  rec_eq_depthFn depthVar x

theorem termDepth_kemPk (s : DY.Bytes) :
    termDepth (DY.PQKem.kemPk s) = 1 + termDepth s :=
  rec_eq_depthFn depthKemPk { sk := s }

theorem termDepth_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.pk) (termDepth x.entropy) :=
  rec_eq_depthFn depthKemEncap x

theorem termDepth_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.pk) (termDepth x.entropy) :=
  rec_eq_depthFn depthKemSS x

theorem termDepth_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.sk) (termDepth x.cipher) :=
  rec_eq_depthFn depthKemRej x

theorem termDepth_vk (s : DY.Bytes) :
    termDepth (DY.Signature.vk s) = 1 + termDepth s :=
  rec_eq_depthFn depthVk { sk := s }

theorem termDepth_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.sk) (max (termDepth x.nonce) (termDepth x.msg)) :=
  rec_eq_depthFn depthSign x

theorem termDepth_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.authKey) (termDepth x.params) :=
  rec_eq_depthFn depthSpqrInit x

theorem termDepth_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.st) (termDepth x.coins) :=
  rec_eq_depthFn depthSpqrSendSt x

theorem termDepth_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.st) (termDepth x.coins) :=
  rec_eq_depthFn depthSpqrSendKey x

theorem termDepth_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.st) (termDepth x.coins) :=
  rec_eq_depthFn depthSpqrSendMsg x

theorem termDepth_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.st) (termDepth x.msg) :=
  rec_eq_depthFn depthSpqrRecvSt x

theorem termDepth_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.st) (termDepth x.msg) :=
  rec_eq_depthFn depthSpqrRecvKey x

theorem termDepth_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    termDepth x.pack = 1 + max (termDepth x.authKey) (max (termDepth x.params) (termDepth x.idx)) :=
  rec_eq_depthFn depthSpqrChainKey x

theorem termDepth_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    termDepth x.pack =
      1 + max (termDepth x.senderRatchetKey) (max (termDepth x.ciphertext) (termDepth x.pqRatchet)) :=
  rec_eq_depthFn depthTrWire x

end DepthUnfold

theorem termDepth_pos (t : DY.Bytes) : 1 ≤ termDepth t := by
  refine composedBytes_ind (P := fun t => 1 ≤ termDepth t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [termDepth_rand]; omega
  · intro x; rw [termDepth_lit]; omega
  · intro x _ _; change 1 ≤ termDepth (DY.Concat.concat x.lhs x.rhs); rw [termDepth_concat]; omega
  · intro x _; change 1 ≤ termDepth (DY.DiffieHellman.dhPk x.sk); rw [termDepth_dhPk]; omega
  · intro x _ _; rw [termDepth_dh_pack]; omega
  · intro x _ _; change 1 ≤ termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm); rw [termDepth_kdf]; omega
  · intro x _ _ _; change 1 ≤ termDepth (DY.SymEnc.symEnc x.key x.iv x.msg); rw [termDepth_sym]; omega
  · intro x _; change 1 ≤ termDepth (DY.Trunc.trunc8 x.input); rw [termDepth_trunc]; omega
  · intro x _; rw [termDepth_var]; omega
  · intro x _; change 1 ≤ termDepth (DY.PQKem.kemPk x.sk); rw [termDepth_kemPk]; omega
  · intro x _ _; rw [termDepth_kemEncap]; omega
  · intro x _ _; rw [termDepth_kemSS]; omega
  · intro x _ _; rw [termDepth_kemRej]; omega
  · intro x _; change 1 ≤ termDepth (DY.Signature.vk x.sk); rw [termDepth_vk]; omega
  · intro x _ _ _; rw [termDepth_sign]; omega
  · intro x _ _; rw [termDepth_spqrInit]; omega
  · intro x _ _; rw [termDepth_spqrSendSt]; omega
  · intro x _ _; rw [termDepth_spqrSendKey]; omega
  · intro x _ _; rw [termDepth_spqrSendMsg]; omega
  · intro x _ _; rw [termDepth_spqrRecvSt]; omega
  · intro x _ _; rw [termDepth_spqrRecvKey]; omega
  · intro x _ _ _; rw [termDepth_spqrChainKey]; omega
  · intro x _ _ _; rw [termDepth_trWire]; omega

/-! ## 3. Basic `gamma` and `length` Helpers for `litOf` and `concat` -/

section GammaUnfold
unseal DY.Bytes

theorem rec_eq_concretizeAll
    {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F DY.Libsignal.Composed.Refinement.ConcretizedTerm)
    (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (DY.Libsignal.Composed.Refinement.concretizeAll i S g) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [DY.Libsignal.Composed.Refinement.concretizeAll,
        DY.Libsignal.Composed.Refinement.allFuns,
        DY.Libsignal.Composed.Refinement.litFuns,
        DY.Libsignal.Composed.Refinement.concatFuns,
        DY.Libsignal.Composed.Refinement.dhFuns,
        DY.Libsignal.Composed.Refinement.kdfFuns,
        DY.Libsignal.Composed.Refinement.symFuns,
        DY.Libsignal.Composed.Refinement.truncFuns,
        DY.Libsignal.Composed.Refinement.x25519Funs,
        DY.Libsignal.Composed.Refinement.kemFuns,
        DY.Libsignal.Composed.Refinement.sigFuns,
        DY.Libsignal.Composed.Refinement.spqrFuns,
        DY.Libsignal.Composed.Refinement.trWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) (DY.BytesView.pack x) =
      pf x (fun y _ => DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) y) :=
  @DY.Bytes.rec_eq _ F _ _ _ pf (DY.Libsignal.Composed.Refinement.concretizeAll i S g) hsub x

theorem gamma_litOf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : HwBytes) : gamma interp S g (litOf v) = v := by
  unfold gamma gamma' litOf
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit]
  simp only [DY.Libsignal.Composed.Refinement.concretizeLit, DY.Libsignal.Composed.Refinement.node,
    ofByteArray, List.map_map]
  have hfn : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := by
    funext b; exact UInt8.toBitVec_ofBitVec b
  rw [hfn, List.map_id]

theorem gamma_concat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (l r : DY.Bytes) :
    gamma interp S g (DY.Concat.concat l r) = gamma interp S g l ++ gamma interp S g r := by
  unfold gamma gamma'
  change (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat]
  rfl

end GammaUnfold

theorem length_litOf (v : HwBytes) : (litOf v).length = v.length := by
  unfold litOf
  change (DY.Literal.literalToBytes (Bytes := DY.Bytes) ⟨(v.map UInt8.ofBitVec).toArray⟩).length =
    v.length
  rw [DY.Literal.length_literalToBytes]
  simp [ByteArray.size]

theorem attackerKnows_litOf (tr : ExecTrace) (v : HwBytes) : (litOf v).AttackerKnows tr := by
  unfold litOf
  exact DY.Literal.attacker_knows_literalToBytes ⟨(v.map UInt8.ofBitVec).toArray⟩ tr

theorem attackerKnows_concat {tr : ExecTrace} {l r : DY.Bytes}
    (hl : l.AttackerKnows tr) (hr : r.AttackerKnows tr) :
    (DY.Concat.concat l r).AttackerKnows tr :=
  DY.Concat.attacker_knows_concat l r tr hl hr

theorem concat_inj {l₁ r₁ l₂ r₂ : DY.Bytes}
    (h : DY.Concat.concat l₁ r₁ = DY.Concat.concat l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have h' : ({ lhs := l₁, rhs := r₁ } : DY.Concat.Concat.SubF DY.Bytes).pack =
      ({ lhs := l₂, rhs := r₂ } : DY.Concat.Concat.SubF DY.Bytes).pack := h
  rw [DY.BytesView.pack_inj] at h'
  cases h'
  exact ⟨rfl, rfl⟩

theorem litOf_ne_concat (v : HwBytes) (l r : DY.Bytes) :
    litOf v ≠ DY.Concat.concat l r := by
  intro h
  exact DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := DY.Literal.Literal.SubF) (F2 := DY.Concat.Concat.SubF) h

theorem literalToBytes_ne_concat (b : ByteArray) (l r : DY.Bytes) :
    DY.Literal.literalToBytes b ≠ DY.Concat.concat l r := by
  intro h
  exact DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := DY.Literal.Literal.SubF) (F2 := DY.Concat.Concat.SubF) h

theorem bytesToLiteral_concat (l r : DY.Bytes) :
    DY.Literal.bytesToLiteral (DY.Concat.concat l r) = none := by
  have h := DY.Literal.literalToBytes_bytesToLiteral (DY.Concat.concat l r)
  cases hb : DY.Literal.bytesToLiteral (DY.Concat.concat l r) with
  | none => rfl
  | some b =>
    rw [hb] at h
    exact absurd h.symm (literalToBytes_ne_concat b l r)

/-! ## 4. Injective Zero-Byte Encodings (`zeroPad`, `zeroList`, `zeroTree`, `tagTerm`) -/

/-- `n`-deep left-nested empty-literal concatenation (`gamma = []`, `length = 0`,
`termDepth = n + 1`, `AttackerKnows = True`). -/
@[expose] def zeroPad : Nat → DY.Bytes
  | 0 => litOf []
  | n + 1 => DY.Concat.concat (zeroPad n) (litOf [])

theorem zeroPad_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ n, gamma interp S g (zeroPad n) = []
  | 0 => gamma_litOf interp S g []
  | n + 1 => by simp [zeroPad, gamma_concat, zeroPad_gamma interp S g n, gamma_litOf]

theorem zeroPad_length : ∀ n, (zeroPad n).length = 0
  | 0 => by simp [zeroPad, length_litOf]
  | n + 1 => by simp [zeroPad, DY.Concat.length_concat, zeroPad_length n, length_litOf]

theorem zeroPad_attackerKnows (tr : ExecTrace) : ∀ n, (zeroPad n).AttackerKnows tr
  | 0 => attackerKnows_litOf tr []
  | n + 1 => attackerKnows_concat (zeroPad_attackerKnows tr n) (attackerKnows_litOf tr [])

theorem zeroPad_termDepth : ∀ n, termDepth (zeroPad n) = n + 1
  | 0 => termDepth_lit _
  | n + 1 => by
    simp only [zeroPad, termDepth_concat, zeroPad_termDepth n]
    have h0 : termDepth (litOf []) = 1 := termDepth_lit _
    omega

theorem zeroPad_inj : ∀ {m n : Nat}, zeroPad m = zeroPad n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => nomatch litOf_ne_concat [] (zeroPad n) (litOf []) h
  | m + 1, 0, h => nomatch litOf_ne_concat [] (zeroPad m) (litOf []) h.symm
  | m + 1, n + 1, h => by
    obtain ⟨hl, _⟩ := concat_inj h
    exact congrArg Nat.succ (zeroPad_inj hl)

/-- Injective zero-byte encoding of `List Nat`. -/
@[expose] def zeroList : List Nat → DY.Bytes
  | [] => litOf []
  | n :: ns => DY.Concat.concat (DY.Concat.concat (litOf []) (zeroPad n)) (zeroList ns)

theorem zeroList_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ ns, gamma interp S g (zeroList ns) = []
  | [] => gamma_litOf interp S g []
  | n :: ns => by
    simp [zeroList, gamma_concat, gamma_litOf, zeroPad_gamma, zeroList_gamma interp S g ns]

theorem zeroList_length : ∀ ns, (zeroList ns).length = 0
  | [] => by simp [zeroList, length_litOf]
  | n :: ns => by
    simp [zeroList, DY.Concat.length_concat, length_litOf, zeroPad_length, zeroList_length ns]

theorem zeroList_attackerKnows (tr : ExecTrace) : ∀ ns, (zeroList ns).AttackerKnows tr
  | [] => attackerKnows_litOf tr []
  | n :: ns =>
    attackerKnows_concat
      (attackerKnows_concat (attackerKnows_litOf tr []) (zeroPad_attackerKnows tr n))
      (zeroList_attackerKnows tr ns)

theorem zeroList_inj : ∀ {xs ys : List Nat}, zeroList xs = zeroList ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => nomatch litOf_ne_concat [] _ _ h
  | x :: xs, [], h => nomatch litOf_ne_concat [] _ _ h.symm
  | x :: xs, y :: ys, h => by
    obtain ⟨hl, hr⟩ := concat_inj h
    obtain ⟨_, hxy⟩ := concat_inj hl
    rw [zeroPad_inj hxy, zeroList_inj hr]

/-- Injective zero-byte encoding of `List (List Nat)`. -/
@[expose] def zeroListList : List (List Nat) → DY.Bytes
  | [] => litOf []
  | xs :: xss => DY.Concat.concat (DY.Concat.concat (litOf []) (zeroList xs)) (zeroListList xss)

theorem zeroListList_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ xss, gamma interp S g (zeroListList xss) = []
  | [] => gamma_litOf interp S g []
  | xs :: xss => by
    simp [zeroListList, gamma_concat, gamma_litOf, zeroList_gamma,
      zeroListList_gamma interp S g xss]

theorem zeroListList_length : ∀ xss, (zeroListList xss).length = 0
  | [] => by simp [zeroListList, length_litOf]
  | xs :: xss => by
    simp [zeroListList, DY.Concat.length_concat, length_litOf, zeroList_length,
      zeroListList_length xss]

theorem zeroListList_attackerKnows (tr : ExecTrace) :
    ∀ xss, (zeroListList xss).AttackerKnows tr
  | [] => attackerKnows_litOf tr []
  | xs :: xss =>
    attackerKnows_concat
      (attackerKnows_concat (attackerKnows_litOf tr []) (zeroList_attackerKnows tr xs))
      (zeroListList_attackerKnows tr xss)

theorem zeroListList_inj : ∀ {xs ys : List (List Nat)}, zeroListList xs = zeroListList ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => nomatch litOf_ne_concat [] _ _ h
  | x :: xs, [], h => nomatch litOf_ne_concat [] _ _ h.symm
  | x :: xs, y :: ys, h => by
    obtain ⟨hl, hr⟩ := concat_inj h
    obtain ⟨_, hxy⟩ := concat_inj hl
    rw [zeroList_inj hxy, zeroListList_inj hr]

private def zeroNode0 (tag : Nat) (hdr : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) hdr

private def zeroNode1 (tag : Nat) (hdr a : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) (DY.Concat.concat hdr a)

private def zeroNode2 (tag : Nat) (hdr a b : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) (DY.Concat.concat hdr (DY.Concat.concat a b))

private def zeroNode3 (tag : Nat) (hdr a b c : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag)
    (DY.Concat.concat hdr (DY.Concat.concat a (DY.Concat.concat b c)))

private def ztRand : DY.Bytes.PartialFunction DY.Random.Random DY.Bytes :=
  fun x _ => zeroNode0 0 (zeroList [x.timestamp, x.size])
private def ztLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF DY.Bytes :=
  fun x _ => zeroNode0 1 (zeroList (x.lit.data.toList.map UInt8.toNat))
private def ztConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF DY.Bytes :=
  fun x rec => zeroNode2 2 (litOf []) (rec x.lhs) (rec x.rhs)
private def ztDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF DY.Bytes :=
  fun x rec => zeroNode1 3 (litOf []) (rec x.sk)
private def ztDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF DY.Bytes :=
  fun x rec => zeroNode2 4 (litOf []) (rec x.pk) (rec x.sk)
private def ztKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF DY.Bytes :=
  fun x rec => zeroNode2 5 (litOf []) (rec x.salt) (rec x.ikm)
private def ztSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF DY.Bytes :=
  fun x rec => zeroNode3 6 (litOf []) (rec x.key) (rec x.iv) (rec x.msg)
private def ztTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF DY.Bytes :=
  fun x rec => zeroNode1 7 (litOf []) (rec x.input)
private def ztVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF DY.Bytes :=
  fun x rec => zeroNode1 8 (zeroList [x.variation.val, x.torsion.val]) (rec x.key)
private def ztKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF DY.Bytes :=
  fun x rec => zeroNode1 9 (litOf []) (rec x.sk)
private def ztKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF DY.Bytes :=
  fun x rec => zeroNode2 10 (litOf []) (rec x.pk) (rec x.entropy)
private def ztKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF DY.Bytes :=
  fun x rec => zeroNode2 11 (litOf []) (rec x.pk) (rec x.entropy)
private def ztKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF DY.Bytes :=
  fun x rec => zeroNode2 12 (litOf []) (rec x.sk) (rec x.cipher)
private def ztVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF DY.Bytes :=
  fun x rec => zeroNode1 13 (litOf []) (rec x.sk)
private def ztSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF DY.Bytes :=
  fun x rec => zeroNode3 14 (litOf []) (rec x.sk) (rec x.nonce) (rec x.msg)
private def ztSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF DY.Bytes :=
  fun x rec => zeroNode2 15 (litOf []) (rec x.authKey) (rec x.params)
private def ztSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF DY.Bytes :=
  fun x rec => zeroNode2 16 (litOf []) (rec x.st) (rec x.coins)
private def ztSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF DY.Bytes :=
  fun x rec => zeroNode2 17 (litOf []) (rec x.st) (rec x.coins)
private def ztSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF DY.Bytes :=
  fun x rec => zeroNode2 18 (litOf []) (rec x.st) (rec x.coins)
private def ztSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF DY.Bytes :=
  fun x rec => zeroNode2 19 (litOf []) (rec x.st) (rec x.msg)
private def ztSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF DY.Bytes :=
  fun x rec => zeroNode2 20 (litOf []) (rec x.st) (rec x.msg)
private def ztSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF DY.Bytes :=
  fun x rec => zeroNode3 21 (litOf []) (rec x.authKey) (rec x.params) (rec x.idx)
private def ztTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF DY.Bytes :=
  fun x rec =>
    zeroNode3 22
      (zeroListList (DY.TrWire.TrWireMsg.TrWireHeaderData.code
        (x.version, x.counter, x.previousCounter, x.encodingVariation)))
      (rec x.senderRatchetKey) (rec x.ciphertext) (rec x.pqRatchet)

private abbrev zeroTreeLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) DY.Bytes
  | 0 => ztLit
private abbrev zeroTreeConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) DY.Bytes
  | 0 => ztConcat
private abbrev zeroTreeDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) DY.Bytes
  | 0 => ztDhPk
  | 1 => ztDh
private abbrev zeroTreeKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) DY.Bytes
  | 0 => ztKdf
private abbrev zeroTreeSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) DY.Bytes
  | 0 => ztSym
private abbrev zeroTreeTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) DY.Bytes
  | 0 => ztTrunc
private abbrev zeroTreeVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) DY.Bytes
  | 0 => ztVar
private abbrev zeroTreeKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) DY.Bytes
  | 0 => ztKemPk
  | 1 => ztKemEncap
  | 2 => ztKemSS
  | 3 => ztKemRej
private abbrev zeroTreeSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) DY.Bytes
  | 0 => ztVk
  | 1 => ztSign
private abbrev zeroTreeSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) DY.Bytes
  | 0 => ztSpqrInit
  | 1 => ztSpqrSendSt
  | 2 => ztSpqrSendKey
  | 3 => ztSpqrSendMsg
  | 4 => ztSpqrRecvSt
  | 5 => ztSpqrRecvKey
  | 6 => ztSpqrChainKey
private abbrev zeroTreeTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) DY.Bytes
  | 0 => ztTrWire

private abbrev zeroTreeAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) DY.Bytes
  | 0 => ztRand
  | 1 => DY.Bytes.PartialFunction.combine zeroTreeLitFuns
  | 2 => DY.Bytes.PartialFunction.combine zeroTreeConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine zeroTreeDhFuns
  | 4 => DY.Bytes.PartialFunction.combine zeroTreeKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine zeroTreeSymFuns
  | 6 => DY.Bytes.PartialFunction.combine zeroTreeTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine zeroTreeVarFuns
  | 8 => DY.Bytes.PartialFunction.combine zeroTreeKemFuns
  | 9 => DY.Bytes.PartialFunction.combine zeroTreeSigFuns
  | 10 => DY.Bytes.PartialFunction.combine zeroTreeSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine zeroTreeTrWireFuns

private abbrev zeroTreeFn : DY.Bytes.Function DY.Bytes :=
  DY.Bytes.PartialFunction.combine zeroTreeAllFuns

/-- Globally injective zero-byte encoding of any `DY.Bytes` term (`gamma = []`, `length = 0`,
unconditionally `AttackerKnows`). -/
def zeroTree (t : DY.Bytes) : DY.Bytes := t.rec zeroTreeFn

section ZeroTreeUnfold
unseal DY.Bytes

private theorem rec_eq_zeroTreeFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F DY.Bytes) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf zeroTreeFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [zeroTreeFn, zeroTreeAllFuns, zeroTreeLitFuns, zeroTreeConcatFuns,
        zeroTreeDhFuns, zeroTreeKdfFuns, zeroTreeSymFuns, zeroTreeTruncFuns, zeroTreeVarFuns,
        zeroTreeKemFuns, zeroTreeSigFuns, zeroTreeSpqrFuns, zeroTreeTrWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    zeroTree (DY.BytesView.pack x) = pf x (fun y _ => zeroTree y) :=
  @DY.Bytes.rec_eq _ F _ _ DY.Bytes pf zeroTreeFn hsub x

private theorem zeroTree_rand (x : DY.Random.Random DY.Bytes) :
    zeroTree x.pack = zeroNode0 0 (zeroList [x.timestamp, x.size]) :=
  rec_eq_zeroTreeFn ztRand x

private theorem zeroTree_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode0 1 (zeroList (x.lit.data.toList.map UInt8.toNat)) :=
  rec_eq_zeroTreeFn ztLit x

private theorem zeroTree_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 2 (litOf []) (zeroTree x.lhs) (zeroTree x.rhs) :=
  rec_eq_zeroTreeFn ztConcat x

private theorem zeroTree_dhPk (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode1 3 (litOf []) (zeroTree x.sk) :=
  rec_eq_zeroTreeFn ztDhPk x

private theorem zeroTree_dh (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 4 (litOf []) (zeroTree x.pk) (zeroTree x.sk) :=
  rec_eq_zeroTreeFn ztDh x

private theorem zeroTree_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 5 (litOf []) (zeroTree x.salt) (zeroTree x.ikm) :=
  rec_eq_zeroTreeFn ztKdf x

private theorem zeroTree_sym (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode3 6 (litOf []) (zeroTree x.key) (zeroTree x.iv) (zeroTree x.msg) :=
  rec_eq_zeroTreeFn ztSym x

private theorem zeroTree_trunc (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode1 7 (litOf []) (zeroTree x.input) :=
  rec_eq_zeroTreeFn ztTrunc x

private theorem zeroTree_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode1 8 (zeroList [x.variation.val, x.torsion.val]) (zeroTree x.key) :=
  rec_eq_zeroTreeFn ztVar x

private theorem zeroTree_kemPk (x : DY.PQKem.Pk.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode1 9 (litOf []) (zeroTree x.sk) :=
  rec_eq_zeroTreeFn ztKemPk x

private theorem zeroTree_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 10 (litOf []) (zeroTree x.pk) (zeroTree x.entropy) :=
  rec_eq_zeroTreeFn ztKemEncap x

private theorem zeroTree_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 11 (litOf []) (zeroTree x.pk) (zeroTree x.entropy) :=
  rec_eq_zeroTreeFn ztKemSS x

private theorem zeroTree_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 12 (litOf []) (zeroTree x.sk) (zeroTree x.cipher) :=
  rec_eq_zeroTreeFn ztKemRej x

private theorem zeroTree_vk (x : DY.Signature.Vk.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode1 13 (litOf []) (zeroTree x.sk) :=
  rec_eq_zeroTreeFn ztVk x

private theorem zeroTree_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode3 14 (litOf []) (zeroTree x.sk) (zeroTree x.nonce) (zeroTree x.msg) :=
  rec_eq_zeroTreeFn ztSign x

private theorem zeroTree_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 15 (litOf []) (zeroTree x.authKey) (zeroTree x.params) :=
  rec_eq_zeroTreeFn ztSpqrInit x

private theorem zeroTree_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 16 (litOf []) (zeroTree x.st) (zeroTree x.coins) :=
  rec_eq_zeroTreeFn ztSpqrSendSt x

private theorem zeroTree_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 17 (litOf []) (zeroTree x.st) (zeroTree x.coins) :=
  rec_eq_zeroTreeFn ztSpqrSendKey x

private theorem zeroTree_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 18 (litOf []) (zeroTree x.st) (zeroTree x.coins) :=
  rec_eq_zeroTreeFn ztSpqrSendMsg x

private theorem zeroTree_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 19 (litOf []) (zeroTree x.st) (zeroTree x.msg) :=
  rec_eq_zeroTreeFn ztSpqrRecvSt x

private theorem zeroTree_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    zeroTree x.pack = zeroNode2 20 (litOf []) (zeroTree x.st) (zeroTree x.msg) :=
  rec_eq_zeroTreeFn ztSpqrRecvKey x

private theorem zeroTree_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    zeroTree x.pack =
      zeroNode3 21 (litOf []) (zeroTree x.authKey) (zeroTree x.params) (zeroTree x.idx) :=
  rec_eq_zeroTreeFn ztSpqrChainKey x

private theorem zeroTree_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    zeroTree x.pack =
      zeroNode3 22
        (zeroListList (DY.TrWire.TrWireMsg.TrWireHeaderData.code
          (x.version, x.counter, x.previousCounter, x.encodingVariation)))
        (zeroTree x.senderRatchetKey) (zeroTree x.ciphertext) (zeroTree x.pqRatchet) :=
  rec_eq_zeroTreeFn ztTrWire x

end ZeroTreeUnfold

private theorem trWireHeaderData_code_inj
    {x y : DY.TrWire.TrWireMsg.TrWireHeaderData}
    (hcode : DY.TrWire.TrWireMsg.TrWireHeaderData.code x =
      DY.TrWire.TrWireMsg.TrWireHeaderData.code y) : x = y := by
  have map_bv : ∀ {l₁ l₂ : List (BitVec 8)},
      l₁.map BitVec.toNat = l₂.map BitVec.toNat → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hm; cases l₂ <;> simp at hm ⊢
    | cons a as ih =>
      intro l₂ hm; cases l₂ with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map, List.cons.injEq] at hm
        rw [BitVec.eq_of_toNat_eq hm.1, ih hm.2]
  have item_inj : ∀ {a b : DY.TrWire.FieldItem}, a.toNats = b.toNats → a = b := by
    intro a b hi
    rcases a with ⟨t₁, kp₁, vp₁⟩ | ⟨t₁, n₁ | b₁ | ⟨wt₁, p₁⟩, kp₁, vp₁⟩ <;>
    rcases b with ⟨t₂, kp₂, vp₂⟩ | ⟨t₂, n₂ | b₂ | ⟨wt₂, p₂⟩, kp₂, vp₂⟩ <;>
    simp only [DY.TrWire.FieldItem.toNats, List.cons.injEq, and_true] at hi <;>
    try (exfalso; exact absurd hi.1 (by decide))
    · obtain ⟨_, rfl, rfl, rfl⟩ := hi; rfl
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hi; rfl
    · obtain ⟨_, rfl, rfl, rfl, hbv⟩ := hi; rw [map_bv hbv]
    · obtain ⟨_, rfl, rfl, rfl, rfl, hbv⟩ := hi; rw [map_bv hbv]
  have map_item : ∀ {l₁ l₂ : List DY.TrWire.FieldItem},
      l₁.map DY.TrWire.FieldItem.toNats = l₂.map DY.TrWire.FieldItem.toNats → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hm; cases l₂ <;> simp at hm ⊢
    | cons a as ih =>
      intro l₂ hm; cases l₂ with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map, List.cons.injEq] at hm
        rw [item_inj hm.1, ih hm.2]
  rcases x with ⟨v₁, c₁, pc₁, ⟨low₁, tr₁, ch₁, pch₁, fs₁⟩⟩
  rcases y with ⟨v₂, c₂, pc₂, ⟨low₂, tr₂, ch₂, pch₂, fs₂⟩⟩
  simp only [DY.TrWire.TrWireMsg.TrWireHeaderData.code, List.cons.injEq, and_true] at hcode
  obtain ⟨⟨hv, hc, hpc, rfl, rfl, rfl⟩, htr, hfs⟩ := hcode
  rw [UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv),
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hc),
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hpc),
      map_bv htr, map_item hfs]

private theorem byteArray_ext_toNat {a b : ByteArray}
    (h : a.data.toList.map UInt8.toNat = b.data.toList.map UInt8.toNat) : a = b := by
  have hlist : a.data.toList = b.data.toList := by
    induction ha : a.data.toList generalizing a b with
    | nil =>
      rw [ha] at h; cases hb : b.data.toList <;> simp_all
    | cons x xs ih =>
      rw [ha] at h
      cases hb : b.data.toList with
      | nil => rw [hb] at h; simp at h
      | cons y ys =>
        rw [hb] at h
        simp only [List.map_cons, List.cons.injEq] at h
        have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.1)
        subst hxy
        have htl := @ih ⟨xs.toArray⟩ ⟨ys.toArray⟩ (by simpa using h.2) (by simp)
        simpa using htl
  cases a; cases b
  congr 1
  exact Array.ext' hlist

theorem zeroTree_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : gamma interp S g (zeroTree t) = [] := by
  refine composedBytes_ind (P := fun t => gamma interp S g (zeroTree t) = []) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [zeroTree_rand]; simp [zeroNode0, gamma_concat, zeroPad_gamma, zeroList_gamma]
  · intro x; rw [zeroTree_lit]; simp [zeroNode0, gamma_concat, zeroPad_gamma, zeroList_gamma]
  · intro x h1 h2; rw [zeroTree_concat]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1; rw [zeroTree_dhPk]; simp [zeroNode1, gamma_concat, zeroPad_gamma, gamma_litOf, h1]
  · intro x h1 h2; rw [zeroTree_dh]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kdf]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2 h3; rw [zeroTree_sym]; simp [zeroNode3, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2, h3]
  · intro x h1; rw [zeroTree_trunc]; simp [zeroNode1, gamma_concat, zeroPad_gamma, gamma_litOf, h1]
  · intro x h1; rw [zeroTree_var]; simp [zeroNode1, gamma_concat, zeroPad_gamma, zeroList_gamma, h1]
  · intro x h1; rw [zeroTree_kemPk]; simp [zeroNode1, gamma_concat, zeroPad_gamma, gamma_litOf, h1]
  · intro x h1 h2; rw [zeroTree_kemEncap]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kemSS]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kemRej]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1; rw [zeroTree_vk]; simp [zeroNode1, gamma_concat, zeroPad_gamma, gamma_litOf, h1]
  · intro x h1 h2 h3; rw [zeroTree_sign]; simp [zeroNode3, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2, h3]
  · intro x h1 h2; rw [zeroTree_spqrInit]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendSt]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendKey]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendMsg]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrRecvSt]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrRecvKey]; simp [zeroNode2, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2]
  · intro x h1 h2 h3; rw [zeroTree_spqrChainKey]; simp [zeroNode3, gamma_concat, zeroPad_gamma, gamma_litOf, h1, h2, h3]
  · intro x h1 h2 h3; rw [zeroTree_trWire]; simp [zeroNode3, gamma_concat, zeroPad_gamma, zeroListList_gamma, h1, h2, h3]

theorem zeroTree_length (t : DY.Bytes) : (zeroTree t).length = 0 := by
  refine composedBytes_ind (P := fun t => (zeroTree t).length = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [zeroTree_rand]; simp [zeroNode0, DY.Concat.length_concat, zeroPad_length, zeroList_length]
  · intro x; rw [zeroTree_lit]; simp [zeroNode0, DY.Concat.length_concat, zeroPad_length, zeroList_length]
  · intro x h1 h2; rw [zeroTree_concat]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1; rw [zeroTree_dhPk]; simp [zeroNode1, DY.Concat.length_concat, zeroPad_length, length_litOf, h1]
  · intro x h1 h2; rw [zeroTree_dh]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kdf]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2 h3; rw [zeroTree_sym]; simp [zeroNode3, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2, h3]
  · intro x h1; rw [zeroTree_trunc]; simp [zeroNode1, DY.Concat.length_concat, zeroPad_length, length_litOf, h1]
  · intro x h1; rw [zeroTree_var]; simp [zeroNode1, DY.Concat.length_concat, zeroPad_length, zeroList_length, h1]
  · intro x h1; rw [zeroTree_kemPk]; simp [zeroNode1, DY.Concat.length_concat, zeroPad_length, length_litOf, h1]
  · intro x h1 h2; rw [zeroTree_kemEncap]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kemSS]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_kemRej]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1; rw [zeroTree_vk]; simp [zeroNode1, DY.Concat.length_concat, zeroPad_length, length_litOf, h1]
  · intro x h1 h2 h3; rw [zeroTree_sign]; simp [zeroNode3, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2, h3]
  · intro x h1 h2; rw [zeroTree_spqrInit]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendSt]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendKey]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrSendMsg]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrRecvSt]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2; rw [zeroTree_spqrRecvKey]; simp [zeroNode2, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2]
  · intro x h1 h2 h3; rw [zeroTree_spqrChainKey]; simp [zeroNode3, DY.Concat.length_concat, zeroPad_length, length_litOf, h1, h2, h3]
  · intro x h1 h2 h3; rw [zeroTree_trWire]; simp [zeroNode3, DY.Concat.length_concat, zeroPad_length, zeroListList_length, h1, h2, h3]

theorem zeroTree_attackerKnows (tr : ExecTrace) (t : DY.Bytes) : (zeroTree t).AttackerKnows tr := by
  have h0 : ∀ tag hdr, hdr.AttackerKnows tr → (zeroNode0 tag hdr).AttackerKnows tr := fun tag hdr h =>
    attackerKnows_concat (zeroPad_attackerKnows tr tag) h
  have h1 : ∀ tag hdr a, hdr.AttackerKnows tr → a.AttackerKnows tr →
      (zeroNode1 tag hdr a).AttackerKnows tr := fun tag hdr a hh ha =>
    attackerKnows_concat (zeroPad_attackerKnows tr tag) (attackerKnows_concat hh ha)
  have h2 : ∀ tag hdr a b, hdr.AttackerKnows tr → a.AttackerKnows tr → b.AttackerKnows tr →
      (zeroNode2 tag hdr a b).AttackerKnows tr := fun tag hdr a b hh ha hb =>
    attackerKnows_concat (zeroPad_attackerKnows tr tag)
      (attackerKnows_concat hh (attackerKnows_concat ha hb))
  have h3 : ∀ tag hdr a b c, hdr.AttackerKnows tr → a.AttackerKnows tr → b.AttackerKnows tr →
      c.AttackerKnows tr → (zeroNode3 tag hdr a b c).AttackerKnows tr := fun tag hdr a b c hh ha hb hc =>
    attackerKnows_concat (zeroPad_attackerKnows tr tag)
      (attackerKnows_concat hh (attackerKnows_concat ha (attackerKnows_concat hb hc)))
  have hnil := attackerKnows_litOf tr []
  refine composedBytes_ind (P := fun t => (zeroTree t).AttackerKnows tr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [zeroTree_rand]; exact h0 _ _ (zeroList_attackerKnows tr _)
  · intro x; rw [zeroTree_lit]; exact h0 _ _ (zeroList_attackerKnows tr _)
  · intro x ha hb; rw [zeroTree_concat]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha; rw [zeroTree_dhPk]; exact h1 _ _ _ hnil ha
  · intro x ha hb; rw [zeroTree_dh]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kdf]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb hc; rw [zeroTree_sym]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha; rw [zeroTree_trunc]; exact h1 _ _ _ hnil ha
  · intro x ha; rw [zeroTree_var]; exact h1 _ _ _ (zeroList_attackerKnows tr _) ha
  · intro x ha; rw [zeroTree_kemPk]; exact h1 _ _ _ hnil ha
  · intro x ha hb; rw [zeroTree_kemEncap]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kemSS]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kemRej]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha; rw [zeroTree_vk]; exact h1 _ _ _ hnil ha
  · intro x ha hb hc; rw [zeroTree_sign]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha hb; rw [zeroTree_spqrInit]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendSt]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendKey]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendMsg]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrRecvSt]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrRecvKey]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb hc; rw [zeroTree_spqrChainKey]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha hb hc; rw [zeroTree_trWire]; exact h3 _ _ _ _ _ (zeroListList_attackerKnows tr _) ha hb hc

/-- Any property closed under `literalToBytes` and `DY.Concat.concat` holds for `zeroTree t`. -/
theorem zeroTree_closed {P : DY.Bytes → Prop}
    (hlit : ∀ b : ByteArray, P (DY.Literal.literalToBytes b))
    (hcat : ∀ l r, P l → P r → P (DY.Concat.concat l r))
    (t : DY.Bytes) : P (zeroTree t) := by
  have hnil : P (litOf []) := hlit _
  have hpad : ∀ n, P (zeroPad n) := by
    intro n; induction n with
    | zero => exact hnil
    | succ n ih => exact hcat _ _ ih hnil
  have hlist : ∀ ns, P (zeroList ns) := by
    intro ns; induction ns with
    | nil => exact hnil
    | cons n ns ih => exact hcat _ _ (hcat _ _ hnil (hpad n)) ih
  have hll : ∀ xss, P (zeroListList xss) := by
    intro xss; induction xss with
    | nil => exact hnil
    | cons xs xss ih => exact hcat _ _ (hcat _ _ hnil (hlist xs)) ih
  have h0 : ∀ tag hdr, P hdr → P (zeroNode0 tag hdr) := fun tag _ h => hcat _ _ (hpad tag) h
  have h1 : ∀ tag hdr a, P hdr → P a → P (zeroNode1 tag hdr a) :=
    fun tag _ _ hh ha => hcat _ _ (hpad tag) (hcat _ _ hh ha)
  have h2 : ∀ tag hdr a b, P hdr → P a → P b → P (zeroNode2 tag hdr a b) :=
    fun tag _ _ _ hh ha hb => hcat _ _ (hpad tag) (hcat _ _ hh (hcat _ _ ha hb))
  have h3 : ∀ tag hdr a b c, P hdr → P a → P b → P c → P (zeroNode3 tag hdr a b c) :=
    fun tag _ _ _ _ hh ha hb hc => hcat _ _ (hpad tag) (hcat _ _ hh (hcat _ _ ha (hcat _ _ hb hc)))
  refine composedBytes_ind (P := fun u => P (zeroTree u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [zeroTree_rand]; exact h0 _ _ (hlist _)
  · intro x; rw [zeroTree_lit]; exact h0 _ _ (hlist _)
  · intro x ha hb; rw [zeroTree_concat]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha; rw [zeroTree_dhPk]; exact h1 _ _ _ hnil ha
  · intro x ha hb; rw [zeroTree_dh]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kdf]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb hc; rw [zeroTree_sym]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha; rw [zeroTree_trunc]; exact h1 _ _ _ hnil ha
  · intro x ha; rw [zeroTree_var]; exact h1 _ _ _ (hlist _) ha
  · intro x ha; rw [zeroTree_kemPk]; exact h1 _ _ _ hnil ha
  · intro x ha hb; rw [zeroTree_kemEncap]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kemSS]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_kemRej]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha; rw [zeroTree_vk]; exact h1 _ _ _ hnil ha
  · intro x ha hb hc; rw [zeroTree_sign]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha hb; rw [zeroTree_spqrInit]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendSt]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendKey]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrSendMsg]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrRecvSt]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb; rw [zeroTree_spqrRecvKey]; exact h2 _ _ _ _ hnil ha hb
  · intro x ha hb hc; rw [zeroTree_spqrChainKey]; exact h3 _ _ _ _ _ hnil ha hb hc
  · intro x ha hb hc; rw [zeroTree_trWire]; exact h3 _ _ _ _ _ (hll _) ha hb hc

private def zeroTreeTag (b : DY.Bytes) : Nat × DY.Bytes :=
  match b.view? DY.Concat.Concat.SubF with
  | some { lhs, rhs } => (termDepth lhs - 1, rhs)
  | none => (99, b)

private theorem zeroTreeTag_node0 (k : Nat) (h : DY.Bytes) :
    zeroTreeTag (zeroNode0 k h) = (k, h) := by
  simp [zeroTreeTag, zeroNode0, DY.Concat.concat, DY.BytesView.view_pack, zeroPad_termDepth]

private theorem zeroTreeTag_node1 (k : Nat) (h a : DY.Bytes) :
    zeroTreeTag (zeroNode1 k h a) = (k, DY.Concat.concat h a) := by
  simp [zeroTreeTag, zeroNode1, DY.Concat.concat, DY.BytesView.view_pack, zeroPad_termDepth]

private theorem zeroTreeTag_node2 (k : Nat) (h a b : DY.Bytes) :
    zeroTreeTag (zeroNode2 k h a b) = (k, DY.Concat.concat h (DY.Concat.concat a b)) := by
  simp [zeroTreeTag, zeroNode2, DY.Concat.concat, DY.BytesView.view_pack, zeroPad_termDepth]

private theorem zeroTreeTag_node3 (k : Nat) (h a b c : DY.Bytes) :
    zeroTreeTag (zeroNode3 k h a b c) =
      (k, DY.Concat.concat h (DY.Concat.concat a (DY.Concat.concat b c))) := by
  simp [zeroTreeTag, zeroNode3, DY.Concat.concat, DY.BytesView.view_pack, zeroPad_termDepth]

private def ZeroTreeCase (t : DY.Bytes) : Prop :=
    (∃ x : DY.Random.Random DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (0, zeroList [x.timestamp, x.size])) ∨
    (∃ x : DY.Literal.Literal.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (1, zeroList (x.lit.data.toList.map UInt8.toNat))) ∨
    (∃ x : DY.Concat.Concat.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (2, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.lhs) (zeroTree x.rhs)))) ∨
    (∃ x : DY.DiffieHellman.DhPk.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (3, DY.Concat.concat (litOf []) (zeroTree x.sk))) ∨
    (∃ x : DY.DiffieHellman.Dh.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (4, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.pk) (zeroTree x.sk)))) ∨
    (∃ x : DY.KdfExtract.KdfExtract.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (5, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.salt) (zeroTree x.ikm)))) ∨
    (∃ x : DY.SymEnc.Enc.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (6, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.key) (DY.Concat.concat (zeroTree x.iv) (zeroTree x.msg))))) ∨
    (∃ x : DY.Trunc.Trunc8.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (7, DY.Concat.concat (litOf []) (zeroTree x.input))) ∨
    (∃ x : DY.X25519.Variant.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (8, DY.Concat.concat (zeroList [x.variation.val, x.torsion.val]) (zeroTree x.key))) ∨
    (∃ x : DY.PQKem.Pk.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (9, DY.Concat.concat (litOf []) (zeroTree x.sk))) ∨
    (∃ x : DY.PQKem.Encap.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (10, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.pk) (zeroTree x.entropy)))) ∨
    (∃ x : DY.PQKem.SharedSecret.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (11, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.pk) (zeroTree x.entropy)))) ∨
    (∃ x : DY.PQKem.RejKey.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (12, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.sk) (zeroTree x.cipher)))) ∨
    (∃ x : DY.Signature.Vk.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (13, DY.Concat.concat (litOf []) (zeroTree x.sk))) ∨
    (∃ x : DY.Signature.Sign.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (14, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.sk) (DY.Concat.concat (zeroTree x.nonce) (zeroTree x.msg))))) ∨
    (∃ x : DY.Spqr.InitState.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (15, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.authKey) (zeroTree x.params)))) ∨
    (∃ x : DY.Spqr.SendState.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (16, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.st) (zeroTree x.coins)))) ∨
    (∃ x : DY.Spqr.SendKey.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (17, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.st) (zeroTree x.coins)))) ∨
    (∃ x : DY.Spqr.SendMsg.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (18, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.st) (zeroTree x.coins)))) ∨
    (∃ x : DY.Spqr.RecvState.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (19, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.st) (zeroTree x.msg)))) ∨
    (∃ x : DY.Spqr.RecvKey.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (20, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.st) (zeroTree x.msg)))) ∨
    (∃ x : DY.Spqr.ChainKey.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (21, DY.Concat.concat (litOf []) (DY.Concat.concat (zeroTree x.authKey) (DY.Concat.concat (zeroTree x.params) (zeroTree x.idx))))) ∨
    (∃ x : DY.TrWire.TrWireMsg.SubF DY.Bytes, t = x.pack ∧ zeroTreeTag (zeroTree t) = (22, DY.Concat.concat (zeroListList (DY.TrWire.TrWireMsg.TrWireHeaderData.code (x.version, x.counter, x.previousCounter, x.encodingVariation))) (DY.Concat.concat (zeroTree x.senderRatchetKey) (DY.Concat.concat (zeroTree x.ciphertext) (zeroTree x.pqRatchet)))))

private theorem zeroTree_cases (t : DY.Bytes) : ZeroTreeCase t := by
  refine composedBytes_ind (P := ZeroTreeCase) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; exact Or.inl ⟨x, rfl, by rw [zeroTree_rand, zeroTreeTag_node0]⟩
  · intro x; exact Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_lit, zeroTreeTag_node0]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_concat, zeroTreeTag_node2]⟩
  · intro x _; exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_dhPk, zeroTreeTag_node1]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_dh, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_kdf, zeroTreeTag_node2]⟩
  · intro x _ _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_sym, zeroTreeTag_node3]⟩
  · intro x _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_trunc, zeroTreeTag_node1]⟩
  · intro x _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_var, zeroTreeTag_node1]⟩
  · intro x _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_kemPk, zeroTreeTag_node1]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_kemEncap, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_kemSS, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_kemRej, zeroTreeTag_node2]⟩
  · intro x _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_vk, zeroTreeTag_node1]⟩
  · intro x _ _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_sign, zeroTreeTag_node3]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrInit, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrSendSt, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrSendKey, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrSendMsg, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrRecvSt, zeroTreeTag_node2]⟩
  · intro x _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrRecvKey, zeroTreeTag_node2]⟩
  · intro x _ _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, rfl, by rw [zeroTree_spqrChainKey, zeroTreeTag_node3]⟩
  · intro x _ _ _; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨x, rfl, by rw [zeroTree_trWire, zeroTreeTag_node3]⟩

private theorem zeroTree_inj_aux (t₁ : DY.Bytes) : ∀ t₂, zeroTree t₁ = zeroTree t₂ → t₁ = t₂ := by
  have step : ∀ {t₁ t₂ : DY.Bytes} {k : Nat} {b : DY.Bytes},
      zeroTreeTag (zeroTree t₁) = (k, b) →
      zeroTree t₁ = zeroTree t₂ →
      zeroTreeTag (zeroTree t₂) = (k, b) := fun h1 h => by rw [← h, h1]
  refine composedBytes_ind (P := fun t₁ => ∀ t₂, zeroTree t₁ = zeroTree t₂ → t₁ = t₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t₁
  · intro x t₂ h
    have h2 := step (by rw [zeroTree_rand, zeroTreeTag_node0]) h
    rcases zeroTree_cases t₂ with ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    have hl := zeroList_inj h2.2; cases x; cases y; simp only [List.cons.injEq, and_true] at hl; rw [hl.1, hl.2]
  · intro x t₂ h
    have h2 := step (by rw [zeroTree_lit, zeroTreeTag_node0]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    have hl := zeroList_inj h2.2; cases x; cases y; congr 1; congr 1; exact (byteArray_ext_toNat hl).symm
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_concat, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 t₂ h
    have h2 := step (by rw [zeroTree_dhPk, zeroTreeTag_node1]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, ha⟩ := concat_inj h2.2; cases x; cases y; dsimp only at ha ih1; rw [ih1 _ ha.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_dh, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_kdf, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 ih3 t₂ h
    have h2 := step (by rw [zeroTree_sym, zeroTreeTag_node3]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hr2⟩ := concat_inj hr1; obtain ⟨hb, hc⟩ := concat_inj hr2
    cases x; cases y; dsimp only at ha hb hc ih1 ih2 ih3; rw [ih1 _ ha.symm, ih2 _ hb.symm, ih3 _ hc.symm]
  · intro x ih1 t₂ h
    have h2 := step (by rw [zeroTree_trunc, zeroTreeTag_node1]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, ha⟩ := concat_inj h2.2; cases x; cases y; dsimp only at ha ih1; rw [ih1 _ ha.symm]
  · intro x ih1 t₂ h
    have h2 := step (by rw [zeroTree_var, zeroTreeTag_node1]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨hl1, ha⟩ := concat_inj h2.2; have hl := zeroList_inj hl1
    cases x; cases y; simp only [List.cons.injEq, and_true] at hl
    dsimp only at ha ih1; rw [ih1 _ ha.symm, Fin.ext hl.1.symm, Fin.ext hl.2.symm]
  · intro x ih1 t₂ h
    have h2 := step (by rw [zeroTree_kemPk, zeroTreeTag_node1]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, ha⟩ := concat_inj h2.2; cases x; cases y; dsimp only at ha ih1; rw [ih1 _ ha.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_kemEncap, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_kemSS, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_kemRej, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 t₂ h
    have h2 := step (by rw [zeroTree_vk, zeroTreeTag_node1]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, ha⟩ := concat_inj h2.2; cases x; cases y; dsimp only at ha ih1; rw [ih1 _ ha.symm]
  · intro x ih1 ih2 ih3 t₂ h
    have h2 := step (by rw [zeroTree_sign, zeroTreeTag_node3]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hr2⟩ := concat_inj hr1; obtain ⟨hb, hc⟩ := concat_inj hr2
    cases x; cases y; dsimp only at ha hb hc ih1 ih2 ih3; rw [ih1 _ ha.symm, ih2 _ hb.symm, ih3 _ hc.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrInit, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrSendSt, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrSendKey, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrSendMsg, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrRecvSt, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 t₂ h
    have h2 := step (by rw [zeroTree_spqrRecvKey, zeroTreeTag_node2]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hb⟩ := concat_inj hr1
    cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha.symm, ih2 _ hb.symm]
  · intro x ih1 ih2 ih3 t₂ h
    have h2 := step (by rw [zeroTree_spqrChainKey, zeroTreeTag_node3]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ | ⟨_, _, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨_, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hr2⟩ := concat_inj hr1; obtain ⟨hb, hc⟩ := concat_inj hr2
    cases x; cases y; dsimp only at ha hb hc ih1 ih2 ih3; rw [ih1 _ ha.symm, ih2 _ hb.symm, ih3 _ hc.symm]
  · intro x ih1 ih2 ih3 t₂ h
    have h2 := step (by rw [zeroTree_trWire, zeroTreeTag_node3]) h
    rcases zeroTree_cases t₂ with ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨_, _, hy⟩ | ⟨y, rfl, hy⟩ <;>
      (rw [hy] at h2; simp only [Prod.mk.injEq] at h2) <;> try (exfalso; exact absurd h2.1 (by decide))
    obtain ⟨hl1, hr1⟩ := concat_inj h2.2; obtain ⟨ha, hr2⟩ := concat_inj hr1; obtain ⟨hb, hc⟩ := concat_inj hr2
    have hdeq := trWireHeaderData_code_inj (zeroListList_inj hl1).symm
    cases x; cases y; dsimp only at hdeq ha hb hc ih1 ih2 ih3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hdeq
    rw [ih1 _ ha.symm, ih2 _ hb.symm, ih3 _ hc.symm]

theorem zeroTree_inj {t₁ t₂ : DY.Bytes} (h : zeroTree t₁ = zeroTree t₂) : t₁ = t₂ :=
  zeroTree_inj_aux t₁ t₂ h

/-! ## 5. `tagTerm` and All Algebraic / Concretization Properties -/

/-- Tagged `Concat`-headed term carrying concrete bytes `v` and an injective zero-byte payload
guarded by `zeroPad M` (disjoint from every term of depth `≤ M` when `M ≥ 1`). -/
@[expose] def tagTerm (M : Nat) (payload : DY.Bytes) (v : HwBytes) : DY.Bytes :=
  DY.Concat.concat (litOf v) (DY.Concat.concat (zeroPad M) payload)

theorem tagTerm_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (M : Nat) {payload : DY.Bytes} (hp : gamma interp S g payload = []) (v : HwBytes) :
    gamma interp S g (tagTerm M payload v) = v := by
  simp [tagTerm, gamma_concat, gamma_litOf, zeroPad_gamma, hp]

theorem tagTerm_length (M : Nat) {payload : DY.Bytes} (hp : payload.length = 0) (v : HwBytes) :
    (tagTerm M payload v).length = v.length := by
  simp [tagTerm, DY.Concat.length_concat, length_litOf, zeroPad_length, hp]

theorem tagTerm_attackerKnows (tr : ExecTrace) (M : Nat) {payload : DY.Bytes}
    (hp : payload.AttackerKnows tr) (v : HwBytes) :
    (tagTerm M payload v).AttackerKnows tr :=
  attackerKnows_concat (attackerKnows_litOf tr v)
    (attackerKnows_concat (zeroPad_attackerKnows tr M) hp)

theorem tagTerm_view?_none (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (M : Nat) (payload : DY.Bytes) (v : HwBytes)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := F)
      (DY.ALaCarte.SubFunctorTC.inj (f := DY.Concat.Concat.SubF) (g := DY.BytesF)
        ({ lhs := litOf v, rhs := DY.Concat.concat (zeroPad M) payload } :
          DY.Concat.Concat.SubF DY.Bytes)) = none := by rfl) :
    (tagTerm M payload v).view? F = none := by
  change (({ lhs := litOf v, rhs := DY.Concat.concat (zeroPad M) payload } :
    DY.Concat.Concat.SubF DY.Bytes).pack).view? F = none
  exact DY.BytesView.view?_pack_eq_none F _ h

theorem tagTerm_x25519LowOrder (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    DY.X25519.x25519LowOrder (tagTerm M payload v) = false := by
  unfold DY.X25519.x25519LowOrder DY.X25519.normalizeX25519Key
  have hv : (tagTerm M payload v).view? DY.X25519.Variant.SubF = none :=
    tagTerm_view?_none DY.X25519.Variant.SubF M payload v
  rw [hv]
  dsimp only
  rw [tagTerm, bytesToLiteral_concat]

theorem tagTerm_isCanonicalKey (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    DY.X25519.isCanonicalKey (tagTerm M payload v) = true := by
  unfold DY.X25519.isCanonicalKey
  have hv : (tagTerm M payload v).view? DY.X25519.Variant.SubF = none :=
    tagTerm_view?_none DY.X25519.Variant.SubF M payload v
  simp [hv, tagTerm_x25519LowOrder]

theorem tagTerm_spqrHeaded (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    spqrHeaded (tagTerm M payload v) = false := by
  unfold spqrHeaded
  simp [tagTerm_view?_none DY.Spqr.InitState.SubF,
    tagTerm_view?_none DY.Spqr.SendState.SubF,
    tagTerm_view?_none DY.Spqr.SendKey.SubF,
    tagTerm_view?_none DY.Spqr.SendMsg.SubF,
    tagTerm_view?_none DY.Spqr.RecvState.SubF,
    tagTerm_view?_none DY.Spqr.RecvKey.SubF,
    tagTerm_view?_none DY.Spqr.ChainKey.SubF]

theorem tagTerm_spqrEmptyMsg (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    DY.Spqr.spqrEmptyMsg (tagTerm M payload v) = false := by
  unfold DY.Spqr.spqrEmptyMsg
  rw [tagTerm, bytesToLiteral_concat]

theorem tagTerm_spqrParamsDir? (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    DY.Spqr.spqrParamsDir? (tagTerm M payload v) = none := by
  unfold DY.Spqr.spqrParamsDir?
  rw [tagTerm, bytesToLiteral_concat]

theorem tagTerm_parseTrSignalMsg (M : Nat) (payload : DY.Bytes) (v : HwBytes) :
    parseTrSignalMsg (tagTerm M payload v) = none := by
  unfold parseTrSignalMsg DY.TrWire.trWireMsgFields?
  rcases hsp : DY.Concat.split (tagTerm M payload v)
      ((tagTerm M payload v).length - DY.Trunc.trunc8Length) with _ | ⟨w, m⟩
  · simp
  · have hcat := DY.Concat.concat_split (tagTerm M payload v) _ w m hsp
    obtain ⟨rfl, _⟩ := concat_inj hcat
    have htw : (litOf v).view? DY.TrWire.TrWireMsg.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.TrWire.TrWireMsg.SubF _
    simp [htw]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
