/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.X25519
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Composed Attacker-Knowledge Over-Approximation and Schedule Inversion

Defines the KDF salt-spine depth `saltDepth`, chain-root injectivity (`IsChainRoot`,
`chainKeyAt_root_inj`), the reusable 12-subtheory attacker-knowledge closure interface
`ComposedClosureOps`, and the parameterized inductive over-approximation `CompTrClosed E` of
composed Dolev-Yao attacker knowledge (`CompTrClosed.attackerKnowledge_implies`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse DY.DiffieHellman DY.KdfExtract DY.Concat DY.Literal DY.SymEnc DY.Trunc
open DY.X25519 DY.Spqr DY.TrWire DY.PQKem DY.Signature
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTermAlgebra

/-! ## KDF salt-spine depth and chain-root injectivity -/

section SizeOfPos
unseal Bytes
attribute [local instance_reducible] Bytes
private theorem bytes_sizeOf_pos (b : Bytes) : 1 ≤ sizeOf b := by
  cases b with
  | mk val prop =>
    change 1 ≤ sizeOf (Subtype.mk val prop)
    rw [Subtype.mk.sizeOf_spec val prop]; omega
end SizeOfPos

set_option linter.unusedVariables false in
/-- Number of `kdfExtract` (`hmac`) applications along the left (`salt`) spine of a symbolic term. -/
@[expose] def saltDepth (b : Bytes) : Nat :=
  match h : b.view? KdfExtract.KdfExtract.SubF with
  | some v => saltDepth v.salt + 1
  | none => 0
termination_by sizeOf b
decreasing_by
  have hsz := Bytes.sizeOf_view KdfExtract.KdfExtract.SubF b; rw [h] at hsz
  have hpos : 1 ≤ sizeOf v.ikm := bytes_sizeOf_pos v.ikm
  change sizeOf v.salt + sizeOf v.ikm ≤ sizeOf b at hsz; omega

@[simp] theorem saltDepth_kdfExtract (salt ikm : Bytes) : saltDepth (kdfExtract salt ikm) = saltDepth salt + 1 := by
  conv => lhs; unfold saltDepth
  split
  · rename_i v hv; dsimp [kdfExtract] at hv; rw [BytesView.view_pack] at hv
    injection hv with hv; cases hv; rfl
  · rename_i hv; dsimp [kdfExtract] at hv; rw [BytesView.view_pack] at hv; cases hv

@[simp] theorem saltDepth_hmac (k m : Bytes) : saltDepth (hmac k m) = saltDepth k + 1 := saltDepth_kdfExtract k m
@[simp] theorem saltDepth_hkdfBlock1 (prk info : Bytes) :
    saltDepth (hkdfBlock1 prk info) = saltDepth prk + 1 := saltDepth_kdfExtract prk _
@[simp] theorem saltDepth_hkdfBlock2 (prk info : Bytes) :
    saltDepth (hkdfBlock2 prk info) = saltDepth prk + 1 := saltDepth_kdfExtract prk _
@[simp] theorem saltDepth_kdfRk_fst (rk dhOut : Bytes) :
    saltDepth (kdfRk rk dhOut).1 = saltDepth rk + 2 := by simp [kdfRk]
@[simp] theorem saltDepth_kdfRk_snd (rk dhOut : Bytes) :
    saltDepth (kdfRk rk dhOut).2 = saltDepth rk + 2 := by simp [kdfRk]
@[simp] theorem saltDepth_createChain_fst (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).1 = saltDepth rk + 2 := by simp [createChain, DY.X25519.agree]
@[simp] theorem saltDepth_createChain_snd (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).2 = saltDepth rk + 2 := by simp [createChain, DY.X25519.agree]
@[simp] theorem saltDepth_kdfCk_fst (ck : Bytes) : saltDepth (kdfCk ck).1 = saltDepth ck + 1 := by simp [kdfCk]
@[simp] theorem saltDepth_kdfCk_snd (ck : Bytes) : saltDepth (kdfCk ck).2 = saltDepth ck + 1 := by simp [kdfCk]

@[simp] theorem saltDepth_chainKeyAt (ck : Bytes) : ∀ n : Nat, saltDepth (chainKeyAt ck n) = saltDepth ck + n
  | 0 => by simp [chainKeyAt]
  | n + 1 => by simp only [chainKeyAt, saltDepth_chainKeyAt _ n, saltDepth_kdfCk_fst]; omega

@[simp] theorem saltDepth_zeroSalt : saltDepth zeroSalt = 0 := by
  unfold saltDepth; split
  · rename_i v hv; dsimp [zeroSalt, literalToBytes] at hv
    rw [DY.BytesView.view?_pack_eq_none KdfExtract.KdfExtract.SubF] at hv; cases hv
  · rfl

@[simp] theorem saltDepth_pqxdhKdf_rk (ikm : Bytes) : saltDepth (pqxdhKdf ikm).rk = 2 := by simp [pqxdhKdf]
@[simp] theorem saltDepth_pqxdhKdf_ck (ikm : Bytes) : saltDepth (pqxdhKdf ikm).ck = 2 := by simp [pqxdhKdf]

/-- Symbolic random term at timestamp `ts` with size `sz`. -/
abbrev mkRand (ts sz : Nat) : Bytes := BytesView.pack (SubF := Random.Random) { timestamp := ts, size := sz }

@[simp] theorem saltDepth_mkRand (ts sz : Nat) : saltDepth (mkRand ts sz) = 0 := by
  unfold saltDepth; split
  · rename_i v hv
    rw [DY.BytesView.view?_pack_eq_none KdfExtract.KdfExtract.SubF] at hv; cases hv
  · rfl

theorem mkRand_inj {t₁ s₁ t₂ s₂ : Nat} (h : mkRand t₁ s₁ = mkRand t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  have hv := congrArg (fun b : Bytes => b.view? Random.Random) h
  simp only [mkRand, BytesView.view_pack, Option.some.injEq, Random.Random.mk.injEq] at hv
  exact hv

theorem kdfCk_fst_ne_snd (ck₁ ck₂ : Bytes) : (kdfCk ck₁).1 ≠ (kdfCk ck₂).2 := by
  intro h; have hm := litByte_inj (hmac_inj h).2; revert hm; decide

/-- A chain root `ck₀` is not the `.1` step of any `kdfCk`. -/
@[expose] def IsChainRoot (ck₀ : Bytes) : Prop := ∀ x, ck₀ ≠ (kdfCk x).1

theorem isChainRoot_mkRand (ts sz : Nat) : IsChainRoot (mkRand ts sz) := fun _ h => by
  dsimp [mkRand, kdfCk, hmac, kdfExtract] at h
  exact DY.BytesView.pack_ne_pack_of_proj_none h

theorem isChainRoot_hkdfBlock2 (prk info : Bytes) : IsChainRoot (hkdfBlock2 prk info) := by
  intro x h; obtain ⟨_, hikm⟩ := hmac_inj h
  dsimp [litByte, literalToBytes, concat] at hikm
  exact DY.BytesView.pack_ne_pack_of_proj_none hikm

theorem isChainRoot_createChain_snd (rk pk sk : Bytes) :
    IsChainRoot (createChain rk pk sk).2 := isChainRoot_hkdfBlock2 _ _

theorem isChainRoot_pqxdhKdf_ck (ikm : Bytes) : IsChainRoot (pqxdhKdf ikm).ck :=
  isChainRoot_hkdfBlock2 (hmac zeroSalt ikm) pqxdhLabel

theorem chainKeyAt_root_inj {ck₁ ck₂ : Bytes} (h₁ : IsChainRoot ck₁) (h₂ : IsChainRoot ck₂) :
    ∀ {n₁ n₂ : Nat}, chainKeyAt ck₁ n₁ = chainKeyAt ck₂ n₂ → ck₁ = ck₂ ∧ n₁ = n₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, n₂ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact False.elim (h₁ _ h)
  | n₁ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact False.elim (h₂ _ h.symm)
  | n₁ + 1, n₂ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨rfl, rfl⟩ := chainKeyAt_root_inj h₁ h₂ (kdfCk_fst_inj h); exact ⟨rfl, rfl⟩

/-! ## Reusable 12-Subtheory Closure Infrastructure -/

/-- Closure obligations sufficient to prove `SubAttackerKnowledge.Implies attackerKnowledge P`
across all 12 sub-theories of `DY.Libsignal.Composed`. -/
structure ComposedClosureOps (P : Bytes → Prop) : Prop where
  literal : ∀ bs, P (literalToBytes bs)
  concat : ∀ {lhs rhs}, P lhs → P rhs → P (Concat.concat lhs rhs)
  inv_concat : ∀ {lhs rhs}, P (Concat.concat lhs rhs) → P lhs ∧ P rhs
  dhPk : ∀ {sk}, P sk → P (DiffieHellman.dhPk sk)
  dh : ∀ {pk sk}, P sk → P (DiffieHellman.dh pk sk)
  kdf : ∀ {salt ikm}, P salt → P ikm → P (kdfExtract salt ikm)
  symEnc : ∀ {k iv msg}, P msg → P (SymEnc.symEnc k iv msg)
  inv_symEnc : ∀ {k iv msg}, P (SymEnc.symEnc k iv msg) → P msg
  trunc8 : ∀ m, P (Trunc.trunc8 m)
  x25519TorsionVariant : ∀ {key} (v : Fin 4) (t : Fin 8), P key → P (X25519.x25519TorsionVariant key v t)
  inv_variant : ∀ {x : X25519.Variant.SubF Bytes}, P x.pack → P x.key
  kemPk : ∀ {sk}, P sk → P (PQKem.kemPk sk)
  kemEncap : ∀ pk e, P (PQKem.kemEncap pk e).1
  kemSs : ∀ pk e, P pk → P e → P (PQKem.kemEncap pk e).2
  kemSsKey : ∀ sk e, P sk → P (PQKem.kemEncap (PQKem.kemPk sk) e).2
  kemRejKey : ∀ {sk ct}, P sk → P ct → P (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  vk : ∀ sk, P (Signature.vk sk)
  sign : ∀ sk nonce msg, P (Signature.sign sk nonce msg)
  spqrInit : ∀ {authKey params}, P authKey → P params → P (Spqr.spqrInit authKey params)
  spqrChainKey : ∀ authKey params idx, P (Spqr.spqrChainKey authKey params idx)
  spqrSendState : ∀ {st coins}, P st → P coins → P (({ st := st, coins := coins } : Spqr.SendState.SubF Bytes).pack)
  spqrSendKey_of : ∀ st coins, P (Spqr.spqrSend st coins).2.1
  spqrSendMsg : ∀ st coins, P (({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes).pack)
  spqrRecvState_of : ∀ {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes},
    Spqr.spqrRecv st msg idx = some r → P st → P msg → P r.1
  spqrRecvKey_of : ∀ {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}, Spqr.spqrRecv st msg idx = some r → P r.2
  inv_spqrInit : ∀ {x : Spqr.InitState.SubF Bytes}, P x.pack → P x.authKey ∧ P x.params
  inv_spqrSendState : ∀ {x : Spqr.SendState.SubF Bytes}, P x.pack → P x.st ∧ P x.coins
  inv_spqrRecvState : ∀ {x : Spqr.RecvState.SubF Bytes}, P x.pack → P x.st ∧ P x.msg
  trWireMsg : ∀ {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation},
    P rk → P ct → P pq → P (TrWire.trWireMsg v rk c pc ct pq ev)
  inv_trWireMsg : ∀ {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation},
    P (TrWire.trWireMsg v rk c pc ct pq ev) → P rk ∧ P ct ∧ P pq

theorem composed_normalizeX25519Key {P : Bytes → Prop} (hinv : ∀ {x : X25519.Variant.SubF Bytes}, P x.pack → P x.key)
    {pk : Bytes} (h : P pk) : P (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key
  have hp := Bytes.pack_view? X25519.Variant.SubF pk
  cases hv : pk.view? X25519.Variant.SubF with
  | none => exact h
  | some x => rw [hv] at hp; rw [← hp] at h; exact hinv h

theorem composed_x25519TorsionVariant {P : Bytes → Prop}
    (hinv : ∀ {x : X25519.Variant.SubF Bytes}, P x.pack → P x.key) (hvar : ∀ {key} (v : Fin 4) {t : Fin 8}, P key →
      P (({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes).pack))
    {key : Bytes} (v : Fin 4) (t : Fin 8) (h : P key) :
    P (X25519.x25519TorsionVariant key v t) := by
  dsimp [X25519.x25519TorsionVariant]; split
  · exact composed_normalizeX25519Key hinv h
  · exact hvar v (composed_normalizeX25519Key hinv h)

theorem composed_spqrSendKey_of {P : Bytes → Prop}
    (hsk : ∀ st coins, P (({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes).pack))
    (hck : ∀ a p i, P (Spqr.spqrChainKey a p i)) (st coins : Bytes) : P (Spqr.spqrSend st coins).2.1 := by
  unfold Spqr.spqrSend; dsimp only
  cases st.view? Spqr.InitState.SubF with
  | none => exact hsk st coins
  | some x => exact hck x.authKey x.params (Spqr.encodeSpqrIndexTerm 1)

theorem composed_spqrRecvKey_of {P : Bytes → Prop} (hlit : ∀ bs, P (literalToBytes bs))
    (hrk : ∀ st msg, P (({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes).pack))
    (hck : ∀ a p i, P (Spqr.spqrChainKey a p i))
    {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : P r.2 := by
  unfold Spqr.spqrRecv at hrecv
  split at hrecv
  · cases hrecv
  · cases hv : st.view? Spqr.InitState.SubF with
    | none => rw [hv] at hrecv; injection hrecv with hrecv'; subst hrecv'; exact hrk st msg
    | some x =>
      rw [hv] at hrecv; rcases x with ⟨authKey, params⟩; dsimp only at hrecv
      cases hd : Spqr.spqrParamsDir? params with
      | none => rw [hd] at hrecv; cases hrecv
      | some dir =>
        rw [hd] at hrecv; injection hrecv with hrecv'; subst hrecv'; dsimp only
        split
        · exact hlit _
        · exact hck authKey _ (Spqr.encodeSpqrIndexTerm idx)

theorem composed_parseTrSignalMsg_fields {P : Bytes → Prop}
    (hcat : ∀ {lhs rhs}, P (Concat.concat lhs rhs) → P lhs ∧ P rhs)
    (htw : ∀ {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation},
      P (TrWire.trWireMsg v rk c pc ct pq ev) → P rk ∧ P ct ∧ P pq)
    {t : Bytes} {msg : TRSignalMsg} (ht : P t) (hp : parseTrSignalMsg t = some msg) :
    P msg.wire ∧ P msg.mac ∧ P msg.ratchetKey ∧ P msg.ciphertext ∧ P msg.pqRatchet := by
  unfold parseTrSignalMsg at hp
  rcases hsplit : Concat.split t (t.length - Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hp; cases hp
  · rw [hsplit] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; injection hp with hp'; subst hp'
      have hcat_eq := Concat.concat_split t (t.length - Trunc.trunc8Length) wire mac hsplit
      obtain ⟨hwire, hmac⟩ := hcat (hcat_eq ▸ ht)
      obtain ⟨hrk, hct, hpq⟩ := htw (TrWire.trWireMsg_of_fields? hwf ▸ hwire)
      exact ⟨hwire, hmac, hrk, hct, hpq⟩

theorem composed_attackerKnowledge_implies {P : Bytes → Prop} (ops : ComposedClosureOps P) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge P :=
  Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_of_ops {
    lit := fun bs _ => ops.literal bs
    concat := fun _ _ _ _ _ hl hr => ops.concat hl hr
    splitLeft := fun _ _ _ _ h => (ops.inv_concat h).1
    splitRight := fun _ _ _ _ h => (ops.inv_concat h).2
    dhPk := fun _ _ _ h => ops.dhPk h
    dh := fun _ _ _ _ _ _ h => ops.dh h
    kdf := fun _ _ _ _ _ hs hi => ops.kdf hs hi
    symEnc := fun _ _ _ _ _ _ _ _ _ hm => ops.symEnc hm
    symDec := fun k iv ct m hdec _ _ _ _ _ _ hct => by
      dsimp [SymEnc.symDec, SymEnc.CanSymEnc.symDec] at hdec
      have hp := Bytes.pack_view? SymEnc.Enc.SubF ct
      cases hv : ct.view? SymEnc.Enc.SubF with
      | none => rw [hv] at hdec; cases hdec
      | some x =>
        rw [hv] at hdec hp; rcases x with ⟨k', iv', msg'⟩; dsimp only at hdec hp
        split at hdec
        · injection hdec with hdec'; subst hdec'; rw [← hp] at hct; exact ops.inv_symEnc hct
        · cases hdec
    trunc := fun m _ _ _ => ops.trunc8 m
    x25519Var := fun _ v t _ _ hk => ops.x25519TorsionVariant v t hk
    x25519Unvar := fun _ _ _ hp => ops.inv_variant hp
    kemPk := fun _ _ _ hs => ops.kemPk hs
    kemEncapFst := fun pk e _ _ _ _ _ => ops.kemEncap pk e
    kemEncapSnd := fun pk e _ _ _ hp he => ops.kemSs pk e hp he
    kemDecap := fun sk ct ss hdec _ _ _ hsk _ => by
      obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp hdec; exact ops.kemSsKey sk e hsk
    kemRej := fun _ _ _ _ _ hsk hct => ops.kemRejKey hsk hct
    vk := fun sk _ _ _ => ops.vk sk
    sign := fun sk n m _ _ _ _ _ _ _ => ops.sign sk n m
    spqrInit := fun _ _ _ _ _ ha hp => ops.spqrInit ha hp
    spqrChainKey := fun a p idx _ _ _ _ _ _ _ => ops.spqrChainKey a p idx
    spqrSendState := fun _ _ _ _ _ hs hc => ops.spqrSendState hs hc
    spqrSendKey := fun st c _ _ _ _ _ => ops.spqrSendKey_of st c
    spqrSendMsg := fun st c _ _ _ _ _ => ops.spqrSendMsg st c
    spqrRecvState := fun _ _ _ _ hr _ _ _ hs hm => ops.spqrRecvState_of hr hs hm
    spqrRecvKey := fun _ _ _ _ hr _ _ _ _ _ => ops.spqrRecvKey_of hr
    spqrInitProj := fun _ _ hp => ops.inv_spqrInit hp
    spqrSendProj := fun _ _ hp => ops.inv_spqrSendState hp
    spqrRecvProj := fun _ _ hp => ops.inv_spqrRecvState hp
    trWire := fun ⟨_, _, _, _, _, _, _⟩ _ _ _ _ hr hc hp => ops.trWireMsg hr hc hp
    trWireProj := fun ⟨_, _, _, _, _, _, _⟩ _ hw => ops.inv_trWireMsg hw
  }

theorem composed_of_attackerKnows {P : Bytes → Prop} {tr : ExecTrace}
    (ops : ComposedClosureOps P) (hbase : ∀ b, tr.BaseAttackerKnows b → P b)
    {b : Bytes} (hk : b.AttackerKnows tr) : P b := by
  refine Bytes.AttackerKnows.is_least_fixpoint P b tr (composed_attackerKnowledge_implies ops) (fun x hx => ?_) hk
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hx
  exact hbase x hx

/-! ## `IsAtomicExposure` and `CompTrClosed` -/

/-- `IsAtomicExposure E` means every term in `E` is atomic (`Random` or `KdfExtract`) and never
packs as `Concat`, `SymEnc.Enc`, `X25519.Variant`, `TrWireMsg`, or `Spqr` states. -/
@[expose] def IsAtomicExposure (E : Bytes → Prop) : Prop :=
  ∀ b, E b → b.view? Concat.Concat.SubF = none ∧ b.view? SymEnc.Enc.SubF = none ∧ b.view? X25519.Variant.SubF = none ∧
    b.view? TrWire.TrWireMsg.SubF = none ∧
    b.view? Spqr.InitState.SubF = none ∧
    b.view? Spqr.SendState.SubF = none ∧
    b.view? Spqr.RecvState.SubF = none

theorem isAtomic_mkRand (ts sz : Nat) : (mkRand ts sz).view? Concat.Concat.SubF = none ∧
    (mkRand ts sz).view? SymEnc.Enc.SubF = none ∧
    (mkRand ts sz).view? X25519.Variant.SubF = none ∧
    (mkRand ts sz).view? TrWire.TrWireMsg.SubF = none ∧
    (mkRand ts sz).view? Spqr.InitState.SubF = none ∧
    (mkRand ts sz).view? Spqr.SendState.SubF = none ∧
    (mkRand ts sz).view? Spqr.RecvState.SubF = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DY.BytesView.view?_pack_eq_none _ _

theorem isAtomic_kdfExtract (salt ikm : Bytes) : (kdfExtract salt ikm).view? Concat.Concat.SubF = none ∧
    (kdfExtract salt ikm).view? SymEnc.Enc.SubF = none ∧
    (kdfExtract salt ikm).view? X25519.Variant.SubF = none ∧
    (kdfExtract salt ikm).view? TrWire.TrWireMsg.SubF = none ∧
    (kdfExtract salt ikm).view? Spqr.InitState.SubF = none ∧
    (kdfExtract salt ikm).view? Spqr.SendState.SubF = none ∧
    (kdfExtract salt ikm).view? Spqr.RecvState.SubF = none := by
  dsimp [kdfExtract]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DY.BytesView.view?_pack_eq_none _ _

/-- Inductive over-approximation `CompTrClosed E` of attacker knowledge over the 12 sub-theories
of `DY.Libsignal.Composed` parameterized by an atomic exposure predicate `E`. -/
inductive CompTrClosed (E : Bytes → Prop) : Bytes → Prop where
  | exposed {b : Bytes} (h : E b) : CompTrClosed E b
  | literal (bs : ByteArray) : CompTrClosed E (literalToBytes bs)
  | dhPk (sk : Bytes) : CompTrClosed E (DiffieHellman.dhPk sk)
  | dhSk (sk pk : Bytes) (h : CompTrClosed E sk) :
      CompTrClosed E (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)
  | dhPeer (sk s : Bytes) (h : CompTrClosed E s) :
      CompTrClosed E (({ sk := sk, pk := DiffieHellman.dhPk s } : DiffieHellman.Dh.SubF Bytes).pack)
  | kemPk (sk : Bytes) : CompTrClosed E (PQKem.kemPk sk)
  | kemEncap (pk e : Bytes) : CompTrClosed E (PQKem.kemEncap pk e).1
  | kemSs (pk e : Bytes) (hpk : CompTrClosed E pk) (he : CompTrClosed E e) : CompTrClosed E (PQKem.kemEncap pk e).2
  | kemSsKey (sk e : Bytes) (hsk : CompTrClosed E sk) : CompTrClosed E (PQKem.kemEncap (PQKem.kemPk sk) e).2
  | kemRejKey {sk ct : Bytes} (hsk : CompTrClosed E sk) (hct : CompTrClosed E ct) :
      CompTrClosed E (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  | vk (sk : Bytes) : CompTrClosed E (Signature.vk sk)
  | sign (sk nonce msg : Bytes) : CompTrClosed E (Signature.sign sk nonce msg)
  | trunc8 (m : Bytes) : CompTrClosed E (Trunc.trunc8 m)
  | kdf {salt ikm : Bytes} (hsalt : CompTrClosed E salt) (hikm : CompTrClosed E ikm) :
      CompTrClosed E (kdfExtract salt ikm)
  | concat {lhs rhs : Bytes} (hlhs : CompTrClosed E lhs) (hrhs : CompTrClosed E rhs) :
      CompTrClosed E (Concat.concat lhs rhs)
  | symEnc {k iv msg : Bytes} (hmsg : CompTrClosed E msg) : CompTrClosed E (SymEnc.symEnc k iv msg)
  | variant {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : CompTrClosed E key) :
      CompTrClosed E (({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes).pack)
  | trWireMsg {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
      {ev : TrWire.EncodingVariation}
      (hrk : CompTrClosed E rk) (hct : CompTrClosed E ct) (hpq : CompTrClosed E pq) :
      CompTrClosed E (TrWire.trWireMsg v rk c pc ct pq ev)
  | spqrInit {authKey params : Bytes} (hauth : CompTrClosed E authKey) (hparams : CompTrClosed E params) :
      CompTrClosed E (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : CompTrClosed E (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : CompTrClosed E st) (hcoins : CompTrClosed E coins) :
      CompTrClosed E (({ st := st, coins := coins } : Spqr.SendState.SubF Bytes).pack)
  | spqrSendKey (st coins : Bytes) : CompTrClosed E (({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes).pack)
  | spqrSendMsg (st coins : Bytes) : CompTrClosed E (({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes).pack)
  | spqrRecvState {st msg : Bytes} (hst : CompTrClosed E st) (hmsg : CompTrClosed E msg) :
      CompTrClosed E (({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes).pack)
  | spqrRecvKey (st msg : Bytes) : CompTrClosed E (({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes).pack)

theorem CompTrClosed.mono {E E' : Bytes → Prop} (hEE' : ∀ b, E b → E' b)
    {b : Bytes} (h : CompTrClosed E b) : CompTrClosed E' b := by
  induction h with
  | exposed h => exact .exposed (hEE' _ h)
  | literal _ => exact .literal _
  | dhPk _ => exact .dhPk _
  | dhSk _ _ _ ih => exact .dhSk _ _ ih
  | dhPeer _ _ _ ih => exact .dhPeer _ _ ih
  | kemPk _ => exact .kemPk _
  | kemEncap _ _ => exact .kemEncap _ _
  | kemSs _ _ _ _ i1 i2 => exact .kemSs _ _ i1 i2
  | kemSsKey _ _ _ ih => exact .kemSsKey _ _ ih
  | kemRejKey _ _ i1 i2 => exact .kemRejKey i1 i2
  | vk _ => exact .vk _
  | sign _ _ _ => exact .sign _ _ _
  | trunc8 _ => exact .trunc8 _
  | kdf _ _ i1 i2 => exact .kdf i1 i2
  | concat _ _ i1 i2 => exact .concat i1 i2
  | symEnc _ ih => exact .symEnc ih
  | variant v _ ih => exact .variant v ih
  | trWireMsg _ _ _ i1 i2 i3 => exact .trWireMsg i1 i2 i3
  | spqrInit _ _ i1 i2 => exact .spqrInit i1 i2
  | spqrChainKey _ _ _ => exact .spqrChainKey _ _ _
  | spqrSendState _ _ i1 i2 => exact .spqrSendState i1 i2
  | spqrSendKey _ _ => exact .spqrSendKey _ _
  | spqrSendMsg _ _ => exact .spqrSendMsg _ _
  | spqrRecvState _ _ i1 i2 => exact .spqrRecvState i1 i2
  | spqrRecvKey _ _ => exact .spqrRecvKey _ _

theorem CompTrClosed.dh {E : Bytes → Prop} {pk sk : Bytes} (hsk : CompTrClosed E sk) :
    CompTrClosed E (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 _; split
    · exact .dhSk sk (DiffieHellman.dhPk sk2) hsk
    · exact .dhPeer sk2 sk hsk
  · exact .dhSk sk pk hsk

section CompTrInversions

local macro "close_ne_pack" hq:ident : tactic =>
  `(tactic| (
    try dsimp [literalToBytes, DiffieHellman.dhPk, PQKem.kemPk, PQKem.kemEncap,
      Signature.vk, Signature.sign, Trunc.trunc8, kdfExtract, Concat.concat,
      SymEnc.symEnc, TrWire.trWireMsg, Spqr.spqrInit, Spqr.spqrChainKey] at $hq:ident
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none $hq)))

local macro "close_atomic_exp" hE:ident hexp:ident hq:ident : tactic =>
  `(tactic| (
    have hnone := $hE _ $hexp
    rw [← $hq] at hnone
    try dsimp [Concat.concat, SymEnc.symEnc, SymEnc.CanSymEnc.symEnc,
      TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg, Spqr.spqrInit] at hnone
    simp only [BytesView.view_pack, reduceCtorEq, false_and, and_false] at hnone))

theorem CompTrClosed.inv_kdfExtract {E : Bytes → Prop} {salt ikm : Bytes} (h : CompTrClosed E (kdfExtract salt ikm)) :
    E (kdfExtract salt ikm) ∨ (CompTrClosed E salt ∧ CompTrClosed E ikm) := by
  generalize hq : kdfExtract salt ikm = q at h
  cases h with
  | exposed hexp => exact .inl hexp
  | kdf hsalt hikm => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact .inr ⟨hsalt, hikm⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_kdfExtract_salt {E : Bytes → Prop} {salt ikm : Bytes}
    (h : CompTrClosed E (kdfExtract salt ikm)) :
    E (kdfExtract salt ikm) ∨ CompTrClosed E salt :=
  (CompTrClosed.inv_kdfExtract h).imp id And.left

theorem CompTrClosed.inv_kdfExtract_ikm {E : Bytes → Prop} {salt ikm : Bytes}
    (h : CompTrClosed E (kdfExtract salt ikm)) :
    E (kdfExtract salt ikm) ∨ CompTrClosed E ikm :=
  (CompTrClosed.inv_kdfExtract h).imp id And.right

theorem CompTrClosed.inv_rnd {E : Bytes → Prop} {t n : Nat}
    (h : CompTrClosed E (BytesView.pack (SubF := Random.Random) { timestamp := t, size := n })) :
    E (BytesView.pack (SubF := Random.Random) { timestamp := t, size := n }) := by
  generalize hq : BytesView.pack (SubF := Random.Random) { timestamp := t, size := n } = q at h
  cases h with
  | exposed hexp => exact hexp
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_concat {E : Bytes → Prop} (hE : IsAtomicExposure E) {lhs rhs : Bytes}
    (h : CompTrClosed E (Concat.concat lhs rhs)) :
    CompTrClosed E lhs ∧ CompTrClosed E rhs := by
  generalize hq : Concat.concat lhs rhs = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | concat hlhs hrhs => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hlhs, hrhs⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_symEnc {E : Bytes → Prop} (hE : IsAtomicExposure E) {k iv msg : Bytes}
    (h : CompTrClosed E (SymEnc.symEnc k iv msg)) : CompTrClosed E msg := by
  generalize hq : SymEnc.symEnc k iv msg = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | symEnc hmsg => dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq; cases BytesView.pack_inj.mp hq; exact hmsg
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_variant {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : X25519.Variant.SubF Bytes} (h : CompTrClosed E x.pack) : CompTrClosed E x.key := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | variant v hkey => have hv := BytesView.pack_inj.mp hq; cases x; cases hv; exact hkey
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_trWireMsg {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
    (h : CompTrClosed E (TrWire.trWireMsg v rk c pc ct pq ev)) :
    CompTrClosed E rk ∧ CompTrClosed E ct ∧ CompTrClosed E pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | trWireMsg hrk hct hpq => dsimp [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq; cases BytesView.pack_inj.mp hq; exact ⟨hrk, hct, hpq⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_spqrInit {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.InitState.SubF Bytes} (h : CompTrClosed E x.pack) :
    CompTrClosed E x.authKey ∧ CompTrClosed E x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | spqrInit hauth hparams => dsimp [Spqr.spqrInit] at hq; have hv := BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hauth, hparams⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_spqrSendState {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.SendState.SubF Bytes} (h : CompTrClosed E x.pack) :
    CompTrClosed E x.st ∧ CompTrClosed E x.coins := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | spqrSendState hst hcoins => have hv := BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hcoins⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_spqrRecvState {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {x : Spqr.RecvState.SubF Bytes} (h : CompTrClosed E x.pack) :
    CompTrClosed E x.st ∧ CompTrClosed E x.msg := by
  generalize hq : x.pack = q at h
  cases h with
  | exposed hexp => close_atomic_exp hE hexp hq
  | spqrRecvState hst hmsg => have hv := BytesView.pack_inj.mp hq; cases x; cases hv; exact ⟨hst, hmsg⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_dh_pack_of_nonDh {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack))
    {sk pk : Bytes} (h : CompTrClosed EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack)) :
    CompTrClosed EW sk ∨ (∃ s, pk = DiffieHellman.dhPk s ∧ CompTrClosed EW s) := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack) = q at h
  cases h with
  | exposed hexp => exact False.elim (hEW sk pk (hq ▸ hexp))
  | dhSk _ _ hsk =>
    have hv := congrArg (fun b : Bytes => b.view? DiffieHellman.Dh.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hv
    exact hv.2 ▸ .inl hsk
  | dhPeer _ s hs =>
    have hv := congrArg (fun b : Bytes => b.view? DiffieHellman.Dh.SubF) hq
    simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hv
    exact .inr ⟨s, hv.1, hs⟩
  | _ => close_ne_pack hq

theorem CompTrClosed.inv_dh_dhPk_of_nonDh {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack))
    {a b : Bytes} (h : CompTrClosed EW (DiffieHellman.dh (DiffieHellman.dhPk a) b)) :
    CompTrClosed EW a ∨ CompTrClosed EW b := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh] at h
  split at h
  · rename_i sk2 hview
    simp only [DiffieHellman.dhPk, DiffieHellman.CanDH.dhPk, BytesView.view_pack,
      Option.some.injEq, DiffieHellman.DhPk.SubF.mk.injEq] at hview
    subst hview; split at h
    · exact (CompTrClosed.inv_dh_pack_of_nonDh hEW h).elim .inr fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inl hcs
    · exact (CompTrClosed.inv_dh_pack_of_nonDh hEW h).elim .inl fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inr hcs
  · exact (CompTrClosed.inv_dh_pack_of_nonDh hEW h).elim .inr fun ⟨_, hs, hcs⟩ => dhPk_inj hs ▸ .inl hcs

theorem CompTrClosed.inv_agree_dhPk_of_nonDh {EW : Bytes → Prop}
    (hEW : ∀ sk pk, ¬ EW (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack))
    {a b : Bytes} (h : CompTrClosed EW (agree (DiffieHellman.dhPk a) b)) :
    CompTrClosed EW a ∨ CompTrClosed EW b := by
  have hnorm : X25519.normalizeX25519Key (DiffieHellman.dhPk a) = DiffieHellman.dhPk a := by
    unfold X25519.normalizeX25519Key; dsimp only [DiffieHellman.dhPk]
    rw [DY.BytesView.view?_pack_eq_none Variant.SubF]
  unfold DY.Libsignal.PQXDH.agree at h; rw [hnorm] at h
  exact CompTrClosed.inv_dh_dhPk_of_nonDh hEW h

theorem CompTrClosed.inv_ss_of_nonSs {EW : Bytes → Prop} (hEW : ∀ pk e, ¬ EW (PQKem.kemEncap pk e).2)
    {pk e : Bytes} (h : CompTrClosed EW (PQKem.kemEncap pk e).2) :
    (CompTrClosed EW pk ∧ CompTrClosed EW e) ∨
    (∃ sk, pk = PQKem.kemPk sk ∧ CompTrClosed EW sk) := by
  generalize hq : (PQKem.kemEncap pk e).2 = q at h
  cases h with
  | exposed hexp => exact False.elim (hEW pk e (hq ▸ hexp))
  | kemSs _ _ hpk he => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inl ⟨hpk, he⟩
  | kemSsKey _ _ hsk => obtain ⟨rfl, rfl⟩ := kemEncap_snd_inj hq; exact .inr ⟨_, rfl, hsk⟩
  | _ => close_ne_pack hq

end CompTrInversions

theorem CompTrClosed.normalizeX25519Key {E : Bytes → Prop} (hE : IsAtomicExposure E) {pk : Bytes}
    (h : CompTrClosed E pk) : CompTrClosed E (X25519.normalizeX25519Key pk) :=
  composed_normalizeX25519Key (CompTrClosed.inv_variant hE) h

theorem CompTrClosed.x25519TorsionVariant {E : Bytes → Prop} (hE : IsAtomicExposure E)
    {key : Bytes} (v : Fin 4) (t : Fin 8) (hkey : CompTrClosed E key) :
    CompTrClosed E (X25519.x25519TorsionVariant key v t) :=
  composed_x25519TorsionVariant (CompTrClosed.inv_variant hE) (fun {_} v {_} h => .variant v h) v t hkey

theorem CompTrClosed.spqrSendKey_of {E : Bytes → Prop} (st coins : Bytes) :
    CompTrClosed E (Spqr.spqrSend st coins).2.1 :=
  composed_spqrSendKey_of .spqrSendKey .spqrChainKey st coins

theorem CompTrClosed.spqrRecvState_of {E : Bytes → Prop} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : CompTrClosed E st) (hm : CompTrClosed E msg) : CompTrClosed E r.1 :=
  Spqr.spqrRecv_state st msg idx r hrecv ▸ .spqrRecvState hst hm

theorem CompTrClosed.spqrRecvKey_of {E : Bytes → Prop} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : CompTrClosed E r.2 :=
  composed_spqrRecvKey_of .literal .spqrRecvKey .spqrChainKey hrecv

theorem CompTrClosed.attackerKnowledge_implies {E : Bytes → Prop} (hE : IsAtomicExposure E) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (CompTrClosed E) :=
  composed_attackerKnowledge_implies
    ⟨.literal, .concat, CompTrClosed.inv_concat hE, fun _ => .dhPk _, CompTrClosed.dh, .kdf,
     .symEnc, CompTrClosed.inv_symEnc hE, .trunc8, CompTrClosed.x25519TorsionVariant hE,
     CompTrClosed.inv_variant hE, fun _ => .kemPk _, .kemEncap, .kemSs, .kemSsKey, .kemRejKey,
     .vk, .sign, .spqrInit, .spqrChainKey, .spqrSendState, CompTrClosed.spqrSendKey_of,
     .spqrSendMsg, CompTrClosed.spqrRecvState_of, CompTrClosed.spqrRecvKey_of,
     CompTrClosed.inv_spqrInit hE, CompTrClosed.inv_spqrSendState hE,
     CompTrClosed.inv_spqrRecvState hE, .trWireMsg, CompTrClosed.inv_trWireMsg hE⟩

/-! ## Schedule and hybrid cipher-key inversion -/

theorem CompTrClosed.inv_chainKeyAt {E : Bytes → Prop} {ck₀ : Bytes} :
    ∀ {n : Nat}, CompTrClosed E (chainKeyAt ck₀ n) → (∃ j ≤ n, E (chainKeyAt ck₀ j)) ∨ CompTrClosed E ck₀
  | 0, h => .inr h
  | n + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at h
    rcases CompTrClosed.inv_kdfExtract_salt h with hexp | hprev
    · exact .inl ⟨n + 1, Nat.le_refl _, by rw [chainKeyAt_succ_eq_kdfCk_fst]; exact hexp⟩
    · exact (CompTrClosed.inv_chainKeyAt hprev).imp (fun ⟨j, hj, hexp⟩ => ⟨j, Nat.le_succ_of_le hj, hexp⟩) id

theorem CompTrClosed.inv_kdfCk_snd_chainKeyAt {E : Bytes → Prop} {ck₀ : Bytes} {n : Nat}
    (h : CompTrClosed E (kdfCk (chainKeyAt ck₀ n)).2) :
    E (kdfCk (chainKeyAt ck₀ n)).2 ∨ (∃ j ≤ n, E (chainKeyAt ck₀ j)) ∨ CompTrClosed E ck₀ :=
  (CompTrClosed.inv_kdfExtract_salt h).imp id CompTrClosed.inv_chainKeyAt

theorem CompTrClosed.inv_createChain_fst {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s)))
    {rk pk sk : Bytes} (h : CompTrClosed E (createChain rk pk sk).1) :
    E (createChain rk pk sk).1 ∨ CompTrClosed E rk :=
  (CompTrClosed.inv_kdfExtract_salt h).elim .inl fun h1 =>
    (CompTrClosed.inv_kdfExtract_salt h1).elim (fun e => False.elim (hprk _ _ _ e)) .inr

theorem CompTrClosed.inv_createChain_snd {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s)))
    {rk pk sk : Bytes} (h : CompTrClosed E (createChain rk pk sk).2) :
    E (createChain rk pk sk).2 ∨ CompTrClosed E rk :=
  (CompTrClosed.inv_kdfExtract_salt h).elim .inl fun h1 =>
    (CompTrClosed.inv_kdfExtract_salt h1).elim (fun e => False.elim (hprk _ _ _ e)) .inr

theorem CompTrClosed.inv_trMsgKeys_cipherKey {E : Bytes → Prop}
    (hcipher : ∀ p c, ¬ E (trMsgKeys p (kdfCk c).2).cipherKey) (hprk_hyb : ∀ p c, ¬ E (hmac p (kdfCk c).2))
    {pqSalt ck : Bytes} (h : CompTrClosed E (trMsgKeys pqSalt (kdfCk ck).2).cipherKey) :
    CompTrClosed E (kdfCk ck).2 :=
  (CompTrClosed.inv_kdfExtract_salt h).elim (fun e => False.elim (hcipher _ _ e)) fun hprk =>
    (CompTrClosed.inv_kdfExtract_ikm hprk).elim (fun e => False.elim (hprk_hyb _ _ e)) id

theorem CompTrClosed.inv_trKeyKnown {E : Bytes → Prop} (hcipher : ∀ p c, ¬ E (trMsgKeys p (kdfCk c).2).cipherKey)
    (hprk_hyb : ∀ p c, ¬ E (hmac p (kdfCk c).2))
    {pqSalt ck : Bytes} (h : TRKeyKnown (CompTrClosed E) (kdfCk ck).2 pqSalt) :
    CompTrClosed E (kdfCk ck).2 :=
  h.elim id (CompTrClosed.inv_trMsgKeys_cipherKey hcipher hprk_hyb)

theorem dh_ne_kdfExtract (pk sk s m : Bytes) : DiffieHellman.dh pk sk ≠ kdfExtract s m := by
  intro h; dsimp [DiffieHellman.dh, DiffieHellman.CanDH.dh, kdfExtract] at h
  split at h
  · split at h <;> exact DY.BytesView.pack_ne_pack_of_proj_none h
  · exact DY.BytesView.pack_ne_pack_of_proj_none h

theorem concat_ne_kdfExtract (a b s m : Bytes) : Concat.concat a b ≠ kdfExtract s m := fun h => by
  dsimp [Concat.concat, kdfExtract] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem litByte_ne_kdfExtract (x : UInt8) (s m : Bytes) : litByte x ≠ kdfExtract s m := fun h => by
  dsimp [litByte, literalToBytes, kdfExtract] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem litByte_ne_concat (x : UInt8) (a b : Bytes) : litByte x ≠ Concat.concat a b := fun h => by
  dsimp [litByte, literalToBytes, Concat.concat] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem trMsgKeys_cipherKey_ne_mkRand (pqSalt seed : Bytes) (t sz : Nat) :
    (trMsgKeys pqSalt seed).cipherKey ≠ mkRand t sz := fun h => by
  dsimp [trMsgKeys, hkdfBlock1, hmac, kdfExtract, mkRand] at h
  exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem trMsgKeys_cipherKey_ne_kdfCk_fst (pqSalt seed ck : Bytes) :
    (trMsgKeys pqSalt seed).cipherKey ≠ (kdfCk ck).1 := fun h =>
  litByte_ne_concat _ _ _ (hmac_inj h).2.symm
theorem trMsgKeys_cipherKey_ne_kdfCk_snd (pqSalt seed ck : Bytes) :
    (trMsgKeys pqSalt seed).cipherKey ≠ (kdfCk ck).2 := fun h =>
  litByte_ne_concat _ _ _ (hmac_inj h).2.symm
theorem trMsgKeys_cipherKey_ne_createChain_fst (pqSalt ck r p sk : Bytes) :
    (trMsgKeys pqSalt (kdfCk ck).2).cipherKey ≠ (createChain r p sk).1 := fun h =>
  dh_ne_kdfExtract _ sk ck (litByte 1) (hmac_inj (hmac_inj h).1).2.symm
theorem trMsgKeys_cipherKey_ne_createChain_snd (pqSalt ck r p sk : Bytes) :
    (trMsgKeys pqSalt (kdfCk ck).2).cipherKey ≠ (createChain r p sk).2 := fun h =>
  dh_ne_kdfExtract _ sk ck (litByte 1) (hmac_inj (hmac_inj h).1).2.symm
theorem hmac_kdfCk_snd_ne_mkRand (pqSalt ck : Bytes) (t sz : Nat) :
    hmac pqSalt (kdfCk ck).2 ≠ mkRand t sz := fun h => by
  dsimp [hmac, kdfExtract, mkRand] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h
theorem hmac_kdfCk_snd_ne_kdfCk_fst (pqSalt ck ck' : Bytes) : hmac pqSalt (kdfCk ck).2 ≠ (kdfCk ck').1 := fun h =>
  litByte_ne_kdfExtract _ _ _ (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_kdfCk_snd (pqSalt ck ck' : Bytes) : hmac pqSalt (kdfCk ck).2 ≠ (kdfCk ck').2 := fun h =>
  litByte_ne_kdfExtract _ _ _ (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_createChain_fst (pqSalt ck r p sk : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (createChain r p sk).1 := fun h =>
  concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm
theorem hmac_kdfCk_snd_ne_createChain_snd (pqSalt ck r p sk : Bytes) :
    hmac pqSalt (kdfCk ck).2 ≠ (createChain r p sk).2 := fun h =>
  concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm

theorem CompTrClosed.not_false_rnd (t n : Nat) : ¬ CompTrClosed (fun _ => False) (mkRand t n) :=
  fun h => CompTrClosed.inv_rnd h

example : ¬ CompTrClosed (fun _ => False) (mkRand 0 32) := CompTrClosed.not_false_rnd 0 32

namespace Closed

end Closed

end Symbolic.Swarm.COMPOSED.CompRatchet
