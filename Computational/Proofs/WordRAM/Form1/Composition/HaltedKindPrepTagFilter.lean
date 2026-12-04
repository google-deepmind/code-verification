/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`stepCtx`, `activeT`, `prepE`, `topE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`RecvTailCtLe`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Receive-tail ciphertext preservation across `prep` (`HaltedKindPrepTagFilter`, `#67` H7)

Untrusted, proof-side only (`std3` axioms, zero heartbeat or recursion-depth raises). Discharges the
sub-lemma chain feeding H-B's `HaltedKindRecvTailCtPre`:

1. **Unlifted `prep` `inr` extraction (`prepLocalSmE2EE_eval_inr_filter`)**: when `prepLocalSmE2EE`
   evaluates to `.inr p`, the active session query `p.2.1` is the `smQenc`-mapped output of
   `bhFilterLocalSmQuery` on `smQdec x.2.2`.
2. **Inner-payload contraction (`bhDecodePreKeyMsgE_inner_le`)**: whenever
   `bhDecodePreKeyMsgE c = some m`, `m.inner.length ≤ c.length` via
   `e2eDecodePreKeyMsg_inner_take`.
3. **Wire-encoding monotonicity (`aEnc_bytes32_mono`)**: `aEnc ℓ Pt (.bytes 32) c` has length
   `9 * c.length + 1` (`PqLay.bytes_encode_length`), hence is monotone in `c.length`.
4. **Lifted `prepE` corollary (`tag_recvTailCtLe_of_prep_inr`)**: if `(ρ.get .zero).2` satisfies
   `RecvTailCtLe ℓ Pt Wc` on receive-tail queries and `prepE` returns `.inr act`, then `act.2.1`
   also satisfies `RecvTailCtLe ℓ Pt Wc` on receive-tail queries.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget SessionId Setup)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes PreKeyMessageFields bhDecodePreKeyMsgE)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (boolToParty e2eOps e2eSig smQT smQenc)
open _root_.ReductionDsl (Env Expr Ty atomicSig)
open Computational.Proofs.E2E.Dsl.ClampsLossless (e2eDecodePreKeyMsg_inner_take)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmCtxTy prepLocalSmE2EE
  prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (smRecvTailTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (bhFilterLocalSmQuery
  e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE eval_filterLocalSmQueryVal)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy smQdec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailCtLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO activeT nInstOf prepE
  stOps stepCtx topE topT)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

/-! ## §1. Expression inversion & pure byte-length helpers -/

section Helpers

private theorem ite_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {ρ : Env Γ} {v : t.denote} (h : (Expr.ite c a b).eval ρ = v) :
    a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

private theorem caseOpt_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem ite_some_eq {α : Type} {c : Bool} {v y : α}
    (h : (if c then some v else none) = some y) : y = v := by
  cases c <;> simp at h
  exact h.symm

private theorem ite_none_some_eq {α : Type} {c : Bool} {v y : α}
    (h : (if c then none else some v) = some y) : y = v := by
  cases c <;> simp at h
  exact h.symm

/-- Inner Whisper ciphertext extracted by `bhDecodePreKeyMsgE` is no longer than the outer wire
message (`m.inner.take c.length = m.inner`). -/
theorem bhDecodePreKeyMsgE_inner_le {c : Bytes} {m : PreKeyMessageFields}
    (h : bhDecodePreKeyMsgE c = some m) : m.inner.length ≤ c.length := by
  rw [← e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE] at h
  rw [← e2eDecodePreKeyMsg_inner_take h]
  exact List.length_take_le _ _

/-- `aEnc ℓ Pt (.bytes 32)` has bit-length `9 * |c| + 1`, hence is monotone in `|c|`. -/
theorem aEnc_bytes32_mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {Wc : ℕ} {c c' : Bytes}
    (hle : c'.length ≤ c.length)
    (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc) :
    (aEnc ℓ Pt (.bytes 32) c').length ≤ Wc := by
  rw [aEnc_bytes_length ℓ Pt 32 c] at hc
  rw [aEnc_bytes_length ℓ Pt 32 c']
  omega

private def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

end Helpers

/-! ## §2. Unlifted `prepLocalSmE2EE` filter extraction & `bhFilterLocalSmQuery` contraction -/

section FilterChain

private theorem prepLocalSmE2EE_eval_inr_filter {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {Pt : Type} {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    ∃ (bob : Bool) (sid : SessionId S) (hdr : SignalPqxdh.HandshakeHdr),
      (bhFilterLocalSmQuery (S := S) bob sid hdr
        (smQdec (St := GhostState Bytes) x.2.2)).map (smQenc (ℓ := ℓ)) = some p.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨mt, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨fq, hfq, h⟩
  · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h
  rw [eval_filterLocalSmQueryVal] at hfq
  exact ⟨_, _, _, hfq⟩

private theorem bhFilterLocalSmQuery_recvTail_ctLe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (bob : Bool) (sid : SessionId S) (hdr)
    (q0 qf : (smQT (ℓ := ℓ)).denote)
    (hfq : (bhFilterLocalSmQuery bob sid hdr
      (smQdec (St := GhostState Bytes) q0)).map (smQenc (ℓ := ℓ)) = some qf)
    (Wc : ℕ)
    (h0 : ∀ tail0, liftVal (Pt := Pt) q0 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0)
    (tail : (smRecvTailTy ℓ Pt).denote)
    (ht : liftVal (Pt := Pt) qf = .inr (.inr tail)) :
    RecvTailCtLe ℓ Pt Wc tail := by
  obtain ⟨sq', hfil, rfl⟩ := Option.map_eq_some_iff.1 hfq
  rcases q0 with ⟨b0, m, r⟩ | ⟨b0, m0, m1, r⟩ | ⟨b0, c⟩ | ⟨b0, c⟩ | b0
  · dsimp only [smQdec, bhFilterLocalSmQuery] at hfil
    injection hfil with hsq
    subst hsq
    cases ht
  · dsimp only [smQdec, bhFilterLocalSmQuery] at hfil
    injection hfil with hsq
    subst hsq
    cases ht
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inl (b0, c)) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 with
    | A =>
      rw [hp] at hfil
      dsimp only [bhFilterLocalSmQuery] at hfil
      obtain rfl := ite_none_some_eq hfil
      obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
      exact hc
    | B =>
      rw [hp] at hfil
      cases bob with
      | false =>
        dsimp only [bhFilterLocalSmQuery, Bool.not_false, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none => rw [hdec] at hfil; cases hfil
        | some m =>
          rw [hdec] at hfil
          dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
          exact aEnc_bytes32_mono (bhDecodePreKeyMsgE_inner_le hdec) hc
      | true =>
        dsimp only [bhFilterLocalSmQuery, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
          rw [hdec] at hfil
          injection hfil with hsq
          subst hsq
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
          exact hc
        | some m =>
          rw [hdec] at hfil
          dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
          exact aEnc_bytes32_mono (bhDecodePreKeyMsgE_inner_le hdec) hc
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inr (.inl (b0, c))) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 with
    | A =>
      rw [hp] at hfil
      dsimp only [bhFilterLocalSmQuery] at hfil
      obtain rfl := ite_none_some_eq hfil
      obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
      exact hc
    | B =>
      rw [hp] at hfil
      cases bob with
      | false =>
        dsimp only [bhFilterLocalSmQuery, Bool.not_false, ↓reduceIte] at hfil
        cases hfil
      | true =>
        dsimp only [bhFilterLocalSmQuery, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
          rw [hdec] at hfil
          injection hfil with hsq
          subst hsq
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
          exact hc
        | some m =>
          rw [hdec] at hfil
          dsimp only at hfil
          obtain rfl := ite_some_eq hfil
          obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
          exact aEnc_bytes32_mono (bhDecodePreKeyMsgE_inner_le hdec) hc
  · dsimp only [smQdec, bhFilterLocalSmQuery] at hfil
    injection hfil with hsq
    subst hsq
    obtain rfl := Sum.inr.inj (Sum.inr.inj ht)
    exact trivial

end FilterChain

/-! ## §3. Exported lifted `prepE` theorem -/

section Main

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

/-- **Receive-tail ciphertext preservation across `prepE`.** When `prepE` returns `.inr act` and
the input session query `(ρ.get .zero).2` satisfies `RecvTailCtLe ℓ Pt Wc` on receive-tail tags,
the filtered query `act.2.1` also satisfies `RecvTailCtLe ℓ Pt Wc` on receive-tail tags. -/
theorem tag_recvTailCtLe_of_prep_inr {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (ρ : Env (stepCtx S ℓ Pt Γ')) (act : (activeT S ℓ Pt).denote)
    (h : (prepE (MP := MP) Γ' b qSt).eval (.cons ((topE (MP := MP) Γ').eval ρ) ρ) = .inr act)
    (Wc : ℕ)
    (h0 : ∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0) :
    ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe ℓ Pt Wc tail := by
  let ρ1 : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') := .cons ((topE (MP := MP) Γ').eval ρ) ρ
  let argE : Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v0)) (.snd .v0)
  have harg : (argE.eval ρ1).2.2 = (ρ.get .zero).2 := rfl
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ1)
  change ((stOps ℓ MP).appLiftE
      (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total) argE).eval ρ1 = .inr act at h
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ1 (unliftVal (argE.eval ρ1)) hx.symm] at h
  have hq0 : (liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ1))).2.2 = (ρ.get .zero).2 :=
    (congrArg (fun z => z.2.2) hx).trans harg
  generalize unliftVal (Pt := Pt) (argE.eval ρ1) = x at h hq0
  obtain ⟨xs, xi, q0⟩ := x
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S b qSt) b.q_total b.q_total).eval
      (.cons (xs, (xi, q0)) .nil) with
  | inl p => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h
    have hp : liftVal (Pt := Pt) p = act := Sum.inr.inj h
    subst hp
    obtain ⟨pg, qf, pctx⟩ := p
    obtain ⟨bob, sid, hdr, hfq⟩ := prepLocalSmE2EE_eval_inr_filter _ _ _ (xs, (xi, q0))
      (pg, (qf, pctx)) hr
    intro tail ht
    exact bhFilterLocalSmQuery_recvTail_ctLe bob sid hdr q0 qf hfq Wc
      (fun tail0 ht0 => h0 tail0 (hq0.symm.trans ht0)) tail ht

end Main

/-! ## §4. Closed `0`-binder Regime A (`w = 64`) and Regime B (`w = 192`, `ℓ = 999999`) witnesses -/

section Witnesses

private def tagFilterWitnessMP (ℓ : ℕ) : ModelPrimArgs ℓ (BitVec 256) where
  P :=
    { x25519 := default, x25519Base := default, isCanonical := default, sigPkGen := default,
      sigSign := default, sigVerify := default, sha512 := default, scalarMul := default,
      scalarAdd := default, scalarFromBytesModOrder := default, scalarFromWide := default,
      montToEd := fun _ _ => none, isTorsionFree := fun _ => false, edNeg := id,
      doubleScalarMulBasepoint := fun _ p _ => p, compress := fun _ => [],
      kemKeyGen := default, kemEncaps := default, kemDecaps := default, hkdfDerive96 := default,
      rootCreateChain := default, chainKdfSeed := default, chainKdfNext := default,
      spqrInitSend := default, spqrInitRecv := default, deriveMsgKeys := default,
      aeadEnc := default, aeadDec := default, pow8 := default, isValidDhTriple := default,
      sha256Compress := default, sha512Compress := default, aesEncBlock := default,
      aesDecBlock := default }
  sp :=
    { C := { F := fun s _ => s, E := fun _ b => b, D := fun _ b => b,
             X := fun s _ => s, pubKey := id }
      K := { keyPair := fun _ => List.Vector.replicate 2400 0,
             encaps1 := fun _ _ => none,
             encaps2 := fun _ _ => List.Vector.replicate 128 0,
             decaps := fun _ _ _ => List.Vector.replicate 32 0,
             validPk := fun _ _ => false }
      Dh := ⟨0, fun _ _ => 0⟩
      encPt := fun _ => []
      encT := fun _ => ⟨List.Vector.replicate 32 0⟩
      decT := fun _ => none
      lam := 0 }

/-- Closed `0`-binder ground **Regime A (`w = 64`, `n = 2 ^ 20`, `ℓ = 1` and `ℓ = 999999`)**
witness instantiating `tag_recvTailCtLe_of_prep_inr`. -/
theorem prepTagFilter_closed_witness_regimeA :
    let S : Setup := ⟨4, 4, 4, 4, 4, 4⟩
    let b : QueryBudget := ⟨16, 16, 16, 16⟩
    RAMWordWindow 64 ∧
    (∃ MP1 : ModelPrimArgs 1 (BitVec 256),
      ∀ (ρ : Env (stepCtx S 1 (BitVec 256) [])) (act : (activeT S 1 (BitVec 256)).denote),
        (prepE (MP := MP1) [] b 2).eval (.cons ((topE (MP := MP1) []).eval ρ) ρ) = .inr act →
        ∀ Wc : ℕ, (∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) →
            RecvTailCtLe 1 (BitVec 256) Wc tail0) →
          ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe 1 (BitVec 256) Wc tail) ∧
    (∃ MPmax : ModelPrimArgs 999999 (BitVec 256),
      ∀ (ρ : Env (stepCtx S 999999 (BitVec 256) []))
          (act : (activeT S 999999 (BitVec 256)).denote),
        (prepE (MP := MPmax) [] b 2).eval (.cons ((topE (MP := MPmax) []).eval ρ) ρ) = .inr act →
        ∀ Wc : ℕ, (∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) →
            RecvTailCtLe 999999 (BitVec 256) Wc tail0) →
          ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe 999999 (BitVec 256) Wc tail) :=
  ⟨⟨by decide, by decide⟩,
    ⟨tagFilterWitnessMP 1,
      fun ρ act h Wc h0 => tag_recvTailCtLe_of_prep_inr _ 2 ρ act h Wc h0⟩,
    ⟨tagFilterWitnessMP 999999,
      fun ρ act h Wc h0 => tag_recvTailCtLe_of_prep_inr _ 2 ρ act h Wc h0⟩⟩

/-- Closed `0`-binder ground **Regime B (`w = 192`, `n = 2 ^ 130`, `ℓ = 999999`)** witness
instantiating `tag_recvTailCtLe_of_prep_inr`. -/
theorem prepTagFilter_closed_witness_regimeB :
    let S : Setup := ⟨4, 4, 4, 4, 4, 4⟩
    let b : QueryBudget := ⟨16, 16, 16, 16⟩
    RAMWordWindow 192 ∧
    ∃ MP : ModelPrimArgs 999999 (BitVec 256),
      ∀ (ρ : Env (stepCtx S 999999 (BitVec 256) []))
          (act : (activeT S 999999 (BitVec 256)).denote),
        (prepE (MP := MP) [] b 2).eval (.cons ((topE (MP := MP) []).eval ρ) ρ) = .inr act →
        ∀ Wc : ℕ, (∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) →
            RecvTailCtLe 999999 (BitVec 256) Wc tail0) →
          ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe 999999 (BitVec 256) Wc tail :=
  ⟨⟨by decide, by decide⟩,
    tagFilterWitnessMP 999999,
    fun ρ act h Wc h0 => tag_recvTailCtLe_of_prep_inr _ 2 ρ act h Wc h0⟩

end Witnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
