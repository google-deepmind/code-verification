/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Pqxdh.Game

/-!
# Standard-Model Post-Quantum HNDL PQXDH Definitions

Self-contained definitions for the one-key harvest-now-decrypt-later (HNDL) PQXDH
key-indistinguishability game (`pqxdhKeyIndImpl1KeyHndl`, `pqxdhKeyInd1KeyHndlExp`,
`KeyInd1KeyHndlAdvantage`), the standard Kyber-1024 IND-CCA2 game (`KemIndCcaAdv`,
`kemIndCcaExp`, `KemIndCca`), the concrete HKDF-SHA256 PRF game keyed on the 32-byte
KEM shared secret (`HkdfPrfAdv`, `hkdfPrfExp`, `HkdfPrf`), flat indexing maps for
PQSPK bundles and initiator send slots, and the closed-form concrete HNDL advantage
bound `hndlPqxdhAdvantageBound`.

No random oracle (`useRo = false`, real `P.hkdfDerive96`) and no X25519 / XEdDSA
hardness are assumed: `.revealDhSecrets` is enabled and returns every honest X25519
identity, signed pre-key, one-time pre-key, and ephemeral secret scalar verbatim.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Defs

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh (Bytes DRKey Primitives Setup SessionId KeyIndQuery KeyIndResponse
  KeyIndAdversary KeyIndState QueryBudget BoundedAdv PrimQuery PrimBaseSpec
  keyIndSpec primBaseImpl isPrimQuery sampleBytes32 sampleCoins32 sampleDRKey96
  sampleKemKeyGen pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal isKeyIndInitStillFresh
  isKeyIndRespStillFresh F_X25519 buildSecrets kyberCtLen)

/-! ## 1. One-key HNDL PQXDH game (`useRo = false`, `.revealDhSecrets` enabled) -/

/-- One-key HNDL PQXDH key-indistinguishability oracle: uses single-scalar X25519/XEdDSA
identities (`.initPrin` via `pqxdhKeyIndImpl1KeyReal`) and delegates every other query —
including concrete `P.hkdfDerive96` (`useRo = false`) and `.revealDhSecrets` — to
`pqxdhKeyIndImpl false S P`. -/
@[expose] def pqxdhKeyIndImpl1KeyHndl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := QueryImpl.mk fun q =>
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | q => pqxdhKeyIndImpl false S P q

/-- Post-game HNDL freshness check (`useRo = false`) across all tested initiator and
responder sessions in `finalSt`. -/
@[expose] def allTestedCleanHndl {S : Setup} (P : Primitives) (finalSt : KeyIndState S) : Bool :=
  finalSt.sessions.all (fun s =>
    !s.tested ||
      isKeyIndInitStillFresh P false finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
  finalSt.respSessions.all (fun r =>
    !r.tested ||
      isKeyIndRespStillFresh P false finalSt.principals finalSt.spkBundles finalSt.sessions r)

/-- One-key HNDL PQXDH key-indistinguishability experiment: runs `A` against
`pqxdhKeyIndImpl1KeyHndl S P` (with `.revealDhSecrets` enabled and concrete `P.hkdfDerive96`),
returning a uniform coin if any tested session fails HNDL freshness (`useRo = false`), or
`b' == secb` otherwise. -/
@[expose] def pqxdhKeyInd1KeyHndlExp (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      pqxdhKeyIndImpl1KeyHndl S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  if !allTestedCleanHndl P finalSt then
    let coin ← $ᵗ Bool
    return coin
  else
    return (b' == secb)

/-- Distinguishing advantage (`boolBias`) of `A` in `pqxdhKeyInd1KeyHndlExp`. -/
@[expose] noncomputable def KeyInd1KeyHndlAdvantage (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  𝒟[pqxdhKeyInd1KeyHndlExp S P A].boolBias

/-! ## 2. Kyber-1024 IND-CCA2 assumption (`KemIndCca`) -/

/-- Decapsulation oracle query in the KEM IND-CCA2 game. -/
inductive KemCcaQuery where
  | decaps (ct : Bytes)
  deriving DecidableEq, Repr

/-- Oracle specification for the KEM IND-CCA2 decapsulation oracle. -/
@[expose, reducible] def kemCcaSpec : OracleSpec KemCcaQuery := fun _ => Option Bytes

/-- Adversary against KEM IND-CCA2 security carrying decapsulation and primitive query budgets. -/
structure KemIndCcaAdv where
  run    : Bytes → Bytes → Bytes → OracleComp (PrimBaseSpec + kemCcaSpec) Bool
  q_dec  : Nat
  q_prim : Nat

/-- Query-budget compliance for a `KemIndCcaAdv`. -/
@[expose] def KemIndCcaAdv.Bounded (A : KemIndCcaAdv) : Prop :=
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => q.isRight = true) A.q_dec) ∧
  (∀ pk ct ss, OracleComp.IsQueryBoundP (A.run pk ct ss) (fun q => isPrimQuery q = true) A.q_prim)

/-- Single-challenge KEM IND-CCA2 experiment: samples `(pk, sk) ← sampleKemKeyGen P`,
encapsulates `(ss0, ctStar) ← P.kemEncaps pk r`, samples uniform `ss1 ← sampleBytes32`,
sets `ssStar := if b then ss0 else ss1`, gives `(pk, ctStar, ssStar)` and a decapsulation
oracle rejecting `ct == ctStar` (and non-`kyberCtLen` ciphertexts) to `A`, and returns
`b' == b`. -/
@[expose] def kemIndCcaExp (P : Primitives) (A : KemIndCcaAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (pk, sk) ← sampleKemKeyGen P
  let r ← sampleCoins32
  let some (ss0, ctStar) := P.kemEncaps pk r | do let coin ← $ᵗ Bool; return coin
  let ss1 ← sampleBytes32
  let ssStar := if b then ss0 else ss1
  let decImpl : QueryImpl kemCcaSpec ProbComp := QueryImpl.mk fun (.decaps ct) =>
    if ct == ctStar || ct.length != kyberCtLen then pure none else pure (P.kemDecaps sk ct)
  let b' ← simulateQ (primBaseImpl P + decImpl) (A.run pk ctStar ssStar)
  return (b' == b)

/-- Distinguishing advantage (`boolBias`) of `A` in `kemIndCcaExp`. -/
@[expose] noncomputable def KemIndCca (P : Primitives) (A : KemIndCcaAdv) : ℝ≥0∞ :=
  𝒟[kemIndCcaExp P A].boolBias

/-! ## 3. Concrete HKDF-SHA256 PRF assumption keyed on the 32-byte KEM secret (`HkdfPrf`) -/

/-- Evaluation query for `HkdfPrf`: evaluates `P.hkdfDerive96 (pfx ++ ss)` on public prefix `pfx`. -/
inductive HkdfPrfQuery where
  | eval (pfx : Bytes)
  deriving DecidableEq, Repr

/-- Oracle specification for `HkdfPrf` (96-byte `DRKey` outputs). -/
@[expose, reducible] def hkdfPrfSpec : OracleSpec HkdfPrfQuery := fun _ => DRKey

/-- Distinguisher against PRF security of `pfx ↦ P.hkdfDerive96 (pfx ++ ss)` keyed on a uniform
32-byte secret `ss`. -/
structure HkdfPrfAdv where
  run    : OracleComp (PrimBaseSpec + hkdfPrfSpec) Bool
  q_prf  : Nat
  q_prim : Nat

/-- Query-budget compliance for an `HkdfPrfAdv`. -/
@[expose] def HkdfPrfAdv.Bounded (A : HkdfPrfAdv) : Prop :=
  OracleComp.IsQueryBoundP A.run (fun q => q.isRight = true) A.q_prf ∧
  OracleComp.IsQueryBoundP A.run (fun q => isPrimQuery q = true) A.q_prim

/-- Real-or-random PRF experiment for `pfx ↦ P.hkdfDerive96 (pfx ++ ss)` under a uniform 32-byte
key `ss` versus a lazy random function into uniform 96-byte `DRKey` values. -/
@[expose] def hkdfPrfExp (P : Primitives) (A : HkdfPrfAdv) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let ss ← sampleBytes32
  let impl : QueryImpl hkdfPrfSpec (StateT (List (Bytes × DRKey)) ProbComp) :=
    QueryImpl.mk fun (.eval pfx) => do
      if b then
        return P.hkdfDerive96 (pfx ++ ss)
      else
        let cache ← get
        match cache.find? (fun (m, _) => m == pfx) with
        | some (_, dk) => return dk
        | none =>
          let dk ← liftM sampleDRKey96
          set ((pfx, dk) :: cache)
          return dk
  let fullImpl := (primBaseImpl P).liftTarget (StateT (List (Bytes × DRKey)) ProbComp) + impl
  let (b', _) ← (simulateQ fullImpl A.run).run []
  return (b' == b)

/-- Distinguishing advantage (`boolBias`) of `A` in `hkdfPrfExp`. -/
@[expose] noncomputable def HkdfPrf (P : Primitives) (A : HkdfPrfAdv) : ℝ≥0∞ :=
  𝒟[hkdfPrfExp P A].boolBias

/-! ## 4. DH transcript prefix helper and flat slot indices -/

/-- Public X25519 prefix passed ahead of the 32-byte KEM shared secret `ss` in `buildSecrets`:
`F_X25519 ++ dh1 ++ dh2 ++ dh3 [++ dh4]`. -/
@[expose] def buildDhPrefix (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) : Bytes :=
  match dh4? with
  | none     => F_X25519 ++ dh1 ++ dh2 ++ dh3
  | some dh4 => F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4

theorem buildSecrets_eq_prefix_append (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (ss : Bytes) :
    buildSecrets dh1 dh2 dh3 dh4? ss = buildDhPrefix dh1 dh2 dh3 dh4? ++ ss := by
  cases dh4? <;> rfl

/-- Flat index `u.val * S.N_recv + j.val` of PQSPK bundle `(u, j)` in `Fin S.N_spk_tot`. -/
@[expose] def spkFlatIdx (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) : Fin S.N_spk_tot :=
  ⟨u.val * S.N_recv + j.val, by
    unfold Setup.N_spk_tot
    calc u.val * S.N_recv + j.val
        < u.val * S.N_recv + S.N_recv := Nat.add_lt_add_left j.isLt _
      _ = (u.val + 1) * S.N_recv := by ring
      _ ≤ S.N_id * S.N_recv := Nat.mul_le_mul_right S.N_recv u.isLt⟩

theorem spkFlatIdx_inj (S : Setup) (u₁ u₂ : Fin S.N_id) (j₁ j₂ : Fin S.N_recv)
    (h : spkFlatIdx S u₁ j₁ = spkFlatIdx S u₂ j₂) :
    u₁ = u₂ ∧ j₁ = j₂ := by
  have hval : u₁.val * S.N_recv + j₁.val = u₂.val * S.N_recv + j₂.val := congrArg Fin.val h
  have hpos : 0 < S.N_recv := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hu : u₁.val = u₂.val := by
    have h1 : (u₁.val * S.N_recv + j₁.val) / S.N_recv = u₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have h2 : (u₂.val * S.N_recv + j₂.val) / S.N_recv = u₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [← h1, hval, h2]
  have hj : j₁.val = j₂.val := Nat.add_left_cancel (hu ▸ hval)
  exact ⟨Fin.ext hu, Fin.ext hj⟩

/-- Flat index of an initiator session slot (`sendOPK` or `sendNoOPK`) in `Fin S.N_send_tot`. -/
@[expose] def sendOpkFlatIdx (S : Setup) (u : Fin S.N_id) (i : Fin S.N_send_opk) :
    Fin S.N_send_tot :=
  ⟨u.val * S.N_send_opk + i.val, by
    unfold Setup.N_send_tot Setup.N_send_opk_tot
    have h1 : u.val * S.N_send_opk + i.val < S.N_id * S.N_send_opk := by
      calc u.val * S.N_send_opk + i.val
          < u.val * S.N_send_opk + S.N_send_opk := Nat.add_lt_add_left i.isLt _
        _ = (u.val + 1) * S.N_send_opk := by ring
        _ ≤ S.N_id * S.N_send_opk := Nat.mul_le_mul_right S.N_send_opk u.isLt
    omega⟩

@[expose] def sendNoOpkFlatIdx (S : Setup) (u : Fin S.N_id) (i : Fin S.N_send_no_opk) :
    Fin S.N_send_tot :=
  ⟨S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val), by
    unfold Setup.N_send_tot Setup.N_send_no_opk_tot
    have h1 : u.val * S.N_send_no_opk + i.val < S.N_id * S.N_send_no_opk := by
      calc u.val * S.N_send_no_opk + i.val
          < u.val * S.N_send_no_opk + S.N_send_no_opk := Nat.add_lt_add_left i.isLt _
        _ = (u.val + 1) * S.N_send_no_opk := by ring
        _ ≤ S.N_id * S.N_send_no_opk := Nat.mul_le_mul_right S.N_send_no_opk u.isLt
    omega⟩

@[expose] def sendSlotIdx {S : Setup} : SessionId S → Option (Fin S.N_send_tot)
  | .sendOPK u i   => some (sendOpkFlatIdx S u i)
  | .sendNoOPK u i => some (sendNoOpkFlatIdx S u i)
  | .recvOPK _ _ _ => none
  | .recvNoOPK _ _ _ => none

theorem sendSlotIdx_inj {S : Setup} {sid₁ sid₂ : SessionId S} {idx : Fin S.N_send_tot}
    (h₁ : sendSlotIdx sid₁ = some idx) (h₂ : sendSlotIdx sid₂ = some idx) :
    sid₁ = sid₂ := by
  cases sid₁ with
  | sendOPK u₁ i₁ =>
    cases sid₂ with
    | sendOPK u₂ i₂ =>
      simp only [sendSlotIdx, Option.some.injEq] at h₁ h₂
      have hval : u₁.val * S.N_send_opk + i₁.val = u₂.val * S.N_send_opk + i₂.val :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hpos : 0 < S.N_send_opk := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
      have hu : u₁.val = u₂.val := by
        have ha : (u₁.val * S.N_send_opk + i₁.val) / S.N_send_opk = u₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i₁.isLt, Nat.add_zero]
        have hb : (u₂.val * S.N_send_opk + i₂.val) / S.N_send_opk = u₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero]
        rw [← ha, hval, hb]
      have hi : i₁.val = i₂.val := Nat.add_left_cancel (hu ▸ hval)
      rw [Fin.ext hu, Fin.ext hi]
    | sendNoOPK u₂ i₂ =>
      simp only [sendSlotIdx, Option.some.injEq] at h₁ h₂
      have hval : u₁.val * S.N_send_opk + i₁.val =
          S.N_send_opk_tot + (u₂.val * S.N_send_no_opk + i₂.val) :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hlt : u₁.val * S.N_send_opk + i₁.val < S.N_send_opk_tot := by
        unfold Setup.N_send_opk_tot
        calc u₁.val * S.N_send_opk + i₁.val
            < u₁.val * S.N_send_opk + S.N_send_opk := Nat.add_lt_add_left i₁.isLt _
          _ = (u₁.val + 1) * S.N_send_opk := by ring
          _ ≤ S.N_id * S.N_send_opk := Nat.mul_le_mul_right S.N_send_opk u₁.isLt
      omega
    | recvOPK _ _ _ => simp [sendSlotIdx] at h₂
    | recvNoOPK _ _ _ => simp [sendSlotIdx] at h₂
  | sendNoOPK u₁ i₁ =>
    cases sid₂ with
    | sendOPK u₂ i₂ =>
      simp only [sendSlotIdx, Option.some.injEq] at h₁ h₂
      have hval : S.N_send_opk_tot + (u₁.val * S.N_send_no_opk + i₁.val) =
          u₂.val * S.N_send_opk + i₂.val :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hlt : u₂.val * S.N_send_opk + i₂.val < S.N_send_opk_tot := by
        unfold Setup.N_send_opk_tot
        calc u₂.val * S.N_send_opk + i₂.val
            < u₂.val * S.N_send_opk + S.N_send_opk := Nat.add_lt_add_left i₂.isLt _
          _ = (u₂.val + 1) * S.N_send_opk := by ring
          _ ≤ S.N_id * S.N_send_opk := Nat.mul_le_mul_right S.N_send_opk u₂.isLt
      omega
    | sendNoOPK u₂ i₂ =>
      simp only [sendSlotIdx, Option.some.injEq] at h₁ h₂
      have hval0 : S.N_send_opk_tot + (u₁.val * S.N_send_no_opk + i₁.val) =
          S.N_send_opk_tot + (u₂.val * S.N_send_no_opk + i₂.val) :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hval : u₁.val * S.N_send_no_opk + i₁.val = u₂.val * S.N_send_no_opk + i₂.val :=
        Nat.add_left_cancel hval0
      have hpos : 0 < S.N_send_no_opk := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
      have hu : u₁.val = u₂.val := by
        have ha : (u₁.val * S.N_send_no_opk + i₁.val) / S.N_send_no_opk = u₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i₁.isLt, Nat.add_zero]
        have hb : (u₂.val * S.N_send_no_opk + i₂.val) / S.N_send_no_opk = u₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero]
        rw [← ha, hval, hb]
      have hi : i₁.val = i₂.val := Nat.add_left_cancel (hu ▸ hval)
      rw [Fin.ext hu, Fin.ext hi]
    | recvOPK _ _ _ => simp [sendSlotIdx] at h₂
    | recvNoOPK _ _ _ => simp [sendSlotIdx] at h₂
  | recvOPK _ _ _ => simp [sendSlotIdx] at h₁
  | recvNoOPK _ _ _ => simp [sendSlotIdx] at h₁

/-- Flat pair index `b.val * S.N_send_tot + s.val` in `Fin (S.N_spk_tot * S.N_send_tot)`. -/
@[expose] def pairFlatIdx (S : Setup) (b : Fin S.N_spk_tot) (s : Fin S.N_send_tot) :
    Fin (S.N_spk_tot * S.N_send_tot) :=
  ⟨b.val * S.N_send_tot + s.val, by
    calc b.val * S.N_send_tot + s.val
        < b.val * S.N_send_tot + S.N_send_tot := Nat.add_lt_add_left s.isLt _
      _ = (b.val + 1) * S.N_send_tot := by ring
      _ ≤ S.N_spk_tot * S.N_send_tot := Nat.mul_le_mul_right S.N_send_tot b.isLt⟩

theorem pairFlatIdx_inj (S : Setup) (b₁ b₂ : Fin S.N_spk_tot) (s₁ s₂ : Fin S.N_send_tot)
    (h : pairFlatIdx S b₁ s₁ = pairFlatIdx S b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  have hval : b₁.val * S.N_send_tot + s₁.val = b₂.val * S.N_send_tot + s₂.val :=
    congrArg Fin.val h
  have hpos : 0 < S.N_send_tot := Nat.lt_of_le_of_lt (Nat.zero_le _) s₁.isLt
  have hb : b₁.val = b₂.val := by
    have h1 : (b₁.val * S.N_send_tot + s₁.val) / S.N_send_tot = b₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt s₁.isLt, Nat.add_zero]
    have h2 : (b₂.val * S.N_send_tot + s₂.val) / S.N_send_tot = b₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt s₂.isLt, Nat.add_zero]
    rw [← h1, hval, h2]
  have hs : s₁.val = s₂.val := Nat.add_left_cancel (hb ▸ hval)
  exact ⟨Fin.ext hb, Fin.ext hs⟩

/-! ## 5. Concrete HNDL security bound and reduction family interface -/

/-- Closed-form concrete standard-model HNDL advantage bound for one-key PQXDH (`useRo = false`,
`.revealDhSecrets` enabled):
- PQSPK public-key collision term: `N_spk * (N_spk - 1) / 2^256`
- Initiator ephemeral EC key collision term: `N_send * (N_send - 1) / 2^251`
- Honest KEM ciphertext collision term: `N_spk * (N_send * (N_send - 1) / 2) * (epsCtColl + 1/2^256)`
  (zero `δ` factor: mismatched-SS collisions are accounted for linearly per `(spk, send)` slot)
- KEM δ-correctness term (linear in `M = N_spk * N_send`, matching `kemDecapsFailureTerm`):
  `3 * M * δ` (`M * δ` from Hop 1 + `2 * M * δ` from Hop 2)
- KEM IND-CCA hybrid term: `2 * M * epsKemCca`
- Concrete HKDF PRF hybrid term: `2 * M * epsHkdfPrf` -/
@[expose] noncomputable def hndlPqxdhAdvantageBound (S : Setup) (δ : ℝ≥0∞)
    (epsCtColl epsKemCca epsHkdfPrf : ℝ≥0∞) : ℝ≥0∞ :=
  let N_spk := S.N_spk_tot
  let N_send := S.N_send_tot
  let M := N_spk * N_send
  ((N_spk * (N_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
  ((N_send * (N_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
  ((N_spk * (N_send * (N_send - 1) / 2) : ℕ) : ℝ≥0∞) *
    (epsCtColl + 1 / (2 : ℝ≥0∞) ^ 256) +
  2 * (M : ℝ≥0∞) * epsKemCca +
  3 * (M : ℝ≥0∞) * δ +
  2 * (M : ℝ≥0∞) * epsHkdfPrf

/-- Explicit primitive-query budget for the HNDL `KemIndCca` and `HkdfPrf` reductions. -/
@[expose] def hndlRedPrimBudget (S : Setup) (b : QueryBudget) : Nat :=
  S.N_spk_tot + S.N_send_tot + S.N_spk_tot * S.N_send_tot +
    (b.q_total + 1) * (16 * (S.N_dh + S.N_sess_tot + b.q_total) + 32)

/-- Straight-line reduction family for the standard-model HNDL PQXDH security theorem. -/
structure HndlPqxdhReductionFamily (S : Setup) where
  ctColl  : KemIndCcaAdv
  kemCca  : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → KemIndCcaAdv
  hkdfPrf : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → HkdfPrfAdv

/-- Query-budget compliance predicate for an `HndlPqxdhReductionFamily`. -/
@[expose] def HndlPqxdhReductionFamily.Bounded {S : Setup}
    (R : HndlPqxdhReductionFamily S) : Prop :=
  R.ctColl.Bounded ∧
  R.ctColl.q_dec = 0 ∧
  R.ctColl.q_prim = 1 ∧
  (∀ b A, (R.kemCca b A).Bounded ∧
    (R.kemCca b A).q_dec ≤ b.q_total ∧
    (R.kemCca b A).q_prim ≤ hndlRedPrimBudget S b) ∧
  (∀ b A, (R.hkdfPrf b A).Bounded ∧
    (R.hkdfPrf b A).q_prf ≤ b.q_total ∧
    (R.hkdfPrf b A).q_prim ≤ hndlRedPrimBudget S b)

end Computational.Proofs.Hndl.Pqxdh.Defs
