/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import VCVio.OracleComp.Support

/-!
# Hybrid Game Definitions for Standard-Model HNDL PQXDH Security

Defines the pre-sampled cryptographic key/randomness tables (`HndlTables`), static collision
abort predicates (`hasPkCollision`, `hasEkCollision`, `hasCtCollision`, `badHndlTable`), the
secret-key-independent responder acceptance guard (`acceptKeysPreChecks`), the KEM IND-CCA
hybrid sequence `H_k` (`hndlKemHybridExp`, `0 ≤ k ≤ N_spk_tot * N_send_tot`), and the concrete
HKDF-PRF hybrid sequence `F_k` (`hndlPrfHybridExp`, `0 ≤ k ≤ N_spk_tot * N_send_tot`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Pqxdh.HybridsDefs

open OracleComp OracleSpec
open scoped ENNReal
open SignalPqxdh (Bytes DRKey Primitives Setup SessionId PreKeyBundleInput HandshakeHdr
  AcceptKeysInput PrincipalEntry SpkBundleEntry KeyIndState KeyIndInitiatorEntry
  KeyIndRespEntry KeyIndQuery KeyIndResponse KeyIndAdversary keyIndSpec
  pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp keyIndPartnerRandKey?
  checkAndMarkKyberBaseKeySeen findHonestPrincipal resolveSigPk isHonestUncorruptedPeer
  checkBundleProvenance koskBundleOk koskSenderOk sampleScalar32 sampleRandom64
  sampleCoins32 sampleBytes32 sampleDRKey96 sampleKemKeyGen encodeEC encodeKEM
  buildSecrets dhOptNonZero kyberPkLen kyberCtLen WellFormedKemδ Model.acceptKeys)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl buildDhPrefix
  spkFlatIdx sendOpkFlatIdx sendNoOpkFlatIdx pairFlatIdx pairFlatIdx_inj)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (sampleFinVec sampleFinVec_support
  length_of_mem_support_sampleBytes32 length_of_mem_support_sampleScalar32
  length_of_mem_support_sampleCoins32)

/-! ## 1. Pair un-flattening -/

/-- Inverse of `pairFlatIdx`: splits `k : Fin (S.N_spk_tot * S.N_send_tot)` into `(b, s)`. -/
@[expose] def pairUnflat (S : Setup) (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    Fin S.N_spk_tot × Fin S.N_send_tot :=
  have hSendPos : 0 < S.N_send_tot := by
    cases h : S.N_send_tot with
    | zero =>
      have hk := k.isLt
      simp [h] at hk
    | succ _ => exact Nat.succ_pos _
  (⟨k.val / S.N_send_tot, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using k.isLt)⟩,
   ⟨k.val % S.N_send_tot, Nat.mod_lt k.val hSendPos⟩)

theorem pairFlatIdx_pairUnflat (S : Setup) (k : Fin (S.N_spk_tot * S.N_send_tot)) :
    pairFlatIdx S (pairUnflat S k).1 (pairUnflat S k).2 = k := by
  apply Fin.ext
  unfold pairFlatIdx pairUnflat
  dsimp only
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k.val S.N_send_tot

theorem pairUnflat_pairFlatIdx (S : Setup) (b : Fin S.N_spk_tot) (s : Fin S.N_send_tot) :
    pairUnflat S (pairFlatIdx S b s) = (b, s) := by
  have h := pairFlatIdx_pairUnflat S (pairFlatIdx S b s)
  have ⟨hb, hs⟩ := pairFlatIdx_inj S _ b _ s h
  exact Prod.ext hb hs

/-! ## 2. Pre-sampled key and randomness tables -/

/-- Eagerly pre-sampled KEM keypairs, initiator ephemeral X25519 scalars, honest KEM
encapsulation coins, and replacement 32-byte shared secrets. -/
structure HndlTables (S : Setup) where
  kemKeys  : Fin S.N_spk_tot → Bytes × Bytes
  ekSks    : Fin S.N_send_tot → Bytes
  kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes
  randSs   : Fin (S.N_spk_tot * S.N_send_tot) → Bytes

/-- Independent uniform sampling of `HndlTables S`. -/
@[expose] def sampleHndlTables (S : Setup) (P : Primitives) : ProbComp (HndlTables S) := do
  let kemKeys  ← sampleFinVec S.N_spk_tot (sampleKemKeyGen P)
  let ekSks    ← sampleFinVec S.N_send_tot sampleScalar32
  let kemCoins ← sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32
  let randSs   ← sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32
  return { kemKeys, ekSks, kemCoins, randSs }

/-- Length invariants satisfied by every `tbl` in the support of `sampleHndlTables S P`. -/
@[expose] def ValidHndlTables (S : Setup) (tbl : HndlTables S) : Prop :=
  (∀ b : Fin S.N_spk_tot, (tbl.kemKeys b).1.length = kyberPkLen ∧ (tbl.kemKeys b).2.length = 3168) ∧
  (∀ s : Fin S.N_send_tot, (tbl.ekSks s).length = 32) ∧
  (∀ idx : Fin (S.N_spk_tot * S.N_send_tot), (tbl.kemCoins idx).length = 32) ∧
  (∀ idx : Fin (S.N_spk_tot * S.N_send_tot), (tbl.randSs idx).length = 32)

theorem validHndlTables_of_mem_support (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    {tbl : HndlTables S} (hMem : tbl ∈ support (sampleHndlTables S P)) :
    ValidHndlTables S tbl := by
  unfold sampleHndlTables at hMem
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨kemKeys, hK, ekSks, hE, kemCoins, hC, randSs, hR, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    exact sampleFinVec_support (P := fun x : Bytes × Bytes => x.1.length = kyberPkLen ∧ x.2.length = 3168)
      (fun x hx => by
        unfold sampleKemKeyGen at hx
        simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
        rcases hx with ⟨seed, _, rfl⟩
        exact hKem.kemKeyGen_valid seed)
      kemKeys hK b
  · intro s
    exact sampleFinVec_support (P := fun x : Bytes => x.length = 32)
      (fun _ hx => length_of_mem_support_sampleScalar32 hx) ekSks hE s
  · intro idx
    exact sampleFinVec_support (P := fun x : Bytes => x.length = 32)
      (fun _ hx => length_of_mem_support_sampleCoins32 hx) kemCoins hC idx
  · intro idx
    exact sampleFinVec_support (P := fun x : Bytes => x.length = 32)
      (fun _ hx => length_of_mem_support_sampleBytes32 hx) randSs hR idx

/-- Pre-sampled KEM encapsulation output `(ss0, ct)` for bundle `b` and initiator slot `s`. -/
@[expose] def kemEncAt {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (b : Fin S.N_spk_tot) (s : Fin S.N_send_tot) : Option (Bytes × Bytes) :=
  P.kemEncaps (tbl.kemKeys b).1 (tbl.kemCoins (pairFlatIdx S b s))

/-- Pre-sampled KEM ciphertext for bundle `b` and initiator slot `s`. -/
@[expose] def kemCtAt {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (b : Fin S.N_spk_tot) (s : Fin S.N_send_tot) : Option Bytes :=
  (kemEncAt P tbl b s).map Prod.snd

theorem kemEncAt_isSome_of_valid {S : Setup} (P : Primitives) (hKem : WellFormedKemδ P)
    {tbl : HndlTables S} (hVal : ValidHndlTables S tbl)
    (b : Fin S.N_spk_tot) (s : Fin S.N_send_tot) :
    (kemEncAt P tbl b s).isSome = true := by
  unfold kemEncAt
  exact hKem.kemEncaps_isSome _ _ (hVal.1 b).1 (hVal.2.2.1 (pairFlatIdx S b s))

/-! ## 3. Static table collision predicates -/

/-- Decidable check that two distinct PQSPK bundles share the same Kyber public key. -/
@[expose] def hasPkCollision {S : Setup} (tbl : HndlTables S) : Bool :=
  (List.finRange S.N_spk_tot).any fun b₁ =>
    (List.finRange S.N_spk_tot).any fun b₂ =>
      decide (b₁.val < b₂.val) && ((tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1)

/-- Decidable check that two distinct initiator slots share the same X25519 ephemeral public key. -/
@[expose] def hasEkCollision {S : Setup} (P : Primitives) (tbl : HndlTables S) : Bool :=
  (List.finRange S.N_send_tot).any fun s₁ =>
    (List.finRange S.N_send_tot).any fun s₂ =>
      decide (s₁.val < s₂.val) &&
        (P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂))

/-- Decidable check that two distinct initiator slots produce the same KEM ciphertext under some
honest PQSPK bundle `b`. -/
@[expose] def hasCtCollision {S : Setup} (P : Primitives) (tbl : HndlTables S) : Bool :=
  (List.finRange S.N_spk_tot).any fun b =>
    (List.finRange S.N_send_tot).any fun s₁ =>
      (List.finRange S.N_send_tot).any fun s₂ =>
        decide (s₁.val < s₂.val) &&
          match kemCtAt P tbl b s₁, kemCtAt P tbl b s₂ with
          | some ct₁, some ct₂ => ct₁ == ct₂
          | _, _ => false

/-- Combined static collision bad event on `HndlTables S`. -/
@[expose] def badHndlTable {S : Setup} (P : Primitives) (tbl : HndlTables S) : Bool :=
  hasPkCollision tbl || hasEkCollision P tbl || hasCtCollision P tbl

theorem hasPkCollision_eq_true_iff {S : Setup} (tbl : HndlTables S) :
    hasPkCollision tbl = true ↔
      ∃ b₁ b₂ : Fin S.N_spk_tot, b₁.val < b₂.val ∧ (tbl.kemKeys b₁).1 = (tbl.kemKeys b₂).1 := by
  unfold hasPkCollision
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem hasPkCollision_eq_false_imp {S : Setup} {tbl : HndlTables S}
    (h : hasPkCollision tbl = false) {b₁ b₂ : Fin S.N_spk_tot}
    (heq : (tbl.kemKeys b₁).1 = (tbl.kemKeys b₂).1) : b₁ = b₂ := by
  by_contra hne
  have hlt : b₁.val < b₂.val ∨ b₂.val < b₁.val := by
    have hval : b₁.val ≠ b₂.val := fun hv => hne (Fin.ext hv)
    omega
  have htrue : hasPkCollision tbl = true := by
    rw [hasPkCollision_eq_true_iff]
    rcases hlt with h12 | h21
    · exact ⟨b₁, b₂, h12, heq⟩
    · exact ⟨b₂, b₁, h21, heq.symm⟩
  rw [h] at htrue
  exact Bool.false_ne_true htrue

theorem hasEkCollision_eq_true_iff {S : Setup} (P : Primitives) (tbl : HndlTables S) :
    hasEkCollision P tbl = true ↔
      ∃ s₁ s₂ : Fin S.N_send_tot,
        s₁.val < s₂.val ∧ P.x25519Base (tbl.ekSks s₁) = P.x25519Base (tbl.ekSks s₂) := by
  unfold hasEkCollision
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem hasEkCollision_eq_false_imp {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (h : hasEkCollision P tbl = false) {s₁ s₂ : Fin S.N_send_tot}
    (heq : P.x25519Base (tbl.ekSks s₁) = P.x25519Base (tbl.ekSks s₂)) : s₁ = s₂ := by
  by_contra hne
  have hlt : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
    have hval : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
    omega
  have htrue : hasEkCollision P tbl = true := by
    rw [hasEkCollision_eq_true_iff]
    rcases hlt with h12 | h21
    · exact ⟨s₁, s₂, h12, heq⟩
    · exact ⟨s₂, s₁, h21, heq.symm⟩
  rw [h] at htrue
  exact Bool.false_ne_true htrue

theorem hasCtCollision_eq_true_iff {S : Setup} (P : Primitives) (tbl : HndlTables S) :
    hasCtCollision P tbl = true ↔
      ∃ (b : Fin S.N_spk_tot) (s₁ s₂ : Fin S.N_send_tot),
        s₁.val < s₂.val ∧
          ∃ ct, kemCtAt P tbl b s₁ = some ct ∧ kemCtAt P tbl b s₂ = some ct := by
  unfold hasCtCollision
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, s₁, s₂, hlt, hm⟩
    cases hc1 : kemCtAt P tbl b s₁ with
    | none => simp [hc1] at hm
    | some ct₁ =>
      cases hc2 : kemCtAt P tbl b s₂ with
      | none => simp [hc1, hc2] at hm
      | some ct₂ =>
        simp only [hc1, hc2, beq_iff_eq] at hm
        exact ⟨b, s₁, s₂, hlt, ct₁, hc1, hm ▸ hc2⟩
  · rintro ⟨b, s₁, s₂, hlt, ct, hc1, hc2⟩
    exact ⟨b, s₁, s₂, hlt, by simp [hc1, hc2]⟩

theorem hasCtCollision_eq_false_imp {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (h : hasCtCollision P tbl = false) {b : Fin S.N_spk_tot} {s₁ s₂ : Fin S.N_send_tot}
    {ct : Bytes} (hc1 : kemCtAt P tbl b s₁ = some ct) (hc2 : kemCtAt P tbl b s₂ = some ct) :
    s₁ = s₂ := by
  by_contra hne
  have hlt : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
    have hval : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
    omega
  have htrue : hasCtCollision P tbl = true := by
    rw [hasCtCollision_eq_true_iff]
    rcases hlt with h12 | h21
    · exact ⟨b, s₁, s₂, h12, ct, hc1, hc2⟩
    · exact ⟨b, s₂, s₁, h21, ct, hc2, hc1⟩
  rw [h] at htrue
  exact Bool.false_ne_true htrue

theorem badHndlTable_eq_false_iff {S : Setup} (P : Primitives) (tbl : HndlTables S) :
    badHndlTable P tbl = false ↔
      hasPkCollision tbl = false ∧ hasEkCollision P tbl = false ∧ hasCtCollision P tbl = false := by
  unfold badHndlTable
  simp only [Bool.or_eq_false_iff, and_assoc]

/-! ## 4. Secret-key-independent responder acceptance check -/

/-- All checks performed by `Model.acceptKeys` prior to KEM decapsulation; depends only on public
keys and X25519 scalars, never on `inp.pqspkBSk`. -/
@[expose] def acceptKeysPreChecks (P : Primitives) (inp : AcceptKeysInput) : Bool :=
  inp.trustedPeer &&
  inp.replayOk &&
  (inp.hdr.ikAPk.length == 32) &&
  (inp.hdr.ekAPk.length == 32) &&
  P.isCanonical inp.hdr.ekAPk &&
  (P.x25519 inp.spkBSk inp.hdr.ikAPk != List.replicate 32 0) &&
  (P.x25519 inp.ikBSk inp.hdr.ekAPk != List.replicate 32 0) &&
  (P.x25519 inp.spkBSk inp.hdr.ekAPk != List.replicate 32 0) &&
  (match inp.hdr.opkId?, inp.opkBSk? with
   | none, none => true
   | some _, some opkSk => P.x25519 opkSk inp.hdr.ekAPk != List.replicate 32 0
   | _, _ => false) &&
  (inp.hdr.kemCt.length == kyberCtLen)

theorem acceptKeys_isSome_eq_preChecks (P : Primitives) (hKem : WellFormedKemδ P)
    (inp : AcceptKeysInput) (hSk : inp.pqspkBSk.length = 3168) :
    (Model.acceptKeys P inp).isSome = acceptKeysPreChecks P inp := by
  unfold Model.acceptKeys acceptKeysPreChecks
  simp only [Option.bind_eq_bind, guard, failure, pure]
  cases inp.trustedPeer
  · simp
  cases inp.replayOk
  · simp
  cases hIk : (inp.hdr.ikAPk.length == 32)
  · simp
  cases hEk : (inp.hdr.ekAPk.length == 32)
  · simp
  cases hCan : P.isCanonical inp.hdr.ekAPk
  · simp
  cases h1 : (P.x25519 inp.spkBSk inp.hdr.ikAPk != List.replicate 32 0)
  · simp
  cases h2 : (P.x25519 inp.ikBSk inp.hdr.ekAPk != List.replicate 32 0)
  · simp
  cases h3 : (P.x25519 inp.spkBSk inp.hdr.ekAPk != List.replicate 32 0)
  · simp
  cases hOpkId : inp.hdr.opkId? with
  | none =>
    cases hOpkSk : inp.opkBSk? with
    | none =>
      simp only [dhOptNonZero, Bool.true_and, ↓reduceIte, Option.bind_some]
      cases hCt : (inp.hdr.kemCt.length == kyberCtLen)
      · simp
      · simp only [↓reduceIte, Option.bind_some]
        have hCtLen : inp.hdr.kemCt.length = 1568 := by
          simpa [kyberCtLen] using (beq_iff_eq.mp hCt)
        have hDec := hKem.kemDecaps_isSome inp.pqspkBSk inp.hdr.kemCt hSk hCtLen
        cases hd : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt <;> simp [hd] at hDec ⊢
    | some _ => simp
  | some _ =>
    cases hOpkSk : inp.opkBSk? with
    | none => simp
    | some opkSk =>
      simp only [dhOptNonZero, Bool.true_and, ↓reduceIte, Option.bind_some]
      by_cases h4 : (P.x25519 opkSk inp.hdr.ekAPk != List.replicate 32 0) = true
      · simp only [h4, Bool.true_and, ↓reduceIte, Option.bind_some]
        by_cases hCt : (inp.hdr.kemCt.length == kyberCtLen) = true
        · simp only [hCt, ↓reduceIte, Option.bind_some]
          have hCtLen : inp.hdr.kemCt.length = 1568 := by
            simpa [kyberCtLen] using (beq_iff_eq.mp hCt)
          have hDec := hKem.kemDecaps_isSome inp.pqspkBSk inp.hdr.kemCt hSk hCtLen
          cases hd : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt <;> simp [hd] at hDec ⊢
        · have hCt' : (inp.hdr.kemCt.length == kyberCtLen) = false := Bool.eq_false_iff.mpr hCt
          simp only [hCt', Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.isSome_none]
      · have h4' : (P.x25519 opkSk inp.hdr.ekAPk != List.replicate 32 0) = false :=
          Bool.eq_false_iff.mpr h4
        simp only [h4', Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.isSome_none,
          Bool.false_and]

/-! ## 5. Honest bundle and ciphertext-slot lookup helpers -/

/-- Finds the flat bundle index `Fin S.N_spk_tot` of the first honest `spkBundles` entry whose
`pqspkPk` equals `pk`. -/
@[expose] def findHonestBundleIdx (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) : Option (Fin S.N_spk_tot) :=
  match spkBundles.find? (fun (_, b) => b.pqspkPk == pk) with
  | none => none
  | some ((u, j), _) =>
    if h : u < S.N_id ∧ j < S.N_recv then
      some (spkFlatIdx S ⟨u, h.1⟩ ⟨j, h.2⟩)
    else
      none

/-- Finds the first initiator slot `s : Fin S.N_send_tot` with `(pairFlatIdx S b s).val < k` whose
pre-sampled ciphertext under bundle `b` equals `ct`. -/
@[expose] def findHonestCtSlotBelow (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (k : Nat) (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s =>
    decide ((pairFlatIdx S b s).val < k) && (kemCtAt P tbl b s == some ct)

/-- Finds the first initiator slot `s : Fin S.N_send_tot` whose pre-sampled ciphertext under
bundle `b` equals `ct`. -/
@[expose] def findHonestCtSlot (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (b : Fin S.N_spk_tot) (ct : Bytes) : Option (Fin S.N_send_tot) :=
  (List.finRange S.N_send_tot).find? fun s => kemCtAt P tbl b s == some ct

theorem findHonestCtSlotBelow_zero (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotBelow S P tbl 0 b ct = none := by
  unfold findHonestCtSlotBelow
  rw [List.find?_eq_none]
  intro s _
  simp

theorem findHonestCtSlotBelow_full (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (b : Fin S.N_spk_tot) (ct : Bytes) :
    findHonestCtSlotBelow S P tbl (S.N_spk_tot * S.N_send_tot) b ct =
      findHonestCtSlot S P tbl b ct := by
  unfold findHonestCtSlotBelow findHonestCtSlot
  congr 1
  funext s
  simp [(pairFlatIdx S b s).isLt]

theorem findHonestCtSlotBelow_eq_some_imp {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {k : Nat} {b : Fin S.N_spk_tot} {ct : Bytes} {s : Fin S.N_send_tot}
    (h : findHonestCtSlotBelow S P tbl k b ct = some s) :
    (pairFlatIdx S b s).val < k ∧ kemCtAt P tbl b s = some ct := by
  unfold findHonestCtSlotBelow at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact hp

theorem findHonestCtSlot_eq_some_imp {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {b : Fin S.N_spk_tot} {ct : Bytes} {s : Fin S.N_send_tot}
    (h : findHonestCtSlot S P tbl b ct = some s) :
    kemCtAt P tbl b s = some ct := by
  unfold findHonestCtSlot at h
  have hp := List.find?_some h
  simpa [beq_iff_eq] using hp

theorem findHonestCtSlot_of_kemCtAt {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (hNoCt : hasCtCollision P tbl = false)
    {b : Fin S.N_spk_tot} {s : Fin S.N_send_tot} {ct : Bytes}
    (hct : kemCtAt P tbl b s = some ct) :
    findHonestCtSlot S P tbl b ct = some s := by
  cases hf : findHonestCtSlot S P tbl b ct with
  | none =>
    unfold findHonestCtSlot at hf
    rw [List.find?_eq_none] at hf
    have hfalse := hf s (List.mem_finRange s)
    simp [hct] at hfalse
  | some s' =>
    have hct' := findHonestCtSlot_eq_some_imp hf
    have heq := hasCtCollision_eq_false_imp hNoCt hct' hct
    rw [heq]

theorem findHonestCtSlotBelow_lt_of_kemCtAt {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (hNoCt : hasCtCollision P tbl = false)
    {b : Fin S.N_spk_tot} {sStar : Fin S.N_send_tot} {ctStar : Bytes}
    (hct : kemCtAt P tbl b sStar = some ctStar) :
    findHonestCtSlotBelow S P tbl (pairFlatIdx S b sStar).val b ctStar = none := by
  unfold findHonestCtSlotBelow
  rw [List.find?_eq_none]
  intro s _
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  intro hlt hct_s
  have heq := hasCtCollision_eq_false_imp hNoCt hct_s hct
  subst heq
  exact Nat.lt_irrefl _ hlt

theorem findHonestCtSlotBelow_succ_of_kemCtAt {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (hNoCt : hasCtCollision P tbl = false)
    {b : Fin S.N_spk_tot} {sStar : Fin S.N_send_tot} {ctStar : Bytes}
    (hct : kemCtAt P tbl b sStar = some ctStar) :
    findHonestCtSlotBelow S P tbl ((pairFlatIdx S b sStar).val + 1) b ctStar = some sStar := by
  cases hf : findHonestCtSlotBelow S P tbl ((pairFlatIdx S b sStar).val + 1) b ctStar with
  | none =>
    unfold findHonestCtSlotBelow at hf
    rw [List.find?_eq_none] at hf
    have hfalse := hf sStar (List.mem_finRange sStar)
    simp [hct] at hfalse
  | some s' =>
    have ⟨_, hct'⟩ := findHonestCtSlotBelow_eq_some_imp hf
    have heq := hasCtCollision_eq_false_imp hNoCt hct' hct
    rw [heq]

theorem findHonestCtSlotBelow_succ_of_ne_ct {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {b : Fin S.N_spk_tot} {sStar : Fin S.N_send_tot} {ctStar ct : Bytes}
    (hct : kemCtAt P tbl b sStar = some ctStar) (hne : ct ≠ ctStar) :
    findHonestCtSlotBelow S P tbl ((pairFlatIdx S b sStar).val + 1) b ct =
      findHonestCtSlotBelow S P tbl (pairFlatIdx S b sStar).val b ct := by
  unfold findHonestCtSlotBelow
  congr 1
  funext s
  by_cases hs : s = sStar
  · subst hs
    have hne' : (some ctStar == some ct) = false := beq_false_of_ne (by
      intro heq; exact hne (Option.some.inj heq).symm)
    simp [hct, hne']
  · have hvalNe : (pairFlatIdx S b s).val ≠ (pairFlatIdx S b sStar).val := by
      intro hv
      have := (pairFlatIdx_inj S b b s sStar (Fin.ext hv)).2
      exact hs this
    have hiff : ((pairFlatIdx S b s).val < (pairFlatIdx S b sStar).val + 1) ↔
        ((pairFlatIdx S b s).val < (pairFlatIdx S b sStar).val) := by omega
    simp [hiff]

theorem findHonestCtSlotBelow_succ_of_ne_bundle {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {b bStar : Fin S.N_spk_tot} {sStar : Fin S.N_send_tot} {ct : Bytes}
    (hne : b ≠ bStar) :
    findHonestCtSlotBelow S P tbl ((pairFlatIdx S bStar sStar).val + 1) b ct =
      findHonestCtSlotBelow S P tbl (pairFlatIdx S bStar sStar).val b ct := by
  unfold findHonestCtSlotBelow
  congr 1
  funext s
  have hvalNe : (pairFlatIdx S b s).val ≠ (pairFlatIdx S bStar sStar).val := by
    intro hv
    have := (pairFlatIdx_inj S b bStar s sStar (Fin.ext hv)).1
    exact hne this
  have hiff : ((pairFlatIdx S b s).val < (pairFlatIdx S bStar sStar).val + 1) ↔
      ((pairFlatIdx S b s).val < (pairFlatIdx S bStar sStar).val) := by omega
  simp [hiff]

/-! ## 6. KEM IND-CCA hybrid games (`H_k`, `0 ≤ k ≤ N_spk_tot * N_send_tot`) -/

/-- Initiator step in KEM hybrid `H_k` using pre-sampled `tbl : HndlTables S`. For honest PQSPK
bundles `b`, slots with `(pairFlatIdx S b sSlot).val < k` replace the real encapsulated shared
secret with `tbl.randSs (pairFlatIdx S b sSlot)`. -/
@[expose] def hndlKemHybridInitiate (S : Setup) (P : Primitives) (k : Nat) (tbl : HndlTables S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.sessions.any (fun e => e.sid == sid) then
    return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return .noneResp
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let ekASk := tbl.ekSks sSlot
  let (ss, kemCt) ← match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
    | some b =>
      let idx := pairFlatIdx S b sSlot
      match P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) with
      | none => return .noneResp
      | some (ss0, ct) =>
        pure (if idx.val < k then tbl.randSs idx else ss0, ct)
    | none =>
      let kemCoins ← liftM sampleCoins32
      match P.kemEncaps bundle.pqspkB kemCoins with
      | none => return .noneResp
      | some (ss0, ct) => pure (ss0, ct)
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let drKeyReal := P.hkdfDerive96 secrets
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid         := sid
    honestPeer  := honestPeer
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    fresh       := honestPeer.isSome
    drKeyReal   := drKeyReal
    drKeyRand   := drKeyReal
    hdr         := hdr
    tested      := false
  }
  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none    => liftM sampleDRKey96
  set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none   => return .initUnfreshResp drKeyReal hdr

/-- Oracle handler for KEM hybrid `H_k` parameterized by pre-sampled `tbl : HndlTables S`. -/
@[expose] def hndlKemHybridImpl (S : Setup) (P : Primitives) (k : Nat) (tbl : HndlTables S) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q => do
  let st ← get
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | .genSPK u j =>
    if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
      return .noneResp
    let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
      | return .noneResp
    let spkSk ← liftM sampleScalar32
    let spkPk := P.x25519Base spkSk
    let rSpk ← liftM sampleRandom64
    let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
    let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
    let rPq ← liftM sampleRandom64
    let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
    let bEntry : SpkBundleEntry := {
      spkSk    := spkSk
      spkPk    := spkPk
      spkSig   := spkSig
      pqspkSk  := pqspkSk
      pqspkPk  := pqspkPk
      pqspkSig := pqspkSig
    }
    set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles }
    let bundleOut : PreKeyBundleInput := {
      ikB      := uEntry.ikAPk
      spkId    := UInt32.ofNat j.val
      spkB     := spkPk
      spkSig   := spkSig
      opkB?    := none
      pqspkId  := UInt32.ofNat j.val
      pqspkB   := pqspkPk
      pqspkSig := pqspkSig
    }
    return .bundleResp bundleOut
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then return .noneResp
    hndlKemHybridInitiate S P k tbl (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then return .noneResp
    hndlKemHybridInitiate S P k tbl (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvOPK.contains (kB.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val))
      | return .noneResp
    if oEntry.consumed then return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := some oEntry.opkSk
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let ss ← match findHonestCtSlotBelow S P tbl k bIdx hdr.kemCt with
      | some s => pure (tbl.randSs (pairFlatIdx S bIdx s))
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure ss
        | none => return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let drKey := P.hkdfDerive96 secrets
    let opkEntries' := st.opkEntries.map (fun (idx, e) =>
      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    set { st with
      opkEntries       := opkEntries'
      usedRecvOPK      := (kB.val, j.val, o.val) :: st.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := none
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let ss ← match findHonestCtSlotBelow S P tbl k bIdx hdr.kemCt with
      | some s => pure (tbl.randSs (pairFlatIdx S bIdx s))
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure ss
        | none => return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let drKey := P.hkdfDerive96 secrets
    set { st with
      usedRecvNoOPK    := (kB.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | q => pqxdhKeyIndImpl false S P q

/-- Body of `hndlKemHybridExpCore` for a fixed table `tbl` (no static collision abort). -/
@[expose] def hndlKemHybridExpCoreAt (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) (tbl : HndlTables S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      hndlKemHybridImpl S P k tbl
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  if !allTestedCleanHndl P finalSt then
    $ᵗ Bool
  else
    return (b' == secb)

/-- Eager-table HNDL game without the `badHndlTable` abort (`k = 0` is distributionally equal to
`pqxdhKeyInd1KeyHndlExp`). -/
@[expose] def hndlKemHybridExpCore (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) : ProbComp Bool :=
  sampleHndlTables S P >>= hndlKemHybridExpCoreAt S P k A

/-- Body of KEM hybrid `H_k` for a fixed table `tbl` (aborts with a uniform coin on
`badHndlTable P tbl`). -/
@[expose] def hndlKemHybridExpAt (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) (tbl : HndlTables S) : ProbComp Bool :=
  if badHndlTable P tbl then
    $ᵗ Bool
  else
    hndlKemHybridExpCoreAt S P k A tbl

/-- KEM IND-CCA hybrid experiment `H_k` (`0 ≤ k ≤ S.N_spk_tot * S.N_send_tot`). -/
@[expose] def hndlKemHybridExp (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) : ProbComp Bool :=
  sampleHndlTables S P >>= hndlKemHybridExpAt S P k A

/-! ## 7. HKDF-PRF hybrid games (`F_k`, `0 ≤ k ≤ N_spk_tot * N_send_tot`) -/

/-- State for the HKDF-PRF hybrid games `F_k`: augments `KeyIndState S` with a lazy random-function
table `prfCache` keyed on `(pairIdx, dhPrefix)`. -/
structure HndlPrfState (S : Setup) where
  base     : KeyIndState S
  prfCache : List ((Nat × Bytes) × DRKey)

@[expose] def HndlPrfState.empty (S : Setup) (secb : Bool) : HndlPrfState S :=
  { base := KeyIndState.empty S secb, prfCache := [] }

/-- Evaluates the lazy random function `prfCache` at `tag = (pairIdx, dhPrefix)`. -/
@[expose] def evalPrfCache (cache : List ((Nat × Bytes) × DRKey)) (tag : Nat × Bytes) :
    ProbComp (DRKey × List ((Nat × Bytes) × DRKey)) :=
  match cache.find? (fun (t, _) => t == tag) with
  | some (_, dk) => pure (dk, cache)
  | none => do
    let dk ← sampleDRKey96
    return (dk, (tag, dk) :: cache)

/-- Lifts a `StateT (KeyIndState S) ProbComp` computation to `StateT (HndlPrfState S) ProbComp`,
leaving `prfCache` unchanged. -/
@[expose] def liftKeyIndToPrf {S : Setup} {α : Type}
    (c : StateT (KeyIndState S) ProbComp α) : StateT (HndlPrfState S) ProbComp α := do
  let pst ← get
  let (a, base') ← liftM (c.run pst.base)
  set { pst with base := base' }
  return a

/-- Initiator step in HKDF-PRF hybrid `F_k` using pre-sampled `tbl : HndlTables S`. For honest
PQSPK bundles `b`, slots with `(pairFlatIdx S b sSlot).val < k` evaluate `evalPrfCache` on
`(idx.val, dhPrefix)` instead of `P.hkdfDerive96 (dhPrefix ++ tbl.randSs idx)`. -/
@[expose] def hndlPrfHybridInitiate (S : Setup) (P : Primitives) (k : Nat) (tbl : HndlTables S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) :
    StateT (HndlPrfState S) ProbComp KeyIndResponse := do
  let pst ← get
  let st := pst.base
  if st.sessions.any (fun e => e.sid == sid) then
    return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return .noneResp
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let ekASk := tbl.ekSks sSlot
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
  let (drKeyReal, kemCt, prfCache') ← match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
    | some b =>
      let idx := pairFlatIdx S b sSlot
      match P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) with
      | none => return .noneResp
      | some (_, ct) =>
        if idx.val < k then do
          let (dk, cache') ← liftM (evalPrfCache pst.prfCache (idx.val, dhPfx))
          pure (dk, ct, cache')
        else
          pure (P.hkdfDerive96 (dhPfx ++ tbl.randSs idx), ct, pst.prfCache)
    | none =>
      let kemCoins ← liftM sampleCoins32
      match P.kemEncaps bundle.pqspkB kemCoins with
      | none => return .noneResp
      | some (ss0, ct) =>
        pure (P.hkdfDerive96 (dhPfx ++ ss0), ct, pst.prfCache)
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid         := sid
    honestPeer  := honestPeer
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    fresh       := honestPeer.isSome
    drKeyReal   := drKeyReal
    drKeyRand   := drKeyReal
    hdr         := hdr
    tested      := false
  }
  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none    => liftM sampleDRKey96
  set ({
    base := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
    prfCache := prfCache' } : HndlPrfState S)
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none   => return .initUnfreshResp drKeyReal hdr

/-- Oracle handler for HKDF-PRF hybrid `F_k` parameterized by pre-sampled `tbl : HndlTables S`. -/
@[expose] def hndlPrfHybridImpl (S : Setup) (P : Primitives) (k : Nat) (tbl : HndlTables S) :
    QueryImpl (keyIndSpec S) (StateT (HndlPrfState S) ProbComp) := fun q => do
  let pst ← get
  let st := pst.base
  match q with
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then return .noneResp
    hndlPrfHybridInitiate S P k tbl (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then return .noneResp
    hndlPrfHybridInitiate S P k tbl (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvOPK.contains (kB.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val))
      | return .noneResp
    if oEntry.consumed then return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := some oEntry.opkSk
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
    let dhPfx := buildDhPrefix dh1 dh2 dh3 (some dh4)
    let (drKey, prfCache') ← match findHonestCtSlot S P tbl bIdx hdr.kemCt with
      | some s =>
        let idx := pairFlatIdx S bIdx s
        if idx.val < k then
          liftM (evalPrfCache pst.prfCache (idx.val, dhPfx))
        else
          pure (P.hkdfDerive96 (dhPfx ++ tbl.randSs idx), pst.prfCache)
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure (P.hkdfDerive96 (dhPfx ++ ss), pst.prfCache)
        | none => return .noneResp
    let opkEntries' := st.opkEntries.map (fun (idx, e) =>
      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    let stMid : KeyIndState S := { st with
      opkEntries       := opkEntries'
      usedRecvOPK      := (kB.val, j.val, o.val) :: st.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    let ((), stFinal) ← liftM ((recordKeyIndResp S P {
      sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }).run stMid)
    set ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S)
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := none
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dhPfx := buildDhPrefix dh1 dh2 dh3 none
    let (drKey, prfCache') ← match findHonestCtSlot S P tbl bIdx hdr.kemCt with
      | some s =>
        let idx := pairFlatIdx S bIdx s
        if idx.val < k then
          liftM (evalPrfCache pst.prfCache (idx.val, dhPfx))
        else
          pure (P.hkdfDerive96 (dhPfx ++ tbl.randSs idx), pst.prfCache)
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure (P.hkdfDerive96 (dhPfx ++ ss), pst.prfCache)
        | none => return .noneResp
    let stMid : KeyIndState S := { st with
      usedRecvNoOPK    := (kB.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    let ((), stFinal) ← liftM ((recordKeyIndResp S P {
      sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }).run stMid)
    set ({ base := stFinal, prfCache := prfCache' } : HndlPrfState S)
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | q => liftKeyIndToPrf (hndlKemHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q)

/-- Body of HKDF-PRF hybrid `F_k` for a fixed table `tbl` (aborts with a uniform coin on
`badHndlTable P tbl`). -/
@[expose] def hndlPrfHybridExpAt (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) (tbl : HndlTables S) : ProbComp Bool :=
  if badHndlTable P tbl then
    $ᵗ Bool
  else do
    let secb ← $ᵗ Bool
    let initSt := HndlPrfState.empty S secb
    let impl :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
        hndlPrfHybridImpl S P k tbl
    let (b', finalSt) ← (simulateQ impl A.run).run initSt
    if !allTestedCleanHndl P finalSt.base then
      $ᵗ Bool
    else
      return (b' == secb)

/-- HKDF-PRF hybrid experiment `F_k` (`0 ≤ k ≤ S.N_spk_tot * S.N_send_tot`). -/
@[expose] def hndlPrfHybridExp (S : Setup) (P : Primitives) (k : Nat)
    (A : KeyIndAdversary S) : ProbComp Bool :=
  sampleHndlTables S P >>= hndlPrfHybridExpAt S P k A

end Computational.Proofs.Hndl.Pqxdh.HybridsDefs
