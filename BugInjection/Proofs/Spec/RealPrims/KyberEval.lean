/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber

/-!
# Computable Bounded-Fuel Evaluators for Round-3 CRYSTALS-Kyber-1024

Provides general `maxExtra`-bounded computable runners (`sampleNttBounded`, `sampleMatrixBounded`,
`kyber1024EncapsBounded`, `kyber1024DecapsBounded`, plus precomputed-matrix runners for repeated
encapsulation/decapsulation under a fixed keypair) and soundness theorems equating `some y` to the
`noncomputable` specifications `sampleNtt`, `kyber1024Encaps`, `kyber1024EncapsVec`,
`kyber1024Decaps`, and `kyber1024DecapsVec` (including both valid roundtrip `ct == c1' ++ c2'` and
implicit-rejection `ct != c1' ++ c2'` decapsulation).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.KyberEval

open CryptoGames.MLKEM
  (Poly Shake128MatrixTerminates Shake128SeedTerminates byteDecodeMod indCpaDecrypt
   indCpaEncryptWith kyber1024Decaps kyber1024DecapsVec kyber1024DecapsWith kyber1024Encaps
   kyber1024EncapsVec kyber1024EncapsWith mlkemQ parseRej12Candidates sampleMatrixWith sampleNtt
   shake128FirstBlocks toByteVec)
open CryptoGames.SHA3
  (keccakAbsorb keccakExtractRate keccakF1600 keccakSqueezeBlocks sha3_256List sha3_512List
   shake256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (arrayGetDFast_eq arrayOfFnFast arrayOfFnFast_eq forceArrayBV64 forceArrayBV64_eq forceListBV8
   forceListBV8_eq forceListNat forceListNat_eq keccakAbsorbFast keccakAbsorbFast_eq
   keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq sha3_256Fast sha3_256Fast_eq sha3_512Fast
   sha3_512Fast_eq shake256Fast shake256Fast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteDecodeModFast byteDecodeModFast_eq forceMatrix forceMatrix_eq forcePoly forcePoly_eq
   forcePolyList forcePolyList_eq forcePolyVec forcePolyVec_eq indCpaDecryptPrecomp
   indCpaDecryptPrecomp_eq indCpaEncryptPrecomp indCpaEncryptPrecomp_eq parseRej12CandidatesFast
   toByteVec_toList_of_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0 compKyberSs0_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber
  (kyberDecapsHybrid_eq kyberEncapsHybrid_eq)

/-! ## 1. General `maxExtra`-Bounded `SampleNTT` Runner & Soundness -/

private theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < mlkemQ then [d1] else []) ++
            (if d2 < mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem keccakExtractRate_21_length (s : Array (BitVec 64)) :
    (keccakExtractRate 21 s).length = 168 := by
  have hr : List.range 21 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := rfl
  unfold keccakExtractRate
  rw [hr]
  rfl

private theorem keccakSqueezeBlocks_21_length :
    ∀ (n : Nat) (s : Array (BitVec 64)), (keccakSqueezeBlocks 21 n s).length = 168 * n
  | 0, _ => rfl
  | 1, s => by simp [keccakSqueezeBlocks, keccakExtractRate_21_length]
  | n + 2, s => by
    simp only [keccakSqueezeBlocks, List.length_append, keccakExtractRate_21_length,
      keccakSqueezeBlocks_21_length (n + 1)]
    omega

private theorem keccakSqueezeBlocks_21_prefix :
    ∀ (m n : Nat) (s : Array (BitVec 64)), m ≤ n →
      ∃ tail, keccakSqueezeBlocks 21 n s = keccakSqueezeBlocks 21 m s ++ tail
  | 0, n, s, _ => ⟨keccakSqueezeBlocks 21 n s, rfl⟩
  | 1, 0, _, h => absurd h (by omega)
  | 1, 1, s, _ => ⟨[], by simp⟩
  | 1, n + 2, s, _ => ⟨keccakSqueezeBlocks 21 (n + 1) (keccakF1600 s), rfl⟩
  | m + 2, 0, _, h => absurd h (by omega)
  | m + 2, 1, _, h => absurd h (by omega)
  | m + 2, n + 2, s, h => by
    obtain ⟨tail, htail⟩ :=
      keccakSqueezeBlocks_21_prefix (m + 1) (n + 1) (keccakF1600 s) (by omega)
    exact ⟨tail, by simp only [keccakSqueezeBlocks, htail, List.append_assoc]⟩

private theorem toArray_append_getD_left {a b : List (BitVec 8)} {idx : Nat}
    (h : idx < a.length) :
    (a ++ b).toArray.getD idx 0#8 = a.toArray.getD idx 0#8 := by
  have hab : idx < a.length + b.length := by omega
  simp [Array.getD, h, hab, List.getElem_append_left h]

private theorem parseRej12Candidates_prefix {a b : List (BitVec 8)} {k : Nat}
    (ha_len : a.length = 3 * k) :
    ∃ rest, parseRej12Candidates (a ++ b) = parseRej12Candidates a ++ rest := by
  have hsa : a.toArray.size / 3 = k := by simp [ha_len]
  have hsab : (a ++ b).toArray.size / 3 = k + b.length / 3 := by simp [ha_len]; omega
  unfold parseRej12Candidates
  dsimp only
  rw [hsa, hsab, List.range_add, List.map_append, List.flatten_append]
  refine ⟨_, congrArg (· ++ _) (congrArg List.flatten (List.map_congr_left fun t ht => ?_))⟩
  have htk : t < k := List.mem_range.mp ht
  have h0 : 3 * t < a.length := by omega
  have h1 : 3 * t + 1 < a.length := by omega
  have h2 : 3 * t + 2 < a.length := by omega
  simp only [toArray_append_getD_left h0, toArray_append_getD_left h1, toArray_append_getD_left h2]

private theorem shake128_take_of_le (cap : Nat) {seed34 : List (BitVec 8)} {m n : Nat}
    (hmn : m ≤ n)
    (hge : cap ≤ (parseRej12Candidates (shake128FirstBlocks seed34 m)).length) :
    (parseRej12Candidates (shake128FirstBlocks seed34 n)).take cap =
      (parseRej12Candidates (shake128FirstBlocks seed34 m)).take cap := by
  unfold shake128FirstBlocks at hge ⊢
  set s0 := keccakAbsorb 21 0x1f#8 seed34
  obtain ⟨tail, htail⟩ := keccakSqueezeBlocks_21_prefix m n s0 hmn
  have hlen : (keccakSqueezeBlocks 21 m s0).length = 3 * (56 * m) := by
    rw [keccakSqueezeBlocks_21_length]; omega
  obtain ⟨rest, hrest⟩ := parseRej12Candidates_prefix (b := tail) hlen
  rw [htail, hrest, List.take_append_of_le_length hge]

theorem sampleNtt_eq_of_extra {seed34 : List (BitVec 8)} {extra : Nat}
    (hge : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).length) :
    sampleNtt seed34 =
      ((parseRej12Candidates (shake128FirstBlocks seed34 (extra + 3))).take 256).toArray ∧
    Shake128SeedTerminates seed34 := by
  have hterm : Shake128SeedTerminates seed34 := ⟨extra, hge⟩
  have hdite : sampleNtt seed34 =
      ((parseRej12Candidates
        (shake128FirstBlocks seed34 (Classical.choose hterm + 3))).take 256).toArray := by
    classical exact dite_eq_left_of_eq_true (eq_true hterm)
  refine ⟨?_, hterm⟩
  rw [hdite]
  apply congrArg List.toArray
  have hchoose := Classical.choose_spec hterm
  rcases Nat.le_total (Classical.choose hterm + 3) (extra + 3) with hle | hle
  · exact (shake128_take_of_le 256 hle hchoose).symm
  · exact shake128_take_of_le 256 hle hge

/-- Bounded-fuel `SampleNTT` search starting at `extra` additional SHAKE-128 blocks for up to
`fuel` attempts. -/
@[expose] def sampleNttFromStateBounded (s0 : Array (BitVec 64)) : Nat → Nat → Option Poly
  | _, 0 => none
  | extra, fuel + 1 =>
    forceListNat (parseRej12CandidatesFast (keccakSqueezeBlocksFast 21 (extra + 3) s0)) fun cs =>
    if 256 ≤ cs.length then
      some (Array.mk (cs.take 256))
    else
      sampleNttFromStateBounded s0 (extra + 1) fuel

/-- Computable bounded-fuel runner for FIPS 203 `SampleNTT`, trying `extra = 0, 1, ..., maxExtra`
(i.e. `3` up to `maxExtra + 3` SHAKE-128 blocks). -/
@[expose] def sampleNttBounded (maxExtra : Nat) (seed34 : List (BitVec 8)) : Option Poly :=
  forceArrayBV64 (keccakAbsorbFast 21 0x1f#8 seed34) fun s0 =>
  sampleNttFromStateBounded s0 0 (maxExtra + 1)

private theorem array_mk_eq_toArray {α : Type} (xs : List α) : Array.mk xs = xs.toArray := by
  apply Array.ext <;> simp

private theorem sampleNttFromStateBounded_sound {seed34 : List (BitVec 8)} :
    ∀ (extra fuel : Nat) {p : Poly},
      sampleNttFromStateBounded (keccakAbsorb 21 0x1f#8 seed34) extra fuel = some p →
      sampleNtt seed34 = p ∧ Shake128SeedTerminates seed34
  | _, 0, _, h => nomatch h
  | extra, fuel + 1, p, h => by
    unfold sampleNttFromStateBounded at h
    rw [forceListNat_eq, parseRej12CandidatesFast_eq, keccakSqueezeBlocksFast_eq] at h
    have hfb : keccakSqueezeBlocks 21 (extra + 3) (keccakAbsorb 21 0x1f#8 seed34) =
        shake128FirstBlocks seed34 (extra + 3) := rfl
    rw [hfb] at h
    split_ifs at h with hge
    · injection h with hp
      subst hp
      obtain ⟨heq, hterm⟩ := sampleNtt_eq_of_extra hge
      exact ⟨heq.trans (array_mk_eq_toArray _).symm, hterm⟩
    · exact sampleNttFromStateBounded_sound (extra + 1) fuel h

/-- Whenever `sampleNttBounded maxExtra seed34 = some p`, the noncomputable specification
`sampleNtt seed34` equals `p` and `Shake128SeedTerminates seed34` holds. -/
theorem sampleNtt_eq_of_bounded {maxExtra : Nat} {seed34 : List (BitVec 8)} {p : Poly}
    (h : sampleNttBounded maxExtra seed34 = some p) :
    sampleNtt seed34 = p ∧ Shake128SeedTerminates seed34 := by
  unfold sampleNttBounded at h
  rw [forceArrayBV64_eq, keccakAbsorbFast_eq] at h
  exact sampleNttFromStateBounded_sound 0 (maxExtra + 1) h

/-! ## 2. Bounded-Fuel Matrix Sampler & Soundness -/

@[expose] def sampleListBounded {α : Type} : List α → (α → Option Poly) → Option (List Poly)
  | [], _ => some []
  | x :: xs, f =>
    match f x, sampleListBounded xs f with
    | some p, some ps => forcePoly p fun p' => some (p' :: ps)
    | _, _ => none

private theorem sampleListBounded_sound {α : Type} :
    ∀ (xs : List α) (f : α → Option Poly) {ps : List Poly},
      sampleListBounded xs f = some ps →
      ∀ (g : α → Poly), (∀ x ∈ xs, ∀ p, f x = some p → g x = p) → ps = xs.map g
  | [], _, _, h, _, _ => by injection h with hp; exact hp.symm
  | x :: xs, f, ps, h, g, hg => by
    unfold sampleListBounded at h
    rcases hfx : f x with _ | p <;> rw [hfx] at h
    · cases h
    · rcases hxs : sampleListBounded xs f with _ | ps' <;> rw [hxs] at h
      · cases h
      · dsimp only at h
        rw [forcePoly_eq] at h
        injection h with hps
        subst hps
        have hp_eq := hg x List.mem_cons_self p hfx
        have hps'_eq := sampleListBounded_sound xs f hxs g
          (fun y hy q hfy => hg y (List.mem_cons_of_mem _ hy) q hfy)
        simp [hp_eq, hps'_eq]

private theorem sampleListBounded_mem_some {α : Type} :
    ∀ (xs : List α) (f : α → Option Poly) {ps : List Poly},
      sampleListBounded xs f = some ps → ∀ x ∈ xs, ∃ p, f x = some p
  | [], _, _, _, _, hm => nomatch hm
  | x :: xs, f, _, h, y, hy => by
    unfold sampleListBounded at h
    rcases hfx : f x with _ | p <;> rw [hfx] at h
    · cases h
    · rcases hxs : sampleListBounded xs f with _ | ps' <;> rw [hxs] at h
      · cases h
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨p, hfx⟩
        · exact sampleListBounded_mem_some xs f hxs y hy'

@[expose] def sampleMatRowsBounded (maxExtra k : Nat) (rho32 : List (BitVec 8)) (transpose : Bool) :
    List Nat → Option (List (Array Poly))
  | [] => some []
  | r :: rs =>
    let row? := sampleListBounded (List.range k) fun c =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNttBounded maxExtra (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
    match row?, sampleMatRowsBounded maxExtra k rho32 transpose rs with
    | some ps, some rows => forcePolyList ps fun ps' => some (Array.mk ps' :: rows)
    | _, _ => none

/-- Computable bounded-fuel `k × k` NTT matrix sampler (`sampleMatrixWith sampleNtt`). -/
@[expose] def sampleMatrixBounded (maxExtra k : Nat) (rho : List (BitVec 8)) (transpose : Bool) :
    Option (Array (Array Poly)) :=
  forceListBV8 (rho.take 32) fun rho32 =>
  match sampleMatRowsBounded maxExtra k rho32 transpose (List.range k) with
  | some rows => some (Array.mk rows)
  | none => none

private theorem sampleMatRowsBounded_sound (maxExtra k : Nat) (rho32 : List (BitVec 8))
    (transpose : Bool) :
    ∀ (rs : List Nat) {rows : List (Array Poly)},
      sampleMatRowsBounded maxExtra k rho32 transpose rs = some rows →
      rows =
        (rs.map fun r =>
          Array.ofFn (n := k) fun ⟨c, _⟩ =>
            let (i, j) := if transpose then (c, r) else (r, c)
            sampleNtt (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])) ∧
      (∀ r ∈ rs, ∀ c < k,
        let (i, j) := if transpose then (c, r) else (r, c)
        Shake128SeedTerminates (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))
  | [], _, h => by
    injection h with hr
    exact ⟨hr.symm, fun _ hm => nomatch hm⟩
  | r :: rs, _, h => by
    unfold sampleMatRowsBounded at h
    let f : Nat → Option Poly := fun c =>
      let (i, j) := if transpose then (c, r) else (r, c)
      sampleNttBounded maxExtra (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j])
    change (match sampleListBounded (List.range k) f,
        sampleMatRowsBounded maxExtra k rho32 transpose rs with
      | some ps, some rows' => forcePolyList ps fun ps' => some (Array.mk ps' :: rows')
      | _, _ => none) = _ at h
    rcases hrow : sampleListBounded (List.range k) f with _ | ps <;> rw [hrow] at h
    · cases h
    · rcases hrest : sampleMatRowsBounded maxExtra k rho32 transpose rs with _ | rows' <;>
        rw [hrest] at h
      · cases h
      · dsimp only at h
        rw [forcePolyList_eq] at h
        injection h with hrows
        subst hrows
        have hps_eq := sampleListBounded_sound (List.range k) f hrow
          (fun c =>
            let (i, j) := if transpose then (c, r) else (r, c)
            sampleNtt (rho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))
          (fun c _ p hfc => by
            dsimp only [f] at hfc ⊢
            cases transpose <;> exact (sampleNtt_eq_of_bounded hfc).1)
        obtain ⟨hrows'_eq, hterm_rest⟩ :=
          sampleMatRowsBounded_sound maxExtra k rho32 transpose rs hrest
        refine ⟨congrArg₂ List.cons ?_ hrows'_eq, ?_⟩
        · apply Array.ext
          · simp [hps_eq]
          · intro c hc1 hc2
            simp [hps_eq, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
        · intro r' hr' c hc
          rcases List.mem_cons.mp hr' with rfl | hr'_rs
          · obtain ⟨p, hfp⟩ :=
              sampleListBounded_mem_some (List.range k) f hrow c (List.mem_range.mpr hc)
            dsimp only [f] at hfp
            cases transpose <;> exact (sampleNtt_eq_of_bounded hfp).2
          · exact hterm_rest r' hr'_rs c hc

theorem sampleMatrix_eq_of_bounded {maxExtra k : Nat} {rho : List (BitVec 8)} {transpose : Bool}
    {mat : Array (Array Poly)}
    (h : sampleMatrixBounded maxExtra k rho transpose = some mat) :
    sampleMatrixWith sampleNtt k rho transpose = mat ∧
    Shake128MatrixTerminates rho k := by
  unfold sampleMatrixBounded at h
  rw [forceListBV8_eq] at h
  rcases hrows : sampleMatRowsBounded maxExtra k (rho.take 32) transpose (List.range k) with
    _ | rows <;> rw [hrows] at h
  · cases h
  · injection h with hmat
    subst hmat
    obtain ⟨hrows_eq, hterm⟩ :=
      sampleMatRowsBounded_sound maxExtra k (rho.take 32) transpose (List.range k) hrows
    refine ⟨?_, ?_⟩
    · unfold sampleMatrixWith
      apply Array.ext
      · simp [hrows_eq]
      · intro r hr1 hr2
        simp [hrows_eq, Array.getElem_ofFn, List.getElem_map, List.getElem_range]
    · unfold Shake128MatrixTerminates
      intro i j hi hj
      cases transpose with
      | false =>
        exact hterm i (List.mem_range.mpr hi) j hj
      | true =>
        exact hterm j (List.mem_range.mpr hj) i hi

/-! ## 3. Computable Bounded-Fuel `kyber1024Encaps` and `kyber1024Decaps` -/

/-- Default extra-block fuel (`6` extra SHAKE-128 blocks = `9` total blocks = `1512` bytes = `504`
12-bit candidates per `SampleNTT` call; failure probability `< 2^{-180}`). -/
abbrev defaultKyberFuel : Nat := 6

/-- Fast computable `kyber1024Encaps` runner given a precomputed `Aᵀ` matrix and `tHat` vector. -/
@[expose] def kyber1024EncapsPrecompFast (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (pk1568 rand32 : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  forceListBV8 (pk1568.take 1568) fun pk =>
  forceListBV8 (sha3_256Fast (rand32.take 32)) fun m =>
  forceListBV8 (sha3_256Fast pk) fun hPk =>
  forceListBV8 (sha3_512Fast (m ++ hPk)) fun kr =>
  let kBar := kr.take 32
  let r := (kr.drop 32).take 32
  let (c1, c2) := indCpaEncryptPrecomp 4 11 5 aTrans tHat m r
  forceListBV8 (c1 ++ c2) fun ct =>
  forceListBV8 (shake256Fast 32 (kBar ++ sha3_256Fast ct)) fun ss =>
  ((toByteVec 1568 ct).toList, (toByteVec 32 ss).toList)

/-- Computable bounded-fuel runner for `kyber1024Encaps`. -/
@[expose] def kyber1024EncapsBounded (maxExtra : Nat) (pk1568 rand32 : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  forceListBV8 (pk1568.take 1568) fun pk =>
  let rho := (pk.drop 1536).take 32
  match sampleMatrixBounded maxExtra 4 rho false with
  | none => none
  | some aTrans =>
    let tHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((pk.drop (384 * i)).take 384)
    some (kyber1024EncapsPrecompFast aTrans tHat pk rand32)

theorem kyber1024EncapsPrecompFast_eq (pk1568 rand32 : List (BitVec 8))
    (aTrans : Array (Array Poly)) (tHat : Array Poly)
    (ha : aTrans = sampleMatrixWith sampleNtt 4 (((pk1568.take 1568).drop 1536).take 32) false)
    (ht : tHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((pk1568.take 1568).drop (384 * i)).take 384)) :
    kyber1024EncapsPrecompFast aTrans tHat (pk1568.take 1568) rand32 =
      kyber1024Encaps pk1568 rand32 := by
  unfold kyber1024EncapsPrecompFast kyber1024Encaps kyber1024EncapsWith
  have htake : (pk1568.take 1568).take 1568 = pk1568.take 1568 := by
    rw [List.take_take, Nat.min_self]
  simp only [forceListBV8_eq, htake, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq]
  have henc := indCpaEncryptPrecomp_eq 4 11 5 (pk1568.take 1568)
    (sha3_256List (rand32.take 32))
    ((sha3_512List (sha3_256List (rand32.take 32) ++ sha3_256List (pk1568.take 1568))).drop 32 |>.take 32)
    aTrans tHat ha ht
  rw [henc]

/-- Soundness of `kyber1024EncapsBounded`: whenever it returns `some y`, `kyber1024Encaps` equals `y`. -/
theorem kyber1024Encaps_eq_of_bounded {maxExtra : Nat} {pk1568 rand32 : List (BitVec 8)}
    {y : List (BitVec 8) × List (BitVec 8)}
    (h : kyber1024EncapsBounded maxExtra pk1568 rand32 = some y) :
    kyber1024Encaps pk1568 rand32 = y := by
  unfold kyber1024EncapsBounded at h
  rw [forceListBV8_eq] at h
  dsimp only at h
  rcases hm : sampleMatrixBounded maxExtra 4 (((pk1568.take 1568).drop 1536).take 32) false with
    _ | aTrans <;> rw [hm] at h
  · cases h
  · injection h with hy
    subst hy
    have ha := (sampleMatrix_eq_of_bounded hm).1.symm
    have ht : (arrayOfFnFast 4 fun i =>
        byteDecodeModFast 12 (((pk1568.take 1568).drop (384 * i)).take 384)) =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((pk1568.take 1568).drop (384 * i)).take 384) := by
      rw [arrayOfFnFast_eq]
      congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
    exact (kyber1024EncapsPrecompFast_eq pk1568 rand32 aTrans _ ha ht).symm

/-- Soundness of `kyber1024EncapsBounded` lifted to `kyber1024EncapsVec` (`realPqxdhPrims.encaps`). -/
theorem kyber1024EncapsVec_eq_of_bounded {maxExtra : Nat}
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    {ct ss : List (BitVec 8)}
    (h : kyber1024EncapsBounded maxExtra pk.toList rand.toList = some (ct, ss)) :
    (kyber1024EncapsVec pk rand).1.toList = ct ∧
    (kyber1024EncapsVec pk rand).2.toList = ss := by
  have heq := kyber1024Encaps_eq_of_bounded h
  unfold kyber1024EncapsVec
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Fast computable `kyber1024Decaps` runner given precomputed `Aᵀ`, `tHat`, and `sHat` (handles
BOTH valid roundtrip ciphertexts `ct == c1' ++ c2'` and malformed implicit-rejection ciphertexts
`ct != c1' ++ c2'`). -/
@[expose] def kyber1024DecapsPrecompFast (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (sk3168 ct1568 : List (BitVec 8)) : List (BitVec 8) :=
  forceListBV8 ((sk3168.drop 3104).take 32) fun hPk =>
  forceListBV8 ((sk3168.drop 3136).take 32) fun z =>
  forceListBV8 (ct1568.take 1568) fun ct =>
  forceListBV8 (indCpaDecryptPrecomp 4 11 5 sHat ct) fun m' =>
  forceListBV8 (sha3_512Fast (m' ++ hPk)) fun kr =>
  let kBar' := kr.take 32
  let r' := (kr.drop 32).take 32
  forceListBV8 (shake256Fast 32 (z ++ ct)) fun kRejPre =>
  let (c1', c2') := indCpaEncryptPrecomp 4 11 5 aTrans tHat m' r'
  forceListBV8 (sha3_256Fast ct) fun hCt =>
  let ssGood := shake256Fast 32 (kBar' ++ hCt)
  let ssRej := shake256Fast 32 (kRejPre ++ hCt)
  let ss := if ct == c1' ++ c2' then ssGood else ssRej
  (toByteVec 32 ss).toList

/-- Computable bounded-fuel runner for `kyber1024Decaps` (both valid and implicit-rejecting `ct`). -/
@[expose] def kyber1024DecapsBounded (maxExtra : Nat) (sk3168 ct1568 : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  forceListBV8 (sk3168.take 1536) fun skPke =>
  forceListBV8 ((sk3168.drop 1536).take 1568) fun pk =>
  let rho := (pk.drop 1536).take 32
  match sampleMatrixBounded maxExtra 4 rho false with
  | none => none
  | some aTrans =>
    let tHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((pk.drop (384 * i)).take 384)
    let sHat := arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((skPke.drop (384 * i)).take 384)
    some (kyber1024DecapsPrecompFast aTrans tHat sHat sk3168 ct1568)

theorem kyber1024DecapsPrecompFast_eq (sk3168 ct1568 : List (BitVec 8))
    (aTrans : Array (Array Poly)) (tHat sHat : Array Poly)
    (ha : aTrans = sampleMatrixWith sampleNtt 4
      ((((sk3168.drop 1536).take 1568).drop 1536).take 32) false)
    (ht : tHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 ((((sk3168.drop 1536).take 1568).drop (384 * i)).take 384))
    (hs : sHat = Array.ofFn (n := 4) fun ⟨i, _⟩ =>
      byteDecodeMod 12 (((sk3168.take 1536).drop (384 * i)).take 384)) :
    kyber1024DecapsPrecompFast aTrans tHat sHat sk3168 ct1568 =
      kyber1024Decaps sk3168 ct1568 := by
  unfold kyber1024DecapsPrecompFast kyber1024Decaps kyber1024DecapsWith
  simp only [forceListBV8_eq, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq]
  rw [indCpaDecryptPrecomp_eq 4 11 5 (sk3168.take 1536) (ct1568.take 1568) sHat hs]
  have henc := indCpaEncryptPrecomp_eq 4 11 5 ((sk3168.drop 1536).take 1568)
    (indCpaDecrypt 4 11 5 (sk3168.take 1536) (ct1568.take 1568))
    ((sha3_512List (indCpaDecrypt 4 11 5 (sk3168.take 1536) (ct1568.take 1568) ++
      (sk3168.drop 3104).take 32)).drop 32 |>.take 32)
    aTrans tHat ha ht
  rw [henc]

/-- Soundness of `kyber1024DecapsBounded`: whenever it returns `some ss`, `kyber1024Decaps` equals `ss`. -/
theorem kyber1024Decaps_eq_of_bounded {maxExtra : Nat} {sk3168 ct1568 ss : List (BitVec 8)}
    (h : kyber1024DecapsBounded maxExtra sk3168 ct1568 = some ss) :
    kyber1024Decaps sk3168 ct1568 = ss := by
  unfold kyber1024DecapsBounded at h
  simp only [forceListBV8_eq] at h
  rcases hm : sampleMatrixBounded maxExtra 4
      ((((sk3168.drop 1536).take 1568).drop 1536).take 32) false with
    _ | aTrans <;> rw [hm] at h
  · cases h
  · injection h with hss
    subst hss
    have ha := (sampleMatrix_eq_of_bounded hm).1.symm
    have ht : (arrayOfFnFast 4 fun i =>
        byteDecodeModFast 12 ((((sk3168.drop 1536).take 1568).drop (384 * i)).take 384)) =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 ((((sk3168.drop 1536).take 1568).drop (384 * i)).take 384) := by
      rw [arrayOfFnFast_eq]; congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
    have hs : (arrayOfFnFast 4 fun i =>
        byteDecodeModFast 12 (((sk3168.take 1536).drop (384 * i)).take 384)) =
      Array.ofFn (n := 4) fun ⟨i, _⟩ =>
        byteDecodeMod 12 (((sk3168.take 1536).drop (384 * i)).take 384) := by
      rw [arrayOfFnFast_eq]; congr 1; funext ⟨i, _⟩; exact byteDecodeModFast_eq _ _
    exact (kyber1024DecapsPrecompFast_eq sk3168 ct1568 aTrans _ _ ha ht hs).symm

/-- Soundness of `kyber1024DecapsBounded` lifted to `kyber1024DecapsVec` (`realPqxdhPrims.decaps`). -/
theorem kyber1024DecapsVec_eq_of_bounded {maxExtra : Nat}
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    {ss : List (BitVec 8)}
    (h : kyber1024DecapsBounded maxExtra sk.toList ct.toList = some ss) :
    (kyber1024DecapsVec sk ct).toList = ss := by
  unfold kyber1024DecapsVec
  exact kyber1024Decaps_eq_of_bounded h

/-! ## 4. Certified Witness-Seed Re-exports & `< 1s` Kernel Smoke Check -/

private theorem compKyberE0_length : compKyberE0.length = 32 := by decide +kernel
private theorem compKyberSk_length : compKyberSk.length = 3168 := by decide +kernel

/-- Certified witness encapsulation & decapsulation on `(compKyberPk, compKyberSk, compKyberE0)`
from `CompHooks0RealKyber`. -/
theorem compKyberRow0_encaps_decaps :
    kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0) ∧
    kyber1024Decaps compKyberSk compKyberCt0 = compKyberSs0 := by
  have he := congrFun₂ kyberEncapsHybrid_eq
    ⟨compKyberPk, compKyberPk_length⟩ ⟨compKyberE0, compKyberE0_length⟩
  have hd := congrFun₂ kyberDecapsHybrid_eq
    ⟨compKyberSk, compKyberSk_length⟩ ⟨compKyberCt0, compKyberCt0_length⟩
  have he_lhs : Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid
      ⟨compKyberPk, compKyberPk_length⟩ ⟨compKyberE0, compKyberE0_length⟩ =
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩) := by
    unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid
    simp only [List.Vector.toList, beq_self_eq_true, ↓reduceIte]
  have hd_lhs : Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid
      ⟨compKyberSk, compKyberSk_length⟩ ⟨compKyberCt0, compKyberCt0_length⟩ =
      ⟨compKyberSs0, compKyberSs0_length⟩ := by
    unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid
    simp only [List.Vector.toList, beq_self_eq_true, ↓reduceIte]
    rfl
  rw [he_lhs] at he
  rw [hd_lhs] at hd
  have h1 : compKyberCt0 = (kyber1024Encaps compKyberPk compKyberE0).1 :=
    congrArg (fun p => p.1.toList) he
  have h2 : compKyberSs0 = (kyber1024Encaps compKyberPk compKyberE0).2 :=
    congrArg (fun p => p.2.toList) he
  have h3 : compKyberSs0 = kyber1024Decaps compKyberSk compKyberCt0 :=
    congrArg List.Vector.toList hd
  exact ⟨Prod.ext h1.symm h2.symm, h3.symm⟩

/-- Kernel-checked `< 1s` smoke verification of `sampleNttBounded` on a concrete 34-byte witness
seed (`compKyberPk` `ρ ‖ [0, 0]`). -/
theorem smoke_sampleNttBounded_witness_seed :
    (sampleNttBounded defaultKyberFuel
      (((compKyberPk.drop 1536).take 32) ++ [0#8, 0#8])).isSome = true := by
  decide +kernel

end Symbolic.BugInjection.Proofs.RealPrims.KyberEval
