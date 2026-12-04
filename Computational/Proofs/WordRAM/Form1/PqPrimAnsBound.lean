/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.ReductionDsl.Spec.SortCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import

/-!
# Word-length bounds on the PQXDH primitive answers (`PqPrimAnsBound`, lane ADV)

Untrusted, proofs only. Discharges the `hd` / `himpl` answer-membership side conditions of the
cap-transfer lemmas (`QueryCapTransfer*.lean`) for the PQXDH primitive interface `pqPrimIface`
(and the primitive / sign / DDH tags of `pqSigAndDdhIface`) at the answer predicate
`fsWordAg w I Bg` (`(I.cod g).wordCodec w` bit length `≤ Bg g`).

The prim codomains are `pbytes` (`List UInt8`, unbounded at the type level), so the bound comes
from the byte-length laws of `CryptoWellFormedPrimitivesδ P`.

* `CodShort g v`: the byte components of a decoded answer `v` at tag `g` have at most their
  nominal lengths (`32` / `64` / `1568` / `3168`).
* `primCap w g`: explicit bit cap at tag `g` (`w` at the `bool` tags, `a·w + 9·bytes` elsewhere).
* `encode_le_primCap`: `CodShort g v → |encode_w v| ≤ primCap w g`.
* `codShort_primVal`: the honest answers `PTag.dec g x (primVal P (g.enc x))` are `CodShort`
  under `CryptoWellFormedPrimitivesδ P` (`himpl`).
* `codShort_default`: the `capQ₀` default answers are `CodShort` (`hd`).
* `primCap_le`: with `12·w ≤ nAns` and `2^16 ≤ nAns`, every non-`bool` cap is `≤ nAns`, so
  `primCap w g ≤ primBg w nAns g` / `sigBg w nAns g` (L5's per-tag caps).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec wordsFor packBits wordBits)
open ReductionDsl (Ty SigCodec atomicSig PB drKeyT drKeyV PTag pqAtomicSig pqPrimIface
  pqSigAndDdhIface)
open SignalPqxdh (Primitives Bytes PrimQuery primSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal)

namespace Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

/-! ## 1. Bit lengths of the word codec on `pbytes` -/

/-- The `List UInt8` carrier codec of `pbytes` emits `9` bits per byte plus a terminator. -/
theorem bytes_encode_length : ∀ l : List UInt8,
    (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) l).length = 9 * l.length + 1
  | [] => by simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]
  | a :: l => by
    have ih := bytes_encode_length l
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append] at ih ⊢
    simp only [List.length_ofFn] at ih ⊢
    omega

theorem wordsFor_mul_add_one_le {w : Nat} (hw : 0 < w) (n : Nat) :
    wordsFor w n * w + 1 ≤ n + w := by
  unfold wordsFor
  split_ifs with h
  · omega
  have := Nat.div_mul_le_self (n + w - 1) w
  omega

/-- Bit length of the word codec = (number of words) · `w`. -/
theorem wordCodec_length {w : Nat} (hw : 0 < w) (t : Ty pqAtomicSig) (v : t.denote) :
    (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w := by
  change ((t.wordEnc (max w 1) v).flatMap (wordBits (max w 1))).length = _
  rw [Nat.max_eq_left hw, List.length_flatMap]
  simp [Computational.Proofs.WordRAM.DslWordCodecProofs.wordBits_length]

theorem pb_wordEnc_length {w : Nat} (hw : 0 < w) (k : ℕ+)
    (l : (PB (ℓ := 0) (Pt := Empty) k).denote) :
    ((PB (ℓ := 0) (Pt := Empty) k).wordEnc w l).length =
      1 + wordsFor w (9 * List.length (α := UInt8) l + 1) := by
  have h : ((SigCodec.codec (S := pqAtomicSig) (.pbytes k)).encode l).length =
      9 * List.length (α := UInt8) l + 1 := bytes_encode_length l
  simp only [Ty.wordEnc, List.length_cons,
    Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw, h]
  omega

/-- A `pbytes` value of at most `B` bytes takes at most `2·w + 9·B` bits. -/
theorem pb_bits_le {w : Nat} (hw : 0 < w) (k : ℕ+) (l : (PB (ℓ := 0) (Pt := Empty) k).denote)
    (B : Nat) (hl : List.length (α := UInt8) l ≤ B) :
    ((PB (ℓ := 0) (Pt := Empty) k).wordEnc w l).length * w ≤ 2 * w + 9 * B := by
  rw [pb_wordEnc_length hw, Nat.add_mul, Nat.one_mul]
  have := wordsFor_mul_add_one_le hw (9 * List.length (α := UInt8) l + 1)
  omega

/-! ## 2. Short answers and the per-tag caps -/

/-- **Short decoded answers**: the byte components of `v` have at most their nominal lengths. -/
@[expose] def CodShort : (g : PTag) → (PTag.cod (ℓ := 0) (Pt := Empty) g).denote → Prop
  | .x25519, v => List.length (α := UInt8) v ≤ 32
  | .x25519Base, v => List.length (α := UInt8) v ≤ 32
  | .pow8, v => List.length (α := UInt8) v ≤ 32
  | .sigPkGen, v => List.length (α := UInt8) v ≤ 32
  | .isCanonical, _ => True
  | .sigVerify _, _ => True
  | .sigSign _, v => List.length (α := UInt8) v ≤ 64
  | .kemKeyGen, v =>
      List.length (α := UInt8) v.1 ≤ 1568 ∧ List.length (α := UInt8) v.2 ≤ 3168
  | .kemEncaps, v => ∀ p : Bytes × Bytes, v = some p → p.1.length ≤ 32 ∧ p.2.length ≤ 1568
  | .kemDecaps, v => ∀ s : Bytes, v = some s → s.length ≤ 32
  | .hkdfDerive96 _, v =>
      List.length (α := UInt8) v.1 ≤ 32 ∧ List.length (α := UInt8) v.2.1 ≤ 32 ∧
        List.length (α := UInt8) v.2.2 ≤ 32

/-- **Per-tag bit caps** of the primitive answers. -/
@[expose] def primCap (w : Nat) : PTag → Nat
  | .x25519 | .x25519Base | .pow8 | .sigPkGen => 2 * w + 288
  | .isCanonical | .sigVerify _ => w
  | .sigSign _ => 2 * w + 576
  | .kemKeyGen => 4 * w + 42624
  | .kemEncaps => 5 * w + 14400
  | .kemDecaps => 3 * w + 288
  | .hkdfDerive96 _ => 6 * w + 864

theorem bool_bits (w : Nat) (v : (Ty.bool : Ty pqAtomicSig).denote) :
    ((Ty.bool : Ty pqAtomicSig).wordEnc w v).length * w = w := by
  simp [Ty.wordEnc]

/-- **Bit bound from shortness.** -/
theorem encode_le_primCap {w : Nat} (hw : 0 < w) (g : PTag)
    (v : (PTag.cod (ℓ := 0) (Pt := Empty) g).denote) (hv : CodShort g v) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w) v).length ≤ primCap w g := by
  rw [wordCodec_length hw]
  cases g with
  | x25519 => exact pb_bits_le hw 32 v 32 hv
  | x25519Base => exact pb_bits_le hw 32 v 32 hv
  | pow8 => exact pb_bits_le hw 32 v 32 hv
  | sigPkGen => exact pb_bits_le hw 32 v 32 hv
  | isCanonical => exact (bool_bits w v).le
  | sigVerify m => exact (bool_bits w v).le
  | sigSign m => exact pb_bits_le hw 64 v 64 hv
  | kemKeyGen =>
    obtain ⟨a, b⟩ := v
    obtain ⟨ha, hb⟩ := hv
    have h1 := pb_bits_le hw 1568 a 1568 ha
    have h2 := pb_bits_le hw 3168 b 3168 hb
    simp only [Ty.wordEnc, List.length_append] at h1 h2 ⊢
    simp only [primCap]
    rw [Nat.add_mul]
    omega
  | kemEncaps =>
    rcases v with _ | ⟨a, b⟩
    · simp [Ty.wordEnc, primCap]; omega
    · obtain ⟨ha, hb⟩ := hv (a, b) rfl
      have h1 := pb_bits_le hw 32 a 32 ha
      have h2 := pb_bits_le hw 1568 b 1568 hb
      simp only [Ty.wordEnc, List.length_append, List.length_cons] at h1 h2 ⊢
      simp only [primCap]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | kemDecaps =>
    rcases v with _ | s
    · simp [Ty.wordEnc, primCap]; omega
    · have h1 := pb_bits_le hw 32 s 32 (hv s rfl)
      simp only [Ty.wordEnc, List.length_cons] at h1 ⊢
      simp only [primCap]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | hkdfDerive96 m =>
    obtain ⟨a, b, c⟩ := v
    obtain ⟨ha, hb, hc⟩ := hv
    have h1 := pb_bits_le hw 32 a 32 ha
    have h2 := pb_bits_le hw 32 b 32 hb
    have h3 := pb_bits_le hw 32 c 32 hc
    simp only [Ty.wordEnc, List.length_append] at h1 h2 h3 ⊢
    simp only [primCap]
    rw [Nat.add_mul, Nat.add_mul]
    omega

/-! ## 3. Honest answers are short (`himpl`) -/

theorem sigSign_length {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (sk msg r : Bytes) : (P.sigSign sk msg r).length = 64 := by
  have hv := hP.sig_corr sk msg r
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold SignalPqxdh.xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

theorem hkdfDerive96_lengths {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (secrets : Bytes) :
    (P.hkdfDerive96 secrets).rootKey.length = 32 ∧
    (P.hkdfDerive96 secrets).chainKey.length = 32 ∧
    (P.hkdfDerive96 secrets).pqrKey.length = 32 := by
  rw [hP.hkdfDerive96_eq_ref]
  simp [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

/-- **`himpl` core**: the honest primitive answers are short. -/
theorem codShort_primVal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (g : PTag) (x : (PTag.dom (ℓ := 0) (Pt := Empty) g).denote) :
    CodShort g (PTag.dec (ℓ := 0) (Pt := Empty) g x
      (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x))) := by
  cases g with
  | x25519 => obtain ⟨a, b⟩ := x; exact (hP.x25519_len a b).le
  | x25519Base => exact (hP.x25519Base_len x).le
  | pow8 => exact (hP.pow8_len x).le
  | sigPkGen =>
    show (P.sigPkGen x).length ≤ 32
    rw [hP.sigPkGen_eq_x25519Base]; exact (hP.x25519Base_len x).le
  | isCanonical => trivial
  | sigVerify m => trivial
  | sigSign m => obtain ⟨a, b, c⟩ := x; exact (sigSign_length hP a b c).le
  | kemKeyGen =>
    have h := hP.kemKeyGen_valid x
    exact ⟨h.1.le, h.2.le⟩
  | kemEncaps =>
    obtain ⟨pk, r⟩ := x
    intro p hp
    have h := hP.kemEncaps_len pk r p.1 p.2 hp
    exact ⟨h.1.le, h.2.le⟩
  | kemDecaps =>
    obtain ⟨sk, ct⟩ := x
    intro s hs
    exact (hP.kemDecaps_len sk ct s hs).le
  | hkdfDerive96 m =>
    have h := hkdfDerive96_lengths hP x
    exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- **`himpl` core, bit form.** -/
theorem primVal_encode_le {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    {w : Nat} (hw : 0 < w) (g : PTag) (x : (pqPrimIface.dom g).denote) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w)
      (pqPrimIface.dec g x (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x)))).length ≤
        primCap w g :=
  encode_le_primCap hw g _ (codShort_primVal hP g x)

/-! ## 4. Default answers are short (`hd`) -/

/-- **`hd` core**: the `capQ₀` default answer (`instInhabitedPrimSpecRange`) is short. -/
theorem codShort_default (g : PTag) (x : (PTag.dom (ℓ := 0) (Pt := Empty) g).denote) :
    CodShort g (PTag.dec (ℓ := 0) (Pt := Empty) g x
      (default : primSpec.Range (PTag.enc (ℓ := 0) (Pt := Empty) g x))) := by
  cases g <;> (try obtain ⟨_, _⟩ := x) <;> (try obtain ⟨_, _, _⟩ := x) <;>
    first
    | trivial
    | exact Nat.zero_le _
    | exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | (intro _ h; cases h)

theorem default_encode_le {w : Nat} (hw : 0 < w) (g : PTag) (x : (pqPrimIface.dom g).denote) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w)
      (pqPrimIface.dec g x
        (default : primSpec.Range (PTag.enc (ℓ := 0) (Pt := Empty) g x)))).length ≤
        primCap w g :=
  encode_le_primCap hw g _ (codShort_default g x)

/-! ## 5. The caps fit `nAns` -/

/-- Every non-`bool` cap is at most `nAns` once `12·w ≤ nAns` and `2^16 ≤ nAns`. -/
theorem primCap_le {w nAns : Nat} (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ nAns := by
  cases g <;> simp only [primCap] <;> omega

/-- The bool tags have cap exactly `w`. -/
theorem primCap_isCanonical (w : Nat) : primCap w .isCanonical = w := rfl
theorem primCap_sigVerify (w : Nat) (m : ℕ+) : primCap w (.sigVerify m) = w := rfl

/-- Sign-oracle answers (`pqSigAndDdhIface`, tag `.inr (.inl m)`, codomain `PB 64`) of at most
`64` bytes take at most `2·w + 576 ≤ nAns` bits. -/
theorem sig_encode_le {w : Nat} (hw : 0 < w) (m : ℕ+)
    (v : (pqSigAndDdhIface.cod (.inr (.inl m))).denote) (hv : List.length (α := UInt8) v ≤ 64) :
    (@BitCodec.encode _ ((pqSigAndDdhIface.cod (.inr (.inl m))).wordCodec w) v).length ≤
      2 * w + 576 := by
  rw [wordCodec_length hw]
  exact pb_bits_le hw 64 v 64 hv

/-- DDH answers (tag `.inr (.inr ())`, codomain `bool`) take exactly one word. -/
theorem ddh_encode_le {w : Nat} (hw : 0 < w)
    (v : (pqSigAndDdhIface.cod (.inr (.inr ()))).denote) :
    (@BitCodec.encode _ ((pqSigAndDdhIface.cod (.inr (.inr ()))).wordCodec w) v).length ≤ w := by
  rw [wordCodec_length hw]
  exact (bool_bits w v).le

end Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
