/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc in statements
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import Sat/Shp in statements
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import SetupFits32
import Computational.Proofs.WordRAM.Compile.DescBits

/-!
# `NatRange.Sat` of raw `KeyInd` query/response values from a native-encoding length bound

**Not trusted.**

* `codecShp N t`: per-leaf caps — `Fin` leaves `(500, 2 ^ 17)`, every other base leaf
  `(N / 288 + 1, N)`, list lengths and `nat` leaves `N`.
* `sat_keyIndQ_of_encode_le` / `sat_keyIndR_of_encode_le`: if the native `BitCodec` encoding of
  the decoded `KeyIndQuery` / `KeyIndResponse` has length `≤ N` (`2 ^ 12 ≤ N`), then the raw atomic
  DSL value satisfies `Sat (aEnc ℓ Pt) _ (codecShp N _)`.

The decoders `keyIndQdec` / `keyIndRdec` copy every raw leaf into the native value, and the native
codecs concatenate the field encodings, so each `PB w` leaf of byte length `x` contributes
`9 x + 1 ≤ N` bits; hence its block count `⌈x / w⌉ ≤ ⌈x / 32⌉ ≤ N / 288 + 1` (all widths `≥ 32`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat

open _root_.MainSecurity (BitCodec natToBits)
open _root_.ReductionDsl (Sig Ty AtomicSort atomicSig bits bundleT hdrT drKeyT sidT dhSecretsT
  bundleOfV hdrOfV drKeyOfV sidOfV)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pb_encode_length)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_bits bits_mono bits_two_pow)

/-! ## 1. Shapes -/

/-- Per-sort leaf caps: `Fin` leaves `(500, 2 ^ 17)`, every other sort `(N / 288 + 1, N)`. -/
@[expose] def baseCap (N : ℕ) : AtomicSort → ℕ × ℕ
  | .fin _ => (500, 2 ^ 17)
  | .pbytes _ | .pu32 | .bytes _ | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => (N / 288 + 1, N)

/-- Codec shape: `baseCap N` at every base leaf, `N` at `nat` leaves and list lengths. -/
@[expose] def codecShp {ℓ : ℕ} {Pt : Type} (N : ℕ) : (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base b => baseCap N b
  | .unit => ()
  | .bool => ()
  | .nat => (N : ℕ)
  | .opt t => codecShp N t
  | .prod t u => (codecShp N t, codecShp N u)
  | .sum t u => (codecShp N t, codecShp N u)
  | .list t => ((N : ℕ), codecShp N t)
  | .tbl t => codecShp N t

/-! ## 2. Leaf lemmas -/

section Leaves

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem encode_nat_len (v : ℕ) :
    (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
  change (((natToBits v).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem sat_fin (N : ℕ) {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    Sat (aEnc ℓ Pt) (.base (AtomicSort.fin M)) (codecShp (ℓ := ℓ) (Pt := Pt) N _) i := by
  have hb : bits i.val ≤ 33 := by
    have := bits_mono (Nat.le_of_lt (lt_of_lt_of_le i.isLt hM))
    rw [bits_two_pow] at this
    exact this
  have hl := natToBits_length_le_bits i.val
  refine ⟨?_, ?_⟩
  · change max 1 (bits i.val) ≤ 500
    omega
  · change (BitCodec.encode i.val).length ≤ 2 ^ 17
    rw [encode_nat_len]
    omega

theorem sat_pb {N : ℕ} (w : ℕ+) (hw : 32 ≤ (w : ℕ)) (x : List UInt8)
    (h : 9 * x.length + 1 ≤ N) :
    Sat (aEnc ℓ Pt) (.base (AtomicSort.pbytes w)) (codecShp (ℓ := ℓ) (Pt := Pt) N _) x := by
  refine ⟨?_, ?_⟩
  · change (x.length + (w : ℕ) - 1) / (w : ℕ) ≤ N / 288 + 1
    have hq : 32 * (N / 288) ≤ (w : ℕ) * (N / 288) := Nat.mul_le_mul_right _ hw
    have hw0 : 0 < (w : ℕ) := w.pos
    rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hw0]
    have : (N / 288 + 1 + 1) * (w : ℕ) = (w : ℕ) * (N / 288) + 2 * (w : ℕ) := by ring
    rw [this]
    omega
  · change (aEnc ℓ Pt (AtomicSort.pbytes w) x).length ≤ N
    rw [pb_encode_length]
    exact h

theorem sat_pu32 {N : ℕ} (hN : 2 ^ 12 ≤ N) (x : UInt32) :
    Sat (aEnc ℓ Pt) (.base AtomicSort.pu32) (codecShp (ℓ := ℓ) (Pt := Pt) N _) x := by
  refine ⟨?_, ?_⟩
  · change 1 ≤ N / 288 + 1
    omega
  · change (BitCodec.encode x.toBitVec).length ≤ N
    change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length ≤ N
    rw [List.length_ofFn]
    omega

theorem sat_bytes {N : ℕ} (w : ℕ+) (hw : 32 ≤ (w : ℕ)) (x : List UInt8)
    (h : (BitCodec.encode x).length ≤ N) :
    Sat (aEnc ℓ Pt) (.base (AtomicSort.pbytes w)) (codecShp (ℓ := ℓ) (Pt := Pt) N _) x := by
  rw [bytes_encode_length] at h
  exact sat_pb w hw x h

end Leaves

/-! ## 3. Record lemmas -/

section Records

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sat_bundle {N : ℕ} (hN : 2 ^ 12 ≤ N) (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (bundleOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) bundleT (codecShp N _) v := by
  rcases v with ⟨a, b, c, d, e, f, g, k⟩
  have h' : (BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++ BitCodec.encode d ++
      BitCodec.encode e ++ BitCodec.encode f ++ BitCodec.encode g ++ BitCodec.encode k).length
      ≤ N := h
  simp only [List.length_append] at h'
  refine ⟨sat_bytes 32 (by norm_num) a (by omega), sat_pu32 hN b,
    sat_bytes 32 (by norm_num) c (by omega), sat_bytes 64 (by norm_num) d (by omega), ?_,
    sat_pu32 hN f, sat_bytes 1568 (by norm_num) g (by omega),
    sat_bytes 64 (by norm_num) k (by omega)⟩
  rcases e with _ | ⟨p, q⟩
  · trivial
  · have he : (BitCodec.encode (some (p, q))).length =
        (BitCodec.encode p).length + (BitCodec.encode q).length + 1 := by
      change (true :: (BitCodec.encode p ++ BitCodec.encode q)).length = _
      simp only [List.length_cons, List.length_append]
    exact ⟨sat_pu32 hN p, sat_bytes 32 (by norm_num) q (by omega)⟩

theorem sat_hdr {N : ℕ} (hN : 2 ^ 12 ≤ N) (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (hdrOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) hdrT (codecShp N _) v := by
  rcases v with ⟨a, b, c, d, e, f⟩
  have h' : (BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++ BitCodec.encode d ++
      BitCodec.encode e ++ BitCodec.encode f).length ≤ N := h
  simp only [List.length_append] at h'
  refine ⟨sat_bytes 32 (by norm_num) a (by omega), sat_bytes 32 (by norm_num) b (by omega),
    sat_pu32 hN c, ?_, sat_pu32 hN e, sat_bytes 1568 (by norm_num) f (by omega)⟩
  rcases d with _ | p
  · trivial
  · exact sat_pu32 hN p

theorem sat_drKey {N : ℕ} (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (drKeyOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) drKeyT (codecShp N _) v := by
  rcases v with ⟨a, b, c⟩
  have h' : (BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c).length ≤ N := h
  simp only [List.length_append] at h'
  exact ⟨sat_bytes 32 (by norm_num) a (by omega), sat_bytes 32 (by norm_num) b (by omega),
    sat_bytes 32 (by norm_num) c (by omega)⟩

theorem sat_sid {S : SignalPqxdh.Setup} (hS : SignalPqxdh.SetupFits32 S) (N : ℕ)
    (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    Sat (aEnc ℓ Pt) (sidT S) (codecShp N _) v := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases v with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendOpk i⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendNoOpk i⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hOpk o⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hNoOpk l⟩

theorem encode_list_bytes_ge : ∀ l : List (List UInt8),
    l.length ≤ (BitCodec.encode l).length ∧
      ∀ x ∈ l, (BitCodec.encode x).length ≤ (BitCodec.encode l).length
  | [] => ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := encode_list_bytes_ge l
    have he : (BitCodec.encode (a :: l)).length =
        (BitCodec.encode a).length + (BitCodec.encode l).length + 1 := by
      change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
      simp only [List.length_cons, List.length_append]
    rw [he]
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih2 x hx
      omega

theorem sat_list32 {N : ℕ} (l : List (List UInt8)) (h : (BitCodec.encode l).length ≤ N) :
    Sat (aEnc ℓ Pt) (.list (_root_.ReductionDsl.PB 32)) (codecShp N _) l := by
  obtain ⟨h1, h2⟩ := encode_list_bytes_ge l
  exact ⟨show l.length ≤ N by omega, fun x hx => sat_bytes 32 (by norm_num) x (le_trans (h2 x hx) h)⟩

end Records

/-! ## 4. Main lemmas -/

theorem sat_keyIndQ_of_encode_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : SignalPqxdh.Setup}
    (hS : SignalPqxdh.SetupFits32 S) {N : ℕ} (hN : 2 ^ 12 ≤ N)
    (kq : (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote)
    (h : (BitCodec.encode (_root_.ReductionDsl.keyIndQdec kq)).length ≤ N) :
    Sat (aEnc ℓ Pt) _ (codecShp N _) kq := by
  have hS' := hS
  rcases hS' with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases kq with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ | ⟨k, j, o, hd⟩ |
    ⟨k, j, l, hd⟩ | sid | sec | ⟨⟩ | sid | sk | ⟨u, j⟩
  · exact sat_fin N hId u
  · exact sat_fin N hId u
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j⟩
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j, sat_fin N hOpk o⟩
  · have h' : (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) b)).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_fin N hId u, sat_fin N hSendOpk i, sat_bundle hN b (by omega)⟩
  · have h' : (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) b)).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_fin N hId u, sat_fin N hSendNoOpk i, sat_bundle hN b (by omega)⟩
  · have h' : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) hd)).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hOpk o, sat_hdr hN hd (by omega)⟩
  · have h' : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) hd)).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hNoOpk l, sat_hdr hN hd (by omega)⟩
  · exact sat_sid hS N sid
  · have h' : (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sec).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_bytes 192 (by norm_num) sec (by omega)
  · trivial
  · exact sat_sid hS N sid
  · have h' : (BitCodec.encode (12 : ℕ) ++ BitCodec.encode sk).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_bytes 32 (by norm_num) sk (by omega)
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j⟩

theorem sat_keyIndR_of_encode_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : 2 ^ 12 ≤ N)
    (kr : (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (_root_.ReductionDsl.keyIndRdec kr)).length ≤ N) :
    Sat (aEnc ℓ Pt) _ (codecShp N _) kr := by
  rcases kr with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ | bd | hd | ⟨dk, hd⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · trivial
  · have h' : (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_bytes 32 (by norm_num) a (by omega), sat_bytes 32 (by norm_num) b (by omega)⟩
  · have h' : (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_bytes 32 (by norm_num) pk (by omega)
  · have h' : (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_bytes 32 (by norm_num) a (by omega), sat_bytes 32 (by norm_num) b (by omega)⟩
  · have h' : (BitCodec.encode (4 : ℕ) ++
        BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) bd)).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_bundle hN bd (by omega)
  · have h' : (BitCodec.encode (5 : ℕ) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) hd)).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_hdr hN hd (by omega)
  · have h' : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) hd)).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_drKey dk (by omega), sat_hdr hN hd (by omega)⟩
  · trivial
  · have h' : (BitCodec.encode (8 : ℕ) ++
        BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk)).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_drKey dk (by omega)
  · have h' : (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
        BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ N := h
    simp only [List.length_append] at h'
    exact ⟨sat_list32 l1 (by omega), sat_list32 l2 (by omega), sat_list32 l3 (by omega),
      sat_list32 l4 (by omega)⟩
  · have h' : (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ N := h
    simp only [List.length_append] at h'
    exact sat_bytes 32 (by norm_num) sk (by omega)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
