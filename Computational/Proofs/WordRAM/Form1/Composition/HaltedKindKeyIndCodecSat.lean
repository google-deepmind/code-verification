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
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat

open _root_.MainSecurity (BitCodec natToBits)
open _root_.ReductionDsl (Ty AtomicSort atomicSig bits bundleT hdrT drKeyT sidT
  bundleOfV hdrOfV drKeyOfV)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pb_encode_length)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_bits bits_mono bits_two_pow)

/-- Per-sort leaf caps: `Fin` leaves `(500, 2 ^ 17)`, every other sort `(N / 288 + 1, N)`. -/
@[expose] def baseCap (N : ℕ) : AtomicSort → ℕ × ℕ
  | .fin _ => (500, 2 ^ 17)
  | .pbytes _ | .pu32 | .bytes _ | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
  | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => (N / 288 + 1, N)

/-- Codec shape: `baseCap N` at every base leaf, `N` at `nat` leaves and list lengths. -/
@[expose] def codecShp {ℓ : ℕ} {Pt : Type} (N : ℕ) : (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base b => baseCap N b
  | .unit | .bool => ()
  | .nat => (N : ℕ)
  | .opt t | .tbl t => codecShp N t
  | .prod t u | .sum t u => (codecShp N t, codecShp N u)
  | .list t => ((N : ℕ), codecShp N t)

section Leaves

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem appL {a b : List Bool} {N : ℕ} (h : (a ++ b).length ≤ N) : a.length ≤ N := by
  rw [List.length_append] at h; omega

private theorem appR {a b : List Bool} {N : ℕ} (h : (a ++ b).length ≤ N) : b.length ≤ N := by
  rw [List.length_append] at h; omega

theorem encode_nat_len (v : ℕ) :
    (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
  change (((natToBits v).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem sat_fin (N : ℕ) {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    Sat (aEnc ℓ Pt) (.base (AtomicSort.fin M)) (codecShp (ℓ := ℓ) (Pt := Pt) N _) i := by
  have hb := bits_mono (Nat.le_of_lt (lt_of_lt_of_le i.isLt hM))
  rw [bits_two_pow] at hb
  have hl := natToBits_length_le_bits i.val
  refine ⟨by change max 1 (bits i.val) ≤ 500; omega, ?_⟩
  change (BitCodec.encode i.val).length ≤ 2 ^ 17
  rw [encode_nat_len]; omega

theorem sat_pu32 {N : ℕ} (hN : 2 ^ 12 ≤ N) (x : UInt32) :
    Sat (aEnc ℓ Pt) (.base AtomicSort.pu32) (codecShp (ℓ := ℓ) (Pt := Pt) N _) x := by
  refine ⟨by change 1 ≤ N / 288 + 1; omega, ?_⟩
  change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length ≤ N
  rw [List.length_ofFn]; omega

private theorem sat_bytes {N : ℕ} (w : ℕ+) (x : List UInt8)
    (h : (BitCodec.encode x).length ≤ N) (hw : 32 ≤ (w : ℕ) := by decide) :
    Sat (aEnc ℓ Pt) (.base (AtomicSort.pbytes w)) (codecShp (ℓ := ℓ) (Pt := Pt) N _) x := by
  rw [bytes_encode_length] at h
  refine ⟨?_, by change (aEnc ℓ Pt (.pbytes w) x).length ≤ N; rw [pb_encode_length]; exact h⟩
  change (x.length + (w : ℕ) - 1) / (w : ℕ) ≤ N / 288 + 1
  have hq : 32 * (N / 288) ≤ (w : ℕ) * (N / 288) := Nat.mul_le_mul_right _ hw
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul w.pos]
  have : (N / 288 + 1 + 1) * (w : ℕ) = (w : ℕ) * (N / 288) + 2 * (w : ℕ) := by ring
  omega

private theorem sat_bundle {N : ℕ} (hN : 2 ^ 12 ≤ N) (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (bundleOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) bundleT (codecShp N _) v := by
  rcases v with ⟨a, b, c, d, e, f, g, k⟩
  have h1 := appL h; have h2 := appL h1; have h3 := appL h2; have h4 := appL h3
  have h5 := appL h4; have h6 := appL h5
  refine ⟨sat_bytes 32 a (appL h6), sat_pu32 hN b, sat_bytes 32 c (appR h5),
    sat_bytes 64 d (appR h4), ?_, sat_pu32 hN f, sat_bytes 1568 g (appR h1),
    sat_bytes 64 k (appR h)⟩
  rcases e with _ | ⟨p, q⟩
  · trivial
  · have he : (BitCodec.encode p ++ BitCodec.encode q).length ≤ N := by
      have := appR h3
      change (true :: (BitCodec.encode p ++ BitCodec.encode q)).length ≤ N at this
      simp only [List.length_cons] at this; omega
    exact ⟨sat_pu32 hN p, sat_bytes 32 q (appR he)⟩

private theorem sat_hdr {N : ℕ} (hN : 2 ^ 12 ≤ N) (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (hdrOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) hdrT (codecShp N _) v := by
  rcases v with ⟨a, b, c, d, e, f⟩
  have h1 := appL h; have h2 := appL h1; have h3 := appL h2; have h4 := appL h3
  refine ⟨sat_bytes 32 a (appL h4), sat_bytes 32 b (appR h4), sat_pu32 hN c, ?_,
    sat_pu32 hN e, sat_bytes 1568 f (appR h)⟩
  rcases d with _ | p
  · trivial
  · exact sat_pu32 hN p

private theorem sat_drKey {N : ℕ} (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (drKeyOfV v)).length ≤ N) :
    Sat (aEnc ℓ Pt) drKeyT (codecShp N _) v := by
  rcases v with ⟨a, b, c⟩
  exact ⟨sat_bytes 32 a (appL (appL h)), sat_bytes 32 b (appR (appL h)), sat_bytes 32 c (appR h)⟩

theorem sat_sid {S : SignalPqxdh.Setup} (hS : SignalPqxdh.SetupFits32 S) (N : ℕ)
    (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    Sat (aEnc ℓ Pt) (sidT S) (codecShp N _) v := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases v with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendOpk i⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendNoOpk i⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hOpk o⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hNoOpk l⟩

private theorem encode_list_bytes_ge : ∀ l : List (List UInt8),
    l.length ≤ (BitCodec.encode l).length ∧
      ∀ x ∈ l, (BitCodec.encode x).length ≤ (BitCodec.encode l).length
  | [] => ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := encode_list_bytes_ge l
    have he : (BitCodec.encode (a :: l)).length =
        (BitCodec.encode a).length + (BitCodec.encode l).length + 1 := by
      change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
      simp only [List.length_cons, List.length_append]
    refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih2 x hx; omega

private theorem sat_list32 {N : ℕ} (l : List (List UInt8)) (h : (BitCodec.encode l).length ≤ N) :
    Sat (aEnc ℓ Pt) (.list (_root_.ReductionDsl.PB 32)) (codecShp N _) l :=
  let ⟨h1, h2⟩ := encode_list_bytes_ge l
  ⟨h1.trans h, fun x hx => sat_bytes 32 x ((h2 x hx).trans h)⟩

end Leaves

theorem sat_keyIndQ_of_encode_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : SignalPqxdh.Setup}
    (hS : SignalPqxdh.SetupFits32 S) {N : ℕ} (hN : 2 ^ 12 ≤ N)
    (kq : (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote)
    (h : (BitCodec.encode (_root_.ReductionDsl.keyIndQdec kq)).length ≤ N) :
    Sat (aEnc ℓ Pt) _ (codecShp N _) kq := by
  have ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  rcases kq with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ | ⟨k, j, o, hd⟩ |
    ⟨k, j, l, hd⟩ | sid | sec | ⟨⟩ | sid | sk | ⟨u, j⟩
  · exact sat_fin N hId u
  · exact sat_fin N hId u
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j⟩
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j, sat_fin N hOpk o⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendOpk i, sat_bundle hN b (appR h)⟩
  · exact ⟨sat_fin N hId u, sat_fin N hSendNoOpk i, sat_bundle hN b (appR h)⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hOpk o, sat_hdr hN hd (appR h)⟩
  · exact ⟨sat_fin N hId k, sat_fin N hRecv j, sat_fin N hNoOpk l, sat_hdr hN hd (appR h)⟩
  · exact sat_sid hS N sid
  · exact sat_bytes 192 sec (appR h)
  · trivial
  · exact sat_sid hS N sid
  · exact sat_bytes 32 sk (appR h)
  · exact ⟨sat_fin N hId u, sat_fin N hRecv j⟩

theorem sat_keyIndR_of_encode_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {N : ℕ} (hN : 2 ^ 12 ≤ N)
    (kr : (_root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (_root_.ReductionDsl.keyIndRdec kr)).length ≤ N) :
    Sat (aEnc ℓ Pt) _ (codecShp N _) kr := by
  rcases kr with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ | bd | hd | ⟨dk, hd⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · trivial
  · exact ⟨sat_bytes 32 a (appR (appL h)), sat_bytes 32 b (appR h)⟩
  · exact sat_bytes 32 pk (appR h)
  · exact ⟨sat_bytes 32 a (appR (appL h)), sat_bytes 32 b (appR h)⟩
  · exact sat_bundle hN bd (appR h)
  · exact sat_hdr hN hd (appR h)
  · exact ⟨sat_drKey dk (appR (appL h)), sat_hdr hN hd (appR h)⟩
  · trivial
  · exact sat_drKey dk (appR h)
  · exact ⟨sat_list32 l1 (appR (appL (appL (appL h)))), sat_list32 l2 (appR (appL (appL h))),
      sat_list32 l3 (appR (appL h)), sat_list32 l4 (appR h)⟩
  · exact sat_bytes 32 sk (appR h)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
