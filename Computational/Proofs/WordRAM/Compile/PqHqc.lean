/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueryCodes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import

/-!
# Honest query-cost premise `hqc` for the PQ query code

Untrusted, proof-side only. For any interface `I` over `pqAtomicSig` whose query domains are
built from `pbytes` leaves, `unit`, `bool`, `opt`, and `prod` (`pbTy`), each containing at least
one `pbytes` leaf (`hasPB`), and whose domain/codomain have at most `9` type nodes, the concrete
`ExtCodeC` `concreteTagExtCodeC sc (pqQueryTagCode I w B tagEnc)` meets the `hqc` premise of
`MacroE2E.g5_e2e` / `MacroWordSpecSum.g5_e2eSum` for every `w ≤ 192` and every sampler code `sc`:

  `EC.queryX g x ≤ (SiteW.honest kappa54 (runWidth c q (2 * B + 1))).q g`.

* `wordEnc_le_ioCap`: `w * |t.wordEnc w x| ≤ (2 * w + 288) * t.ioCap W` on `pbTy` types with
  `t.Fits W x` (a `pbytes n` leaf of length `≤ n * W` encodes in `9 * len + 1` bits).
* `le_ioCap_of_hasPB`: `W ≤ 32 * t.ioCap W` whenever `t` has a `pbytes` leaf; this absorbs the
  global answer-guard term `8 * B` since `4 * B + 4 ≤ runWidth c q (2 * B + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHqc

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

open _root_.MainSecurity (BitCodec wordsFor)
open _root_.ReductionDsl (Sig Ty Ops Iface SigCodec AtomicSort pqAtomicSig)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode concreteTagExtCodeC QueryCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqQueryTagCode pqQueryCode_XQ_le)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open OracleSpec

/-! ## 1. Shape predicates on `pqAtomicSig` types -/

/-- Types built from `pbytes` leaves, `unit`, `bool`, `opt`, and `prod`. -/
@[expose] def pbTy : Ty pqAtomicSig → Bool
  | .base (.pbytes _) => true
  | .unit => true
  | .bool => true
  | .opt t => pbTy t
  | .prod t u => pbTy t && pbTy u
  | _ => false

/-- The type has a `pbytes` leaf (under `opt` / `prod`). -/
@[expose] def hasPB : Ty pqAtomicSig → Bool
  | .base (.pbytes _) => true
  | .opt t => hasPB t
  | .prod t u => hasPB t || hasPB u
  | _ => false

/-! ## 2. Arithmetic helpers -/

theorem mul_wordsFor_le {w : Nat} (hw : 0 < w) (n : Nat) : w * wordsFor w n + 1 ≤ n + w := by
  unfold wordsFor
  rw [ite_eq_right (by omega)]
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  omega

theorem le_mul_ceil {n : Nat} (hn : 0 < n) (a : Nat) : a ≤ n * ((a + n - 1) / n) := by
  have h1 := Nat.div_add_mod (a + n - 1) n
  have h2 := Nat.mod_lt (a + n - 1) hn
  omega

theorem le_32_ceil (a : Nat) : a ≤ 32 * ((a + 31) / 32) := by
  have h1 := Nat.div_add_mod (a + 31) 32
  have h2 := Nat.mod_lt (a + 31) (show 0 < 32 by decide)
  omega

theorem encode_uint8_list_length :
    ∀ x : List UInt8,
      (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length = 9 * x.length + 1
  | [] => rfl
  | a :: l => by
    have := encode_uint8_list_length l
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList, List.length_cons,
      List.length_append, List.length_ofFn] at this ⊢
    omega

/-! ## 3. Word-length bound against `ioCap` -/

theorem wordEnc_le_ioCap {w : Nat} (hw : 0 < w) (W : Nat) :
    ∀ (t : Ty pqAtomicSig), pbTy t = true → ∀ x : t.denote, t.Fits W x →
      w * (t.wordEnc w x).length ≤ (2 * w + 288) * t.ioCap W
  | .base (.pbytes n), _, x, hx => by
    have hn := n.pos
    have hlen : x.length ≤ n * W := by
      have h1 := le_mul_ceil hn x.length
      have h2 : (x.length + n - 1) / n ≤ W := hx
      exact h1.trans (Nat.mul_le_mul_left _ h2)
    have hL := encode_uint8_list_length x
    have hwf := mul_wordsFor_le hw
      ((@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length)
    have hc := le_32_ceil (n * W)
    change w * ((_root_.MainSecurity.packBits w
        (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x)).length + 1) ≤
      (2 * w + 288) * ((n * W + 31) / 32 + 1)
    rw [packBits_length hw, hL] at *
    rw [hL] at hwf
    generalize (n * W + 31) / 32 = k at *
    generalize wordsFor w (9 * x.length + 1) = m at *
    have : (2 * w + 288) * (k + 1) = 2 * w * k + 2 * w + 288 * k + 288 := by ring
    rw [this, Nat.mul_add, Nat.mul_one]
    omega
  | .unit, _, _, _ => by simp [Ty.wordEnc]
  | .bool, _, x, _ => by
    simp only [Ty.wordEnc, List.length_singleton, Ty.ioCap, Nat.mul_one]
    omega
  | .opt t, ht, none, _ => by
    simp only [Ty.wordEnc, List.length_singleton, Ty.ioCap, Nat.mul_one, Nat.mul_add]
    omega
  | .opt t, ht, some a, hx => by
    have ih := wordEnc_le_ioCap hw W t ht a hx
    simp only [Ty.wordEnc, List.length_cons, Ty.ioCap, Nat.mul_add, Nat.mul_one]
    omega
  | .prod t u, ht, x, hx => by
    simp only [pbTy, Bool.and_eq_true] at ht
    have ih1 := wordEnc_le_ioCap hw W t ht.1 x.1 hx.1
    have ih2 := wordEnc_le_ioCap hw W u ht.2 x.2 hx.2
    simp only [Ty.wordEnc, List.length_append, Ty.ioCap, Nat.mul_add, Nat.mul_one]
    omega
  | .base (.pu32), h, _, _ | .base (.bytes _), h, _, _ | .base .u8, h, _, _
  | .base .u32, h, _, _ | .base .u64, h, _, _ | .base .bv128, h, _, _
  | .base .bv256, h, _, _ | .base .bv512, h, _, _ | .base (.fin _), h, _, _
  | .base .pk, h, _, _ | .base .idKey, h, _, _ | .base .plain, h, _, _
  | .base .pt, h, _, _ | .base .ghostSt, h, _, _ | .base .binSt, h, _, _
  | .nat, h, _, _ | .sum _ _, h, _, _ | .list _, h, _, _ | .tbl _, h, _, _ => by
    simp [pbTy] at h

theorem le_ioCap_of_hasPB (W : Nat) :
    ∀ (t : Ty pqAtomicSig), hasPB t = true → W ≤ 32 * t.ioCap W
  | .base (.pbytes n), _ => by
    have hn := n.pos
    have hc := le_32_ceil (n * W)
    have : W ≤ n * W := Nat.le_mul_of_pos_left W hn
    change W ≤ 32 * ((n * W + 31) / 32 + 1)
    omega
  | .opt t, h => by
    have := le_ioCap_of_hasPB W t h
    simp only [Ty.ioCap]
    omega
  | .prod t u, h => by
    simp only [hasPB, Bool.or_eq_true] at h
    simp only [Ty.ioCap]
    rcases h with h | h
    · have := le_ioCap_of_hasPB W t h; omega
    · have := le_ioCap_of_hasPB W u h; omega
  | .base (.pu32), h | .base (.bytes _), h | .base .u8, h
  | .base .u32, h | .base .u64, h | .base .bv128, h
  | .base .bv256, h | .base .bv512, h | .base (.fin _), h
  | .base .pk, h | .base .idKey, h | .base .plain, h
  | .base .pt, h | .base .ghostSt, h | .base .binSt, h
  | .unit, h | .bool, h | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by
    simp [hasPB] at h

theorem four_le_runWidth (c q B : Nat) : 4 * B + 4 ≤ runWidth c q (2 * B + 1) := by
  unfold runWidth
  have : 1 ≤ c + q + 1 := by omega
  have h : 2 * 1 * (2 * B + 1 + 1) ≤ 2 * (c + q + 1) * (2 * B + 1 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  omega

/-! ## 4. The `hqc` premise -/

section Hqc

variable {ι : Type} {T : OracleSpec ι}

/-- **Per-tag `hqc`**: on a `pbTy` domain with a `pbytes` leaf and `≤ 9`-node domain/codomain,
the PQ query code's extra time is below the honest query weight at slope `kappa54`. -/
theorem pqQueryXQ_le_honest (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T) {w : Nat}
    (hw0 : 0 < w) (hw : w ≤ 192) (B : Nat) (tagEnc : I.Tag → Nat) (c q : Nat) (g : I.Tag)
    (hpb : pbTy (I.dom g) = true) (hhas : hasPB (I.dom g) = true)
    (hdomFlat : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hnd : tyNodes (I.dom g) ≤ 9) (hnc : tyNodes (I.cod g) ≤ 9)
    (x : (I.dom g).denote) (hx : (I.dom g).Fits (runWidth c q (2 * B + 1)) x) :
    (QueryCode.ofTagCode (pqQueryTagCode I w B tagEnc)).XQ g x + 6 ≤
      (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B + 1))).q g := by
  have h := pqQueryCode_XQ_le I hw0 B tagEnc g hdomFlat hdomNo x
  have hE := wordEnc_le_ioCap hw0 (runWidth c q (2 * B + 1)) (I.dom g) hpb x hx
  have hP := le_ioCap_of_hasPB (runWidth c q (2 * B + 1)) (I.dom g) hhas
  have hR := four_le_runWidth c q B
  have hq : (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B + 1))).q g =
      31162 * (I.qCost g + ((I.dom g).ioCap (runWidth c q (2 * B + 1)) +
        (I.cod g).ioCap (runWidth c q (2 * B + 1)))) := rfl
  rw [hq]
  generalize (I.dom g).ioCap (runWidth c q (2 * B + 1)) = D at *
  generalize (I.cod g).ioCap (runWidth c q (2 * B + 1)) = C at *
  generalize ((I.dom g).wordEnc w x).length = E at *
  generalize runWidth c q (2 * B + 1) = W at *
  have h1 : tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) ≤ 9 * (2 * 9 + 8) :=
    Nat.mul_le_mul hnd (by omega)
  have h2 : tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) ≤ 9 * (2 * 9 + 28) :=
    Nat.mul_le_mul hnc (by omega)
  have h3 : (2 * w + 288) * D ≤ 672 * D := Nat.mul_le_mul_right _ (by omega)
  have h4 : 24 * (1 + E) * w = 24 * w + 24 * (w * E) := by ring
  have h5 : 2 * tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) =
      2 * (tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8)) := by ring
  rw [h4, h5] at h
  omega

theorem concreteTagExtCodeC_queryX {S : Sig} {O : Ops S} {I : Iface S T} (sc : SampCode I)
    (qi : (g : I.Tag) → Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryTagCode I g)
    (g : I.Tag) (x : (I.dom g).denote) :
    (concreteTagExtCodeC (O := O) sc qi).queryX g x = (QueryCode.ofTagCode qi).XQ g x + 6 := by
  simp only [concreteTagExtCodeC, Computational.Proofs.WordRAM.Compile.ExtAssembleC.extCodeC,
    Computational.Proofs.WordRAM.Compile.ExtAssembleC.asmExtCodeC,
    Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]

/-- **`hqc` for the concrete PQ `ExtCodeC`** (all tags, any sampler code). -/
theorem pq_hqc (O : Ops pqAtomicSig) (I : Iface pqAtomicSig T) {w : Nat}
    (hw0 : 0 < w) (hw : w ≤ 192) (B : Nat) (tagEnc : I.Tag → Nat) (sc : SampCode I) (c q : Nat)
    (hpb : ∀ g, pbTy (I.dom g) = true) (hhas : ∀ g, hasPB (I.dom g) = true)
    (hdomFlat : ∀ g, Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat (I.dom g))
    (hdomNo : ∀ g, Computational.Proofs.WordRAM.Compile.QueryCodec.NoNatTbl (I.dom g))
    (hnd : ∀ g, tyNodes (I.dom g) ≤ 9) (hnc : ∀ g, tyNodes (I.cod g) ≤ 9) :
    ∀ g x, (I.dom g).Fits (runWidth c q (2 * B + 1)) x →
      (concreteTagExtCodeC (O := O) sc (pqQueryTagCode I w B tagEnc)).queryX g x ≤
        (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B + 1))).q g :=
  fun g x hx => (concreteTagExtCodeC_queryX (O := O) sc _ g x).trans_le <| pqQueryXQ_le_honest O I hw0 hw B tagEnc c q g (hpb g) (hhas g) (hdomFlat g)
    (hdomNo g) (hnd g) (hnc g) x hx

end Hqc

end Computational.Proofs.WordRAM.Compile.PqHqc
