/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.UnifSampRand  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import VCVio.OracleComp.Constructions.SampleableType.Measure  -- proof-setup: allow-public-import
public import VCVio.EvalDist.EvalDistEq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Macro-free uniform samplers: distribution and the atomic instantiation (lane L1d)

Untrusted.

* `drawDigits_val`: drawing one uniform digit `≤ c` per cap and reading the digits in mixed radix
  `(c + 1)` is one uniform draw from `Fin (∏ (c + 1))`.
* `ofNat_drawDigits_uniform`: if the radix product is `2 ^ n * M`, the low `n` bits of the drawn
  value form a uniform `BitVec n` (for every `SampleableType (BitVec n)` instance).
* `unifSampR_deq`: the re-implemented samplers `unifSampR cost R` are equal in distribution to
  `unifSamplers f cost`, given that each base decoder is uniform (hypothesis `hf` of
  `ReSampDist.eval_reSampC` / `wireEval_reSampC` / `eval_reSampR`).
* `atomicBaseRand w`: the `UnifBaseRand` for `AtomicBaseUnif.sort` (full `w`-bit words), its
  distribution lemma `atomicBaseRand_uniform`, and the drop-in replacements
  `atomicSampCodeR_ok35` / `_W` / `_L` / `_R` of `UnifSamp.atomicSampCode_ok35'` etc.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic

open OracleComp OracleSpec

open Computational.Proofs.WordRAM.Compile.UnifSampRand (drawDigits)

/-! ## 1. Mixed-radix digits -/

/-- Mixed-radix value of digits `ds` under caps `cs` (radix `c + 1`, least significant first). -/
@[expose] def valR : List Nat → List Nat → Nat
  | c :: cs, d :: ds => d + (c + 1) * valR cs ds
  | _, _ => 0

/-- Product of the radices `c + 1`. -/
@[expose] def prodR : List Nat → Nat
  | [] => 1
  | c :: cs => (c + 1) * prodR cs

theorem prodR_pos : ∀ cs : List Nat, 0 < prodR cs
  | [] => Nat.one_pos
  | c :: cs => Nat.mul_pos (Nat.succ_pos c) (prodR_pos cs)

instance prodR_neZero (cs : List Nat) : NeZero (prodR cs) := ⟨Nat.pos_iff_ne_zero.mp (prodR_pos cs)⟩

theorem prodR_cons (c : Nat) (cs : List Nat) : prodR (c :: cs) = (c + 1) * prodR cs := rfl

/-- `$[0..c]` is the uniform draw from `Fin (c + 1)`. -/
theorem uniformFin_deq (c : Nat) :
    ($[0..c] : ProbComp (Fin (c + 1))) =ᵈ ($ᵗ (Fin (c + 1)) : ProbComp (Fin (c + 1))) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  rw [ProbComp.evalDist_uniformFin, SampleableType.evalDist_uniformSample]

/-- `Fin.val` of a uniform `Fin 1` draw is `pure 0`. -/
theorem val_fin_one_deq : (Fin.val <$> ($ᵗ (Fin 1) : ProbComp (Fin 1))) =ᵈ (pure 0 : ProbComp Nat) := by
  classical
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [prEvent_map, prEvent_pure]
  have h0 : ∀ x : Fin 1, x.val = 0 := fun x => by have := x.isLt; omega
  split_ifs with hp
  · exact (SampleableType.prEvent_uniformSample_eq_one_iff _).2 fun x => by rw [h0 x]; exact hp
  · exact (SampleableType.prEvent_uniformSample_eq_zero_iff _).2 fun x => by rw [h0 x]; exact hp

/-- Two independent uniform digits combine in radix `a` into one uniform draw. -/
theorem pair_unif (a P : Nat) [NeZero a] [NeZero P] :
    (do let u ← ($ᵗ (Fin a) : ProbComp (Fin a)); let x ← ($ᵗ (Fin P) : ProbComp (Fin P));
        pure (u.val + a * x.val)) =ᵈ
      (Fin.val <$> ($ᵗ (Fin (a * P)) : ProbComp (Fin (a * P)))) := by
  have hbnd : ∀ z : Fin a × Fin P, z.1.val + a * z.2.val < a * P := fun z => by
    have h1 := z.1.isLt
    have h2 := z.2.isLt
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * P := Nat.mul_le_mul_left _ h2
  let e : Fin a × Fin P → Fin (a * P) := fun z => ⟨z.1.val + a * z.2.val, hbnd z⟩
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hbij : Function.Bijective e := by
    refine ⟨fun z z' h => ?_, fun t => ?_⟩
    · have hv : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := congrArg Fin.val h
      have h1 := z.1.isLt
      have h1' := z'.1.isLt
      have hm : z.1.val = z'.1.val := by
        have := congrArg (· % a) hv
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at this
        exact this
      have hd : z.2.val = z'.2.val := by
        have := congrArg (· / a) hv
        rw [Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1,
          Nat.div_eq_of_lt h1'] at this
        omega
      exact Prod.ext (Fin.ext hm) (Fin.ext hd)
    · have ht := t.isLt
      refine ⟨(⟨t.val % a, Nat.mod_lt _ ha⟩, ⟨t.val / a, ?_⟩), ?_⟩
      · exact (Nat.div_lt_iff_lt_mul ha).2 (lt_of_lt_of_eq ht (Nat.mul_comm a P))
      · exact Fin.ext (by simp only [e]; exact Nat.mod_add_div t.val a)
  refine EvalDistEq.trans ?_ (EvalDistEq.map_congr Fin.val
    (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij))
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure, e]
  exact EvalDistEq.refl _

/-- **Mixed-radix draw**: the digits drawn by `drawDigits cs`, read in mixed radix, are one uniform
draw from `Fin (prodR cs)`. -/
theorem drawDigits_val : ∀ cs : List Nat,
    (valR cs <$> drawDigits cs) =ᵈ (Fin.val <$> ($ᵗ (Fin (prodR cs)) : ProbComp (Fin (prodR cs))))
  | [] => by
      simp only [drawDigits, map_pure, valR]
      exact (val_fin_one_deq).symm
  | c :: cs => by
      have ih := drawDigits_val cs
      have hL : (valR (c :: cs) <$> drawDigits (c :: cs)) =
          (do let u ← ($[0..c] : ProbComp (Fin (c + 1)))
              let V ← valR cs <$> drawDigits cs
              pure (u.val + (c + 1) * V)) := by
        simp only [drawDigits, map_bind, map_pure, valR, bind_map_left]
      rw [hL]
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun u => EvalDistEq.bind_left ih _) ?_
      refine EvalDistEq.trans (EvalDistEq.bind_left (uniformFin_deq c) _) ?_
      simp only [bind_map_left]
      exact pair_unif (c + 1) (prodR cs)

/-! ## 2. Low bits of a uniform value -/

/-- If `P = 2 ^ n * M`, the low `n` bits of a uniform draw from `Fin P` are a uniform `BitVec n`
(for every sampler instance on `BitVec n`). -/
theorem ofNat_fin_uniform (n M : Nat) [NeZero M] (P : Nat) [NeZero P] (hP : P = 2 ^ n * M)
    {inst : SampleableType (BitVec n)} :
    ((fun x : Fin P => BitVec.ofNat n x.val) <$> ($ᵗ (Fin P) : ProbComp (Fin P))) =ᵈ
      (@uniformSample (BitVec n) inst) := by
  subst hP
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  let h : Fin (2 ^ n * M) → BitVec n × Fin M := fun x =>
    (BitVec.ofNat n x.val, ⟨x.val / 2 ^ n,
      (Nat.div_lt_iff_lt_mul hpos).2 (lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩)
  have hbij : Function.Bijective h := by
    refine ⟨fun x x' hx => ?_, fun yz => ?_⟩
    · have h1 : x.val % 2 ^ n = x'.val % 2 ^ n := by
        have := congrArg (fun q => (q.1 : BitVec n).toNat) hx
        simpa [h, BitVec.toNat_ofNat] using this
      have h2 : x.val / 2 ^ n = x'.val / 2 ^ n := by
        have := congrArg (fun q => (q.2 : Fin M).val) hx
        simpa [h] using this
      exact Fin.ext (by rw [← Nat.mod_add_div x.val (2 ^ n), ← Nat.mod_add_div x'.val (2 ^ n), h1, h2])
    · obtain ⟨y, z⟩ := yz
      have hy := y.isLt
      have hz := z.isLt
      have hb : y.toNat + 2 ^ n * z.val < 2 ^ n * M := by
        calc y.toNat + 2 ^ n * z.val < 2 ^ n + 2 ^ n * z.val := by omega
          _ = 2 ^ n * (z.val + 1) := by ring
          _ ≤ 2 ^ n * M := Nat.mul_le_mul_left _ hz
      refine ⟨⟨y.toNat + 2 ^ n * z.val, hb⟩, ?_⟩
      refine Prod.ext ?_ (Fin.ext ?_)
      · apply BitVec.eq_of_toNat_eq
        simp only [h, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      · simp only [h]
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
  have hm : ((fun x : Fin (2 ^ n * M) => BitVec.ofNat n x.val) <$>
      ($ᵗ (Fin (2 ^ n * M)) : ProbComp (Fin (2 ^ n * M)))) =
      Prod.fst <$> (h <$> ($ᵗ (Fin (2 ^ n * M)) : ProbComp (Fin (2 ^ n * M)))) := by
    rw [Functor.map_map]
  rw [hm]
  refine EvalDistEq.trans (EvalDistEq.map_congr Prod.fst
    (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij)) ?_
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [prEvent_map, SampleableType.prEvent_uniformSample_fst]

/-- **Uniform bit vector from digits**: if the radix product of `cs` is `2 ^ n * M`, the low `n`
bits of the mixed-radix value of `drawDigits cs` are a uniform `BitVec n`. -/
theorem ofNat_drawDigits_uniform (cs : List Nat) (n M : Nat) [NeZero M] (hP : prodR cs = 2 ^ n * M)
    {inst : SampleableType (BitVec n)} :
    ((fun ds => BitVec.ofNat n (valR cs ds)) <$> drawDigits cs) =ᵈ
      (@uniformSample (BitVec n) inst) := by
  have hm : ((fun ds => BitVec.ofNat n (valR cs ds)) <$> drawDigits cs) =
      (BitVec.ofNat n) <$> (valR cs <$> drawDigits cs) := by
    rw [Functor.map_map]
  rw [hm]
  refine EvalDistEq.trans (EvalDistEq.map_congr _ (drawDigits_val cs)) ?_
  rw [Functor.map_map]
  exact ofNat_fin_uniform n M (prodR cs) hP

/-! ## 3. Full-word caps: bits and distribution -/

open _root_.MainSecurity (BitCodec wordsFor wordBits Fits)
open Computational.Proofs.WordRAM.DslWordCodecProofs (wordBits_length)

/-- Caps of `k` full `w`-bit words. -/
@[expose] def fullCaps (w k : Nat) : List Nat := List.replicate k (2 ^ w - 1)

theorem prodR_fullCaps (w : Nat) : ∀ k, prodR (fullCaps w k) = 2 ^ (w * k)
  | 0 => rfl
  | k + 1 => by
      rw [fullCaps, List.replicate_succ, prodR_cons, ← fullCaps, prodR_fullCaps w k,
        Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem flatMap_wordBits (w : Nat) : ∀ ds : List Nat, (∀ d ∈ ds, d < 2 ^ w) →
    ds.flatMap (wordBits w) = wordBits (w * ds.length) (valR (fullCaps w ds.length) ds)
  | [], _ => by simp [wordBits]
  | d :: ds, h => by
      rw [List.flatMap_cons, flatMap_wordBits w ds (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      have hd := h d List.mem_cons_self
      simp only [List.length_cons, fullCaps, List.replicate_succ, valR,
        Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [← fullCaps]
      generalize valR (fullCaps w ds.length) ds = V
      have key : ∀ j, (d + 2 ^ w * V).testBit j =
          if j < w then d.testBit j else V.testBit (j - w) := fun j => by
        rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add _ hd j
      apply List.ext_getElem
      · simp only [List.length_append, wordBits_length, Nat.mul_succ]; omega
      · intro i h1 h2
        rw [List.getElem_append]
        simp only [wordBits, List.getElem_ofFn, List.length_ofFn, key]
        split <;> rfl

theorem encode_ofNat (n V : Nat) : BitCodec.encode (BitVec.ofNat n V) = wordBits n V := by
  simp only [BitCodec.encode, wordBits]
  congr 1
  funext i
  rw [BitVec.getLsbD_ofNat]
  simp [i.isLt]

theorem take_wordBits (n m V : Nat) (h : n ≤ m) : (wordBits m V).take n = wordBits n V := by
  apply List.ext_getElem
  · simp [wordBits_length, h]
  · intro i h1 h2
    simp [wordBits]

theorem le_mul_wordsFor {w : Nat} (hw : 0 < w) (n : Nat) : n ≤ w * wordsFor w n := by
  have h0 : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  simp only [wordsFor, h0, ite_false]
  have := Nat.div_add_mod (n + w - 1) w
  have := Nat.mod_lt (n + w - 1) hw
  omega

theorem forall_lt_of_forall₂ {w : Nat} : ∀ {ds cs : List Nat},
    List.Forall₂ (· ≤ ·) ds cs → (∀ c ∈ cs, c = 2 ^ w - 1) → ∀ d ∈ ds, d < 2 ^ w
  | _, _, .nil, _ => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons (a := d) (b := c) hdc hrest, hc => by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := hc c List.mem_cons_self
        have := Nat.one_le_two_pow (n := w)
        omega
      · exact forall_lt_of_forall₂ hrest (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) x hx

/-- Encoding contract for full-word caps: the low `n` bits of the drawn words. -/
theorem encode_ofNat_fullCaps {w : Nat} (hw : 0 < w) (n : Nat) (ds : List Nat)
    (hds : List.Forall₂ (· ≤ ·) ds (fullCaps w (wordsFor w n))) :
    BitCodec.encode (BitVec.ofNat n (valR (fullCaps w (wordsFor w n)) ds)) =
      (ds.flatMap (wordBits w)).take n := by
  have hlen : ds.length = wordsFor w n := by
    have := hds.length_eq; simpa [fullCaps] using this
  have hlt := forall_lt_of_forall₂ hds (fun c hc => List.eq_of_mem_replicate hc)
  rw [flatMap_wordBits w ds hlt, hlen, take_wordBits n _ _ (le_mul_wordsFor hw n), encode_ofNat]

/-- **Distribution, full-word caps**: drawing `wordsFor w n` full words and keeping the low `n`
bits is a uniform `BitVec n`. -/
theorem fullCaps_uniform {w : Nat} (hw : 0 < w) (n : Nat) {inst : SampleableType (BitVec n)} :
    ((fun ds => BitVec.ofNat n (valR (fullCaps w (wordsFor w n)) ds)) <$>
      drawDigits (fullCaps w (wordsFor w n))) =ᵈ (@uniformSample (BitVec n) inst) := by
  have hle := le_mul_wordsFor hw n
  have : NeZero (2 ^ (w * wordsFor w n - n)) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)⟩
  refine ofNat_drawDigits_uniform _ n (2 ^ (w * wordsFor w n - n)) ?_
  rw [prodR_fullCaps, ← Nat.pow_add, Nat.add_sub_cancel' hle]

/-! ## 4. Generic distribution lemma (the `hf` of `ReSampDist`) -/

section Generic

open _root_.ReductionDsl (Sig Iface UniformSamplerTag unifSamplers SigCodec)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (UnifBaseRand unifSampR unifSamplersR
  withUnifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (withUnifSamp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI SampFn)

variable {S : Sig} [SigCodec S] {Bs : Type} {f : Bs → S.Base} (cost : Bs → Nat)
  [∀ b, SampleableType (S.den (f b))] {w : Nat}

/-- **Distribution lemma**: if every base decoder is uniform, the word-by-word samplers
`unifSampR cost R` are equal in distribution to `unifSamplers f cost` (tag by tag). -/
theorem unifSampR_deq (R : UnifBaseRand f w)
    (hR : ∀ b, (R.dec b <$> drawDigits (R.caps b)) =ᵈ ($ᵗ (S.den (f b)))) :
    ∀ s x, unifSampR cost R s =ᵈ (unifSamplers (S := S) f cost).samp s x
  | .bool, _ => EvalDistEq.refl _
  | .index _, _ => EvalDistEq.refl _
  | .base b, _ => hR b

variable {ι : Type} {T : OracleSpec ι}

end Generic

/-! ## 5. The atomic instantiation -/

section Atomic

open _root_.ReductionDsl (Ty Ops Iface UniformSamplerTag unifSamplers atomicSig AtomicBaseUnif
  atomicBaseSamplers)
open _root_.MainSecurity (RAMMacros)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (UnifBaseRand unifSampR unifSamplersR
  withUnifSampR unifSampCodeR unifSampCodeR_ok unifSampCodeR_W unifSampCodeR_L unifSampCodeR_R)
open Computational.Proofs.WordRAM.Compile.UnifSamp (atomicBitLen atomicBitLen_le wordCap)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampW SampL SampR)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)

theorem wordsFor_le {w n k : Nat} (hw : 0 < w) (h : n ≤ w * k) : wordsFor w n ≤ k := by
  unfold wordsFor
  rw [ite_eq_right_iff.2 (by omega)]
  have hk : (k + 1) * w = w * k + w := by rw [Nat.succ_mul, Nat.mul_comm]
  have hlt : (n + w - 1) / w < k + 1 := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
  omega

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt]

/-- Full-word caps of an atomic sort. -/
@[expose] def atomicCaps (w : Nat) (b : AtomicBaseUnif) : List Nat :=
  fullCaps w (wordsFor w (atomicBitLen b))

/-- Decoder of an atomic sort: the low `bitLen` bits of the mixed-radix value. -/
@[expose] def atomicDec (ℓ : Nat) (Pt : Type) (w : Nat) :
    (b : AtomicBaseUnif) → List Nat → (atomicSig ℓ Pt).den b.sort
  | .bv128, ds => BitVec.ofNat 128 (valR (atomicCaps w .bv128) ds)
  | .bv256, ds => BitVec.ofNat 256 (valR (atomicCaps w .bv256) ds)
  | .bv512, ds => BitVec.ofNat 512 (valR (atomicCaps w .bv512) ds)

/-- `UnifBaseRand` for `atomicBaseSamplers`: full `w`-bit words, low bits kept. -/
@[expose] def atomicBaseRand (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) (hw : 0 < w) :
    UnifBaseRand (S := atomicSig ℓ Pt) AtomicBaseUnif.sort w where
  bitLen := atomicBitLen
  len_eq b y := by cases b <;> exact encode_bitVec_length y
  len_le := atomicBitLen_le
  caps := atomicCaps w
  caps_len b := by simp [atomicCaps, fullCaps]
  caps_fit b c hc := by
    rw [List.eq_of_mem_replicate hc]
    exact Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  dec := atomicDec ℓ Pt w
  enc_dec b ds hds := by
    cases b
    · exact encode_ofNat_fullCaps hw 128 ds hds
    · exact encode_ofNat_fullCaps hw 256 ds hds
    · exact encode_ofNat_fullCaps hw 512 ds hds

/-- **Atomic distribution lemma**: each atomic base decoder is uniform. -/
theorem atomicBaseRand_uniform (w : Nat) (hw : 0 < w) (b : AtomicBaseUnif) :
    ((atomicBaseRand ℓ Pt w hw).dec b <$> drawDigits ((atomicBaseRand ℓ Pt w hw).caps b)) =ᵈ
      ($ᵗ ((atomicSig ℓ Pt).den b.sort)) := by
  cases b
  · exact fullCaps_uniform hw 128
  · exact fullCaps_uniform hw 256
  · exact fullCaps_uniform hw 512

/-- `hf` for the atomic re-sampling: `fun s _ => unifSampR cost (atomicBaseRand …) s` versus
`atomicBaseSamplers`. -/
theorem atomicSampR_deq (w : Nat) (hw : 0 < w) :
    ∀ s x, unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s =ᵈ
      (atomicBaseSamplers ℓ Pt).samp s x :=
  unifSampR_deq _ _ (atomicBaseRand_uniform w hw)

variable {ι : Type} {T : OracleSpec ι}

/-- Macro-free atomic sampler code. -/
@[expose] def atomicSampCodeR {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (hw : 0 < w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampCode I :=
  unifSampCodeR (atomicBaseRand ℓ Pt w hw) hI

theorem atomicCaps_length_le {w k : Nat} (hw : 0 < w) (h : 512 ≤ w * k) (b : AtomicBaseUnif) :
    (atomicCaps w b).length ≤ k := by
  simp only [atomicCaps, fullCaps, List.length_replicate]
  exact wordsFor_le hw (le_trans (atomicBitLen_le b) h)

theorem atomicCaps_budget {w B : Nat} (hw : 35 ≤ w) (hB : 41 ≤ B) (b : AtomicBaseUnif) :
    5 + 4 * (atomicCaps w b).length + 4 ≤ B * b.cost := by
  cases b
  · have := wordsFor_le (w := w) (n := 128) (k := 4) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega
  · have := wordsFor_le (w := w) (n := 256) (k := 8) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega
  · have := wordsFor_le (w := w) (n := 512) (k := 15) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega

theorem atomicCaps_budget64 {w : Nat} (hw : 64 ≤ w) (b : AtomicBaseUnif) :
    5 + 4 * (atomicCaps w b).length + 4 ≤ 35 * b.cost := by
  cases b
  · have := wordsFor_le (w := w) (n := 128) (k := 2) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega
  · have := wordsFor_le (w := w) (n := 256) (k := 4) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega
  · have := wordsFor_le (w := w) (n := 512) (k := 8) (by omega) (by omega)
    simp only [atomicCaps, fullCaps, List.length_replicate, atomicBitLen, AtomicBaseUnif.cost]
    omega

/-- Macro-free `SampCodeOK` at the approved multiplier `B = 35` (`64 ≤ w`), codecs implicit. -/
theorem atomicSampCodeR_ok35' {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {qc : BitCodec (Σ g : I.Tag, (I.dom g).denote)}
    {ac : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)}
    {w : Nat} {M : RAMMacros} (A : AnsPred I) (hw : 64 ≤ w)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    @SampCodeOK _ O _ _ I qc ac w M sEnc A 35 (atomicSampCodeR w (by omega) hI) :=
  letI := qc; letI := ac
  unifSampCodeR_ok _ A (by omega) (by omega) (atomicCaps_budget64 hw) hI

/-- `SampW N` for `atomicSampCodeR`. -/
theorem atomicSampCodeR_W {I : Iface (atomicSig ℓ Pt) T} {N w : Nat} (hw : 0 < w)
    (hN1 : 1 ≤ N) (hcap : wordCap w ≤ N) (hn : 512 ≤ N)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampW N (atomicSampCodeR w hw hI) :=
  unifSampCodeR_W _ hN1 hcap (fun b => le_trans (atomicBitLen_le b) hn) hI

/-- `SampL C` for `atomicSampCodeR` (`35 ≤ w`, `75 ≤ C`). -/
theorem atomicSampCodeR_L {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 35 ≤ w) (hC : 75 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampL C (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_L _ (by omega)
    (fun b => by
      show 4 * (atomicCaps w b).length + 15 ≤ C
      have := atomicCaps_length_le (w := w) (k := 15) (by omega) (by omega) b; omega) hI

/-- `SampR C` for `atomicSampCodeR` (`3 ≤ C`). -/
theorem atomicSampCodeR_R {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 0 < w) (hC : 3 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl) :
    SampR C (atomicSampCodeR w hw hI) :=
  unifSampCodeR_R _ hC hI

end Atomic

end Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
