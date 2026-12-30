/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
meta import Lean

/-!
# Pure 5-Stage NEON `InvNtt` Vector DAG (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure`)

Defines the encapsulated 32-vector stage sequence `st0 .. st5, stOut` for `P8` (`+0x1078..+0x28bc`,
layers `len ∈ {8, 16, 32, 64, 128}` + final `neonBarrettReduce16` pass) and proves bit-exact
equivalence to `CryptoGames.MLKEM.neonInvNttMontgomery16` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure

open CryptoGames.MLKEM (
  Poly16 neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16 zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 ext_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetasTimesMontgomeryR_getD montgomery_precomp_mul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  simdMontMul8h lane16_simdMontMul8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer8hVecPair lane16_invNttLayer8hVecPair
)

/-! ## 1. Encapsulated 32-Vector Stage Sequence `st0 .. st5, stOut` -/

def invStageVec (step kInit : Nat) (barrettFirst : Bool)
    (prev : Nat → BitVec 128) (idx : Nat) : BitVec 128 :=
  let i := idx % 32
  let blk := i / (2 * step)
  let k := kInit - blk
  if i % (2 * step) < step then
    (invNttLayer8hVecPair barrettFirst (prev i) (prev ((i + step) % 32)) k).1
  else
    (invNttLayer8hVecPair barrettFirst (prev ((i - step) % 32)) (prev i) k).2

def st0 (p : Poly16) (idx : Nat) : BitVec 128 :=
  PolyVec128 p ⟨idx % 32, Nat.mod_lt _ (by decide)⟩

def st1 (p : Poly16) : Nat → BitVec 128 := invStageVec 1 31 false (st0 p)
def st2 (p : Poly16) : Nat → BitVec 128 := invStageVec 2 15 true (st1 p)
def st3 (p : Poly16) : Nat → BitVec 128 := invStageVec 4 7 true (st2 p)
def st4 (p : Poly16) : Nat → BitVec 128 := invStageVec 8 3 true (st3 p)
def st5 (p : Poly16) : Nat → BitVec 128 := invStageVec 16 1 true (st4 p)
def stOut (p : Poly16) (idx : Nat) : BitVec 128 := simdBarrett8h (st5 p idx)

theorem polyVec128_eq_st0 (p : Poly16) (idx : Nat) (h : idx < 32) :
    PolyVec128 p ⟨idx, h⟩ = st0 p idx := by
  unfold st0; congr 1; ext; exact (Nat.mod_eq_of_lt h).symm

theorem trunc16_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 (n % 65536) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]

private theorem simdPrecompMont8h_const (d : BitVec 128) (k : Nat) (z kLow : BitVec 16)
    (hk : k < 128 := by decide) (hz : z = montZetaAt k := by decide)
    (hkl : kLow = z * 62209#16 := by decide) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h d (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 kLow)) (dup8x16 3329#16)) 1) =
    simdMontMul8h d (dup8x16 (zetaTableAt k)) := by
  have hzt : zetaTableAt k = z := by rw [zetaTableAt, zetasTimesMontgomeryR_getD hk, hz]
  rw [hzt]; subst hkl
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

/-! ## 2. Precomputed Zeta Montgomery-Multiply (`k = 31 .. 1`) & Stage Folding (`st1 .. st5, stOut`) -/

theorem fold_stOut (p : Poly16) (idx : Nat) : simdBarrett8h (st5 p idx) = stOut p idx := by rfl

section GenPureIdentities
open Lean Elab Command

local elab "gen_encaps2_inv_ntt_identities" : command => do
  let montTbl : Array (Nat × Nat × Nat) := #[
    (31, 63965, 49373), (30, 65331, 26675), (29, 411, 8859), (28, 63994, 18426),
    (27, 608, 8800), (26, 732, 55004), (25, 1017, 24313), (24, 64855, 37463),
    (23, 65406, 39294), (22, 63934, 21438), (21, 1458, 64434), (20, 64707, 5571),
    (19, 383, 36479), (18, 264, 39176), (17, 64211, 17363), (16, 573, 59709),
    (15, 1468, 31164), (14, 64062, 54334), (13, 64334, 1358), (12, 962, 10690),
    (11, 182, 49846), (10, 1577, 61737), (9, 622, 27758), (8, 65365, 44629),
    (7, 202, 48842), (6, 287, 28191), (5, 1422, 53134), (4, 1493, 13525),
    (3, 64019, 787), (2, 65177, 14745), (1, 64778, 31498)]
  for (k, z, kl) in montTbl do
    let nm := mkIdent (Name.mkSimple s!"mont_k{k}")
    let kLit := Syntax.mkNumLit (toString k)
    let zLit := Syntax.mkNumLit (toString z)
    let klLit := Syntax.mkNumLit (toString kl)
    elabCommand (← `(command|
      theorem $nm (d : BitVec 128) :
          simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 (BitVec.ofNat 16 $zLit))) 1)
            (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 (BitVec.ofNat 16 $klLit))) (dup8x16 3329#16)) 1) =
          simdMontMul8h d (dup8x16 (zetaTableAt $kLit)) :=
        simdPrecompMont8h_const d $kLit (BitVec.ofNat 16 $zLit) (BitVec.ofNat 16 $klLit)))
  let stages : Array (Nat × Nat × Nat × Bool) := #[
    (1, 1, 31, false), (2, 2, 15, true), (3, 4, 7, true), (4, 8, 3, true), (5, 16, 1, true)]
  for (s, step, kInit, barrett) in stages do
    let prevId := mkIdent (Name.mkSimple s!"st{s - 1}")
    let curId := mkIdent (Name.mkSimple s!"st{s}")
    for i in [0:32] do
      let iLit := Syntax.mkNumLit (toString i)
      if i % (2 * step) < step then
        let pLit := Syntax.mkNumLit (toString (i + step))
        if barrett then
          let nm := mkIdent (Name.mkSimple s!"st{s}_{i}_c")
          elabCommand (← `(command|
            theorem $nm (p : Poly16) : simdBarrett8h (simdAdd8h ($prevId p $pLit) ($prevId p $iLit)) = $curId p $iLit := by
              rw [simdAdd8h_comm]; rfl))
        else
          let nm := mkIdent (Name.mkSimple s!"st{s}_{i}")
          elabCommand (← `(command|
            theorem $nm (p : Poly16) : simdAdd8h ($prevId p $iLit) ($prevId p $pLit) = $curId p $iLit := by rfl))
      else
        let pLit := Syntax.mkNumLit (toString (i - step))
        let kLit := Syntax.mkNumLit (toString (kInit - i / (2 * step)))
        let nm := mkIdent (Name.mkSimple s!"st{s}_{i}")
        elabCommand (← `(command|
          theorem $nm (p : Poly16) :
              simdMontMul8h (simdSub8h ($prevId p $iLit) ($prevId p $pLit)) (dup8x16 (zetaTableAt $kLit)) = $curId p $iLit := by
            rfl))

gen_encaps2_inv_ntt_identities
end GenPureIdentities

/-! ## 3. Stage-by-Stage Bridge to `neonInvNttMontgomery16` -/

private theorem neonInvNttStage16_eq_butterfly_local (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit barrettFirst p =
      (butterflyStage len
        (fun blk a b =>
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16)
          (a', b'))
        0#16 p,
       kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let a := arr.getD j 0#16
          let b := arr.getD (j + len) 0#16
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16)
          (arr.set! j a').set! (j + len) b')
        cur)
    (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p

private theorem neonInvNttStage16_size_local (len kInit : Nat) (barrettFirst : Bool) {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit barrettFirst p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly_local]; dsimp only
  exact butterflyStage_size _ 0#16 hp hlen hdiv

set_option maxRecDepth 20000 in
private theorem invStageVec_eq_polyVec128 {step kInit : Nat} {barrettFirst : Bool}
    {prev : Nat → BitVec 128} {p : Poly16}
    (hp : p.size = 256)
    (hstep : step = 1 ∨ step = 2 ∨ step = 4 ∨ step = 8 ∨ step = 16)
    (hk_hi : kInit < 128)
    (hprev : ∀ idx (h : idx < 32), prev idx = PolyVec128 p ⟨idx, h⟩) :
    ∀ idx (h : idx < 32), invStageVec step kInit barrettFirst prev idx =
      PolyVec128 (neonInvNttStage16 (8 * step) kInit barrettFirst p).1 ⟨idx, h⟩ := by
  intro idx hidx
  have hpos : 0 < 8 * step := by rcases hstep with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv : 2 * (8 * step) ∣ 256 := by rcases hstep with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold invStageVec
  have himod : idx % 32 = idx := Nat.mod_eq_of_lt hidx
  dsimp only; rw [himod]
  apply ext_lane16; intro lane
  have hlane := lane.isLt
  rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly_local]
  dsimp only
  rw [butterflyStage_getD _ 0#16 hp hpos hdiv (by omega)]
  dsimp only
  have hblk : (8 * idx + lane.val) / (2 * (8 * step)) = idx / (2 * step) := by
    rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hblk]
  by_cases hhalf : idx % (2 * step) < step
  · have hchalf : (8 * idx + lane.val) % (2 * (8 * step)) < 8 * step := by
      rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpart_lt : idx + step < 32 := by
      rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpart_mod : (idx + step) % 32 = idx + step := Nat.mod_eq_of_lt hpart_lt
    simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx + step) hpart_lt]
    have hk_lt : kInit - idx / (2 * step) < 128 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk_hi
    rw [(lane16_invNttLayer8hVecPair hk_lt barrettFirst _ _ lane).1]
    simp only [lane16_polyVec128]
    exact congrArg (fun x => if barrettFirst = true then neonBarrettReduce16 x else x)
      (congrArg _ (congrArg (p.getD · 0#16) (by omega)))
  · have hchalf : ¬ ((8 * idx + lane.val) % (2 * (8 * step)) < 8 * step) := by
      rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
    have hstep_le : step ≤ idx := by
      rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpart_lt : idx - step < 32 := by
      rcases hstep with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpart_mod : (idx - step) % 32 = idx - step := Nat.mod_eq_of_lt hpart_lt
    simp only [hhalf, hchalf, ↓reduceIte, hpart_mod, hprev idx hidx, hprev (idx - step) hpart_lt]
    have hk_lt : kInit - idx / (2 * step) < 128 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk_hi
    rw [(lane16_invNttLayer8hVecPair hk_lt barrettFirst _ _ lane).2]
    simp only [lane16_polyVec128]
    exact congrArg (neonMontgomeryMul16 · _)
      (congrArg (p.getD (8 * idx + lane.val) 0#16 - ·) (congrArg (p.getD · 0#16) (by omega)))

theorem stOut_eq_inv_polyVec128 {dot : Poly16} (hdot : dot.size = 256) (idx : Nat) (hidx : idx < 32) :
    let s1 := (neonInvNttStage16 2 127 true dot).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    stOut s2 idx = PolyVec128 (neonInvNttMontgomery16 dot) ⟨idx, hidx⟩ := by
  dsimp only; unfold neonInvNttMontgomery16
  have hstep16 : ∀ (len kInit kNext : Nat) (bf : Bool) (p : Poly16),
      p.size = 256 → 0 < len → 2 * len ∣ 256 → kInit - 256 / (2 * len) = kNext →
      ∃ p', neonInvNttStage16 len kInit bf p = (p', kNext) ∧ p'.size = 256 := fun len kInit kNext bf p hp hl hd hk =>
    ⟨(neonInvNttStage16 len kInit bf p).1,
      Prod.ext rfl (by rw [neonInvNttStage16_eq_butterfly_local]; exact hk),
      neonInvNttStage16_size_local len kInit bf hp hl hd⟩
  rcases hstep16 2 127 63 true dot hdot (by decide) (by decide) rfl with ⟨p1, hs1, hp1⟩
  rcases hstep16 4 63 31 false p1 hp1 (by decide) (by decide) rfl with ⟨p2, hs2, hp2⟩
  rcases hstep16 8 31 15 false p2 hp2 (by decide) (by decide) rfl with ⟨p3, hs3, hp3⟩
  rcases hstep16 16 15 7 true p3 hp3 (by decide) (by decide) rfl with ⟨p4, hs4, hp4⟩
  rcases hstep16 32 7 3 true p4 hp4 (by decide) (by decide) rfl with ⟨p5, hs5, hp5⟩
  rcases hstep16 64 3 1 true p5 hp5 (by decide) (by decide) rfl with ⟨p6, hs6, hp6⟩
  rcases hstep16 128 1 0 true p6 hp6 (by decide) (by decide) rfl with ⟨p7, hs7, hp7⟩
  have hst0 : ∀ i (hi : i < 32), st0 p2 i = PolyVec128 p2 ⟨i, hi⟩ := fun i hi => (polyVec128_eq_st0 p2 i hi).symm
  have hst1 : ∀ i (hi : i < 32), st1 p2 i = PolyVec128 p3 ⟨i, hi⟩ := by
    have h := invStageVec_eq_polyVec128 (kInit := 31) (barrettFirst := false) hp2 (Or.inl rfl) (by decide) hst0
    simpa [st1, hs3] using h
  have hst2 : ∀ i (hi : i < 32), st2 p2 i = PolyVec128 p4 ⟨i, hi⟩ := by
    have h := invStageVec_eq_polyVec128 (kInit := 15) (barrettFirst := true) hp3 (Or.inr (Or.inl rfl)) (by decide) hst1
    simpa [st2, hs4] using h
  have hst3 : ∀ i (hi : i < 32), st3 p2 i = PolyVec128 p5 ⟨i, hi⟩ := by
    have h := invStageVec_eq_polyVec128 (kInit := 7) (barrettFirst := true) hp4 (Or.inr (Or.inr (Or.inl rfl))) (by decide) hst2
    simpa [st3, hs5] using h
  have hst4 : ∀ i (hi : i < 32), st4 p2 i = PolyVec128 p6 ⟨i, hi⟩ := by
    have h := invStageVec_eq_polyVec128 (kInit := 3) (barrettFirst := true) hp5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide) hst3
    simpa [st4, hs6] using h
  have hst5 : st5 p2 idx = PolyVec128 p7 ⟨idx, hidx⟩ := by
    have h := invStageVec_eq_polyVec128 (kInit := 1) (barrettFirst := true) hp6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide) hst4 idx hidx
    simpa [st5, hs7] using h
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7]; unfold stOut; rw [hst5]
  apply ext_lane16; intro lane
  have hlt256 : 8 * idx + lane.val < p7.size := by omega
  simp [lane16_simdBarrett8h, lane16_polyVec128, Array.getD, hlt256]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
