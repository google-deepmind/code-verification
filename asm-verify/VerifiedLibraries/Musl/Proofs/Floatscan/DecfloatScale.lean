/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
public import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScalePure

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale.Stage12
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale.Stage3
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale.Stage4

/-!
# Phase 2 (`DecfloatScale`) ProofLib V5 Machine-Code Proof for `__floatscan`

Verifies blocks `bStripZeros` (`187`) through `b236` reaching `bAssemble4` (`254`) of musl's
`__floatscan` (`floatscan_l2`) using ProofLib V5 `MidProg` (`FloatscanWpBlk`), with zero calls
and zero `isaRaw` instructions:
1. Trailing zero-limb strip (`B187 → B188 → B189`), matching `decfloatStripZeros`.
2. Radix-point `mod 9` alignment (`B189 → B190..B197 → B198`), matching `decfloatAlign9`.
3. Upscale 29-bit left-shift loop (`B198..B212 → B213`), matching `decfloatShiftLeftFuel`.
4. Downscale 1/9-bit right-shift loop (`B213..B236 → B254`), matching `decfloatShiftRightFuel`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## Top-Level Exported Phase 2 Theorem (`bStripZeros` → `bAssemble4`) -/

private theorem decfloatScale_wp_gen {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {kP fuelL fuelR : Nat}
    {rp64 k64 : BitVec 64} {rp32 bits emin sign : BitVec 32}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign)
    (hfL : 3728 ≤ fuelL) (hfR : 3710 ≤ fuelR)
    (hrp64 : rp64.truncate 32 = rp32)
    (hrpMsb : rp64.msb = rp32.msb)
    (hk64 : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hCont :
      let zStrip := decfloatStripZeros arr kP
      let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
      let (arrR, aR, zR, _rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
      DecfloatPhase3Pre arrR aR zR bits emin sign e2R →
      decfloatScaleStack (ab 0) bits arrR ∗
        ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    decfloatScaleStack (ab 0) bits arr ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bStripZeros
        [Val.int .w64 rp64, Val.int .w64 k64] tailPost := by
  have hPhase3 := decfloatScale_phase3Pre_gen hPre hfL hfR
  dsimp only at hCont hPhase3
  rcases hPre with ⟨hlen, hk1, hk2, h0, hlt, hvalid, hrplo, hrphi⟩
  have hemin := hexfloatArgsValid_emin_bounds hvalid
  have hmaxLrp := hexfloatArgsValid_maxLrp_le hvalid
  rcases decfloatStripZeros_props arr kP hk1 h0 with ⟨hz1, hz2, _⟩
  have halign := decfloatAlign9_props (rp32 := rp32) hlen hz1 (by omega) h0
    (fun i hi => hlt i (by omega)) (by omega) (by omega)
  generalize hA : decfloatAlign9 arr (decfloatStripZeros arr kP) rp32 = resA
  rcases resA with ⟨arrA, aA, zA, rpA⟩
  rw [hA] at halign hCont hPhase3
  rcases halign with ⟨hlenA, haA1, haAzA, hzA, hnzA, hltA, hrpAmod, hrpAlo, hrpAhi⟩
  have hlmA : shiftLeftMeasure arrA aA rpA ≤ 3728 := by
    unfold shiftLeftMeasure
    split
    · omega
    · split <;> omega
  have hL0 : LeftInv arrA aA zA rpA 0#32 := by
    refine ⟨hlenA, by omega, by omega, by omega, hnzA, hltA, fun h => by omega,
            hrpAmod, hrpAlo, hrpAhi, fun h => by omega, ?_, by decide⟩
    have : (0#32 : BitVec 32).toInt = 0 := by decide
    omega
  have hLProps := decfloatShiftLeftFuel_props fuelL arrA aA zA rpA 0#32 hL0 (by omega)
  generalize hL : decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL = resL
  rcases resL with ⟨arrL, aL, zL, rpL, e2L⟩
  rw [hL] at hLProps hCont hPhase3
  have hR0 : RightInv arrL aL zL rpL e2L := leftInv_to_rightInv hLProps.1 hLProps.2
  have hrmL : shiftRightMeasure arrL aL rpL ≤ 3710 := by
    rcases hR0 with ⟨_, haL, hzL, hazL, _, hltL, _, _, _, hrpLhi, _, _⟩
    have hx0 : (ringGet arrL aL).toNat < 2 ^ 30 := by
      have := hltL 0 (by unfold ringLen; omega); simpa using this
    have hlog : Nat.log2 (ringGet arrL aL).toNat ≤ 29 := by
      by_cases h0' : (ringGet arrL aL).toNat = 0
      · simp [h0']
      · have hlt30 : Nat.log2 (ringGet arrL aL).toNat < 30 := (Nat.log2_lt h0').2 hx0; omega
    have hsr : sub9Rank (ringGet arrL aL).toNat ≤ 3 := by
      unfold sub9Rank
      by_cases h1 : (ringGet arrL aL).toNat < 512 <;> simp [h1]
      by_cases h2 : (ringGet arrL aL).toNat < 512 * 512 <;> simp [h2]
      by_cases h3 : (ringGet arrL aL).toNat < 512 * 512 * 512 <;> simp [h3]
    unfold shiftRightMeasure
    by_cases h45 : 45 < rpL.toInt
    · simp only [h45, ↓reduceIte]; omega
    · simp only [h45, ↓reduceIte]
      by_cases heq45 : rpL.toInt = 45 <;> simp only [heq45, ↓reduceIte] <;> omega
  generalize hR : decfloatShiftRightFuel arrL aL zL rpL e2L fuelR = resR
  rcases resR with ⟨arrR, aR, zR, rpR, e2R⟩
  rw [hR] at hCont hPhase3
  dsimp only at hCont hPhase3
  unfold decfloatScaleStack at hCont ⊢
  refine Entails.trans (by sep_perm :
    (ptsToU32 (ab 0 + 12#64) .full bits ∗ ptsToWords32 (ab 0 + 72#64) arr) ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
    ptsToWords32 (ab 0 + 72#64) arr ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F))) ?_
  refine stage1_stripZeros_wp hlen hk1 hk2 h0 hk64 ?_
  refine Entails.trans (by sep_perm :
    ptsToWords32 (ab 0 + 72#64) arr ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
    ptsToU32 (ab 0 + 12#64) .full bits ∗
      (ptsToWords32 (ab 0 + 72#64) arr ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F))) ?_
  refine stage2_align9_wp hlen hz1 (by omega) (by omega) (by omega) hrp64 hrpMsb ?_
  rw [hA]
  dsimp only
  intro rpA64 hrpA64
  refine stage3_shiftLeft_wp (fuelL := fuelL) hL0 (by omega) hrpA64 ?_
  rw [hL]
  dsimp only
  intro rpL64 hrpL64
  refine stage4_shiftRight_wp (fuelR := fuelR) hR0 (by omega) hrpL64 ?_
  rw [hR]
  dsimp only
  refine Entails.trans (by sep_perm :
    ptsToWords32 (ab 0 + 72#64) arrR ∗
      (ptsToU32 (ab 0 + 12#64) .full bits ∗
        (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F)) ⊢
    (ptsToU32 (ab 0 + 12#64) .full bits ∗ ptsToWords32 (ab 0 + 72#64) arrR) ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F) ?_
  exact hCont hPhase3.1


/-- **Phase 2 (`DecfloatScale`, blocks `b187..b251`) machine-code correctness theorem.**

    Starting from `bStripZeros` (`187`) under `DecfloatPhase2Pre arr kP rp32 bits emin sign`
    (with `rp64.truncate 32 = rp32`, `rp64.msb = rp32.msb`, and `k64.truncate 32 = BitVec.ofNat 32 kP`),
    executes zero-call ring-buffer trailing-zero stripping (`decfloatStripZeros`), radix-point mod-9
    alignment (`decfloatAlign9`), 29-bit left-shift upscaling (`decfloatShiftLeftFuel ... 6000`),
    and 1/9-bit right-shift downscaling (`decfloatShiftRightFuel ... 60000`) to arrive at
    `bAssemble4` (`254`) with `DecfloatPhase3Pre arrR aR zR bits emin sign e2R` and exact
    register arguments `[e2R.zeroExtend 64, (ringGet arrR aR).zeroExtend 64, zR, bits, aR]`.
    Touches only `decfloatScaleStack (ab 0) bits arr` and read-only `symP10s`, framing `F`. -/
theorem decfloatScale_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {arr : List (BitVec 32)} {kP : Nat}
    {rp64 k64 : BitVec 64} {rp32 bits emin sign : BitVec 32}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign)
    (hrp64 : rp64.truncate 32 = rp32)
    (hrpMsb : rp64.msb = rp32.msb)
    (hk64 : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hCont :
      let zStrip := decfloatStripZeros arr kP
      let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
      let (arrR, aR, zR, _rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
      DecfloatPhase3Pre arrR aR zR bits emin sign e2R →
      decfloatScaleStack (ab 0) bits arrR ∗
        ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost) :
    decfloatScaleStack (ab 0) bits arr ∗
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ F ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bStripZeros
        [Val.int .w64 rp64, Val.int .w64 k64] tailPost :=
  decfloatScale_wp_gen (fuelL := 6000) (fuelR := 60000) hPre (by omega) (by omega) hrp64 hrpMsb hk64 hCont


end VerifiedLibraries.Musl.Floatscan
