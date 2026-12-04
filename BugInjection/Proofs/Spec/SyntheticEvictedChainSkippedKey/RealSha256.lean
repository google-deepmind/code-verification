/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsShaRows -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S3
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S4
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S5
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S6
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S7
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S8
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S9
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S10
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S11
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S12
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S13
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S14
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S15
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S16
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S17
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S18
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealSha256S19

/-!
# Certified FIPS 180-4 SHA-256 Table Cache for `EvictedChainSkippedKeyCli`

Combines the 20 balanced `rfl_kernel` shards (`RealSha256S0..S19`) certifying all 591 rows
(575 uncached + 16 overlapping `CompHooks0Guard.witnessSha256Rows`) of
`DefsShaRows.evictedSha256Bucket` with O(1) bucket dispatch (`kBlk % 64`), falling back to
`CompHooks0Guard.sha256CompressTabled`. Exports `evictedSha256CompressTabled_eq_spqr`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256

open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.Composed.Refinement.Cli (shaStateOfBytes_shaStateBytes)
open DY.Libsignal.Refinement (shaStateBytes shaStateOfBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  leBytes_bytesToNat sha256CompressTabled sha256CompressTabled_eq_spqr
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsShaRows (evictedSha256Bucket)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S0 (bucket_0_ok bucket_11_ok bucket_42_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S1 (bucket_1_ok bucket_32_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S2 (bucket_2_ok bucket_22_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S3 (bucket_3_ok bucket_47_ok bucket_61_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S4 (bucket_4_ok bucket_27_ok bucket_35_ok bucket_56_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S5 (bucket_5_ok bucket_21_ok bucket_46_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S6 (bucket_6_ok bucket_8_ok bucket_24_ok bucket_51_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S7 (bucket_7_ok bucket_48_ok bucket_54_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S8 (bucket_9_ok bucket_15_ok bucket_20_ok bucket_36_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S9 (bucket_10_ok bucket_16_ok bucket_18_ok bucket_29_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S10 (bucket_12_ok bucket_17_ok bucket_30_ok bucket_57_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S11 (bucket_13_ok bucket_26_ok bucket_40_ok bucket_62_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S12 (bucket_14_ok bucket_38_ok bucket_44_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S13 (bucket_19_ok bucket_28_ok bucket_31_ok bucket_58_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S14 (bucket_23_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S15 (bucket_25_ok bucket_37_ok bucket_39_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S16 (bucket_33_ok bucket_49_ok bucket_52_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S17 (bucket_34_ok bucket_41_ok bucket_55_ok bucket_59_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S18 (bucket_43_ok bucket_50_ok bucket_60_ok)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S19 (bucket_45_ok bucket_53_ok bucket_63_ok)

public section
set_option autoImplicit false

private theorem row_ok_of_mem_bucket {b : Nat} (hb : b < 64) {r : Nat × Nat × Nat}
    (hmem : r ∈ evictedSha256Bucket b) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  by_cases h0_32 : b < 32
  · by_cases h0_16 : b < 16
    · by_cases h0_8 : b < 8
      · by_cases h0_4 : b < 4
        · by_cases h0_2 : b < 2
          · by_cases h0_1 : b < 1
            · have h : b = 0 := by omega
              subst h
              exact bucket_0_ok hmem
            · have h : b = 1 := by omega
              subst h
              exact bucket_1_ok hmem
          · by_cases h2_3 : b < 3
            · have h : b = 2 := by omega
              subst h
              exact bucket_2_ok hmem
            · have h : b = 3 := by omega
              subst h
              exact bucket_3_ok hmem
        · by_cases h4_6 : b < 6
          · by_cases h4_5 : b < 5
            · have h : b = 4 := by omega
              subst h
              exact bucket_4_ok hmem
            · have h : b = 5 := by omega
              subst h
              exact bucket_5_ok hmem
          · by_cases h6_7 : b < 7
            · have h : b = 6 := by omega
              subst h
              exact bucket_6_ok hmem
            · have h : b = 7 := by omega
              subst h
              exact bucket_7_ok hmem
      · by_cases h8_12 : b < 12
        · by_cases h8_10 : b < 10
          · by_cases h8_9 : b < 9
            · have h : b = 8 := by omega
              subst h
              exact bucket_8_ok hmem
            · have h : b = 9 := by omega
              subst h
              exact bucket_9_ok hmem
          · by_cases h10_11 : b < 11
            · have h : b = 10 := by omega
              subst h
              exact bucket_10_ok hmem
            · have h : b = 11 := by omega
              subst h
              exact bucket_11_ok hmem
        · by_cases h12_14 : b < 14
          · by_cases h12_13 : b < 13
            · have h : b = 12 := by omega
              subst h
              exact bucket_12_ok hmem
            · have h : b = 13 := by omega
              subst h
              exact bucket_13_ok hmem
          · by_cases h14_15 : b < 15
            · have h : b = 14 := by omega
              subst h
              exact bucket_14_ok hmem
            · have h : b = 15 := by omega
              subst h
              exact bucket_15_ok hmem
    · by_cases h16_24 : b < 24
      · by_cases h16_20 : b < 20
        · by_cases h16_18 : b < 18
          · by_cases h16_17 : b < 17
            · have h : b = 16 := by omega
              subst h
              exact bucket_16_ok hmem
            · have h : b = 17 := by omega
              subst h
              exact bucket_17_ok hmem
          · by_cases h18_19 : b < 19
            · have h : b = 18 := by omega
              subst h
              exact bucket_18_ok hmem
            · have h : b = 19 := by omega
              subst h
              exact bucket_19_ok hmem
        · by_cases h20_22 : b < 22
          · by_cases h20_21 : b < 21
            · have h : b = 20 := by omega
              subst h
              exact bucket_20_ok hmem
            · have h : b = 21 := by omega
              subst h
              exact bucket_21_ok hmem
          · by_cases h22_23 : b < 23
            · have h : b = 22 := by omega
              subst h
              exact bucket_22_ok hmem
            · have h : b = 23 := by omega
              subst h
              exact bucket_23_ok hmem
      · by_cases h24_28 : b < 28
        · by_cases h24_26 : b < 26
          · by_cases h24_25 : b < 25
            · have h : b = 24 := by omega
              subst h
              exact bucket_24_ok hmem
            · have h : b = 25 := by omega
              subst h
              exact bucket_25_ok hmem
          · by_cases h26_27 : b < 27
            · have h : b = 26 := by omega
              subst h
              exact bucket_26_ok hmem
            · have h : b = 27 := by omega
              subst h
              exact bucket_27_ok hmem
        · by_cases h28_30 : b < 30
          · by_cases h28_29 : b < 29
            · have h : b = 28 := by omega
              subst h
              exact bucket_28_ok hmem
            · have h : b = 29 := by omega
              subst h
              exact bucket_29_ok hmem
          · by_cases h30_31 : b < 31
            · have h : b = 30 := by omega
              subst h
              exact bucket_30_ok hmem
            · have h : b = 31 := by omega
              subst h
              exact bucket_31_ok hmem
  · by_cases h32_48 : b < 48
    · by_cases h32_40 : b < 40
      · by_cases h32_36 : b < 36
        · by_cases h32_34 : b < 34
          · by_cases h32_33 : b < 33
            · have h : b = 32 := by omega
              subst h
              exact bucket_32_ok hmem
            · have h : b = 33 := by omega
              subst h
              exact bucket_33_ok hmem
          · by_cases h34_35 : b < 35
            · have h : b = 34 := by omega
              subst h
              exact bucket_34_ok hmem
            · have h : b = 35 := by omega
              subst h
              exact bucket_35_ok hmem
        · by_cases h36_38 : b < 38
          · by_cases h36_37 : b < 37
            · have h : b = 36 := by omega
              subst h
              exact bucket_36_ok hmem
            · have h : b = 37 := by omega
              subst h
              exact bucket_37_ok hmem
          · by_cases h38_39 : b < 39
            · have h : b = 38 := by omega
              subst h
              exact bucket_38_ok hmem
            · have h : b = 39 := by omega
              subst h
              exact bucket_39_ok hmem
      · by_cases h40_44 : b < 44
        · by_cases h40_42 : b < 42
          · by_cases h40_41 : b < 41
            · have h : b = 40 := by omega
              subst h
              exact bucket_40_ok hmem
            · have h : b = 41 := by omega
              subst h
              exact bucket_41_ok hmem
          · by_cases h42_43 : b < 43
            · have h : b = 42 := by omega
              subst h
              exact bucket_42_ok hmem
            · have h : b = 43 := by omega
              subst h
              exact bucket_43_ok hmem
        · by_cases h44_46 : b < 46
          · by_cases h44_45 : b < 45
            · have h : b = 44 := by omega
              subst h
              exact bucket_44_ok hmem
            · have h : b = 45 := by omega
              subst h
              exact bucket_45_ok hmem
          · by_cases h46_47 : b < 47
            · have h : b = 46 := by omega
              subst h
              exact bucket_46_ok hmem
            · have h : b = 47 := by omega
              subst h
              exact bucket_47_ok hmem
    · by_cases h48_56 : b < 56
      · by_cases h48_52 : b < 52
        · by_cases h48_50 : b < 50
          · by_cases h48_49 : b < 49
            · have h : b = 48 := by omega
              subst h
              exact bucket_48_ok hmem
            · have h : b = 49 := by omega
              subst h
              exact bucket_49_ok hmem
          · by_cases h50_51 : b < 51
            · have h : b = 50 := by omega
              subst h
              exact bucket_50_ok hmem
            · have h : b = 51 := by omega
              subst h
              exact bucket_51_ok hmem
        · by_cases h52_54 : b < 54
          · by_cases h52_53 : b < 53
            · have h : b = 52 := by omega
              subst h
              exact bucket_52_ok hmem
            · have h : b = 53 := by omega
              subst h
              exact bucket_53_ok hmem
          · by_cases h54_55 : b < 55
            · have h : b = 54 := by omega
              subst h
              exact bucket_54_ok hmem
            · have h : b = 55 := by omega
              subst h
              exact bucket_55_ok hmem
      · by_cases h56_60 : b < 60
        · by_cases h56_58 : b < 58
          · by_cases h56_57 : b < 57
            · have h : b = 56 := by omega
              subst h
              exact bucket_56_ok hmem
            · have h : b = 57 := by omega
              subst h
              exact bucket_57_ok hmem
          · by_cases h58_59 : b < 59
            · have h : b = 58 := by omega
              subst h
              exact bucket_58_ok hmem
            · have h : b = 59 := by omega
              subst h
              exact bucket_59_ok hmem
        · by_cases h60_62 : b < 62
          · by_cases h60_61 : b < 61
            · have h : b = 60 := by omega
              subst h
              exact bucket_60_ok hmem
            · have h : b = 61 := by omega
              subst h
              exact bucket_61_ok hmem
          · by_cases h62_63 : b < 63
            · have h : b = 62 := by omega
              subst h
              exact bucket_62_ok hmem
            · have h : b = 63 := by omega
              subst h
              exact bucket_63_ok hmem

@[expose] def evictedSha256CompressTabled (st : ShaState) (blk : List (BitVec 8)) : ShaState :=
  let stBytes := shaStateBytes st
  if stBytes.length == 32 && blk.length == 64 then
    let kSt := bytesToNat stBytes
    let kBlk := bytesToNat blk
    match (evictedSha256Bucket (kBlk % 64)).find? (fun r => (r.1 == kSt) && (r.2.1 == kBlk)) with
    | some (_, _, outNat) => shaStateOfBytes (leBytes 32 outNat)
    | none => sha256CompressTabled st blk
  else
    sha256CompressTabled st blk

theorem evictedSha256CompressTabled_eq_spqr : evictedSha256CompressTabled = sha256Compress := by
  funext st blk
  unfold evictedSha256CompressTabled
  dsimp only
  split_ifs with hlen
  · obtain ⟨hl1, hl2⟩ := (Bool.and_eq_true _ _).mp hlen
    have hst_len : (shaStateBytes st).length = 32 := beq_iff_eq.mp hl1
    have hblk_len : blk.length = 64 := beq_iff_eq.mp hl2
    cases hfind : (evictedSha256Bucket (bytesToNat blk % 64)).find?
        (fun r => (r.1 == bytesToNat (shaStateBytes st)) && (r.2.1 == bytesToNat blk)) with
    | none => rw [sha256CompressTabled_eq_spqr]
    | some r =>
      rcases r with ⟨rSt, rBlk, rOut⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      obtain ⟨he1, he2⟩ := (Bool.and_eq_true _ _).mp hpred
      have hcert := row_ok_of_mem_bucket (Nat.mod_lt _ (by decide)) hmem
      dsimp only at he1 he2 hcert ⊢
      have hst_eq : shaStateOfBytes (leBytes 32 rSt) = st := by
        rw [beq_iff_eq.mp he1, ← hst_len, leBytes_bytesToNat, shaStateOfBytes_shaStateBytes]
      have hblk_eq : leBytes 64 rBlk = blk := by
        rw [beq_iff_eq.mp he2, ← hblk_len, leBytes_bytesToNat]
      rw [hst_eq, hblk_eq] at hcert
      have hout := congrArg shaStateOfBytes hcert
      rw [shaStateOfBytes_shaStateBytes] at hout
      exact hout.symm
  · rw [sha256CompressTabled_eq_spqr]

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256
