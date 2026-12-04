/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import

/-!
# Stage-Node Folding Lemmas for Unrolled Kyber-1024 `InvNTT` (`Ntt1024InvStageFold`)

Provides O(1) `congrArg` projection rewrites folding raw `simdAdd8h` / `simdBarrett8h` /
`simdMontMul8h` butterfly outputs into opaque `Vec32` stage variables `s1..s6` at segment boundaries
so expression depth never exceeds 3 across 1,561-instruction unrolled `InvNTT` blocks
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
)

theorem fold_s1_00 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v00 a.v01 = b.v00 := congrArg Vec32.v00 h
theorem fold_s1_01 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v01 a.v00) (dup8x16 (zetaTableAt 31)) = b.v01 := congrArg Vec32.v01 h
theorem fold_s1_02 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v02 a.v03 = b.v02 := congrArg Vec32.v02 h
theorem fold_s1_03 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v03 a.v02) (dup8x16 (zetaTableAt 30)) = b.v03 := congrArg Vec32.v03 h
theorem fold_s1_04 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v04 a.v05 = b.v04 := congrArg Vec32.v04 h
theorem fold_s1_05 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v05 a.v04) (dup8x16 (zetaTableAt 29)) = b.v05 := congrArg Vec32.v05 h
theorem fold_s1_06 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v06 a.v07 = b.v06 := congrArg Vec32.v06 h
theorem fold_s1_07 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v07 a.v06) (dup8x16 (zetaTableAt 28)) = b.v07 := congrArg Vec32.v07 h
theorem fold_s1_08 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v08 a.v09 = b.v08 := congrArg Vec32.v08 h
theorem fold_s1_09 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v09 a.v08) (dup8x16 (zetaTableAt 27)) = b.v09 := congrArg Vec32.v09 h
theorem fold_s1_10 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v10 a.v11 = b.v10 := congrArg Vec32.v10 h
theorem fold_s1_11 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v11 a.v10) (dup8x16 (zetaTableAt 26)) = b.v11 := congrArg Vec32.v11 h
theorem fold_s1_12 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v12 a.v13 = b.v12 := congrArg Vec32.v12 h
theorem fold_s1_13 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v13 a.v12) (dup8x16 (zetaTableAt 25)) = b.v13 := congrArg Vec32.v13 h
theorem fold_s1_14 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v14 a.v15 = b.v14 := congrArg Vec32.v14 h
theorem fold_s1_15 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v15 a.v14) (dup8x16 (zetaTableAt 24)) = b.v15 := congrArg Vec32.v15 h
theorem fold_s1_16 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v16 a.v17 = b.v16 := congrArg Vec32.v16 h
theorem fold_s1_17 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v17 a.v16) (dup8x16 (zetaTableAt 23)) = b.v17 := congrArg Vec32.v17 h
theorem fold_s1_18 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v18 a.v19 = b.v18 := congrArg Vec32.v18 h
theorem fold_s1_19 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v19 a.v18) (dup8x16 (zetaTableAt 22)) = b.v19 := congrArg Vec32.v19 h
theorem fold_s1_20 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v20 a.v21 = b.v20 := congrArg Vec32.v20 h
theorem fold_s1_21 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v21 a.v20) (dup8x16 (zetaTableAt 21)) = b.v21 := congrArg Vec32.v21 h
theorem fold_s1_22 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v22 a.v23 = b.v22 := congrArg Vec32.v22 h
theorem fold_s1_23 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v23 a.v22) (dup8x16 (zetaTableAt 20)) = b.v23 := congrArg Vec32.v23 h
theorem fold_s1_24 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v24 a.v25 = b.v24 := congrArg Vec32.v24 h
theorem fold_s1_25 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v25 a.v24) (dup8x16 (zetaTableAt 19)) = b.v25 := congrArg Vec32.v25 h
theorem fold_s1_26 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v26 a.v27 = b.v26 := congrArg Vec32.v26 h
theorem fold_s1_27 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v27 a.v26) (dup8x16 (zetaTableAt 18)) = b.v27 := congrArg Vec32.v27 h
theorem fold_s1_28 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v28 a.v29 = b.v28 := congrArg Vec32.v28 h
theorem fold_s1_29 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v29 a.v28) (dup8x16 (zetaTableAt 17)) = b.v29 := congrArg Vec32.v29 h
theorem fold_s1_30 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdAdd8h a.v30 a.v31 = b.v30 := congrArg Vec32.v30 h
theorem fold_s1_31 {a b : Vec32} (h : stage8Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v31 a.v30) (dup8x16 (zetaTableAt 16)) = b.v31 := congrArg Vec32.v31 h
theorem fold_s2_00 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v02 a.v00) = b.v00 := congrArg Vec32.v00 h
theorem fold_s2_01 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v03 a.v01) = b.v01 := congrArg Vec32.v01 h
theorem fold_s2_02 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v02 a.v00) (dup8x16 (zetaTableAt 15)) = b.v02 := congrArg Vec32.v02 h
theorem fold_s2_03 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v03 a.v01) (dup8x16 (zetaTableAt 15)) = b.v03 := congrArg Vec32.v03 h
theorem fold_s2_04 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v06 a.v04) = b.v04 := congrArg Vec32.v04 h
theorem fold_s2_05 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v07 a.v05) = b.v05 := congrArg Vec32.v05 h
theorem fold_s2_06 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v06 a.v04) (dup8x16 (zetaTableAt 14)) = b.v06 := congrArg Vec32.v06 h
theorem fold_s2_07 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v07 a.v05) (dup8x16 (zetaTableAt 14)) = b.v07 := congrArg Vec32.v07 h
theorem fold_s2_08 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v10 a.v08) = b.v08 := congrArg Vec32.v08 h
theorem fold_s2_09 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v11 a.v09) = b.v09 := congrArg Vec32.v09 h
theorem fold_s2_10 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v10 a.v08) (dup8x16 (zetaTableAt 13)) = b.v10 := congrArg Vec32.v10 h
theorem fold_s2_11 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v11 a.v09) (dup8x16 (zetaTableAt 13)) = b.v11 := congrArg Vec32.v11 h
theorem fold_s2_12 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v14 a.v12) = b.v12 := congrArg Vec32.v12 h
theorem fold_s2_13 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v15 a.v13) = b.v13 := congrArg Vec32.v13 h
theorem fold_s2_14 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v14 a.v12) (dup8x16 (zetaTableAt 12)) = b.v14 := congrArg Vec32.v14 h
theorem fold_s2_15 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v15 a.v13) (dup8x16 (zetaTableAt 12)) = b.v15 := congrArg Vec32.v15 h
theorem fold_s2_16 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v18 a.v16) = b.v16 := congrArg Vec32.v16 h
theorem fold_s2_17 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v19 a.v17) = b.v17 := congrArg Vec32.v17 h
theorem fold_s2_18 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v18 a.v16) (dup8x16 (zetaTableAt 11)) = b.v18 := congrArg Vec32.v18 h
theorem fold_s2_19 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v19 a.v17) (dup8x16 (zetaTableAt 11)) = b.v19 := congrArg Vec32.v19 h
theorem fold_s2_20 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v22 a.v20) = b.v20 := congrArg Vec32.v20 h
theorem fold_s2_21 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v23 a.v21) = b.v21 := congrArg Vec32.v21 h
theorem fold_s2_22 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v22 a.v20) (dup8x16 (zetaTableAt 10)) = b.v22 := congrArg Vec32.v22 h
theorem fold_s2_23 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v23 a.v21) (dup8x16 (zetaTableAt 10)) = b.v23 := congrArg Vec32.v23 h
theorem fold_s2_24 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v26 a.v24) = b.v24 := congrArg Vec32.v24 h
theorem fold_s2_25 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v27 a.v25) = b.v25 := congrArg Vec32.v25 h
theorem fold_s2_26 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v26 a.v24) (dup8x16 (zetaTableAt 9)) = b.v26 := congrArg Vec32.v26 h
theorem fold_s2_27 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v27 a.v25) (dup8x16 (zetaTableAt 9)) = b.v27 := congrArg Vec32.v27 h
theorem fold_s2_28 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v30 a.v28) = b.v28 := congrArg Vec32.v28 h
theorem fold_s2_29 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v31 a.v29) = b.v29 := congrArg Vec32.v29 h
theorem fold_s2_30 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v30 a.v28) (dup8x16 (zetaTableAt 8)) = b.v30 := congrArg Vec32.v30 h
theorem fold_s2_31 {a b : Vec32} (h : stage16Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v31 a.v29) (dup8x16 (zetaTableAt 8)) = b.v31 := congrArg Vec32.v31 h
theorem fold_s3_00 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v04 a.v00) = b.v00 := congrArg Vec32.v00 h
theorem fold_s3_01 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v05 a.v01) = b.v01 := congrArg Vec32.v01 h
theorem fold_s3_02 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v06 a.v02) = b.v02 := congrArg Vec32.v02 h
theorem fold_s3_03 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v07 a.v03) = b.v03 := congrArg Vec32.v03 h
theorem fold_s3_04 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v04 a.v00) (dup8x16 (zetaTableAt 7)) = b.v04 := congrArg Vec32.v04 h
theorem fold_s3_05 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v05 a.v01) (dup8x16 (zetaTableAt 7)) = b.v05 := congrArg Vec32.v05 h
theorem fold_s3_06 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v06 a.v02) (dup8x16 (zetaTableAt 7)) = b.v06 := congrArg Vec32.v06 h
theorem fold_s3_07 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v07 a.v03) (dup8x16 (zetaTableAt 7)) = b.v07 := congrArg Vec32.v07 h
theorem fold_s3_08 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v12 a.v08) = b.v08 := congrArg Vec32.v08 h
theorem fold_s3_09 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v13 a.v09) = b.v09 := congrArg Vec32.v09 h
theorem fold_s3_10 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v14 a.v10) = b.v10 := congrArg Vec32.v10 h
theorem fold_s3_11 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v15 a.v11) = b.v11 := congrArg Vec32.v11 h
theorem fold_s3_12 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v12 a.v08) (dup8x16 (zetaTableAt 6)) = b.v12 := congrArg Vec32.v12 h
theorem fold_s3_13 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v13 a.v09) (dup8x16 (zetaTableAt 6)) = b.v13 := congrArg Vec32.v13 h
theorem fold_s3_14 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v14 a.v10) (dup8x16 (zetaTableAt 6)) = b.v14 := congrArg Vec32.v14 h
theorem fold_s3_15 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v15 a.v11) (dup8x16 (zetaTableAt 6)) = b.v15 := congrArg Vec32.v15 h
theorem fold_s3_16 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v20 a.v16) = b.v16 := congrArg Vec32.v16 h
theorem fold_s3_17 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v21 a.v17) = b.v17 := congrArg Vec32.v17 h
theorem fold_s3_18 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v22 a.v18) = b.v18 := congrArg Vec32.v18 h
theorem fold_s3_19 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v23 a.v19) = b.v19 := congrArg Vec32.v19 h
theorem fold_s3_20 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v20 a.v16) (dup8x16 (zetaTableAt 5)) = b.v20 := congrArg Vec32.v20 h
theorem fold_s3_21 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v21 a.v17) (dup8x16 (zetaTableAt 5)) = b.v21 := congrArg Vec32.v21 h
theorem fold_s3_22 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v22 a.v18) (dup8x16 (zetaTableAt 5)) = b.v22 := congrArg Vec32.v22 h
theorem fold_s3_23 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v23 a.v19) (dup8x16 (zetaTableAt 5)) = b.v23 := congrArg Vec32.v23 h
theorem fold_s3_24 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v28 a.v24) = b.v24 := congrArg Vec32.v24 h
theorem fold_s3_25 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v29 a.v25) = b.v25 := congrArg Vec32.v25 h
theorem fold_s3_26 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v30 a.v26) = b.v26 := congrArg Vec32.v26 h
theorem fold_s3_27 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v31 a.v27) = b.v27 := congrArg Vec32.v27 h
theorem fold_s3_28 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v28 a.v24) (dup8x16 (zetaTableAt 4)) = b.v28 := congrArg Vec32.v28 h
theorem fold_s3_29 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v29 a.v25) (dup8x16 (zetaTableAt 4)) = b.v29 := congrArg Vec32.v29 h
theorem fold_s3_30 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v30 a.v26) (dup8x16 (zetaTableAt 4)) = b.v30 := congrArg Vec32.v30 h
theorem fold_s3_31 {a b : Vec32} (h : stage32Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v31 a.v27) (dup8x16 (zetaTableAt 4)) = b.v31 := congrArg Vec32.v31 h
theorem fold_s4_00 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v08 a.v00) = b.v00 := congrArg Vec32.v00 h
theorem fold_s4_01 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v09 a.v01) = b.v01 := congrArg Vec32.v01 h
theorem fold_s4_02 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v10 a.v02) = b.v02 := congrArg Vec32.v02 h
theorem fold_s4_03 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v11 a.v03) = b.v03 := congrArg Vec32.v03 h
theorem fold_s4_04 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v12 a.v04) = b.v04 := congrArg Vec32.v04 h
theorem fold_s4_05 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v13 a.v05) = b.v05 := congrArg Vec32.v05 h
theorem fold_s4_06 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v14 a.v06) = b.v06 := congrArg Vec32.v06 h
theorem fold_s4_07 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v15 a.v07) = b.v07 := congrArg Vec32.v07 h
theorem fold_s4_08 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v08 a.v00) (dup8x16 (zetaTableAt 3)) = b.v08 := congrArg Vec32.v08 h
theorem fold_s4_09 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v09 a.v01) (dup8x16 (zetaTableAt 3)) = b.v09 := congrArg Vec32.v09 h
theorem fold_s4_10 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v10 a.v02) (dup8x16 (zetaTableAt 3)) = b.v10 := congrArg Vec32.v10 h
theorem fold_s4_11 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v11 a.v03) (dup8x16 (zetaTableAt 3)) = b.v11 := congrArg Vec32.v11 h
theorem fold_s4_12 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v12 a.v04) (dup8x16 (zetaTableAt 3)) = b.v12 := congrArg Vec32.v12 h
theorem fold_s4_13 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v13 a.v05) (dup8x16 (zetaTableAt 3)) = b.v13 := congrArg Vec32.v13 h
theorem fold_s4_14 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v14 a.v06) (dup8x16 (zetaTableAt 3)) = b.v14 := congrArg Vec32.v14 h
theorem fold_s4_15 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v15 a.v07) (dup8x16 (zetaTableAt 3)) = b.v15 := congrArg Vec32.v15 h
theorem fold_s4_16 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v24 a.v16) = b.v16 := congrArg Vec32.v16 h
theorem fold_s4_17 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v25 a.v17) = b.v17 := congrArg Vec32.v17 h
theorem fold_s4_18 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v26 a.v18) = b.v18 := congrArg Vec32.v18 h
theorem fold_s4_19 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v27 a.v19) = b.v19 := congrArg Vec32.v19 h
theorem fold_s4_20 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v28 a.v20) = b.v20 := congrArg Vec32.v20 h
theorem fold_s4_21 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v29 a.v21) = b.v21 := congrArg Vec32.v21 h
theorem fold_s4_22 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v30 a.v22) = b.v22 := congrArg Vec32.v22 h
theorem fold_s4_23 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v31 a.v23) = b.v23 := congrArg Vec32.v23 h
theorem fold_s4_24 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v24 a.v16) (dup8x16 (zetaTableAt 2)) = b.v24 := congrArg Vec32.v24 h
theorem fold_s4_25 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v25 a.v17) (dup8x16 (zetaTableAt 2)) = b.v25 := congrArg Vec32.v25 h
theorem fold_s4_26 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v26 a.v18) (dup8x16 (zetaTableAt 2)) = b.v26 := congrArg Vec32.v26 h
theorem fold_s4_27 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v27 a.v19) (dup8x16 (zetaTableAt 2)) = b.v27 := congrArg Vec32.v27 h
theorem fold_s4_28 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v28 a.v20) (dup8x16 (zetaTableAt 2)) = b.v28 := congrArg Vec32.v28 h
theorem fold_s4_29 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v29 a.v21) (dup8x16 (zetaTableAt 2)) = b.v29 := congrArg Vec32.v29 h
theorem fold_s4_30 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v30 a.v22) (dup8x16 (zetaTableAt 2)) = b.v30 := congrArg Vec32.v30 h
theorem fold_s4_31 {a b : Vec32} (h : stage64Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v31 a.v23) (dup8x16 (zetaTableAt 2)) = b.v31 := congrArg Vec32.v31 h
theorem fold_s5_00 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v16 a.v00) = b.v00 := congrArg Vec32.v00 h
theorem fold_s5_01 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v17 a.v01) = b.v01 := congrArg Vec32.v01 h
theorem fold_s5_02 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v18 a.v02) = b.v02 := congrArg Vec32.v02 h
theorem fold_s5_03 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v19 a.v03) = b.v03 := congrArg Vec32.v03 h
theorem fold_s5_04 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v20 a.v04) = b.v04 := congrArg Vec32.v04 h
theorem fold_s5_05 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v21 a.v05) = b.v05 := congrArg Vec32.v05 h
theorem fold_s5_06 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v22 a.v06) = b.v06 := congrArg Vec32.v06 h
theorem fold_s5_07 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v23 a.v07) = b.v07 := congrArg Vec32.v07 h
theorem fold_s5_08 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v24 a.v08) = b.v08 := congrArg Vec32.v08 h
theorem fold_s5_09 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v25 a.v09) = b.v09 := congrArg Vec32.v09 h
theorem fold_s5_10 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v26 a.v10) = b.v10 := congrArg Vec32.v10 h
theorem fold_s5_11 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v27 a.v11) = b.v11 := congrArg Vec32.v11 h
theorem fold_s5_12 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v28 a.v12) = b.v12 := congrArg Vec32.v12 h
theorem fold_s5_13 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v29 a.v13) = b.v13 := congrArg Vec32.v13 h
theorem fold_s5_14 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v30 a.v14) = b.v14 := congrArg Vec32.v14 h
theorem fold_s5_15 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdBarrett8h (simdAdd8h a.v31 a.v15) = b.v15 := congrArg Vec32.v15 h
theorem fold_s5_16 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v16 a.v00) (dup8x16 (zetaTableAt 1)) = b.v16 := congrArg Vec32.v16 h
theorem fold_s5_17 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v17 a.v01) (dup8x16 (zetaTableAt 1)) = b.v17 := congrArg Vec32.v17 h
theorem fold_s5_18 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v18 a.v02) (dup8x16 (zetaTableAt 1)) = b.v18 := congrArg Vec32.v18 h
theorem fold_s5_19 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v19 a.v03) (dup8x16 (zetaTableAt 1)) = b.v19 := congrArg Vec32.v19 h
theorem fold_s5_20 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v20 a.v04) (dup8x16 (zetaTableAt 1)) = b.v20 := congrArg Vec32.v20 h
theorem fold_s5_21 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v21 a.v05) (dup8x16 (zetaTableAt 1)) = b.v21 := congrArg Vec32.v21 h
theorem fold_s5_22 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v22 a.v06) (dup8x16 (zetaTableAt 1)) = b.v22 := congrArg Vec32.v22 h
theorem fold_s5_23 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v23 a.v07) (dup8x16 (zetaTableAt 1)) = b.v23 := congrArg Vec32.v23 h
theorem fold_s5_24 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v24 a.v08) (dup8x16 (zetaTableAt 1)) = b.v24 := congrArg Vec32.v24 h
theorem fold_s5_25 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v25 a.v09) (dup8x16 (zetaTableAt 1)) = b.v25 := congrArg Vec32.v25 h
theorem fold_s5_26 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v26 a.v10) (dup8x16 (zetaTableAt 1)) = b.v26 := congrArg Vec32.v26 h
theorem fold_s5_27 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v27 a.v11) (dup8x16 (zetaTableAt 1)) = b.v27 := congrArg Vec32.v27 h
theorem fold_s5_28 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v28 a.v12) (dup8x16 (zetaTableAt 1)) = b.v28 := congrArg Vec32.v28 h
theorem fold_s5_29 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v29 a.v13) (dup8x16 (zetaTableAt 1)) = b.v29 := congrArg Vec32.v29 h
theorem fold_s5_30 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v30 a.v14) (dup8x16 (zetaTableAt 1)) = b.v30 := congrArg Vec32.v30 h
theorem fold_s5_31 {a b : Vec32} (h : stage128Vec32 a = b) :
    simdMontMul8h (simdSub8h a.v31 a.v15) (dup8x16 (zetaTableAt 1)) = b.v31 := congrArg Vec32.v31 h
theorem fold_s6_00 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v00 = b.v00 := congrArg Vec32.v00 h
theorem fold_s6_01 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v01 = b.v01 := congrArg Vec32.v01 h
theorem fold_s6_02 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v02 = b.v02 := congrArg Vec32.v02 h
theorem fold_s6_03 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v03 = b.v03 := congrArg Vec32.v03 h
theorem fold_s6_04 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v04 = b.v04 := congrArg Vec32.v04 h
theorem fold_s6_05 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v05 = b.v05 := congrArg Vec32.v05 h
theorem fold_s6_06 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v06 = b.v06 := congrArg Vec32.v06 h
theorem fold_s6_07 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v07 = b.v07 := congrArg Vec32.v07 h
theorem fold_s6_08 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v08 = b.v08 := congrArg Vec32.v08 h
theorem fold_s6_09 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v09 = b.v09 := congrArg Vec32.v09 h
theorem fold_s6_10 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v10 = b.v10 := congrArg Vec32.v10 h
theorem fold_s6_11 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v11 = b.v11 := congrArg Vec32.v11 h
theorem fold_s6_12 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v12 = b.v12 := congrArg Vec32.v12 h
theorem fold_s6_13 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v13 = b.v13 := congrArg Vec32.v13 h
theorem fold_s6_14 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v14 = b.v14 := congrArg Vec32.v14 h
theorem fold_s6_15 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v15 = b.v15 := congrArg Vec32.v15 h
theorem fold_s6_16 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v16 = b.v16 := congrArg Vec32.v16 h
theorem fold_s6_17 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v17 = b.v17 := congrArg Vec32.v17 h
theorem fold_s6_18 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v18 = b.v18 := congrArg Vec32.v18 h
theorem fold_s6_19 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v19 = b.v19 := congrArg Vec32.v19 h
theorem fold_s6_20 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v20 = b.v20 := congrArg Vec32.v20 h
theorem fold_s6_21 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v21 = b.v21 := congrArg Vec32.v21 h
theorem fold_s6_22 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v22 = b.v22 := congrArg Vec32.v22 h
theorem fold_s6_23 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v23 = b.v23 := congrArg Vec32.v23 h
theorem fold_s6_24 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v24 = b.v24 := congrArg Vec32.v24 h
theorem fold_s6_25 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v25 = b.v25 := congrArg Vec32.v25 h
theorem fold_s6_26 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v26 = b.v26 := congrArg Vec32.v26 h
theorem fold_s6_27 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v27 = b.v27 := congrArg Vec32.v27 h
theorem fold_s6_28 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v28 = b.v28 := congrArg Vec32.v28 h
theorem fold_s6_29 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v29 = b.v29 := congrArg Vec32.v29 h
theorem fold_s6_30 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v30 = b.v30 := congrArg Vec32.v30 h
theorem fold_s6_31 {a b : Vec32} (h : barrettVec32 a = b) :
    simdBarrett8h a.v31 = b.v31 := congrArg Vec32.v31 h

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold
