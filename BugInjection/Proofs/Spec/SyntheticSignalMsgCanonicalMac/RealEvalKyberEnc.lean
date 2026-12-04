/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat01
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat23
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Seed-7003 Kyber-1024 Bounded Encapsulation Certification (`SignalMsgCanonicalMacCli`)

Combines rows 0–3 of `Aᵀ` with per-step `rfl_kernel` lemmas (`sha3_256Fast`, `sha3_512Fast`,
`indCpaEncryptPrecomp`, `shake256Fast`) and symbolic `toByteVec_toList_of_length` (`< 2.5 GiB` RSS)
to certify `kyber1024EncapsBounded defaultKyberFuel kyber7003Pk kyber7003E0`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayOfFnFast forceListBV8_eq leBytesFast_length sha3_256Fast sha3_512Fast shake256Fast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  byteDecodeModFast forcePolyList_eq indCpaEncryptPrecomp toByteVec_toList_of_length
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (
  defaultKyberFuel kyber1024EncapsBounded kyber1024EncapsPrecompFast sampleMatRowsBounded
  sampleMatrixBounded
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits (
  kyber7003ATLit kyber7003Ct0 kyber7003E0 kyber7003Pk kyber7003RhoLit kyber7003Ss0 kyber7003THatLit
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat01 (
  row0_eval row1_eval
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberMat23 (
  row2_eval row3_eval
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def kyber7003M0Lit : List (BitVec 8) :=
[
  0x37#8, 0xac#8, 0x3c#8, 0x98#8, 0x26#8, 0xcf#8, 0x17#8, 0x74#8, 0xac#8, 0xd9#8, 0x3b#8, 0xeb#8, 0x41#8, 0x31#8, 0xdb#8, 0x60#8,
  0xe8#8, 0x08#8, 0x40#8, 0xf8#8, 0xbc#8, 0xda#8, 0x54#8, 0x99#8, 0x8c#8, 0xd7#8, 0xf9#8, 0x3e#8, 0x1d#8, 0x57#8, 0x88#8, 0x6a#8
]

@[expose] def kyber7003HPkLit : List (BitVec 8) :=
[
  0x33#8, 0xc0#8, 0x48#8, 0x39#8, 0x3f#8, 0xa9#8, 0xaa#8, 0xb5#8, 0x4f#8, 0x48#8, 0x26#8, 0x3d#8, 0xd2#8, 0xe7#8, 0x97#8, 0x4e#8,
  0x94#8, 0x3c#8, 0xc8#8, 0xf7#8, 0x32#8, 0x38#8, 0x87#8, 0xfa#8, 0xd3#8, 0xfc#8, 0xe3#8, 0xba#8, 0x59#8, 0xf3#8, 0x06#8, 0x45#8
]

@[expose] def kyber7003Kr0Lit : List (BitVec 8) :=
[
  0x8e#8, 0xeb#8, 0x22#8, 0x70#8, 0x61#8, 0x30#8, 0x71#8, 0xa2#8, 0x51#8, 0x62#8, 0xf8#8, 0xa8#8, 0x3f#8, 0xf7#8, 0xc8#8, 0x75#8,
  0xd9#8, 0x6f#8, 0x46#8, 0x16#8, 0x25#8, 0x33#8, 0x69#8, 0x82#8, 0xd1#8, 0xa4#8, 0xcc#8, 0xc4#8, 0x77#8, 0x7a#8, 0x60#8, 0x51#8,
  0xbc#8, 0x33#8, 0x8a#8, 0x17#8, 0x5b#8, 0xf8#8, 0x11#8, 0x9e#8, 0xda#8, 0xfe#8, 0x4e#8, 0xa9#8, 0xa7#8, 0x99#8, 0x98#8, 0x30#8,
  0x10#8, 0x0b#8, 0xa4#8, 0x30#8, 0xd2#8, 0x97#8, 0x97#8, 0x4d#8, 0x19#8, 0x14#8, 0x62#8, 0x97#8, 0x6d#8, 0x67#8, 0x69#8, 0x2b#8
]

@[expose] def kyber7003HCt0Lit : List (BitVec 8) :=
[
  0xa2#8, 0x36#8, 0x9e#8, 0x30#8, 0x65#8, 0x68#8, 0x0d#8, 0x46#8, 0x40#8, 0xe3#8, 0x46#8, 0xe2#8, 0x4e#8, 0x2d#8, 0x9e#8, 0x51#8,
  0x7b#8, 0xed#8, 0x9b#8, 0x75#8, 0xe8#8, 0x90#8, 0x70#8, 0x36#8, 0x83#8, 0x2a#8, 0x33#8, 0xca#8, 0x59#8, 0xcf#8, 0x97#8, 0x62#8
]

theorem aTrans_eval :
    sampleMatrixBounded defaultKyberFuel 4 kyber7003RhoLit false = some kyber7003ATLit := by
  unfold sampleMatrixBounded
  have hrho32 : kyber7003RhoLit.take 32 = kyber7003RhoLit := rfl
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [forceListBV8_eq, hrho32, hr4]
  simp only [sampleMatRowsBounded]
  rw [row0_eval, row1_eval, row2_eval, row3_eval]
  simp only [forcePolyList_eq]
  rfl

private theorem pk_take_beq : (kyber7003Pk.take 1568 == kyber7003Pk) = true := by
  rfl_kernel

theorem pk_rho_beq : (((kyber7003Pk.drop 1536).take 32) == kyber7003RhoLit) = true := by
  rfl_kernel

theorem tHat_beq :
    ((arrayOfFnFast 4 fun i => byteDecodeModFast 12 ((kyber7003Pk.drop (384 * i)).take 384)) ==
      kyber7003THatLit) = true := by
  rfl_kernel

private theorem m0_beq : (sha3_256Fast (kyber7003E0.take 32) == kyber7003M0Lit) = true := by
  rfl_kernel

theorem hPk_beq : (sha3_256Fast kyber7003Pk == kyber7003HPkLit) = true := by
  rfl_kernel

theorem kr0_beq : (sha3_512Fast (kyber7003M0Lit ++ kyber7003HPkLit) == kyber7003Kr0Lit) = true := by
  rfl_kernel

theorem indCpa_enc_beq :
    (let p := indCpaEncryptPrecomp 4 11 5 kyber7003ATLit kyber7003THatLit
        kyber7003M0Lit ((kyber7003Kr0Lit.drop 32).take 32)
     p.1 ++ p.2 == kyber7003Ct0) = true := by
  rfl_kernel

theorem hCt0_beq : (sha3_256Fast kyber7003Ct0 == kyber7003HCt0Lit) = true := by
  rfl_kernel

theorem ss0_beq :
    (shake256Fast 32 (kyber7003Kr0Lit.take 32 ++ kyber7003HCt0Lit) == kyber7003Ss0) = true := by
  rfl_kernel

private theorem enc_precomp_eq :
    kyber1024EncapsPrecompFast kyber7003ATLit kyber7003THatLit kyber7003Pk kyber7003E0 =
      (kyber7003Ct0, kyber7003Ss0) := by
  unfold kyber1024EncapsPrecompFast
  simp only [forceListBV8_eq]
  rw [beq_iff_eq.mp pk_take_beq, beq_iff_eq.mp m0_beq, beq_iff_eq.mp hPk_beq, beq_iff_eq.mp kr0_beq]
  have henc := beq_iff_eq.mp indCpa_enc_beq
  generalize indCpaEncryptPrecomp 4 11 5 kyber7003ATLit kyber7003THatLit
    kyber7003M0Lit ((kyber7003Kr0Lit.drop 32).take 32) = p at henc ⊢
  rcases p with ⟨c1, c2⟩
  dsimp -failIfUnchanged only at henc ⊢
  have hct_len : kyber7003Ct0.length = 1568 := leBytesFast_length 1568 _
  have hss_len : kyber7003Ss0.length = 32 := leBytesFast_length 32 _
  rw [henc, beq_iff_eq.mp hCt0_beq, beq_iff_eq.mp ss0_beq,
      toByteVec_toList_of_length hct_len,
      toByteVec_toList_of_length hss_len]

theorem kyber7003_encaps_eval :
    kyber1024EncapsBounded defaultKyberFuel kyber7003Pk kyber7003E0 =
      some (kyber7003Ct0, kyber7003Ss0) := by
  unfold kyber1024EncapsBounded
  rw [forceListBV8_eq, beq_iff_eq.mp pk_take_beq]
  dsimp -failIfUnchanged only
  rw [beq_iff_eq.mp pk_rho_beq, aTrans_eval]
  dsimp -failIfUnchanged only
  rw [beq_iff_eq.mp tHat_beq, enc_precomp_eq]

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc
