/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Seed-7003 Kyber-1024 Bounded Decapsulation Certification (`SignalMsgCanonicalMacCli`)

Combines `RealEvalKyberEnc` (`aTrans_eval`, `kr0_beq`, `indCpa_enc_beq`, `hCt0_beq`, `ss0_beq`)
with `indCpaDecryptPrecomp` and symbolic `toByteVec_toList_of_length` (`< 2.5 GiB` RSS) to certify
`kyber1024DecapsBounded defaultKyberFuel kyber7003Sk kyber7003Ct0`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayOfFnFast forceListBV8_eq leBytesFast_length shake256Fast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  byteDecodeModFast indCpaDecryptPrecomp indCpaEncryptPrecomp toByteVec_toList_of_length
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (
  defaultKyberFuel kyber1024DecapsBounded kyber1024DecapsPrecompFast
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc (
  aTrans_eval hCt0_beq indCpa_enc_beq kr0_beq kyber7003HCt0Lit kyber7003HPkLit kyber7003Kr0Lit
  kyber7003M0Lit pk_rho_beq ss0_beq tHat_beq
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits (
  kyber7003ATLit kyber7003Ct0 kyber7003Pk kyber7003SHatLit kyber7003Sk kyber7003Ss0 kyber7003THatLit
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def kyber7003ZLit : List (BitVec 8) :=
[
  0x07#8, 0xdd#8, 0x47#8, 0x2e#8, 0xbc#8, 0xea#8, 0xa3#8, 0xe1#8, 0xdc#8, 0x20#8, 0x6e#8, 0x29#8, 0x1c#8, 0x6b#8, 0xe0#8, 0x33#8,
  0xea#8, 0xba#8, 0x26#8, 0x38#8, 0x8c#8, 0xe4#8, 0x0b#8, 0x53#8, 0x5e#8, 0xb3#8, 0x91#8, 0xba#8, 0xf1#8, 0xef#8, 0x52#8, 0xc1#8
]

@[expose] def kyber7003KRejLit : List (BitVec 8) :=
[
  0xb9#8, 0xc5#8, 0x00#8, 0x2a#8, 0x0c#8, 0x9b#8, 0x6e#8, 0x79#8, 0xf2#8, 0x71#8, 0x13#8, 0x51#8, 0x6d#8, 0xd4#8, 0xfe#8, 0x95#8,
  0x22#8, 0x95#8, 0x9b#8, 0xc2#8, 0x38#8, 0xff#8, 0x11#8, 0x34#8, 0xb0#8, 0xe3#8, 0xa0#8, 0x35#8, 0xe6#8, 0x1c#8, 0x0e#8, 0xd7#8
]

private theorem sk_pk_beq : (((kyber7003Sk.drop 1536).take 1568) == kyber7003Pk) = true := by
  rfl_kernel

private theorem sk_hpk_beq : (((kyber7003Sk.drop 3104).take 32) == kyber7003HPkLit) = true := by
  rfl_kernel

private theorem sk_z_beq : (((kyber7003Sk.drop 3136).take 32) == kyber7003ZLit) = true := by
  rfl_kernel

private theorem ct_take_beq : (kyber7003Ct0.take 1568 == kyber7003Ct0) = true := by
  rfl_kernel

private theorem sHat_beq :
    ((arrayOfFnFast 4 fun i =>
        byteDecodeModFast 12 (((kyber7003Sk.take 1536).drop (384 * i)).take 384)) ==
      kyber7003SHatLit) = true := by
  rfl_kernel

private theorem indCpa_dec_beq :
    (indCpaDecryptPrecomp 4 11 5 kyber7003SHatLit kyber7003Ct0 == kyber7003M0Lit) = true := by
  rfl_kernel

private theorem krej_beq :
    (shake256Fast 32 (kyber7003ZLit ++ kyber7003Ct0) == kyber7003KRejLit) = true := by
  rfl_kernel

private theorem dec_precomp_eq :
    kyber1024DecapsPrecompFast kyber7003ATLit kyber7003THatLit kyber7003SHatLit
      kyber7003Sk kyber7003Ct0 = kyber7003Ss0 := by
  unfold kyber1024DecapsPrecompFast
  simp only [forceListBV8_eq]
  rw [beq_iff_eq.mp sk_hpk_beq, beq_iff_eq.mp sk_z_beq, beq_iff_eq.mp ct_take_beq,
      beq_iff_eq.mp indCpa_dec_beq, beq_iff_eq.mp kr0_beq, beq_iff_eq.mp krej_beq]
  have henc := beq_iff_eq.mp indCpa_enc_beq
  generalize indCpaEncryptPrecomp 4 11 5 kyber7003ATLit kyber7003THatLit
    kyber7003M0Lit ((kyber7003Kr0Lit.drop 32).take 32) = p at henc ⊢
  rcases p with ⟨c1', c2'⟩
  dsimp -failIfUnchanged only at henc ⊢
  have hss_len : kyber7003Ss0.length = 32 := leBytesFast_length 32 _
  rw [henc, beq_self_eq_true]
  simp only [↓reduceIte]
  rw [beq_iff_eq.mp hCt0_beq, beq_iff_eq.mp ss0_beq,
      toByteVec_toList_of_length hss_len]

theorem kyber7003_decaps_eval :
    kyber1024DecapsBounded defaultKyberFuel kyber7003Sk kyber7003Ct0 = some kyber7003Ss0 := by
  unfold kyber1024DecapsBounded
  rw [forceListBV8_eq, forceListBV8_eq, beq_iff_eq.mp sk_pk_beq]
  dsimp -failIfUnchanged only
  rw [beq_iff_eq.mp pk_rho_beq, aTrans_eval]
  dsimp -failIfUnchanged only
  rw [beq_iff_eq.mp tHat_beq, beq_iff_eq.mp sHat_beq, dec_precomp_eq]

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec
