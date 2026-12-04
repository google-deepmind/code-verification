/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqCodecSz  -- proof-setup: allow-public-import

/-!
# Kernel checks for `pqCodecSz` (`PqCodecSzChk`)

**Not trusted.** The ten T1 reductions' codec types satisfy the `pqCodecSz` side conditions
(`CodecSzTys1` / `CodecSzTys2`), decided by the kernel (`decide +kernel`, no `native_decide`) on
`chkSz1` / `chkSz2` at the reference point `Sref` / `bref`. The checked types do not depend on
`S` / `b`, so the facts hold at every `S` / `b` definitionally.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqCodecSzChk

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (fgKeyInd1KeyGapDhKindAtomicProg shcrKeyInd1KeyKindAtomicProg sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg prfCk1KeyKindProg prfHmac1KeyKindProg prfMsgKeys1KeyKindProg
    shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (Sref bref)
open Computational.Proofs.WordRAM.Compile.PqCodecSz (CodecSzTys1 CodecSzTys2 chkSz1 chkSz2
  codecSzTys1_of codecSzTys2_of)

theorem chkSz_sig : chkSz1 (sigKeyInd1KeyKindAtomicProg Sref bref) = true := by decide +kernel
theorem chkSz_gdh : chkSz1 (fgKeyInd1KeyGapDhKindAtomicProg Sref bref) = true := by
  decide +kernel
theorem chkSz_a1s2 : chkSz1 (a1s2KindProg Sref bref) = true := by decide +kernel
theorem chkSz_a1g2 : chkSz1 (a1g2KindProg Sref bref) = true := by decide +kernel
theorem chkSz_ck : chkSz1 (prfCk1KeyKindProg Sref bref) = true := by decide +kernel
theorem chkSz_mk : chkSz1 (prfMsgKeys1KeyKindProg Sref bref) = true := by decide +kernel
theorem chkSz_hm : chkSz1 (prfHmac1KeyKindProg Sref bref) = true := by decide +kernel
theorem chkSz_shcrK : chkSz2 (shcrKeyInd1KeyKindAtomicProg Sref bref) = true := by
  decide +kernel
theorem chkSz_shcrA : chkSz2 (shcrAuth1KeyKindProg Sref bref) = true := by decide +kernel
theorem chkSz_cpa : chkSz2 (aeadCpa1KeyKindProg Sref bref) = true := by decide +kernel

variable (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)

set_option maxHeartbeats 2000000 in
theorem sz_sig : CodecSzTys1 (sigKeyInd1KeyKindAtomicProg S b) :=
  codecSzTys1_of (R := sigKeyInd1KeyKindAtomicProg S b) chkSz_sig
set_option maxHeartbeats 2000000 in
theorem sz_gdh : CodecSzTys1 (fgKeyInd1KeyGapDhKindAtomicProg S b) :=
  codecSzTys1_of (R := fgKeyInd1KeyGapDhKindAtomicProg S b) chkSz_gdh
theorem sz_a1s2 : CodecSzTys1 (a1s2KindProg S b) :=
  codecSzTys1_of (R := a1s2KindProg S b) chkSz_a1s2
theorem sz_a1g2 : CodecSzTys1 (a1g2KindProg S b) :=
  codecSzTys1_of (R := a1g2KindProg S b) chkSz_a1g2
theorem sz_ck : CodecSzTys1 (prfCk1KeyKindProg S b) :=
  codecSzTys1_of (R := prfCk1KeyKindProg S b) chkSz_ck
theorem sz_mk : CodecSzTys1 (prfMsgKeys1KeyKindProg S b) :=
  codecSzTys1_of (R := prfMsgKeys1KeyKindProg S b) chkSz_mk
theorem sz_hm : CodecSzTys1 (prfHmac1KeyKindProg S b) :=
  codecSzTys1_of (R := prfHmac1KeyKindProg S b) chkSz_hm
set_option maxHeartbeats 2000000 in
theorem sz_shcrK : CodecSzTys2 (shcrKeyInd1KeyKindAtomicProg S b) :=
  codecSzTys2_of (R := shcrKeyInd1KeyKindAtomicProg S b) chkSz_shcrK
theorem sz_shcrA : CodecSzTys2 (shcrAuth1KeyKindProg S b) :=
  codecSzTys2_of (R := shcrAuth1KeyKindProg S b) chkSz_shcrA
theorem sz_cpa : CodecSzTys2 (aeadCpa1KeyKindProg S b) :=
  codecSzTys2_of (R := aeadCpa1KeyKindProg S b) chkSz_cpa

end Computational.Proofs.WordRAM.Compile.PqCodecSzChk
