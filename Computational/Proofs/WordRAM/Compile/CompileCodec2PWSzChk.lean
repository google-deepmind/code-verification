/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecSzChk  -- proof-setup: allow-public-import

/-!
# Kernel checks: `NoNatTbl` handle-pre answer types (`CompileCodec2PWSzChk`)

Untrusted. For the three two-stage T1 reductions, the handle-pre answer type `.sum C.R ch` is
`NoNatTbl`. This is decided by the kernel (`decide +kernel`, no `native_decide`) at the reference
point `Sref` / `bref`, so `CompileCodec2PWSz.pqCodecSz_hK` applies at `Kw = kS` (not `2 * kS`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2PWSzChk

open _root_.ReductionDsl (Ty Iface GameCodec TwoStageCostedReduction pqAtomicSig pqAtomicOps)
open OracleSpec
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg shcrAuth1KeyKindProg)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (Sref bref)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz (noNatTblB noNatTblB_sound)

section Defs

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}

/-- The handle-pre answer type `.sum C.R ch` of a two-stage reduction is `NoNatTbl`. -/
@[expose] def NoNatAns2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Prop :=
  NoNatTbl (Ty.sum C.R ch)

/-- Boolean `NoNatAns2`. -/
@[expose] def chkNN2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Bool :=
  noNatTblB (Ty.sum C.R ch)

theorem noNatAns2_of {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out}
    (h : chkNN2 R = true) : NoNatAns2 R :=
  noNatTblB_sound _ h

end Defs

theorem chkNN_shcrK : chkNN2 (shcrKeyInd1KeyKindAtomicProg Sref bref) = true := by
  decide +kernel
theorem chkNN_shcrA : chkNN2 (shcrAuth1KeyKindProg Sref bref) = true := by decide +kernel
theorem chkNN_cpa : chkNN2 (aeadCpa1KeyKindProg Sref bref) = true := by decide +kernel

variable (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)

set_option maxHeartbeats 2000000 in
theorem nn_shcrK : NoNatAns2 (shcrKeyInd1KeyKindAtomicProg S b) :=
  noNatAns2_of (R := shcrKeyInd1KeyKindAtomicProg S b) chkNN_shcrK
theorem nn_shcrA : NoNatAns2 (shcrAuth1KeyKindProg S b) :=
  noNatAns2_of (R := shcrAuth1KeyKindProg S b) chkNN_shcrA
theorem nn_cpa : NoNatAns2 (aeadCpa1KeyKindProg S b) :=
  noNatAns2_of (R := aeadCpa1KeyKindProg S b) chkNN_cpa

end Computational.Proofs.WordRAM.Compile.CompileCodec2PWSzChk
