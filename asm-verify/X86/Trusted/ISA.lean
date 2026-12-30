/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Syntax
public import X86.Trusted.ISA.CpuProfile
public import X86.Trusted.ISA.VecState
public import X86.Trusted.ISA.State
public import X86.Trusted.ISA.Memory
public import X86.Trusted.ISA.Float
public import X86.Trusted.ISA.DecodePrefix
public import X86.Trusted.ISA.DecodeSseExt
public import X86.Trusted.ISA.DecodeSse
public import X86.Trusted.ISA.DecodeAvx
public import X86.Trusted.ISA.DecodeVex
public import X86.Trusted.ISA.DecodeEvex
public import X86.Trusted.ISA.DecodeEvexOps
public import X86.Trusted.ISA.Decode
public import X86.Trusted.ISA.EvalAlu
public import X86.Trusted.ISA.EvalSse
public import X86.Trusted.ISA.EvalSseExt
public import X86.Trusted.ISA.EvalSseFp
public import X86.Trusted.ISA.EvalBmi
public import X86.Trusted.ISA.EvalAvx
public import X86.Trusted.ISA.EvalAvxFp
public import X86.Trusted.ISA.EvalCrypto
public import X86.Trusted.ISA.EvalOpmask
public import X86.Trusted.ISA.EvalEvex
public import X86.Trusted.ISA.EvalEvexPerm
public import X86.Trusted.ISA.EvalEvexInt
public import X86.Trusted.ISA.Eval
public import X86.Trusted.ISA.Semantics

/-!
# Trusted x86-64 ISA Umbrella (`X86.Trusted.ISA`)

Re-exports the pure x86-64 ISA model (`Syntax`, `State`, `Memory`, `Float`, `Decode*`, `Eval*`,
and `Semantics`) with zero Linux syscall or ELF loader dependencies.
-/

@[expose] public section
