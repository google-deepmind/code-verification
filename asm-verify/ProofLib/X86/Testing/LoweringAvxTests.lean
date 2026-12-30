/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.Cert

/-!
# SSSE3 and VEX/AVX2 Lowering Certificate Regression Tests (`ProofLib.X86.Testing.LoweringAvxTests`)

- **Layer / Role**: Untrusted verification test suite (`ProofLib.X86.Testing:Proof`, pure x86-64
  stack with zero Iris imports).
- **Coverage**:
  1. `X86Loc.ymmHi` index mapping and round-trip (`39..54`), injectivity, and disjointness, plus
     `X86CpuReq.holds` and `cpuOk_of_profile` across `.baseline`, `.ssse3`, `.avx`, and `.avx2`.
  2. Legacy SSSE3/SSE2 extended packed-integer lowering (`pshufb`, `pmaddubsw`, `pmaddwd`,
     `pmulhuw`, `pmullw`, `psubusb`) via `checkX86AtomCert` and `x86LowerCert_of_check` under
     `reqCpu := .ssse3` and `c.ssse3 = true`.
  3. VEX/AVX2 256-bit lowering (`vmovdqu` load/store, `vpshufb`, `vpblendd`, `vpermd`, `vpermq`,
     `vpbroadcastd`, `vptest`, `vzeroupper`, and `cs nop`) via `checkX86AtomCert` and
     `x86LowerCert_of_check` under `reqCpu := .avx2` and `c.avx2Enabled = true`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.LoweringAvxTests

open _root_.X86 (Reg64 XmmReg CpuProfile)
open _root_.X86.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 (X86Loc X86Flag x86LocIdx x86LocIdx_inj cpuRes x86CallConvTable
  ccSysv2 ccSysv6 mkX86Cc baseDispOps rawZext64ToV128 rawTruncV128To64
  rawSsePshufb rawSsePmaddubsw rawSsePmaddwd rawSsePmulhuw rawSsePmullw rawSsePsubusb
  rawSsePblendd rawBroadcastD rawAvxVpermd rawAvxVpermq rawAvxVptest256)
open ProofLib.X86.Program (X86LowerCert)
open ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

abbrev sysv2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]

abbrev sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

private theorem lookup_ccSysv2 : x86CallConvTable.lookup ccSysv2 = some sysv2Cc := rfl

private theorem lookup_ccSysv6 : x86CallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

/-! ## 1. `X86Loc.ymmHi` Index Round-Trip (`39..54`) & `X86CpuReq` Profile Gates -/

/-- Inverse of `x86LocIdx` on the upper-YMM index slice `39..54`. -/
@[expose] def ymmHiOfIdx? (i : Nat) : Option X86Loc :=
  if 39 ≤ i ∧ i ≤ 54 then some (.ymmHi (XmmReg.ofBits4 (BitVec.ofNat 4 (i - 39))))
  else none

/-- Every `X86Loc.ymmHi x` maps bijectively onto `39..54` and round-trips through `x86LocIdx`. -/
theorem ymmHi_idx_roundTrip (x : XmmReg) :
    39 ≤ x86LocIdx (.ymmHi x) ∧
    x86LocIdx (.ymmHi x) ≤ 54 ∧
    ymmHiOfIdx? (x86LocIdx (.ymmHi x)) = some (.ymmHi x) := by
  cases x <;> exact ⟨by decide, by decide, rfl⟩

/-- Reverse round-trip: every index `i ∈ 39..54` decodes to a `.ymmHi` whose `x86LocIdx` is `i`. -/
theorem ymmHiOfIdx_roundTrip :
    (List.range' 39 16).map (fun i => (ymmHiOfIdx? i).map x86LocIdx) =
      (List.range' 39 16).map some := by
  decide

/-- `allYmmHiLocs` enumerates indices `39..54` in exact order. -/
theorem allYmmHiLocs_indices :
    allYmmHiLocs.map x86LocIdx = List.range' 39 16 := by
  decide

theorem ymmHi_idx_disjoint (x : XmmReg) (r : Reg64) (y : XmmReg) (f : X86Flag) :
    x86LocIdx (.ymmHi x) ≠ x86LocIdx (.gpr r) ∧
    x86LocIdx (.ymmHi x) ≠ x86LocIdx (.xmm y) ∧
    x86LocIdx (.ymmHi x) ≠ x86LocIdx (.flag f) := by
  have hx : 39 ≤ x86LocIdx (.ymmHi x) := (ymmHi_idx_roundTrip x).1
  have hr : x86LocIdx (.gpr r) < 16 := by cases r <;> decide
  have hy : x86LocIdx (.xmm y) < 32 := by cases y <;> decide
  have hf : x86LocIdx (.flag f) < 39 := by cases f <;> decide
  omega

theorem ymmHi_idx_injective {a b : XmmReg} (h : x86LocIdx (.ymmHi a) = x86LocIdx (.ymmHi b)) :
    a = b := by
  have heq := x86LocIdx_inj h
  injection heq

/-- `X86CpuReq.holds` checks across `.baseline`, `.ssse3`, `.avx`, and `.avx2`. -/
theorem cpuReq_holds_profiles :
    X86CpuReq.baseline.holds none ∧
    X86CpuReq.baseline.holds (some CpuProfile.baseline) ∧
    X86CpuReq.ssse3.holds (some CpuProfile.x86_64_v2) ∧
    ¬ X86CpuReq.ssse3.holds none ∧
    ¬ X86CpuReq.ssse3.holds (some CpuProfile.baseline) ∧
    X86CpuReq.avx.holds (some CpuProfile.x86_64_v3) ∧
    ¬ X86CpuReq.avx.holds (some CpuProfile.x86_64_v2) ∧
    X86CpuReq.avx2.holds (some CpuProfile.x86_64_v3) ∧
    ¬ X86CpuReq.avx2.holds (some CpuProfile.x86_64_v2) := by
  refine ⟨trivial, trivial, rfl, id, ?_, rfl, ?_, rfl, ?_⟩ <;>
    simp [X86CpuReq.holds, CpuProfile.baseline, CpuProfile.x86_64_v2,
      CpuProfile.avxEnabled, CpuProfile.avx2Enabled]

/-- `cpuOk_of_profile` witnesses `req.holds` + `cpuRes` for all four `X86CpuReq` levels. -/
theorem cpuOk_of_profile_all {ctx : X86.SepProp} {c : CpuProfile}
    (hOwn : ctx ⊢ X86.cpuOwn c)
    (hSsse3 : c.ssse3 = true)
    (hAvx : c.avxEnabled = true)
    (hAvx2 : c.avx2Enabled = true) :
    (∃ cpu, X86CpuReq.baseline.holds cpu ∧ ctx ⊢ cpuRes cpu) ∧
    (∃ cpu, X86CpuReq.ssse3.holds cpu ∧ ctx ⊢ cpuRes cpu) ∧
    (∃ cpu, X86CpuReq.avx.holds cpu ∧ ctx ⊢ cpuRes cpu) ∧
    (∃ cpu, X86CpuReq.avx2.holds cpu ∧ ctx ⊢ cpuRes cpu) :=
  ⟨cpuOk_of_profile (req := .baseline) trivial hOwn,
   cpuOk_of_profile (req := .ssse3) hSsse3 hOwn,
   cpuOk_of_profile (req := .avx) hAvx hOwn,
   cpuOk_of_profile (req := .avx2) hAvx2 hOwn⟩

/-! ## 2. Legacy SSSE3 / SSE2 Packed-Integer Lowering Certificate -/

private def ssse3PackedInsns : List (List (BitVec 8)) :=
  [ [0x66#8, 0x48#8, 0x0F#8, 0x6E#8, 0xC7#8]
  , [0x66#8, 0x48#8, 0x0F#8, 0x6E#8, 0xCE#8]
  , [0x66#8, 0x0F#8, 0x38#8, 0x00#8, 0xC1#8]
  , [0x66#8, 0x0F#8, 0x38#8, 0x04#8, 0xC1#8]
  , [0x66#8, 0x0F#8, 0xF5#8, 0xC1#8]
  , [0x66#8, 0x0F#8, 0xE4#8, 0xC1#8]
  , [0x66#8, 0x0F#8, 0xD5#8, 0xC1#8]
  , [0x66#8, 0x0F#8, 0xD8#8, 0xC1#8]
  , [0x66#8, 0x48#8, 0x0F#8, 0x7E#8, 0xC0#8]
  , [0xC3#8] ]

/-- Machine code exercising legacy SSE2/SSSE3 packed-int ops (`pshufb`, `pmaddubsw`, `pmaddwd`,
    `pmulhuw`, `pmullw`, `psubusb`) between `movq xmm0/xmm1` and `movq rax, xmm0; ret`. -/
def ssse3PackedAtom : CodeAtom where
  id := ⟨"avx_test.o", 1⟩
  debugName := "ssse3_packed_mix"
  bytes := ssse3PackedInsns.flatten
  align := 16
  relocs := []

private def ssse3PackedMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns := ssse3PackedInsns
        staticPcs :=
          [0x00#64, 0x05#64, 0x0A#64, 0x0F#64, 0x14#64,
           0x18#64, 0x1C#64, 0x20#64, 0x24#64, 0x29#64] } ]

private def ssse3PackedL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .isaRaw rawZext64ToV128 [1]
          , .isaRaw rawZext64ToV128 [1]
          , .isaRaw rawSsePshufb [1, 0]
          , .isaRaw rawSsePmaddubsw [0, 1]
          , .isaRaw rawSsePmaddwd [0, 2]
          , .isaRaw rawSsePmulhuw [0, 3]
          , .isaRaw rawSsePmullw [0, 4]
          , .isaRaw rawSsePsubusb [0, 5]
          , .pure (.trunc .w64 .w64) [0] ]
        term := .ret [0] } ]

private def ssse3PackedL2Hints : L2Hints :=
  { rawTable :=
      [ { id := rawZext64ToV128, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePshufb,    eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePmaddubsw, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePmaddwd,   eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePmulhuw,   eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePmullw,    eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePsubusb,   eff := .pureDet, timing := .ditSafe, retTys := [.v128] } ] }

def ssse3PackedCert : X86AtomCert where
  atom := ssse3PackedAtom
  l1Fn := ssse3PackedL1Fn
  l2Fn := raiseFn .erased ssse3PackedL1Fn ssse3PackedL2Hints
  l2Hints := ssse3PackedL2Hints
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv2
  machCfg := ssse3PackedMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi]]
  blkFrames := [{}]
  reqCpu := .ssse3

/-- Kernel-checked SSSE3/SSE2 packed-int lowering certificate across both `.erased` and `.traced`. -/
theorem ssse3PackedCert_ok (lm : LeakModel) : checkX86AtomCert ssse3PackedCert lm = true := by
  cases lm <;> decide +kernel

/-- The SSSE3 certificate fails closed when `reqCpu` is downgraded to `.baseline`. -/
theorem ssse3PackedCert_rejects_baseline :
    checkX86AtomCert { ssse3PackedCert with reqCpu := .baseline } .erased = false := by
  decide +kernel

/-- End-to-end `X86LowerCert` soundness for `ssse3PackedAtom` under `c.ssse3 = true`. -/
theorem ssse3PackedCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat} {c : CpuProfile}
    (hCode : ctx ⊢ CodeAtomLoaded ssse3PackedAtom pl)
    (hCpuOwn : ctx ⊢ X86.cpuOwn c)
    (hSsse3 : c.ssse3 = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr ssse3PackedAtom.id) ctx envCtx
      sysv2Cc 0 lm tls ssse3PackedCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv2 (ssse3PackedCert_ok lm)
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt
      (cpuOk_of_profile (req := .ssse3) hSsse3 hCpuOwn))

/-! ## 3. VEX / AVX2 256-Bit Lowering Certificate -/

private def avx2PipelineInsns : List (List (BitVec 8)) :=
  [ [0xC5#8, 0xFE#8, 0x6F#8, 0x07#8]
  , [0xC5#8, 0xFE#8, 0x6F#8, 0x0E#8]
  , [0xC4#8, 0xE2#8, 0x7D#8, 0x00#8, 0xC1#8]
  , [0xC4#8, 0xE3#8, 0x7D#8, 0x02#8, 0xC1#8, 0x5A#8]
  , [0xC4#8, 0xE2#8, 0x7D#8, 0x36#8, 0xC1#8]
  , [0xC4#8, 0xE3#8, 0xFD#8, 0x00#8, 0xC0#8, 0x4E#8]
  , [0xC4#8, 0xE2#8, 0x7D#8, 0x58#8, 0xD1#8]
  , [0xC4#8, 0xE2#8, 0x7D#8, 0x17#8, 0xC2#8]
  , [0xC5#8, 0xFE#8, 0x7F#8, 0x02#8]
  , [0xC5#8, 0xF8#8, 0x77#8]
  , [0x66#8, 0x2E#8, 0x0F#8, 0x1F#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
  , [0x66#8, 0x48#8, 0x0F#8, 0x7E#8, 0xC0#8]
  , [0xC3#8] ]

/-- Machine code exercising 256-bit VEX/AVX2 ops (`vmovdqu` load/store, `vpshufb`, `vpblendd`,
    `vpermd`, `vpermq`, `vpbroadcastd`, `vptest`, `vzeroupper`) and `cs nop`. -/
def avx2PipelineAtom : CodeAtom where
  id := ⟨"avx_test.o", 2⟩
  debugName := "avx2_pipeline"
  bytes := avx2PipelineInsns.flatten
  align := 16
  relocs := []

private def avx2PipelineMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns := avx2PipelineInsns
        staticPcs :=
          [0x00#64, 0x04#64, 0x08#64, 0x0D#64, 0x13#64, 0x18#64, 0x1E#64,
           0x23#64, 0x28#64, 0x2C#64, 0x2F#64, 0x39#64, 0x3E#64] } ]

private def avx2PipelineL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          -- `vmovdqu ymm0, [rdi]` & `vmovdqu ymm1, [rsi]`
          baseDispOps 0x0#64 5 ++
          [.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
           .load .w128 0] ++
          baseDispOps 0x0#64 10 ++
          [.load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
           .load .w128 0] ++
          -- `vpshufb`, `vpblendd`, `vpermd`, `vpermq`, `vpbroadcastd`, `vptest`
          [.isaRaw rawSsePshufb [9, 3], .isaRaw rawSsePshufb [7, 1],
           .pure (.const .w64 0x0A#64) [], .isaRaw rawSsePblendd [2, 6, 0],
           .pure (.const .w64 0x05#64) [], .isaRaw rawSsePblendd [3, 5, 0],
           .isaRaw rawAvxVpermd [2, 0, 9, 6],
           .pure (.const .w64 0x4E#64) [], .isaRaw rawAvxVpermq [2, 1, 0],
           .isaRaw rawTruncV128To64 [14], .isaRaw rawBroadcastD [0],
           .isaRaw rawAvxVptest256 [3, 2, 0, 0], .pure (.constBool false) []] ++
          -- `vmovdqu [rdx], ymm0`, `vzeroupper`, `cs nop`, `movq rax, xmm0`
          baseDispOps 0x0#64 31 ++
          [.store .w128 0 8, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [1, 0],
           .store .w128 0 9, .pure (.const128 0#128) [], .pure (.trunc .w64 .w64) [11]]
        term := .ret [0] } ]

private def avx2PipelineL2Hints : L2Hints :=
  { rawTable :=
      [ { id := rawSsePshufb,    eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePblendd,   eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawAvxVpermd,    eff := .pureDet, timing := .ditSafe, retTys := [.v128, .v128] }
      , { id := rawAvxVpermq,    eff := .pureDet, timing := .ditSafe, retTys := [.v128, .v128] }
      , { id := rawTruncV128To64, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] }
      , { id := rawBroadcastD,   eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawAvxVptest256, eff := .pureDet, timing := .ditSafe, retTys := [.bool, .bool] } ] }

def avx2PipelineCert : X86AtomCert where
  atom := avx2PipelineAtom
  l1Fn := avx2PipelineL1Fn
  l2Fn := raiseFn .erased avx2PipelineL1Fn avx2PipelineL2Hints
  l2Hints := avx2PipelineL2Hints
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := avx2PipelineMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]
  reqCpu := .avx2

/-- Kernel-checked 256-bit VEX/AVX2 lowering certificate across both `.erased` and `.traced`. -/
theorem avx2PipelineCert_ok (lm : LeakModel) : checkX86AtomCert avx2PipelineCert lm = true := by
  cases lm <;> decide +kernel

/-- The AVX2 certificate fails closed when `reqCpu` is downgraded to `.avx`. -/
theorem avx2PipelineCert_rejects_avx :
    checkX86AtomCert { avx2PipelineCert with reqCpu := .avx } .erased = false := by
  decide +kernel

/-- End-to-end `X86LowerCert` soundness for `avx2PipelineAtom` under `c.avx2Enabled = true`. -/
theorem avx2PipelineCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat} {c : CpuProfile}
    (hCode : ctx ⊢ CodeAtomLoaded avx2PipelineAtom pl)
    (hCpuOwn : ctx ⊢ X86.cpuOwn c)
    (hAvx2 : c.avx2Enabled = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr avx2PipelineAtom.id) ctx envCtx
      sysv6Cc 0 lm tls avx2PipelineCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 (avx2PipelineCert_ok lm)
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt
      (cpuOk_of_profile (req := .avx2) hAvx2 hCpuOwn))

end

end ProofLib.X86.Testing.LoweringAvxTests
