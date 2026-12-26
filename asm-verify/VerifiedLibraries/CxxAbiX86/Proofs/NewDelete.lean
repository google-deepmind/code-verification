/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Generated.CxxAbiX86Atoms
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Global `operator new` / `operator delete` Proofs (`VerifiedLibraries.CxxAbiX86.Proofs.NewDelete`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for all 20 freestanding C++17 global
allocation/deallocation overloads in `VerifiedLibraries.CxxAbiX86`, parameterized over abstract
`malloc`, `aligned_alloc`, and `free` `FnSpecAt` contracts.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbiX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Canonical Allocator & `operator new` `FnSpec` Contracts -/

/-- Clamp a C++ `operator new` size argument to at least `1` byte (`size != 0 ? size : 1`). -/
@[expose] def cxxNewReqSize (size : BitVec 64) : BitVec 64 :=
  if size = 0#64 then 1#64 else size

/-- Abstract `malloc(req)` contract parameterized by `(pre, post, stackNeed)`. -/
@[expose] def abstractMallocSpec
    (pre : BitVec 64 → X86.SepProp) (post : BitVec 64 → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with | .int .w64 req :: _ => pre req | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | .int .w64 req :: _, [.int .w64 ptr] => post req ptr | _, _ => ⌜False⌝ }

/-- Contract for unaligned `operator new(size)` / `operator new[](size)` (clamping `0 → 1`). -/
@[expose] def cxxNewSpec
    (pre : BitVec 64 → X86.SepProp) (post : BitVec 64 → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with | .int .w64 size :: _ => pre (cxxNewReqSize size) | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | .int .w64 size :: _, [.int .w64 ptr] => post (cxxNewReqSize size) ptr | _, _ => ⌜False⌝ }

/-- Abstract `aligned_alloc(align, req)` contract parameterized by `(pre, post, stackNeed)`. -/
@[expose] def abstractAlignedAllocSpec
    (pre : BitVec 64 → BitVec 64 → X86.SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 align :: .int .w64 req :: _ => pre align req | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | .int .w64 align :: .int .w64 req :: _, [.int .w64 ptr] => post align req ptr | _, _ => ⌜False⌝ }

/-- Contract for C++17 aligned `operator new(size, std::align_val_t align)`. -/
@[expose] def cxxNewAlignedSpec
    (pre : BitVec 64 → BitVec 64 → X86.SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 size :: .int .w64 align :: _ => pre align (cxxNewReqSize size) | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | .int .w64 size :: .int .w64 align :: _, [.int .w64 ptr] => post align (cxxNewReqSize size) ptr
        | _, _ => ⌜False⌝ }

/-! ## 2. Shared Argument-Setup & Return-Epilogue Steppers -/

/-- Shared 2-instruction unaligned size clamp (`cmp $1,%rdi; adc $0,%rdi`) at `base + off`. -/
private theorem steps_clamp_rdi {cfg : RunCfg} {base : BitVec 64} {off : Nat}
    {C : X86.SepProp} [X86.SepPersistent C] {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hc0 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x83#8, 0xff#8, 0x01#8])
    (hc4 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 4)) [0x48#8, 0x83#8, 0xd7#8, 0x00#8]) :
    let size := rb.readReg64 .rdi
    let flags1 := (computeSub .Q64 size 1#64 false false).2
    let rb2 : X86Regs := { rb.writeReg64 .rdi (cxxNewReqSize size) with
      rflags := (computeAdd .Q64 size 0#64 flags1.cf false).2 }
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 8)⌝ ∗ C ∗ X86.regsOwn rb2) := by
  intro size flags1 rb2
  let rb1 : X86Regs := { rb with rflags := flags1 }
  have hcmp : X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x83#8, 0xff#8, 0x01#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 4)⌝ ∗ X86.regsOwn rb1) := by
    have h := step_cmp_reg64_imm1 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
      (bs := [0x48#8, 0x83#8, 0xff#8, 0x01#8]) (r := .rdi) (rb := rb) (hext _)
      (by decide) (by decide) (by decide)
    rw [hdf] at h; simpa [rb1, flags1, bv64_add_ofNat] using h
  have hadc : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 4))
      (X86.codeAt (base + BitVec.ofNat 64 (off + 4)) [0x48#8, 0x83#8, 0xd7#8, 0x00#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 8)⌝ ∗ X86.regsOwn rb2) := by
    have h := step_adc_reg64_imm0 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 4))
      (bs := [0x48#8, 0x83#8, 0xd7#8, 0x00#8]) (r := .rdi) (rb := rb1) (hext _)
      (by decide) (by decide) (by decide)
    have hval := clamp_nonzero_of_cmp_adc size
    rw [show rb1.readReg64 .rdi = size from rfl, show rb1.rflags.cf = flags1.cf from rfl,
        show rb1.rflags.df = false from rfl] at h
    simpa [rb2, rb1, flags1, size, cxxNewReqSize, hval, X86Regs.writeReg64, bv64_add_ofNat, Nat.add_assoc] using h
  refine X86.Reaches.bind_at (step_with_code hc0 hcmp) ?_
  exact step_with_code hc4 hadc

/-- Shared 5-instruction aligned clamp+swap (`mov %rdi,%rax; cmp $1,%rdi; adc $0,%rax; mov %rsi,%rdi;
    mov %rax,%rsi`) at `base + off`. -/
private theorem steps_clamp_swap_aligned {cfg : RunCfg} {base : BitVec 64} {off : Nat}
    {C : X86.SepProp} [X86.SepPersistent C] {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hdf : rb.rflags.df = false)
    (hc0 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x89#8, 0xf8#8])
    (hc3 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 3)) [0x48#8, 0x83#8, 0xff#8, 0x01#8])
    (hc7 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 7)) [0x48#8, 0x83#8, 0xd0#8, 0x00#8])
    (hc11 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 11)) [0x48#8, 0x89#8, 0xf7#8])
    (hc14 : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 14)) [0x48#8, 0x89#8, 0xc6#8]) :
    let size := rb.readReg64 .rdi; let align := rb.readReg64 .rsi; let req := cxxNewReqSize size
    let flags2 := (computeSub .Q64 size 1#64 false false).2
    let rb3 : X86Regs := { (rb.writeReg64 .rax size).writeReg64 .rax req with
      rflags := (computeAdd .Q64 size 0#64 flags2.cf false).2 }
    let rb5 := (rb3.writeReg64 .rdi align).writeReg64 .rsi req
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (C ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 17)⌝ ∗ C ∗ X86.regsOwn rb5) := by
  intro size align req flags2 rb3 rb5
  let rb1 := rb.writeReg64 .rax size
  let rb2 : X86Regs := { rb1 with rflags := flags2 }
  let rb4 := rb3.writeReg64 .rdi align
  have h1 : X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x89#8, 0xf8#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 3)⌝ ∗ X86.regsOwn rb1) := by
    simpa [rb1, bv64_add_ofNat] using step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 off)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  have h2 : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 3))
      (X86.codeAt (base + BitVec.ofNat 64 (off + 3)) [0x48#8, 0x83#8, 0xff#8, 0x01#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 7)⌝ ∗ X86.regsOwn rb2) := by
    have h := step_cmp_reg64_imm1 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 3))
      (bs := [0x48#8, 0x83#8, 0xff#8, 0x01#8]) (r := .rdi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [show rb1.readReg64 .rdi = size from rfl, show rb1.rflags.df = false from hdf] at h
    simpa [rb2, flags2, bv64_add_ofNat] using h
  have h3 : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 7))
      (X86.codeAt (base + BitVec.ofNat 64 (off + 7)) [0x48#8, 0x83#8, 0xd0#8, 0x00#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 11)⌝ ∗ X86.regsOwn rb3) := by
    have h := step_adc_reg64_imm0 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 7))
      (bs := [0x48#8, 0x83#8, 0xd0#8, 0x00#8]) (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hval := clamp_nonzero_of_cmp_adc size
    rw [show rb2.readReg64 .rax = size from rfl, show rb2.rflags.cf = flags2.cf from rfl,
        show rb2.rflags.df = false from rfl] at h
    simpa [rb3, rb2, rb1, flags2, req, cxxNewReqSize, hval, X86Regs.writeReg64, bv64_add_ofNat, Nat.add_assoc] using h
  have h4 : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 11))
      (X86.codeAt (base + BitVec.ofNat 64 (off + 11)) [0x48#8, 0x89#8, 0xf7#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 14)⌝ ∗ X86.regsOwn rb4) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 11))
      (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rsi = align from rfl] at h; simpa [rb4, bv64_add_ofNat, Nat.add_assoc] using h
  have h5 : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 14))
      (X86.codeAt (base + BitVec.ofNat 64 (off + 14)) [0x48#8, 0x89#8, 0xc6#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (off + 17)⌝ ∗ X86.regsOwn rb5) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 14))
      (bs := [0x48#8, 0x89#8, 0xc6#8]) (dst := .rsi) (src := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [show rb4.readReg64 .rax = req from rfl] at h; simpa [rb5, bv64_add_ofNat, Nat.add_assoc] using h
  refine X86.Reaches.bind_at (step_with_code hc0 h1) ?_
  refine X86.Reaches.bind_at (step_with_code hc3 h2) ?_
  refine X86.Reaches.bind_at (step_with_code hc7 h3) ?_
  refine X86.Reaches.bind_at (step_with_code hc11 h4) ?_
  exact step_with_code hc14 h5

/-- Shared `call <sym>; test %rax,%rax; je +2; pop %rcx; ret` driver for throwing `operator new`. -/
private theorem throwing_call_and_epilogue {cfg : RunCfg} {base : BitVec 64} {callOff : Nat}
    {C ctx PostRes : X86.SepProp} [X86.SepPersistent C] [X86.SepPersistent ctx]
    {rb rbSetup : X86Regs} {retAddr pushVal : BitVec 64} {cap : Nat}
    {b0 b1 b2 b3 : BitVec 8} {calleeSpec : FnSpec} {postOfPtr : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcCall : C ⊢ X86.codeAt (base + BitVec.ofNat 64 callOff) [0xe8#8, b0, b1, b2, b3])
    (hcTest : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (callOff + 5)) [0x48#8, 0x85#8, 0xc0#8])
    (hcJe : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (callOff + 8)) [0x74#8, 0x02#8])
    (hcPop : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (callOff + 10)) [0x59#8])
    (hcRet : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (callOff + 11)) [0xc3#8])
    (hcc : calleeSpec.cc = sysv6Cc) (hlm : calleeSpec.lm = .erased) (htls : calleeSpec.tls = none)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false)
    (hrspGe : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hCap : calleeSpec.stackNeed + 16 ≤ cap)
    (h1 : rbSetup.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (h1_df : rbSetup.rflags.df = false)
    (h1_cs : ∀ loc ∈ sysv6Cc.preservedLocs, x86LocEnv rbSetup loc = x86LocEnv rb loc)
    (hCallee : FnSpecAt cfg
      ((base + BitVec.ofNat 64 callOff + 5#64) + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      ctx calleeSpec)
    (hPre : PostRes ⊢ calleeSpec.spec.pre (readCallConvArgs calleeSpec.cc rbSetup))
    (hPost : ∀ rbRet, calleeSpec.spec.post (readCallConvArgs calleeSpec.cc rbSetup)
      (readCallConvRets calleeSpec.cc rbRet) ⊢ postOfPtr (rbRet.readReg64 .rax))
    (hNonnull : ∀ ptr, postOfPtr ptr ⊢ ⌜ptr ≠ 0#64⌝) :
    X86.Reaches cfg (base + BitVec.ofNat 64 callOff)
      (C ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbSetup ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full pushVal ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postOfPtr (rb'.readReg64 .rax)) := by
  let rsp := rb.readReg64 .rsp
  have hAlign : X86.rspAligned16 (rbSetup.readReg64 .rsp) := by
    rw [h1]; exact X86.rspAlignedEntry_sub_frame hsp (frame := 8) (by decide) (by omega)
  have hGe : 8 ≤ (rbSetup.readReg64 .rsp).toNat := by
    rw [h1]; have := rsp.isLt; rw [BitVec.toNat_sub]; simp; omega
  have hcall := FnSpecAt.call_rel (runCfg := cfg) (pc := base + BitVec.ofNat 64 callOff)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := calleeSpec) (rb := rbSetup) (cap := cap - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    (by rw [hcc]; exact rsp_not_in_sysv6Cc_argLocs) hAlign hGe h1_df (by omega) hCallee
  rw [hlm, htls, h1] at hcall
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (PostRes ∗ (C ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbSetup ∗
          X86.stackBytes (rsp - 8#64) (cap - 8) ∗
          (X86.retSlot rsp retAddr ∗ X86.ptsToU64 (rsp - 8#64) .full pushVal))))
      (X86.Entails.trans (X86.sepConj_mono_left _ hPre) (by sep_perm)))
      (X86.Reaches.frame (X86.retSlot rsp retAddr ∗ X86.ptsToU64 (rsp - 8#64) .full pushVal)
        (step_with_code hcCall hcall))) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_
  rw [show pc1 = base + BitVec.ofNat 64 (callOff + 5) by
        rw [hpc1, show ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 from rfl, bv64_add_ofNat]]
  rw [X86.sepConj_assoc, X86.sepConj_comm C, X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb2 => ?_; rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hC2 => ?_
  -- Postcondition -> `postOfPtr (rb2.readReg64 .rax)` + non-null witness
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (calleeSpec.spec.post (readCallConvArgs calleeSpec.cc rbSetup)
        (readCallConvRets calleeSpec.cc rb2) ∗ _))
    (X86.sepConj_mono_left _ (X86.Entails.trans (hPost rb2)
      (X86.extract_pers (hNonnull (rb2.readReg64 .rax)))))) ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hne0 => ?_
  -- +5: test %rax, %rax
  have htest := step_test_reg64_self (cfg := cfg) (pc := base + BitVec.ofNat 64 (callOff + 5))
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 ([0x48#8, 0x85#8, 0xc0#8] : List (BitVec 8)).length = 3#64 from rfl, bv64_add_ofNat] at htest
  refine step_bind hcTest htest (by sep_perm) ?_
  rw [X86.sepConj_comm C, X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_; rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag => ?_
  obtain ⟨hregs3, _, _, hdf3, hzf3, _⟩ := agreeExcept_af_preserves hag
  -- +8: je +2 (not taken)
  have hzfFalse : rb3.rflags.zf = false := by
    have h1' : (rb2.readReg64 .rax &&& 0xffffffffffffffff#64) = rb2.readReg64 .rax := by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    simpa [hzf3, computeLogicFlags, opSizeMask, h1'] using beq_false_of_ne hne0
  have hje : X86.Reaches cfg (base + BitVec.ofNat 64 (callOff + 8))
      (X86.codeAt (base + BitVec.ofNat 64 (callOff + 8)) [0x74#8, 0x02#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (callOff + 10)⌝ ∗ X86.regsOwn rb3) := by
    simpa [evalCond, hzfFalse, bv64_add_ofNat] using step_jcc_rel (cfg := cfg)
      (pc := base + BitVec.ofNat 64 (callOff + 8)) (disp := 2#64) (bs := [0x74#8, 0x02#8])
      (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  refine step_bind hcJe hje (by sep_perm) ?_
  -- +10: pop %rcx
  have hrsp3 : rb3.readReg64 .rsp = rsp - 8#64 := by
    rw [show rb3.readReg64 .rsp = rb2.readReg64 .rsp from by simp [X86Regs.readReg64, hregs3], hC2.1]
  let rb4 := (rb3.writeReg64 .rsp rsp).writeReg64 .rcx pushVal
  have hpop : X86.Reaches cfg (base + BitVec.ofNat 64 (callOff + 10))
      (X86.codeAt (base + BitVec.ofNat 64 (callOff + 10)) [0x59#8] ∗ X86.regsOwn rb3 ∗
        X86.ptsToU64 (rsp - 8#64) .full pushVal)
      (fun pc' => ⌜pc' = base + BitVec.ofNat 64 (callOff + 11)⌝ ∗ X86.regsOwn rb4 ∗
        X86.ptsToU64 (rsp - 8#64) .full pushVal) := by
    have h := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (callOff + 10))
      (bs := [0x59#8]) (dst := .rcx) (rb := rb3) (q := .full) (v := pushVal) (hext _)
      (by decide) (by decide) (by decide)
    dsimp only at h; rw [hrsp3, BitVec.sub_add_cancel rsp 8#64] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hcPop hpop (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := pushVal) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- +11: ret
  have hpres : SysvPreserved sysv6Cc rb (rb4.writeReg64 .rsp (rsp + 8#64)) := by
    have hC2' : SysvPreserved sysv6Cc (rbSetup.writeReg64 .rsp (rbSetup.readReg64 .rsp - 8#64)) rb2 := by
      simpa [hcc, h1] using hC2.2
    refine sysvPreserved_of_callee h1 (by rw [h1_df, hdf]) h1_cs hC2' ?_ ?_ ?_
    · rw [show (rb4.writeReg64 .rsp (rsp + 8#64)).readReg64 .rsp = rb.readReg64 .rsp + 8#64 from rfl, hC2.1]; bv_omega
    · rw [show (rb4.writeReg64 .rsp (rsp + 8#64)).rflags.df = rb3.rflags.df from rfl, hdf3]; rfl
    · intro loc hmem
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [x86LocEnv, rb4, X86Regs.readReg64, X86Regs.writeReg64, hregs3, RegFile.get, RegFile.set]
  have hraxEq : (rb4.writeReg64 .rsp (rsp + 8#64)).readReg64 .rax = rb2.readReg64 .rax := by
    simp [rb4, X86Regs.readReg64, X86Regs.writeReg64, hregs3, RegFile.get, RegFile.set]
  refine finish_ret_step (C := C) (rbPre := rb4) (PostRes := postOfPtr (rb2.readReg64 .rax)) (hext _) hcRet rfl hpres
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((C ∗ X86.regsOwn rb4 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        postOfPtr (rb2.readReg64 .rax)) ∗ (C ∗ C ∗ C ∗ C))) (X86.sepConj_elim_left _ _))
    (by rw [hraxEq]; exact X86.Entails.rfl)

/-! ## 3. Unaligned `operator new` / `operator new[]` Overloads (4 Symbols) -/

/-- `_Znwm`: `push %rax; cmp $1,%rdi; adc $0,%rdi; call malloc; test %rax,%rax; je +2; pop %rcx; ret`. -/
theorem operator_new_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {pre : BitVec 64 → X86.SepProp} {post : BitVec 64 → BitVec 64 → X86.SepProp}
    {mallocStack : Nat} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded operator_newAtom pl)
    (hmalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (abstractMallocSpec pre post mallocStack))
    (hnonnull : ∀ req ptr, post req ptr ⊢ ⌜ptr ≠ 0#64⌝) :
    FnSpecAt cfg (pl.atomAddr operator_newAtom.id) ctx (cxxNewSpec pre post (mallocStack + 16)) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxNewSpec] at hcap ⊢; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr operator_newAtom.id; let rsp := rb.readReg64 .rsp; let req := cxxNewReqSize (rb.readReg64 .rdi)
  have hdup : ctx ⊢ (CodeAtomLoaded operator_newAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hc9, htgt⟩ := extract_plt32_5 (op := 0xe8#8) (off := 9) (sym := "malloc")
    hreal (by decide) (by decide) (by decide) (by decide)
    (by intro r1 hr1; simp [operator_newAtom] at hr1; rcases hr1 with rfl | rfl <;> simp)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind (by simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide))
    (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hcl := steps_clamp_rdi (cfg := cfg) (base := base) (off := 1) (C := X86.codeAt base slice) (rb := rb1)
    hext hdf
    (codeAt_atom_noReloc_eq hreal (off := 1) (len := 4) (by decide) (by decide) (by decide))
    (codeAt_atom_noReloc_eq hreal (off := 5) (len := 4) (by decide) (by decide) (by decide))
  let rbSetup : X86Regs := { rb1.writeReg64 .rdi (cxxNewReqSize (rb1.readReg64 .rdi)) with
    rflags := (computeAdd .Q64 (rb1.readReg64 .rdi) 0#64
      (computeSub .Q64 (rb1.readReg64 .rdi) 1#64 false false).2.cf false).2 }
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.frame
    (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax) ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
      X86.codeAt base slice ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp retAddr ∗ pre req) hcl)) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  refine X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbSetup ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax) ∗ pre req) ∗ X86.codeAt base slice))
      (X86.sepConj_elim_left _ _))
    (fun _ => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => by
      have : readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] := rfl
      rw [this]; exact X86.Entails.rfl))
    (throwing_call_and_epilogue (base := base) (callOff := 9) (C := X86.codeAt base slice) (rbSetup := rbSetup)
      (calleeSpec := abstractMallocSpec pre post mallocStack) (postOfPtr := post req)
      hext hc9
      (codeAt_atom_noReloc_eq hreal (off := 14) (len := 3) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 17) (len := 2) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 19) (len := 1) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 20) (len := 1) (by decide) (by decide) (by decide))
      rfl rfl rfl hsp hdf hrspGe h264 hcap rfl rfl
      (fun loc hmem => by
        simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by rw [htgt]; exact hmalloc)
      (by dsimp only [abstractMallocSpec]; rw [show readCallConvArgs sysv6Cc rbSetup = _ from readCallConvArgs_sysv6 rbSetup]; exact X86.Entails.rfl)
      (fun rbRet => by
        dsimp only [abstractMallocSpec]
        rw [show readCallConvArgs sysv6Cc rbSetup = _ from readCallConvArgs_sysv6 rbSetup,
            show readCallConvRets sysv6Cc rbRet = [.int .w64 (rbRet.readReg64 .rax)] from rfl]
        exact X86.Entails.rfl)
      (hnonnull req))

/-- `_Znam`: 1-instruction `jmp _Znwm` trampoline. -/
theorem operator_new_array_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {spec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded operator_new_arrayAtom pl)
    (hnew : FnSpecAt cfg (pl.symAddr "_Znwm") ctx spec) :
    FnSpecAt cfg (pl.atomAddr operator_new_arrayAtom.id) ctx spec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hnew

private theorem operator_new_nothrow_generic {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {atom : CodeAtom}
    {pre : BitVec 64 → X86.SepProp} {post : BitVec 64 → BitVec 64 → X86.SepProp} {mallocStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0x48#8, 0x83#8, 0xff#8, 0x01#8, 0x48#8, 0x83#8, 0xd7#8, 0x00#8,
                            0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 9, kind := .plt32, target := .sym "malloc" false, addend := -4 }])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (abstractMallocSpec pre post mallocStack)) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (cxxNewSpec pre post mallocStack) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxNewSpec] at hcap ⊢; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id; let req := cxxNewReqSize (rb.readReg64 .rdi)
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hc8, htgt⟩ := extract_plt32_5 (op := 0xe9#8) (off := 8) (sym := "malloc") hreal
    (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide) (by rw [hrel]; simp)
    (by intro r1 hr1; rw [hrel] at hr1; simp at hr1; subst hr1; simp)
  have hcl := steps_clamp_rdi (cfg := cfg) (base := base) (off := 0) (C := X86.codeAt base slice) (rb := rb) hext hdf
    (codeAt_atom_noReloc_eq hreal (off := 0) (len := 4) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
    (codeAt_atom_noReloc_eq hreal (off := 4) (len := 4) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
  rw [BitVec.add_zero] at hcl
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.frame
    (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ pre req) hcl)) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  let rb2 : X86Regs := { rb.writeReg64 .rdi req with
    rflags := (computeAdd .Q64 (rb.readReg64 .rdi) 0#64 (computeSub .Q64 (rb.readReg64 .rdi) 1#64 false false).2.cf false).2 }
  have hjmp := step_jmp_rel (cfg := cfg) (pc := base + 8#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe9#8, b0, b1, b2, b3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_jmpRel_5 b0 b1 b2 b3)
  rw [show BitVec.ofNat 64 ([0xe9#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt] at hjmp
  refine step_bind hc8 hjmp (by sep_perm) ?_
  have hcall := hmalloc rb2 retAddr cap hsp rfl hcap
  dsimp only [abstractMallocSpec] at hcall
  rw [show readCallConvArgs sysv6Cc rb2 = _ from readCallConvArgs_sysv6 rb2] at hcall
  refine X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb2 ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ pre req) ∗
        X86.codeAt base slice)) (X86.sepConj_elim_left _ _))
    (fun _ => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb3 =>
      X86.pure_sepConj_elim_left fun hpres2 => X86.pure_sepConj_intro_left
        ⟨hpres2.1, by rw [hpres2.2.1, show rb2.rflags.df = false from rfl, hdf], fun loc hmem => by
          rw [hpres2.2.2 loc hmem]
          simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩ X86.Entails.rfl)) hcall

/-- `_ZnwmRKSt9nothrow_t`. -/
theorem operator_new_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {pre : BitVec 64 → X86.SepProp} {post : BitVec 64 → BitVec 64 → X86.SepProp}
    {mallocStack : Nat} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_newAtom pl)
    (hmalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (abstractMallocSpec pre post mallocStack)) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_newAtom.id) ctx (cxxNewSpec pre post mallocStack) :=
  operator_new_nothrow_generic hprog rfl rfl hcode hmalloc

/-- `_ZnamRKSt9nothrow_t`. -/
theorem operator_new_array_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {pre : BitVec 64 → X86.SepProp} {post : BitVec 64 → BitVec 64 → X86.SepProp}
    {mallocStack : Nat} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_new_arrayAtom pl)
    (hmalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (abstractMallocSpec pre post mallocStack)) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_new_arrayAtom.id) ctx (cxxNewSpec pre post mallocStack) :=
  operator_new_nothrow_generic hprog rfl rfl hcode hmalloc

/-! ## 4. Aligned `operator new` / `operator new[]` Overloads (4 Symbols) -/

/-- `_ZnwmSt11align_val_t`. -/
theorem operator_new_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    {pre : BitVec 64 → BitVec 64 → X86.SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp} {alignedStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_new_s5Atom pl)
    (haligned : FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx (abstractAlignedAllocSpec pre post alignedStack))
    (hnonnull : ∀ align req ptr, post align req ptr ⊢ ⌜ptr ≠ 0#64⌝) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_new_s5Atom.id) ctx
      (cxxNewAlignedSpec pre post (alignedStack + 16)) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxNewAlignedSpec] at hcap ⊢; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr cxx_abi_x86_operator_new_s5Atom.id; let rsp := rb.readReg64 .rsp
  let align := rb.readReg64 .rsi; let req := cxxNewReqSize (rb.readReg64 .rdi)
  have hdup : ctx ⊢ (CodeAtomLoaded cxx_abi_x86_operator_new_s5Atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hc18, htgt⟩ := extract_plt32_5 (op := 0xe8#8) (off := 18)
    (sym := "aligned_alloc") hreal (by decide) (by decide) (by decide) (by decide)
    (by intro r1 hr1; simp [cxx_abi_x86_operator_new_s5Atom] at hr1; rcases hr1 with rfl | rfl <;> simp)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  refine step_bind (by simpa [base, BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide))
    (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hsw := steps_clamp_swap_aligned (cfg := cfg) (base := base) (off := 1) (C := X86.codeAt base slice) (rb := rb1)
    hext hdf
    (codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide))
    (codeAt_atom_noReloc_eq hreal (off := 4) (len := 4) (by decide) (by decide) (by decide))
    (codeAt_atom_noReloc_eq hreal (off := 8) (len := 4) (by decide) (by decide) (by decide))
    (codeAt_atom_noReloc_eq hreal (off := 12) (len := 3) (by decide) (by decide) (by decide))
    (codeAt_atom_noReloc_eq hreal (off := 15) (len := 3) (by decide) (by decide) (by decide))
  let rbSetup : X86Regs :=
    (({ (rb1.writeReg64 .rax (rb1.readReg64 .rdi)).writeReg64 .rax (cxxNewReqSize (rb1.readReg64 .rdi)) with
        rflags := (computeAdd .Q64 (rb1.readReg64 .rdi) 0#64
          (computeSub .Q64 (rb1.readReg64 .rdi) 1#64 false false).2.cf false).2 }.writeReg64
      .rdi (rb1.readReg64 .rsi)).writeReg64 .rsi (cxxNewReqSize (rb1.readReg64 .rdi)))
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.frame
    (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax) ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
      X86.codeAt base slice ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp retAddr ∗ pre align req) hsw)) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  refine X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbSetup ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes (rsp - 8#64) (cap - 8) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rax) ∗ pre align req) ∗ X86.codeAt base slice))
      (X86.sepConj_elim_left _ _))
    (fun _ => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => by
      have : readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] := rfl
      rw [this]; exact X86.Entails.rfl))
    (throwing_call_and_epilogue (base := base) (callOff := 18) (C := X86.codeAt base slice) (rbSetup := rbSetup)
      (calleeSpec := abstractAlignedAllocSpec pre post alignedStack) (postOfPtr := post align req)
      hext hc18
      (codeAt_atom_noReloc_eq hreal (off := 23) (len := 3) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 26) (len := 2) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 28) (len := 1) (by decide) (by decide) (by decide))
      (codeAt_atom_noReloc_eq hreal (off := 29) (len := 1) (by decide) (by decide) (by decide))
      rfl rfl rfl hsp hdf hrspGe h264 hcap rfl rfl
      (fun loc hmem => by
        simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by rw [htgt]; exact haligned)
      (by dsimp only [abstractAlignedAllocSpec]; rw [show readCallConvArgs sysv6Cc rbSetup = _ from readCallConvArgs_sysv6 rbSetup]; exact X86.Entails.rfl)
      (fun rbRet => by
        dsimp only [abstractAlignedAllocSpec]
        rw [show readCallConvArgs sysv6Cc rbSetup = _ from readCallConvArgs_sysv6 rbSetup,
            show readCallConvRets sysv6Cc rbRet = [.int .w64 (rbRet.readReg64 .rax)] from rfl]
        exact X86.Entails.rfl)
      (hnonnull align req))

/-- `_ZnamSt11align_val_t`: 1-instruction `jmp _ZnwmSt11align_val_t` trampoline. -/
theorem operator_new_array_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {spec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_new_array_s6Atom pl)
    (hnew : FnSpecAt cfg (pl.symAddr "_ZnwmSt11align_val_t") ctx spec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_new_array_s6Atom.id) ctx spec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hnew

private theorem operator_new_aligned_nothrow_generic {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {atom : CodeAtom}
    {pre : BitVec 64 → BitVec 64 → X86.SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp} {alignedStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hbytes : atom.bytes = [0x48#8, 0x89#8, 0xf8#8, 0x48#8, 0x83#8, 0xff#8, 0x01#8,
                            0x48#8, 0x83#8, 0xd0#8, 0x00#8, 0x48#8, 0x89#8, 0xf7#8,
                            0x48#8, 0x89#8, 0xc6#8, 0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hrel : atom.relocs = [{ offset := 18, kind := .plt32, target := .sym "aligned_alloc" false, addend := -4 }])
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (haligned : FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx (abstractAlignedAllocSpec pre post alignedStack)) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (cxxNewAlignedSpec pre post alignedStack) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [cxxNewAlignedSpec] at hcap ⊢; rw [show readCallConvArgs sysv6Cc rb = _ from readCallConvArgs_sysv6 rb]; dsimp only
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr atom.id; let size := rb.readReg64 .rdi
  let align := rb.readReg64 .rsi; let req := cxxNewReqSize size
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  obtain ⟨b0, b1, b2, b3, hc17, htgt⟩ := extract_plt32_5 (op := 0xe9#8) (off := 17)
    (sym := "aligned_alloc") hreal (by rw [hrel]; decide) (by rw [hbytes]; decide)
    (by rw [hbytes]; decide) (by rw [hrel]; simp)
    (by intro r1 hr1; rw [hrel] at hr1; simp at hr1; subst hr1; simp)
  have hsw := steps_clamp_swap_aligned (cfg := cfg) (base := base) (off := 0) (C := X86.codeAt base slice) (rb := rb) hext hdf
    (codeAt_atom_noReloc_eq hreal (off := 0) (len := 3) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
    (codeAt_atom_noReloc_eq hreal (off := 3) (len := 4) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
    (codeAt_atom_noReloc_eq hreal (off := 7) (len := 4) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
    (codeAt_atom_noReloc_eq hreal (off := 11) (len := 3) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
    (codeAt_atom_noReloc_eq hreal (off := 14) (len := 3) (by rw [hrel]; decide) (by rw [hbytes]; decide) (by rw [hbytes]; decide))
  rw [BitVec.add_zero] at hsw
  refine X86.Reaches.trans (X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.frame
    (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ pre align req) hsw)) fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_; rw [hpc1]
  let rb3 : X86Regs := { (rb.writeReg64 .rax size).writeReg64 .rax req with
    rflags := (computeAdd .Q64 size 0#64 (computeSub .Q64 size 1#64 false false).2.cf false).2 }
  let rb5 := (rb3.writeReg64 .rdi align).writeReg64 .rsi req
  have hjmp := step_jmp_rel (cfg := cfg) (pc := base + 17#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe9#8, b0, b1, b2, b3]) (rb := rb5) (hext _) (by simp) (by simp) (decode_jmpRel_5 b0 b1 b2 b3)
  rw [show BitVec.ofNat 64 ([0xe9#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt] at hjmp
  refine step_bind hc17 hjmp (by sep_perm) ?_
  have hcall := haligned rb5 retAddr cap hsp rfl hcap
  dsimp only [abstractAlignedAllocSpec] at hcall
  rw [show readCallConvArgs sysv6Cc rb5 = _ from readCallConvArgs_sysv6 rb5] at hcall
  refine X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb5 ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ pre align req) ∗
        X86.codeAt base slice)) (X86.sepConj_elim_left _ _))
    (fun _ => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb6 =>
      X86.pure_sepConj_elim_left fun hpres5 => X86.pure_sepConj_intro_left
        ⟨hpres5.1, by rw [hpres5.2.1, show rb5.rflags.df = false from rfl, hdf], fun loc hmem => by
          rw [hpres5.2.2 loc hmem]
          simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩ X86.Entails.rfl)) hcall

/-- `_ZnwmSt11align_val_tRKSt9nothrow_t`. -/
theorem operator_new_aligned_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pre : BitVec 64 → BitVec 64 → X86.SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp} {alignedStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_new_s7Atom pl)
    (haligned : FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx (abstractAlignedAllocSpec pre post alignedStack)) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_new_s7Atom.id) ctx (cxxNewAlignedSpec pre post alignedStack) :=
  operator_new_aligned_nothrow_generic hprog rfl rfl hcode haligned

/-- `_ZnamSt11align_val_tRKSt9nothrow_t`. -/
theorem operator_new_array_aligned_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pre : BitVec 64 → BitVec 64 → X86.SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp} {alignedStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_new_array_s8Atom pl)
    (haligned : FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx (abstractAlignedAllocSpec pre post alignedStack)) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_new_array_s8Atom.id) ctx (cxxNewAlignedSpec pre post alignedStack) :=
  operator_new_aligned_nothrow_generic hprog rfl rfl hcode haligned

/-! ## 5. Global `operator delete` / `operator delete[]` Trampolines (12 Symbols) -/

theorem operator_delete_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr operator_deleteAtom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_sized_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_deleteAtom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_deleteAtom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr operator_delete_arrayAtom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_sized_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_arrayAtom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_arrayAtom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_s13Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_s13Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_array_s14Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_array_s14Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_s15Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_s15Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_array_s16Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_array_s16Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_sized_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_s17Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_s17Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_sized_aligned_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_array_s18Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_array_s18Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_aligned_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_s19Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_s19Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

theorem operator_delete_array_aligned_nothrow_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_x86_operator_delete_array_s20Atom pl)
    (hfree : FnSpecAt cfg (pl.symAddr "free") ctx freeSpec) :
    FnSpecAt cfg (pl.atomAddr cxx_abi_x86_operator_delete_array_s20Atom.id) ctx freeSpec :=
  tail_jmp_rel32_fnSpecAt hprog rfl rfl hcode hfree

end VerifiedLibraries.CxxAbiX86

end
