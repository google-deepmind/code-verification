/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringFrame
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCore

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringGrowSteps

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
# LLVM `libc++` `std::__1::basic_string<char>::push_back(char)` Proof (`StringPushBack`)

SysV x86-64 machine-code `FnSpecAt` proofs for `std_1_basic_string_push_backAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc`):
1. `libcxx_string_push_back_inplace_fnSpecAt`: zero-callee in-place fast path when capacity suffices.
2. `libcxx_string_push_back_fnSpecAt`: full SSO + Long in-place and heap-growing slow path
   (`_Znwm`, `memmove`, `_ZdlPvm`).
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Growth Capacity & Public Specifications -/

/-- Allocation byte capacity chosen by `basic_string<char>::push_back` when the buffer is full. -/
@[expose] def pushBackGrowCap (len : Nat) : Nat := ((2 * len) / 8 + 1) * 8

theorem pushBackGrowCap_eq_align {len : Nat} (hge : 22 ≤ len) :
    alignAllocSize (max (len + 1) (2 * len)) = pushBackGrowCap len := by
  have hmax : max (len + 1) (2 * len) = 2 * len := by omega
  rw [hmax]; unfold alignAllocSize Libcxx.Pure.alignUp8 pushBackGrowCap; split <;> omega

theorem pushBackGrowCap_mod2 (len : Nat) : pushBackGrowCap len % 2 = 0 := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_ge_24 {len : Nat} (h : 22 ≤ len) : 24 ≤ pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

theorem pushBackGrowCap_gt_succ {len : Nat} (h : 22 ≤ len) : len + 1 < pushBackGrowCap len := by
  unfold pushBackGrowCap; omega

/-- Owning `std::string` at `strPtr` with at least 1 byte of free capacity. -/
@[expose] def LibcxxStringHasRoomAt (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : X86.SepProp :=
  (⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)

theorem libcxxStringAt_hasRoom_of_lt_22 {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} (hlt : bs.length < 22) :
    LibcxxStringAt block strPtr bs ⊢ LibcxxStringHasRoomAt block strPtr bs := by
  refine libcxxStringAt_cases ?_ ?_
  · exact X86.Entails.trans (X86.pure_sepConj_intro_left hlt X86.Entails.rfl) (X86.sepOr_intro_left _ _)
  · intro cap dataPtr
    refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ cap)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ dataPtr)
    unfold LibcxxStringLongAt
    exact X86.pure_sepConj_elim_left fun h =>
      X86.pure_sepConj_intro_left (by omega) (X86.pure_sepConj_intro_left h X86.Entails.rfl)

/-- Zero-callee SysV x86-64 contract for `push_back(char)` when capacity suffices. -/
@[expose] def libcxxStringPushBackInplaceSpec (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (ch : BitVec 8) : FnSpec where
  cc := sysv6Cc
  stackNeed := 80
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 (BitVec.zeroExtend 64 ch)]⌝ ∗
        LibcxxStringHasRoomAt block strPtr bs
      post := fun _ _ => LibcxxStringAt block strPtr (bs ++ [ch]) }

/-- Full SysV x86-64 contract for `push_back(char)` covering both in-place and growing paths. -/
@[expose] def libcxxStringPushBackSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64)
    (bs : List (BitVec 8)) (ch : BitVec 8) (stackNeed : Nat := 80) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 (BitVec.zeroExtend 64 ch)] ∧
          bs.length ≤ 0x7ffffffffffffff3⌝ ∗
        LibcxxStringAt block strPtr bs ∗ heapPre
      post := fun _ _ => LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost }

/-! ## 2. Local Compact Step Macros & Tiny Register Lemmas -/

private abbrev pbAtom := std_1_basic_string_push_backAtom

local macro "pb_mov" off:term "," bs:term "," dst:term "," src:term "," vs:term "," h:term : tactic =>
  `(tactic| refine k_mov_rr (atom := pbAtom) (off := $off) (bs := $bs) (dst := $dst) (src := $src) (vs := $vs)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $h ?_)

local macro "pb_movi32" off:term "," bs:term "," dst:term "," imm:term : tactic =>
  `(tactic| refine k_mov_ri32 (atom := pbAtom) (off := $off) (bs := $bs) (dst := $dst) (imm := $imm)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) ?_)

local macro "pb_lea" off:term "," bs:term "," dst:term "," baseR:term "," disp:term "," vb:term "," h:term : tactic =>
  `(tactic| refine k_lea_r64_disp (atom := pbAtom) (off := $off) (bs := $bs) (dst := $dst) (baseR := $baseR)
    (disp := $disp) (vb := $vb) (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) $h ?_)

local macro "pb_jmp" off:term "," tgt:term "," bs:term "," disp:term : tactic =>
  `(tactic| refine k_jmp (atom := pbAtom) (off := $off) (target := $tgt) (bs := $bs) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "pb_jt" off:term "," tgt:term "," bs:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_t (atom := pbAtom) (off := $off) (target := $tgt) (bs := $bs) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $hc (by decide) ?_)

local macro "pb_jf" off:term "," bs:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_f (atom := pbAtom) (off := $off) (bs := $bs) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) $hc ?_)

local macro "pb_cmov" off:term "," bs:term "," cc:term "," dst:term "," src:term "," vs:term "," c:term "," hc:term "," hs:term : tactic =>
  `(tactic| refine k_cmov_rr (atom := pbAtom) (off := $off) (bs := $bs) (cc := $cc) (dst := $dst) (src := $src)
    (vs := $vs) (c := $c) (by assumption) (by assumption) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) $hc $hs ?_)

private theorem readReg8_lo_eq {rb : X86Regs} {r8 : Reg8} (r : Reg64) {v : BitVec 64}
    (hlo : r8.isHigh = false) (hr : r8.toReg64 = r) (hv : rb.readReg64 r = v) :
    rb.readReg8 r8 = v.truncate 8 := by
  have h1 : rb.regs.get r = v := hv
  simp only [X86Regs.readReg8, hlo, hr, h1, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', BitVec.truncate]

private theorem readReg64_writeReg32_eq (rb : X86Regs) (r : Reg64) (v : BitVec 32) :
    (rb.writeReg32 r v).readReg64 r = v.zeroExtend 64 :=
  readReg64_writeReg64_eq rb r (v.zeroExtend 64)

private theorem readReg64_writeReg32_ne (rb : X86Regs) {r1 r2 : Reg64} (v : BitVec 32) (hne : r1 ≠ r2) :
    (rb.writeReg32 r1 v).readReg64 r2 = rb.readReg64 r2 :=
  readReg64_writeReg64_ne rb hne (v.zeroExtend 64)

private theorem readReg8_writeReg32_ne (rb : X86Regs) (r1 : Reg64) (r2 : Reg8) (v : BitVec 32) (hne : r1 ≠ r2.toReg64) :
    (rb.writeReg32 r1 v).readReg8 r2 = rb.readReg8 r2 :=
  readReg8_writeReg64_ne rb (v.zeroExtend 64) hne.symm

private theorem trunc8_zeroExt64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_zeroExt64 (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]

private theorem trunc8_zeroExt32_64 (b : BitVec 8) : ((b.zeroExtend 32).zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_add_neg1 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h2 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 := rfl
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h1, h2, hc]; omega

/-! ## 3. Shared Epilogue (`0x11d`) & Growth Cap Block (`0x79..0xb1`) -/

private theorem push_back_tail_11d {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb rbOrig : X86Regs} {retAddr bufPtr : BitVec 64} {len cap : Nat}
    {ch oldB : BitVec 8} {F PostRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hcap : 72 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hsp : rb.readReg64 .rsp = rbOrig.readReg64 .rsp - 72#64) (hdf : rb.rflags.df = rbOrig.rflags.df)
    (hr12 : rb.readReg64 .r12 = bufPtr) (hr15 : rb.readReg64 .r15 = BitVec.ofNat 64 len)
    (hsil : rb.readReg8 .sil = ch)
    (hPost : (X86.ptsToU8 (bufPtr + BitVec.ofNat 64 len) .full ch ∗
      X86.ptsToU8 (bufPtr + BitVec.ofNat 64 (len + 1)) .full 0#8 ∗ F) ⊢ PostRes) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x11d#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.ptsToU8 (bufPtr + BitVec.ofNat 64 len) .full oldB ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (len + 1)) 1 ∗
        X86.ptsToUninit (rbOrig.readReg64 .rsp - 72#64) 24 ∗
        Frame6Saved rbOrig (rbOrig.readReg64 .rsp) ∗
        X86.stackBytes (rbOrig.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗ F)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rbOrig rb'⌝ ∗ X86.regsOwn rb' ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗ PostRes) := by
  have ha0 : bufPtr + BitVec.ofNat 64 len + 0#64 = bufPtr + BitVec.ofNat 64 len := BitVec.add_zero _
  have ha1 : bufPtr + BitVec.ofNat 64 len + 1#64 = bufPtr + BitVec.ofNat 64 (len + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine X86.Reaches.mono_pre (by rw [ha0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.ptsToU8 (bufPtr + BitVec.ofNat 64 len + 0#64) .full oldB ∗ _)
    (k_store_u8_sib1_r8 (atom := pbAtom) (off := 0x11d) (bs := [0x43#8, 0x88#8, 0x34#8, 0x3c#8])
      (baseR := .r12) (idxR := .r15) (src8 := .sil) (disp := 0#64) (vb := bufPtr)
      (vi := BitVec.ofNat 64 len) (vs := ch) (oldB := oldB) (rb := rb)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hr12 hr15 hsil ?_)
  rw [ha0]
  refine X86.Reaches.mono_pre (by rw [ha1]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 len + 1#64) 1 ∗ _)
    (k_store_u8_sib1_uninit_imm (atom := pbAtom) (off := 0x121) (bs := [0x43#8, 0xc6#8, 0x44#8, 0x3c#8, 0x01#8, 0x00#8])
      (baseR := .r12) (idxR := .r15) (disp := 1#64) (imm := 0#64) (vb := bufPtr) (vi := BitVec.ofNat 64 len) (rb := rb)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hr12 hr15 ?_)
  rw [ha1]
  refine X86.Reaches.mono_pre (by sep_perm)
    (epilogue6_ret (atom := pbAtom) (off := 0x127) (loc := 24) (locByte := 0x18#8)
      (rb := rb) (rbOrig := rbOrig) (retAddr := retAddr) (cap := cap)
      (PostRes := X86.ptsToU8 (bufPtr + BitVec.ofNat 64 len) .full ch ∗
        X86.ptsToU8 (bufPtr + BitVec.ofNat 64 (len + 1)) .full 0#8 ∗ F)
      (postFun := fun _ => PostRes) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by omega) h264 hsp hdf (fun _ _ => hPost))

private theorem pb_grow_cap_79 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {len : Nat} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hge22 : 22 ≤ len) (hmaxLen : len ≤ 0x7ffffffffffffff3)
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 len)
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 (len + 1))
    (hk : ∀ rb', rb'.readReg64 .rbp = BitVec.ofNat 64 (pushBackGrowCap len) →
      (∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rbp → rb'.readReg64 r = rb.readReg64 r) →
      rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr pbAtom.id + 0xb1#64) (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x79#64) (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine k_grow_cap (atom := pbAtom) (off := 0x79) (curR := .rax) (tmpR := .rdx) (reqR := .rcx) (limR := .rcx) (dstR := .rbp)
    (b0 := [0x48#8, 0x8d#8, 0x14#8, 0x00#8]) (b1 := [0x48#8, 0x39#8, 0xd1#8])
    (b2 := [0x48#8, 0x0f#8, 0x47#8, 0xd1#8]) (b3 := [0x48#8, 0x83#8, 0xe2#8, 0xf8#8])
    (b4 := [0x48#8, 0x83#8, 0xc2#8, 0x08#8])
    (b5 := [0x48#8, 0xb9#8, 0xf3#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
    (b6 := [0x48#8, 0x39#8, 0xc8#8]) (b7 := [0x48#8, 0xc7#8, 0xc0#8, 0xf8#8, 0xff#8, 0xff#8, 0xff#8])
    (b8 := [0x48#8, 0x0f#8, 0x46#8, 0xc2#8]) (b9 := [0x48#8, 0x83#8, 0xf8#8, 0x18#8])
    (b10 := [0xbd#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8]) (b11 := [0x48#8, 0x0f#8, 0x45#8, 0xe8#8])
    (curCap := len) (req := len + 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hmaxLen (by omega)
    hext hreal (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hrax hrcx fun rb' hrbp hreg hdf => ?_
  rw [pushBackGrowCap_eq_align hge22] at hrbp
  exact hk rb' hrbp hreg hdf

/-! ## 4. Growth Path Tail (`0xe8..ret`) & Growth Body (`0x58..0xe8`) -/

private theorem push_back_grow_e8 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctx heapPost : X86.SepProp} {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr newPtr retAddr w0 : BitVec 64} {bs : List (BitVec 8)} {ch : BitVec 8}
    {newCap cap : Nat} {rb rbe8 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap) (hNewCapGt : bs.length + 1 < newCap)
    (hNewNe : newPtr ≠ 0#64) (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 72 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hspE8 : rbe8.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdfE8 : rbe8.rflags.df = false)
    (hrbpE8 : rbe8.readReg64 .rbp = BitVec.ofNat 64 newCap) (hr12E8 : rbe8.readReg64 .r12 = newPtr)
    (hr14E8 : rbe8.readReg64 .r14 = strPtr) (hr15E8 : rbe8.readReg64 .r15 = BitVec.ofNat 64 bs.length) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0xe8#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbe8 ∗
        X86.ptsToUninit strPtr 24 ∗ X86.ptsTo newPtr .full bs ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heapPost ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  have h24Split : X86.ptsToUninit strPtr 24 =
      (X86.ptsToUninit strPtr 8 ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ X86.ptsToUninit (strPtr + 16#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, X86.ptsToUninit_add (by omega),
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  rw [h24Split]
  refine k_or_ri64 (atom := pbAtom) (off := 0xe8) (bs := [0x48#8, 0x83#8, 0xcd#8, 0x01#8]) (dst := .rbp)
    (imm := 1#64) (vd := BitVec.ofNat 64 newCap) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hrbpE8 fun rbec hregsEC hdfEC => ?_
  have hr14EC : rbec.readReg64 .r14 = strPtr := by
    rw [readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hr14E8]
  refine X86.Reaches.mono_pre (by rw [BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbec ∗ X86.ptsToUninit (strPtr + 0#64) 8 ∗ _)
    (k_store_u64_uninit (atom := pbAtom) (off := 0xec) (bs := [0x49#8, 0x89#8, 0x2e#8]) (baseR := .r14) (src := .rbp)
      (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 64 newCap ||| 1#64) (rb := rbec)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hr14EC
      (by rw [readReg64_of_regs_eq hregsEC, readReg64_writeReg64_eq]) ?_)
  rw [BitVec.add_zero]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbec ∗ X86.ptsToUninit (strPtr + 16#64) 8 ∗ _)
    (k_store_u64_uninit (atom := pbAtom) (off := 0xef) (bs := [0x4d#8, 0x89#8, 0x66#8, 0x10#8]) (baseR := .r14) (src := .r12)
      (disp := 16#64) (vb := strPtr) (vs := newPtr) (rb := rbec) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) hr14EC (by rw [readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hr12E8]) ?_)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbec ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗ _)
    (k_load_u32 (atom := pbAtom) (off := 0xf3) (bs := [0x8b#8, 0x74#8, 0x24#8, 0x0c#8]) (dst := .rsi) (baseR := .rsp)
      (disp := 12#64) (vb := rb.readReg64 .rsp - 72#64) (v := BitVec.zeroExtend 32 ch) (rb := rbec) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hspE8]) ?_)
  pb_jmp 0xf7, 0x115, [0xeb#8, 0x1c#8], 0x1c#64
  pb_lea 0x115, [0x49#8, 0x8d#8, 0x47#8, 0x01#8], .rax, .r15, 1#64, (BitVec.ofNat 64 bs.length),
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hr15E8])
  rw [← BitVec.ofNat_add]
  let rb119 := (rbec.writeReg64 .rsi ((BitVec.zeroExtend 32 ch).zeroExtend 64)).writeReg64 .rax (BitVec.ofNat 64 (bs.length + 1))
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb119 ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ _)
    (k_store_u64_uninit (atom := pbAtom) (off := 0x119) (bs := [0x49#8, 0x89#8, 0x46#8, 0x08#8]) (baseR := .r14) (src := .rax)
      (disp := 8#64) (vb := strPtr) (vs := BitVec.ofNat 64 (bs.length + 1)) (rb := rb119)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr14EC])
      (readReg64_writeReg64_eq _ _ _) ?_)
  have hReclaimLoc : (X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
      X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
      X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0) ⊢ |==> X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 := by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono (ptsToU32_to_uninit _ _)
      (by unfold X86.ptsToU64; simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (rb.readReg64 .rsp - 72#64 + 16#64) (AsmCore.leBytes64 w0)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _))
      (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_))
    rw [show rb.readReg64 .rsp - 72#64 + 16#64 = rb.readReg64 .rsp - 72#64 + 12#64 + 4#64 by bv_omega,
      ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]; exact X86.Entails.rfl
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hReclaimLoc)) ?_
  refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
  have hTailSplit : newCap - bs.length = 1 + (1 + (newCap - (bs.length + 2))) := by omega
  have ha1 : newPtr + BitVec.ofNat 64 bs.length + 1#64 = newPtr + BitVec.ofNat 64 (bs.length + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : newPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = newPtr + BitVec.ofNat 64 (bs.length + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hTailSplit, X86.ptsToUninit_add (by have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega),
    ha1, X86.ptsToUninit_add (by have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega), ha2]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗ _)
    (X86.Reaches.ptsToUninit_to_ptsTo _ _ fun b1 hb1 => ?_)
  match b1, hb1 with
  | [oldByte], _ =>
    refine X86.Reaches.mono_pre (by unfold X86.ptsToU8; sep_perm)
      (push_back_tail_11d (bufPtr := newPtr) (len := bs.length) (ch := ch) (oldB := oldByte)
        (rb := rb119) (rbOrig := rb) (retAddr := retAddr) (cap := cap) hext hreal hcap h264
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hspE8])
        (by dsimp only [rb119]; rw [rflags_writeReg64, rflags_writeReg64, hdfEC, hdfE8, hdf])
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hr12E8])
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_of_regs_eq hregsEC, readReg64_writeReg64_ne _ (by decide), hr15E8])
        (by dsimp only [rb119]; rw [readReg8_writeReg64_ne _ _ (by decide)]
            exact (readReg8_lo_eq .rsi rfl rfl (readReg64_writeReg64_eq _ _ _)).trans (trunc8_zeroExt32_64 ch))
        (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
            X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            X86.ptsToU64 (strPtr + 16#64) .full newPtr ∗ X86.ptsTo newPtr .full bs ∗
            X86.ptsToU8 (newPtr + BitVec.ofNat 64 bs.length) .full ch ∗
            X86.ptsToU8 (newPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 2)) (newCap - (bs.length + 2)) ∗
            block newPtr newCap) ∗ heapPost ∗ ctx)
          (X86.Entails.trans (X86.sepConj_mono
            (X86.Entails.trans (libcxxStringLongAt_push_back hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa)
              (libcxxStringAt_of_long block strPtr _ newCap newPtr))
            (X86.sepConj_elim_left _ _)) X86.Entails.rfl)))

private theorem push_back_grow_d6 {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {heapMid heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr newPtr oldData retAddr w0 w1 w2 : BitVec 64}
    {bs : List (BitVec 8)} {ch : BitVec 8} {newCap oldCap delStack cap : Nat}
    {rb rbd6 : X86Regs} {slice : List (BitVec 8)} {isLong : Bool}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hSsoGrow : heapMid ⊢ heapPost) (hge22 : 22 ≤ bs.length)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap) (hNewCapGt : bs.length + 1 < newCap)
    (hNewNe : newPtr ≠ 0#64) (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 80 + delStack ≤ cap) (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64))
    (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat) (h264 : cap ≤ 2 ^ 64)
    (hdel : 22 ≤ bs.length → ∀ oldPtr, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapMid heapPost block oldPtr (bs.length + 1) delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ bs.length + 1 = oldCap ∧
        w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w1 = BitVec.ofNat 64 bs.length ∧ w2 = oldData ∧ oldData ≠ 0#64
      else bs.length = 22 ∧ w0.truncate 8 = BitVec.ofNat 8 44)
    (hspD6 : rbd6.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdfD6 : rbd6.rflags.df = false)
    (hrbxD6 : rbd6.readReg64 .rbx = w2) (hrbpD6 : rbd6.readReg64 .rbp = BitVec.ofNat 64 newCap)
    (hr12D6 : rbd6.readReg64 .r12 = newPtr) (hr13D6 : rbd6.readReg64 .r13 = w0 &&& 0xfffffffffffffffe#64)
    (hr14D6 : rbd6.readReg64 .r14 = strPtr) (hr15D6 : rbd6.readReg64 .r15 = BitVec.ofNat 64 bs.length) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0xd6#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbd6 ∗
        X86.ptsToUninit strPtr 24 ∗
        (if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) ∗
        X86.ptsTo newPtr .full bs ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heapMid ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbd6 ∗
        X86.ptsToU8 (rb.readReg64 .rsp - 72#64 + 16#64) .full (w0.truncate 8) ∗ _)
    (k_test_m8_imm (atom := pbAtom) (off := 0xd6) (bs := [0xf6#8, 0x44#8, 0x24#8, 0x10#8, 0x01#8])
      (baseR := .rsp) (disp := 16#64) (imm := 1#64) (vb := rb.readReg64 .rsp - 72#64) (b := w0.truncate 8)
      (rb := rbd6) (q := .full) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hspD6 fun rbdb hregsDB heDB _ hdfDB => ?_)
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbdb ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗ _) ?_
  cases isLong
  · rcases hInv with ⟨_, hw0⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    pb_jt 0xdb, 0xe8, [0x74#8, 0x0b#8], .e, 0x0b#64, (by rw [heDB, hw0]; rfl)
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbdb ∗ X86.ptsToUninit strPtr 24 ∗
          X86.ptsTo newPtr .full bs ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          block newPtr newCap ∗ heapMid ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
          X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSsoGrow)))))))))
      (push_back_grow_e8 (w0 := w0) hext hreal hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf (by omega) h264
        (by rw [readReg64_of_regs_eq hregsDB, hspD6]) (hdfDB.trans hdfD6)
        (by rw [readReg64_of_regs_eq hregsDB, hrbpD6]) (by rw [readReg64_of_regs_eq hregsDB, hr12D6])
        (by rw [readReg64_of_regs_eq hregsDB, hr14D6]) (by rw [readReg64_of_regs_eq hregsDB, hr15D6]))
  · rcases hInv with ⟨_, heven, hfull, hw0, _, hw2, hdne⟩
    simp only [↓reduceIte]
    pb_jf 0xdb, [0x74#8, 0x0b#8], .e, 0x0b#64,
      (by rw [heDB, hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl)
    pb_mov 0xdd, [0x48#8, 0x89#8, 0xdf#8], .rdi, .rbx, oldData, (by rw [readReg64_of_regs_eq hregsDB, hrbxD6, hw2])
    have hr13Mask : (w0 &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 (bs.length + 1) := by
      rw [hw0, long_capWord_mask heven, hfull]
    pb_mov 0xe0, [0x4c#8, 0x89#8, 0xee#8], .rsi, .r13, (BitVec.ofNat 64 (bs.length + 1)),
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsDB, hr13D6, hr13Mask])
    let rbe3 := (rbdb.writeReg64 .rdi oldData).writeReg64 .rsi (BitVec.ofNat 64 (bs.length + 1))
    have hspE3 : rbe3.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
      dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_of_regs_eq hregsDB, hspD6]
    have hdfE3 : rbe3.rflags.df = false := by simp [rbe3, rflags_writeReg64, hdfDB, hdfD6]
    rw [← hfull]
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := pbAtom) (off := 0xe3) (sym := "_ZdlPvm") (weak := false)
        (calleeSpec := cxxDeleteBlockSpec heapMid heapPost block oldData (bs.length + 1) delStack) (rb := rbe3) (cap := cap - 72)
        (F := X86.ptsToUninit strPtr 24 ∗ X86.ptsTo newPtr .full bs ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗ block newPtr newCap ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
          X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefDel rfl rfl rfl
        (by rw [hspE3]; exact hAl) (by rw [hspE3]; exact hGe8) hdfE3
        (by dsimp only [cxxDeleteBlockSpec]; omega) (hdel hge22 oldData)
        fun rbe8 hspE8' hdfE8' _ hrbpE8' hr12E8' _ hr14E8' hr15E8' => ?_)
    · dsimp only [cxxDeleteBlockSpec]; rw [hspE3]
      have ha : (readCallConvArgs sysv6Cc rbe3).take 2 = [.int .w64 oldData, .int .w64 (BitVec.ofNat 64 (bs.length + 1))] := by
        change [Val.int .w64 (rbe3.readReg64 .rdi), Val.int .w64 (rbe3.readReg64 .rsi)] = _
        dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_eq]
      rw [ha]; exact X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, hdne⟩ X86.Entails.rfl))))))
    dsimp only [cxxDeleteBlockSpec]; rw [hspE3]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗
        X86.regsOwn rbe8 ∗ X86.ptsToUninit strPtr 24 ∗ X86.ptsTo newPtr .full bs ∗
        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heapPost ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (push_back_grow_e8 (w0 := w0) hext hreal hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf (by omega) h264
        (hspE8'.trans hspE3) hdfE8'
        (by rw [hrbpE8']; dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsDB, hrbpD6])
        (by rw [hr12E8']; dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsDB, hr12D6])
        (by rw [hr14E8']; dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsDB, hr14D6])
        (by rw [hr15E8']; dsimp only [rbe3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsDB, hr15D6]))

private theorem push_back_grow_b9 {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {heapMid heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr newPtr oldData retAddr w0 w1 w2 : BitVec 64}
    {bs : List (BitVec 8)} {ch : BitVec 8} {newCap oldCap memmoveStack delStack cap : Nat}
    {rb rbb9 : X86Regs} {slice : List (BitVec 8)} {isLong : Bool} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hSsoGrow : heapMid ⊢ heapPost) (hge22 : 22 ≤ bs.length)
    (hNewCapEven : newCap % 2 = 0) (hNewCapGe24 : 24 ≤ newCap) (hNewCapGt : bs.length + 1 < newCap)
    (hNewNe : newPtr ≠ 0#64) (hNewVa : newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hdf : rb.rflags.df = false) (hcap : 80 + max memmoveStack delStack ≤ cap)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hmemmove : 22 ≤ bs.length → ∀ dst src, FnSpecAt cfg (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dst src .full bs memmoveStack))
    (hdel : 22 ≤ bs.length → ∀ oldPtr, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapMid heapPost block oldPtr (bs.length + 1) delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ bs.length + 1 = oldCap ∧
        w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w1 = BitVec.ofNat 64 bs.length ∧ w2 = oldData ∧ oldData ≠ 0#64
      else bs.length = 22 ∧ w0.truncate 8 = BitVec.ofNat 8 44)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap)
      else srcMem = X86.emp ∧
        (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8))
    (hraxB9 : rbb9.readReg64 .rax = newPtr) (hspB9 : rbb9.readReg64 .rsp = rb.readReg64 .rsp - 72#64)
    (hdfB9 : rbb9.rflags.df = false) (hrbxB9 : rbb9.readReg64 .rbx = w0)
    (hrbpB9 : rbb9.readReg64 .rbp = BitVec.ofNat 64 newCap)
    (hr13B9 : rbb9.readReg64 .r13 = w0 &&& 0xfffffffffffffffe#64)
    (hr14B9 : rbb9.readReg64 .r14 = strPtr) (hr15B9 : rbb9.readReg64 .r15 = BitVec.ofNat 64 bs.length) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0xb9#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbb9 ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  have hcLong : (w0.truncate 8 &&& BitVec.truncate 8 1#64 != 0#8) = isLong := by
    cases isLong
    · rcases hInv with ⟨_, hw0⟩; rw [hw0]; rfl
    · rcases hInv with ⟨_, _, _, hw0, _, _, _⟩; rw [hw0, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl
  pb_mov 0xb9, [0x49#8, 0x89#8, 0xc4#8], .r12, .rax, newPtr, hraxB9
  pb_lea 0xbc, [0x49#8, 0x8d#8, 0x76#8, 0x01#8], .rsi, .r14, 1#64, strPtr, (by rw [readReg64_writeReg64_ne _ (by decide), hr14B9])
  refine k_test_r8_imm (atom := pbAtom) (off := 0xc0) (bs := [0xf6#8, 0xc3#8, 0x01#8]) (r := .bl) (imm := 1#64)
    (vr := w0.truncate 8) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide)]
        exact readReg8_lo_eq .rbx rfl rfl hrbxB9) fun rbc3 hregsC3 _ hneC3 hdfC3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbc3 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ _)
    (k_mov_rm64 (atom := pbAtom) (off := 0xc3) (bs := [0x49#8, 0x8b#8, 0x5e#8, 0x10#8]) (dst := .rbx) (baseR := .r14)
      (disp := 16#64) (vb := strPtr) (v := w2) (rb := rbc3) (q := .full) hext hreal (by decide) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_of_regs_eq hregsC3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr14B9]) ?_)
  let srcPtr := if isLong then w2 else strPtr + 1#64
  pb_cmov 0xc7, [0x48#8, 0x0f#8, 0x45#8, 0xf3#8], .ne, .rsi, .rbx, w2, isLong,
    (by rw [rflags_writeReg64, hneC3, hcLong]), (readReg64_writeReg64_eq _ _ _)
  let rbcb := if isLong then (rbc3.writeReg64 .rbx w2).writeReg64 .rsi w2 else rbc3.writeReg64 .rbx w2
  have hrsiCb : rbcb.readReg64 .rsi = srcPtr := by
    cases isLong
    · dsimp only [rbcb, srcPtr]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsC3, readReg64_writeReg64_eq]
    · dsimp only [rbcb, srcPtr]; simp only [↓reduceIte]; exact readReg64_writeReg64_eq _ _ _
  have hcbOther : ∀ r, r ≠ .rbx → r ≠ .rsi → rbcb.readReg64 r = (rbb9.writeReg64 .r12 newPtr).readReg64 r := fun r hrb hrs => by
    cases isLong <;> (dsimp only [rbcb]; simp only [Bool.false_eq_true, ↓reduceIte]; try rw [readReg64_writeReg64_ne _ hrs.symm]) <;>
      rw [readReg64_writeReg64_ne _ hrb.symm, readReg64_of_regs_eq hregsC3, readReg64_writeReg64_ne _ hrs.symm]
  have hrbxCb : rbcb.readReg64 .rbx = w2 := by
    cases isLong <;> (dsimp only [rbcb]; simp only [Bool.false_eq_true, ↓reduceIte]; try rw [readReg64_writeReg64_ne _ (by decide)]) <;>
      exact readReg64_writeReg64_eq _ _ _
  pb_mov 0xcb, [0x48#8, 0x89#8, 0xc7#8], .rdi, .rax, newPtr,
    (by rw [hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hraxB9])
  pb_mov 0xce, [0x4c#8, 0x89#8, 0xfa#8], .rdx, .r15, (BitVec.ofNat 64 bs.length),
    (by rw [readReg64_writeReg64_ne _ (by decide), hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hr15B9])
  let rbd1 := (rbcb.writeReg64 .rdi newPtr).writeReg64 .rdx (BitVec.ofNat 64 bs.length)
  have hspD1 : rbd1.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
    dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hspB9]
  have hdfD1 : rbd1.rflags.df = false := by
    cases isLong <;> simp [rbd1, rbcb, rflags_writeReg64, hdfC3, hdfB9]
  have hNewSplit : X86.ptsToUninit newPtr newCap =
      (X86.ptsToUninit newPtr bs.length ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length)) := by
    have hsum : newCap = bs.length + (newCap - bs.length) := by omega
    conv => lhs; rw [hsum]
    exact X86.ptsToUninit_add (by have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega)
  rw [hNewSplit]
  have h24Uninit : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
      X86.ptsToU64 (strPtr + 16#64) .full w2) ⊢ |==> X86.ptsToUninit strPtr 24 := by
    unfold X86.ptsToU64
    refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit strPtr _)
      (X86.sepConj_mono (X86.ptsTo_to_uninit (strPtr + 8#64) _) (X86.ptsTo_to_uninit (strPtr + 16#64) _))) ?_
    simp only [AsmCore.leBytes64, List.length_cons, List.length_nil]
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _))
      (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
    have h16 : strPtr + 8#64 + 8#64 = strPtr + 16#64 := by bv_omega
    rw [← h16, ← X86.ptsToUninit_add (by omega), ← X86.ptsToUninit_add (by omega)]; exact X86.Entails.rfl
  have hSrcSplit : ∃ RestSrc : X86.SepProp,
      ((X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ srcMem) =
       (X86.ptsTo srcPtr .full bs ∗ RestSrc)) ∧
      ((X86.ptsTo srcPtr .full bs ∗ RestSrc) ⊢
       |==> (X86.ptsToUninit strPtr 24 ∗ if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp)) := by
    cases isLong
    · rcases hSrc with ⟨hEmp, hSsoEq⟩; subst hEmp
      refine ⟨X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8,
        by dsimp only [srcPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [X86.sepConj_emp, hSsoEq]; sep_perm,
        by dsimp only [srcPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [X86.sepConj_emp]
           exact X86.Entails.trans (by rw [hSsoEq]; sep_perm) h24Uninit⟩
    · subst hSrc; rcases hInv with ⟨_, _, hfull, _, _, hw2, _⟩
      refine ⟨X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
          X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap,
        by dsimp only [srcPtr]; simp only [↓reduceIte]; rw [hw2]
           rw [X86.ptsTo_append (by simp only [List.length_singleton]; omega)]; unfold X86.ptsToU8; sep_perm, ?_⟩
      dsimp only [srcPtr]; simp only [↓reduceIte]; rw [hw2]
      have hOld : (X86.ptsTo oldData .full bs ∗ X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ⊢ |==> X86.ptsToUninit oldData oldCap := by
        rw [show oldCap - (bs.length + 1) = 0 by omega, X86.ptsToUninit_zero, X86.sepConj_emp]
        unfold X86.ptsToU8; rw [← X86.ptsTo_append (by simp only [List.length_singleton]; omega)]
        simpa [show (bs ++ [0#8]).length = oldCap by simp; omega] using X86.ptsTo_to_uninit oldData (bs ++ [0#8])
      have h24' : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
          X86.ptsToU64 (strPtr + 16#64) .full oldData) ⊢ |==> X86.ptsToUninit strPtr 24 := hw2 ▸ h24Uninit
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full oldData) ∗
            (X86.ptsTo oldData .full bs ∗ X86.ptsToU8 (oldData + BitVec.ofNat 64 bs.length) .full 0#8 ∗
             X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1))) ∗ block oldData oldCap) ?_
      exact X86.Entails.trans (X86.sepConj_mono h24' (X86.sepConj_mono hOld X86.Entails.rfl))
        (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_frame_r _ _))
          (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono (by sep_perm))))
  rcases hSrcSplit with ⟨RestSrc, hSrcEq, hSrcUninit⟩
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ srcMem) ∗ _) ?_
  rw [hSrcEq]
  refine X86.Reaches.mono_pre ?_
    (call_rel32_any (atom := pbAtom) (off := 0xd1) (sym := "memmove") (weak := false)
      (calleeSpec := memmoveUninitSpec newPtr srcPtr .full bs memmoveStack) (rb := rbd1) (cap := cap - 72)
      (F := RestSrc ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heapMid ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefMem rfl rfl rfl
      (by rw [hspD1]; exact hAl) (by rw [hspD1]; exact hGe8) hdfD1
      (by dsimp only [memmoveUninitSpec]; omega) (hmemmove hge22 newPtr srcPtr)
      fun rbd6 hspD6' hdfD6' hrbxD6' hrbpD6' hr12D6' hr13D6' hr14D6' hr15D6' => ?_)
  · dsimp only [memmoveUninitSpec]; rw [hspD1]
    have ha : (readCallConvArgs sysv6Cc rbd1).take 3 = [.int .w64 newPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
      change [Val.int .w64 (rbd1.readReg64 .rdi), Val.int .w64 (rbd1.readReg64 .rsi), Val.int .w64 (rbd1.readReg64 .rdx)] = _
      dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsiCb, readReg64_writeReg64_eq]
    rw [ha]; exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
  dsimp only [memmoveUninitSpec]; rw [hspD1]
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ hSrcUninit)) ?_
  refine X86.reaches_bupd (X86.Entails.trans (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbd6 ∗
        X86.ptsToUninit strPtr 24 ∗
        (if isLong then X86.ptsToUninit oldData oldCap ∗ block oldData oldCap else X86.emp) ∗
        X86.ptsTo newPtr .full bs ∗ X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heapMid ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
    (push_back_grow_d6 (w1 := w1) hext hreal hdefDel hSsoGrow hge22 hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa hdf
      (by omega) hAl hGe8 h264 hdel hInv (hspD6'.trans hspD1) hdfD6'
      (by rw [hrbxD6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrbxCb])
      (by rw [hrbpD6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hrbpB9])
      (by rw [hr12D6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            hcbOther _ (by decide) (by decide), readReg64_writeReg64_eq])
      (by rw [hr13D6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hr13B9])
      (by rw [hr14D6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hr14B9])
      (by rw [hr15D6']; dsimp only [rbd1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            hcbOther _ (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), hr15B9]))

private theorem push_back_grow_79 {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {heapPre heapMid heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {newStack memmoveStack delStack cap : Nat} {rb rb79 : X86Regs}
    {retAddr oldData w0 w1 w2 : BitVec 64} {slice : List (BitVec 8)} {isLong : Bool}
    {oldCap : Nat} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hSsoGrow : heapMid ⊢ heapPost) (hge22 : 22 ≤ bs.length)
    (hmaxLen : bs.length ≤ 0x7ffffffffffffff3) (hdf : rb.rflags.df = false)
    (hcap : 80 + max newStack (max memmoveStack delStack) ≤ cap)
    (hnew : 22 ≤ bs.length → FnSpecAt cfg (pl.symAddr "_Znwm") ctx
      (cxxNewBlockSpec heapPre heapMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : 22 ≤ bs.length → ∀ dst src, FnSpecAt cfg (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dst src .full bs memmoveStack))
    (hdel : 22 ≤ bs.length → ∀ oldPtr, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapMid heapPost block oldPtr (bs.length + 1) delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ bs.length + 1 = oldCap ∧
        w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w1 = BitVec.ofNat 64 bs.length ∧ w2 = oldData ∧ oldData ≠ 0#64
      else bs.length = 22 ∧ w0.truncate 8 = BitVec.ofNat 8 44)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap)
      else srcMem = X86.emp ∧
        (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8))
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hrax79 : rb79.readReg64 .rax = BitVec.ofNat 64 bs.length)
    (hrcx79 : rb79.readReg64 .rcx = BitVec.ofNat 64 (bs.length + 1))
    (hsp79 : rb79.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdf79 : rb79.rflags.df = rb.rflags.df)
    (hrbx79 : rb79.readReg64 .rbx = w0) (hr13_79 : rb79.readReg64 .r13 = w0 &&& 0xfffffffffffffffe#64)
    (hr14_79 : rb79.readReg64 .r14 = strPtr) (hr15_79 : rb79.readReg64 .r15 = BitVec.ofNat 64 bs.length) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x79#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb79 ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  let newCap := pushBackGrowCap bs.length
  have hNewCapEven : newCap % 2 = 0 := pushBackGrowCap_mod2 _
  have hNewCapGe24 : 24 ≤ newCap := pushBackGrowCap_ge_24 hge22
  have hNewCapGt : bs.length + 1 < newCap := pushBackGrowCap_gt_succ hge22
  refine pb_grow_cap_79 hext hreal hge22 hmaxLen hrax79 hrcx79 fun rbb1 hrbpB1 hregB1 hdfB1 => ?_
  pb_mov 0xb1, [0x48#8, 0x89#8, 0xef#8], .rdi, .rbp, (BitVec.ofNat 64 newCap), hrbpB1
  let rbb4 := rbb1.writeReg64 .rdi (BitVec.ofNat 64 newCap)
  have hspB4 : rbb4.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
    dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide), hregB1 _ (by decide) (by decide) (by decide) (by decide), hsp79]
  have hdfB4 : rbb4.rflags.df = false := by dsimp only [rbb4]; rw [rflags_writeReg64, hdfB1, hdf79, hdf]
  refine X86.Reaches.mono_pre ?_
    (call_rel32_any (atom := pbAtom) (off := 0xb4) (sym := "_Znwm") (weak := false)
      (calleeSpec := cxxNewBlockSpec heapPre heapMid block newCap newStack) (rb := rbb4) (cap := cap - 72)
      (F := X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗
        X86.ptsToU64 (strPtr + 16#64) .full w2 ∗ srcMem ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hdefNew rfl rfl rfl
      (by rw [hspB4]; exact hAl) (by rw [hspB4]; exact hGe8) hdfB4
      (by dsimp only [cxxNewBlockSpec]; omega) (hnew hge22)
      fun rbb9 hspB9' hdfB9' hrbxB9' hrbpB9' _ hr13B9' hr14B9' hr15B9' => ?_)
  · dsimp only [cxxNewBlockSpec]; rw [hspB4]
    have ha : (readCallConvArgs sysv6Cc rbb4).take 1 = [.int .w64 (BitVec.ofNat 64 newCap)] := by
      change [Val.int .w64 (rbb4.readReg64 .rdi)] = _; dsimp only [rbb4]; rw [readReg64_writeReg64_eq]
    rw [ha]; exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
  dsimp only [cxxNewBlockSpec]; rw [hspB4]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ newPtr, ⌜readCallConvRets sysv6Cc rbb9 = [.int .w64 newPtr] ∧ newPtr ≠ 0#64 ∧
        newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid) ∗ _) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun newPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜readCallConvRets sysv6Cc rbb9 = [.int .w64 newPtr] ∧ newPtr ≠ 0#64 ∧
        newPtr.toNat + newCap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hRetNew, hNewNe, hNewVa⟩ => ?_)
  have hraxB9 : rbb9.readReg64 .rax = newPtr := by
    have h1 : readCallConvRets sysv6Cc rbb9 = [.int .w64 (rbb9.readReg64 .rax)] := rfl
    rw [h1] at hRetNew; injection hRetNew with h2; injection h2
  have hspB9 : rbb9.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := hspB9'.trans hspB4
  have hrbxB9 : rbb9.readReg64 .rbx = w0 := by
    rw [hrbxB9']; dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide),
      hregB1 _ (by decide) (by decide) (by decide) (by decide), hrbx79]
  have hrbpB9 : rbb9.readReg64 .rbp = BitVec.ofNat 64 newCap := by
    rw [hrbpB9']; dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide), hrbpB1]
  have hr13B9 : rbb9.readReg64 .r13 = w0 &&& 0xfffffffffffffffe#64 := by
    rw [hr13B9']; dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide),
      hregB1 _ (by decide) (by decide) (by decide) (by decide), hr13_79]
  have hr14B9 : rbb9.readReg64 .r14 = strPtr := by
    rw [hr14B9']; dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide),
      hregB1 _ (by decide) (by decide) (by decide) (by decide), hr14_79]
  have hr15B9 : rbb9.readReg64 .r15 = BitVec.ofNat 64 bs.length := by
    rw [hr15B9']; dsimp only [rbb4]; rw [readReg64_writeReg64_ne _ (by decide),
      hregB1 _ (by decide) (by decide) (by decide) (by decide), hr15_79]
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbb9 ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapMid ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
    (push_back_grow_b9 hext hreal hdefMem hdefDel hSsoGrow hge22 hNewCapEven hNewCapGe24 hNewCapGt hNewNe hNewVa
      hdf (by omega) hAl hGe8 h264 hmemmove hdel hInv hSrc hraxB9 hspB9 hdfB9' hrbxB9 hrbpB9 hr13B9 hr14B9 hr15B9)

private theorem push_back_grow_058 {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {heapPre heapMid heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {newStack memmoveStack delStack cap : Nat} {rb rbG : X86Regs}
    {retAddr oldData w0 w1 w2 : BitVec 64} {slice : List (BitVec 8)} {isLong : Bool}
    {oldCap : Nat} {srcMem : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hSsoGrow : heapMid ⊢ heapPost)
    (hmaxLen : bs.length ≤ 0x7ffffffffffffff3) (hdf : rb.rflags.df = false)
    (hcap : 80 + max newStack (max memmoveStack delStack) ≤ cap)
    (hnew : 22 ≤ bs.length → FnSpecAt cfg (pl.symAddr "_Znwm") ctx
      (cxxNewBlockSpec heapPre heapMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : 22 ≤ bs.length → ∀ dst src, FnSpecAt cfg (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dst src .full bs memmoveStack))
    (hdel : 22 ≤ bs.length → ∀ oldPtr, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapMid heapPost block oldPtr (bs.length + 1) delStack))
    (hInv : if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ bs.length + 1 = oldCap ∧
        w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w1 = BitVec.ofNat 64 bs.length ∧ w2 = oldData ∧ oldData ≠ 0#64
      else bs.length = 22 ∧ w0.truncate 8 = BitVec.ofNat 8 44)
    (hspG : rbG.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdfG : rbG.rflags.df = rb.rflags.df)
    (hr14G : rbG.readReg64 .r14 = strPtr) (hr15G : rbG.readReg64 .r15 = BitVec.ofNat 64 bs.length)
    (hrcxG : rbG.readReg64 .rcx = BitVec.ofNat 64 (bs.length + 1)) (halG : rbG.readReg8 .al = w0.truncate 8)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat)
    (h264 : cap ≤ 2 ^ 64)
    (hSrc : if isLong then
        srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
          X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap)
      else srcMem = X86.emp ∧
        (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8)) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x58#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbG ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 16#64) 8 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  have hge22 : 22 ≤ bs.length := by cases isLong <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hInv; omega)
  refine k_mov_rm64_0 (atom := pbAtom) (off := 0x58) (bs := [0x49#8, 0x8b#8, 0x16#8]) (dst := .rdx) (baseR := .r14)
    (vb := strPtr) (v := w0) (q := .full) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hr14G ?_
  pb_mov 0x5b, [0x49#8, 0x89#8, 0xd5#8], .r13, .rdx, w0, (readReg64_writeReg64_eq _ _ _)
  pb_mov 0x5e, [0x48#8, 0x89#8, 0xd3#8], .rbx, .rdx, w0, (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
  let rb61 := ((rbG.writeReg64 .rdx w0).writeReg64 .r13 w0).writeReg64 .rbx w0
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb61 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 16#64) 8 ∗ _)
    (k_store_u64_uninit (atom := pbAtom) (off := 0x61) (bs := [0x48#8, 0x89#8, 0x54#8, 0x24#8, 0x10#8])
      (baseR := .rsp) (src := .rdx) (disp := 16#64) (vb := rb.readReg64 .rsp - 72#64) (vs := w0) (rb := rb61)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb61]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_writeReg64_ne _ (by decide), hspG])
      (by dsimp only [rb61]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_)
  refine k_and_ri64 (atom := pbAtom) (off := 0x66) (bs := [0x49#8, 0x83#8, 0xe5#8, 0xfe#8]) (dst := .r13)
    (imm := 0xfffffffffffffffe#64) (vd := w0) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by dsimp only [rb61]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) fun rb6a hregs6a hdf6a => ?_
  let r13Val := w0 &&& 0xfffffffffffffffe#64
  pb_lea 0x6a, [0x49#8, 0x8d#8, 0x55#8, 0xff#8], .rdx, .r13, 0xffffffffffffffff#64, r13Val,
    (by rw [readReg64_of_regs_eq hregs6a, readReg64_writeReg64_eq])
  refine k_test_r8_imm (atom := pbAtom) (off := 0x6e) (bs := [0xa8#8, 0x01#8]) (r := .al) (imm := 1#64)
    (vr := w0.truncate 8) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_of_regs_eq hregs6a, readReg8_writeReg64_ne _ _ (by decide)]
        dsimp only [rb61]; rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide),
          readReg8_writeReg64_ne _ _ (by decide), halG]) fun rb70 hregs70 _ hne70 hdf70 => ?_
  pb_movi32 0x70, [0xb8#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8], .rax, 22#64
  have h70 : ∀ r, r ≠ .rdx → r ≠ .r13 → r ≠ .rbx → rb70.readReg64 r = rbG.readReg64 r := fun r hrd hr13 hrb => by
    rw [readReg64_of_regs_eq hregs70, readReg64_writeReg64_ne _ hrd.symm, readReg64_of_regs_eq hregs6a,
      readReg64_writeReg64_ne _ hr13.symm]; dsimp only [rb61]
    rw [readReg64_writeReg64_ne _ hrb.symm, readReg64_writeReg64_ne _ hr13.symm, readReg64_writeReg64_ne _ hrd.symm]
  have hrbx70 : rb70.readReg64 .rbx = w0 := by
    rw [readReg64_of_regs_eq hregs70, readReg64_writeReg64_ne _ (show Reg64.rdx ≠ Reg64.rbx from by decide),
      readReg64_of_regs_eq hregs6a, readReg64_writeReg64_ne _ (show Reg64.r13 ≠ Reg64.rbx from by decide)]
    dsimp only [rb61]; exact readReg64_writeReg64_eq _ _ _
  have hr13_70 : rb70.readReg64 .r13 = r13Val := by
    rw [readReg64_of_regs_eq hregs70, readReg64_writeReg64_ne _ (show Reg64.rdx ≠ Reg64.r13 from by decide),
      readReg64_of_regs_eq hregs6a, readReg64_writeReg64_eq]
  have hdf70' : rb70.rflags.df = rb.rflags.df := by
    rw [hdf70, rflags_writeReg64, hdf6a]; dsimp only [rb61]
    rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, hdfG]
  have h22 : (BitVec.truncate 32 22#64).zeroExtend 64 = 22#64 := by decide
  have hwr70 : rb70.writeReg32 .rax (BitVec.truncate 32 22#64) = rb70.writeReg64 .rax 22#64 := by
    unfold X86Regs.writeReg32 X86Regs.writeReg64; rw [h22]
  rw [hwr70]
  have hrdx70 : (rb70.writeReg64 .rax 22#64).readReg64 .rdx = r13Val + 0xffffffffffffffff#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs70, readReg64_writeReg64_eq]
  cases isLong
  · rcases hInv with ⟨hlen22, hw0⟩
    pb_cmov 0x75, [0x48#8, 0x0f#8, 0x45#8, 0xc2#8], .ne, .rax, .rdx, (r13Val + 0xffffffffffffffff#64), false,
      (by rw [rflags_writeReg64, hne70, hw0]; decide), hrdx70
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn (rb70.writeReg64 .rax 22#64) ∗
          X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
          srcMem ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
          X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (push_back_grow_79 (isLong := false) (oldCap := oldCap) (oldData := oldData) hext hreal hdefNew hdefMem hdefDel
        hSsoGrow hge22 hmaxLen hdf hcap hnew hmemmove hdel ⟨hlen22, hw0⟩ hSrc hAl hGe8 h264
        (by rw [hlen22, readReg64_writeReg64_eq])
        (by rw [readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hrcxG])
        (by rw [readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hspG])
        (by rw [rflags_writeReg64, hdf70'])
        (by rw [readReg64_writeReg64_ne _ (by decide), hrbx70])
        (by rw [readReg64_writeReg64_ne _ (by decide), hr13_70])
        (by rw [readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hr14G])
        (by rw [readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hr15G]))
  · rcases hInv with ⟨h24, heven, hfull, hw0, hw1, hw2, hdne⟩
    pb_cmov 0x75, [0x48#8, 0x0f#8, 0x45#8, 0xc2#8], .ne, .rax, .rdx, (r13Val + 0xffffffffffffffff#64), true,
      (by rw [rflags_writeReg64, hne70, hw0, show BitVec.truncate 8 1#64 = 1#8 from by decide, long_capWord_byte0_lsb]; decide),
      hrdx70
    simp only [↓reduceIte]
    have hlt64 : oldCap < 2 ^ 64 := by omega
    have hsub1 : oldCap - 1 = bs.length := by omega
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗
          X86.regsOwn ((rb70.writeReg64 .rax 22#64).writeReg64 .rax (r13Val + 0xffffffffffffffff#64)) ∗
          X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
          srcMem ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
          X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
          X86.ptsToU64 (rb.readReg64 .rsp - 72#64 + 16#64) .full w0 ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx) ∗ _) (X86.sepConj_elim_left _ _))
      (push_back_grow_79 (isLong := true) (oldCap := oldCap) (oldData := oldData) hext hreal hdefNew hdefMem hdefDel
        hSsoGrow hge22 hmaxLen hdf hcap hnew hmemmove hdel ⟨h24, heven, hfull, hw0, hw1, hw2, hdne⟩ hSrc hAl hGe8 h264
        (by rw [readReg64_writeReg64_eq]; dsimp only [r13Val]; rw [hw0, long_capWord_mask heven, bv64_add_neg1 (by omega) hlt64, hsub1])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hrcxG])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hspG])
        (by rw [rflags_writeReg64, rflags_writeReg64, hdf70'])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrbx70])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hr13_70])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hr14G])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), h70 _ (by decide) (by decide) (by decide), hr15G]))

/-! ## 5. Modular Branch Helpers (`SSO In-Place`, `SSO Grow`, `Long`) & Dispatcher -/

private abbrev GrowBranchCont (cfg : RunCfg) (pl : LinkPlacement) (ctx heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8))
    (ch : BitVec 8) (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat) (canGrow : Prop) : Prop :=
  ∀ (slice : List (BitVec 8)) (isLong : Bool) (oldCap : Nat) (oldData w0 w1 w2 : BitVec 64)
    (rbG : X86Regs) (srcMem : X86.SepProp), canGrow →
    codeAtomRealizesSlice pbAtom pl slice = true →
    (if isLong then 24 ≤ oldCap ∧ oldCap % 2 = 0 ∧ bs.length + 1 = oldCap ∧
      w0 = (BitVec.ofNat 64 oldCap ||| 1#64) ∧ w1 = BitVec.ofNat 64 bs.length ∧ w2 = oldData ∧ oldData ≠ 0#64
    else bs.length = 22 ∧ w0.truncate 8 = BitVec.ofNat 8 44) →
    rbG.readReg64 .rsp = rb.readReg64 .rsp - 72#64 → rbG.rflags.df = rb.rflags.df →
    rbG.readReg64 .r14 = strPtr → rbG.readReg64 .r15 = BitVec.ofNat 64 bs.length →
    rbG.readReg64 .rcx = BitVec.ofNat 64 (bs.length + 1) → rbG.readReg8 .al = w0.truncate 8 →
    X86.rspAligned16 (rb.readReg64 .rsp - 72#64) → 8 ≤ (rb.readReg64 .rsp - 72#64).toNat → cap ≤ 2 ^ 64 →
    (if isLong then
      srcMem = (X86.ptsTo oldData .full (bs ++ [0#8]) ∗
        X86.ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCap - (bs.length + 1)) ∗ block oldData oldCap)
    else srcMem = X86.emp ∧
      (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
      (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8)) →
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x58#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rbG ∗
        X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2 ∗
        srcMem ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗
        X86.ptsToU32 (rb.readReg64 .rsp - 72#64 + 12#64) .full (BitVec.zeroExtend 32 ch) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 16#64) 8 ∗
        Frame6Saved rb (rb.readReg64 .rsp) ∗ X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost))

private theorem push_back_sso_inplace {cfg : RunCfg} {pl : LinkPlacement} {ctx heapPre heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr retAddr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {cap : Nat} {rb rb11 : X86Regs} {slice : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hcap : 72 ≤ cap) (h264 : cap ≤ 2 ^ 64) (hlt22 : bs.length < 22)
    (hsp11 : rb11.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdf11 : rb11.rflags.df = rb.rflags.df)
    (hrdi11 : rb11.readReg64 .rdi = strPtr) (hrsi11 : rb11.readReg64 .rsi = BitVec.zeroExtend 64 ch)
    (hr14_11 : rb11.readReg64 .r14 = strPtr) (hNoGrow : heapPre ⊢ heapPost) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x11#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringSsoAt strPtr bs ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
        X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  unfold LibcxxStringSsoAt
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _) (X86.reaches_pure_elim fun _ => ?_)
  refine X86.Reaches.mono_pre (by rw [BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗
        X86.ptsToU8 (strPtr + 0#64) .full (BitVec.ofNat 8 (bs.length * 2)) ∗ _)
    (k_movzx_r32_m8 (atom := pbAtom) (off := 0x11) (bs := [0x0f#8, 0xb6#8, 0x07#8]) (dst := .rax) (baseR := .rdi)
      (disp := 0#64) (vb := strPtr) (b := BitVec.ofNat 8 (bs.length * 2)) (rb := rb11) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrdi11 ?_)
  rw [BitVec.add_zero]
  let rb14 := rb11.writeReg64 .rax ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64)
  have hal14 : rb14.readReg8 .al = BitVec.ofNat 8 (bs.length * 2) :=
    (readReg8_lo_eq .rax rfl rfl (readReg64_writeReg64_eq _ _ _)).trans (trunc8_zeroExt64 _)
  refine k_test_r8_imm (atom := pbAtom) (off := 0x14) (bs := [0xa8#8, 0x01#8]) (r := .al) (imm := 1#64)
    (vr := BitVec.ofNat 8 (bs.length * 2)) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hal14 fun rb16 hregs16 _ hne16 hdf16 => ?_
  pb_jf 0x16, [0x75#8, 0x1a#8], .ne, 0x1a#64, (by rw [hne16, show BitVec.truncate 8 1#64 = 1#8 from rfl, sso_tag_byte_lsb]; rfl)
  have hrax16 : rb16.readReg64 .rax = (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 := by
    rw [readReg64_of_regs_eq hregs16]; exact readReg64_writeReg64_eq _ _ _
  refine k_cmp_ri32 (atom := pbAtom) (off := 0x18) (bs := [0x83#8, 0xf8#8, 0x2c#8]) (dst := .rax) (imm := 0x2c#64)
    (vd := (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64) hext hreal (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) hrax16 ?_
  have hNe44 : evalCond .ne (computeSub .D32
      ((((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64).truncate 32).zeroExtend 64)
      (0x2c#64 &&& opSizeMask .D32) false rb16.rflags.df).2 = true := by
    rw [show (0x2c#64 : BitVec 64) &&& opSizeMask .D32 = BitVec.zeroExtend 64 0x2c#32 from rfl, evalCond_ne_sub32]
    have hne : ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64).truncate 32 ≠ 0x2c#32 := by
      intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 8 by omega),
        Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 32 by omega)] at h1; omega
    simp only [bne, beq_eq_false_iff_ne.mpr hne]; rfl
  pb_jt 0x1b, 0xf9, [0x0f#8, 0x85#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xd8#64, hNe44
  refine k_mov_rr32 (atom := pbAtom) (off := 0xf9) (bs := [0x41#8, 0x89#8, 0xc7#8]) (dst := .r15) (src := .rax)
    (vs := (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64) hext hreal (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by rw [readReg64_mk_flags, hrax16]) ?_
  refine k_shr_r32_1 (atom := pbAtom) (off := 0xfc) (bs := [0x41#8, 0xd1#8, 0xef#8]) (dst := .r15)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (readReg64_writeReg64_eq _ _ _) fun rbff hregsff hdfff => ?_
  have hr15ff : rbff.readReg64 .r15 = BitVec.ofNat 64 bs.length := by
    rw [readReg64_of_regs_eq hregsff, readReg64_writeReg64_eq]
    have hId : (((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64).truncate 32).zeroExtend 64 =
        (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 8 by omega),
        Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 64 by omega)]
    rw [hId]; exact sso_shr1_tag (by omega)
  have hraxff : rbff.readReg64 .rax = (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 := by
    rw [readReg64_of_regs_eq hregsff, readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrax16]
  refine k_add_ri32 (atom := pbAtom) (off := 0xff) (bs := [0x83#8, 0xc0#8, 0x02#8]) (dst := .rax) (imm := 2#64)
    (vd := (BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64) hext hreal (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) hraxff ?_
  let addV := computeAdd .D32 ((((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64).truncate 32).zeroExtend 64)
      (2#64 &&& opSizeMask .D32) false rbff.rflags.df
  have hnewTag : ((addV.1.truncate 32).zeroExtend 64).truncate 8 = BitVec.ofNat 8 ((bs.length + 1) * 2) := by
    dsimp only [addV]; apply BitVec.eq_of_toNat_eq
    simp only [computeAdd, opSizeMask, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ofNat, Bool.false_eq_true, ↓reduceIte,
      show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 8 by omega), Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show bs.length * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (bs.length + 1) * 2 < 2 ^ 8 by omega),
      Nat.add_zero]; omega
  let rb102 : X86Regs := { rbff.writeReg64 .rax ((addV.1.truncate 32).zeroExtend 64) with rflags := addV.2 }
  have hr14_102 : rb102.readReg64 .r14 = strPtr := by
    dsimp only [rb102]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregsff,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
      readReg64_of_regs_eq hregs16, readReg64_writeReg64_ne _ (by decide), hr14_11]
  refine X86.Reaches.mono_pre (by rw [BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb102 ∗
        X86.ptsToU8 (strPtr + 0#64) .full (BitVec.ofNat 8 (bs.length * 2)) ∗ _)
    (k_mov_m8_r8 (atom := pbAtom) (off := 0x102) (bs := [0x41#8, 0x88#8, 0x06#8]) (baseR := .r14) (src := .al)
      (disp := 0#64) (vb := strPtr) (bNew := BitVec.ofNat 8 ((bs.length + 1) * 2)) (rb := rb102)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hr14_102
      (by exact (readReg8_lo_eq .rax rfl rfl (by dsimp only [rb102]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])).trans hnewTag) ?_)
  rw [BitVec.add_zero]
  refine k_add_ri64 (atom := pbAtom) (off := 0x105) (bs := [0x49#8, 0x83#8, 0xc6#8, 0x01#8]) (r := .r14) (imm := 1#64)
    (vr := strPtr) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hr14_102 ?_
  pb_mov 0x109, [0x4d#8, 0x89#8, 0xf4#8], .r12, .r14, (strPtr + 1#64), (by rw [readReg64_mk_flags, readReg64_writeReg64_eq])
  pb_jmp 0x10c, 0x11d, [0xeb#8, 0x0f#8], 0x0f#64
  have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 bs.length]
  have ha2 : strPtr + 1#64 + BitVec.ofNat 64 (bs.length + 1) = strPtr + BitVec.ofNat 64 (bs.length + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 (bs.length + 1)]
  have ha3 : strPtr + BitVec.ofNat 64 (bs.length + 2) + 1#64 = strPtr + BitVec.ofNat 64 (bs.length + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show 22 - bs.length = 1 + (21 - bs.length) by omega, X86.ptsToUninit_add (by omega), ha3]
  let rb11d := ({ rb102.writeReg64 .r14 (strPtr + 1#64) with
    rflags := (computeAdd .Q64 strPtr 1#64 false rb102.rflags.df).2 }).writeReg64 .r12 (strPtr + 1#64)
  refine X86.Reaches.mono_pre (by rw [ha1, ha2]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11d ∗
        X86.ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full 0#8 ∗
        X86.ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
        X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ _)
    (push_back_tail_11d (bufPtr := strPtr + 1#64) (len := bs.length) (ch := ch) (oldB := 0#8)
      (rb := rb11d) (rbOrig := rb) (retAddr := retAddr) (cap := cap) hext hreal hcap h264
      (by dsimp only [rb11d, rb102]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
            readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
            readReg64_of_regs_eq hregsff, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_mk_flags, readReg64_of_regs_eq hregs16, readReg64_writeReg64_ne _ (by decide), hsp11])
      (by dsimp only [rb11d, rb102, addV]; simp [rflags_writeReg64, computeAdd_df, computeSub_df, hdfff, hdf16, hdf11])
      (readReg64_writeReg64_eq _ _ _)
      (by dsimp only [rb11d, rb102]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
            readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr15ff])
      (by refine (readReg8_lo_eq .rsi rfl rfl ?_).trans (trunc8_zeroExt64 ch)
          dsimp only [rb11d, rb102]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
            readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
            readReg64_of_regs_eq hregsff, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_mk_flags, readReg64_of_regs_eq hregs16, readReg64_writeReg64_ne _ (by decide), hrsi11])
      (by rw [ha1, ha2]
          exact X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
              X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full ch ∗
              X86.ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8 ∗
              X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (21 - bs.length)) ∗ heapPre ∗ ctx)
            (X86.sepConj_mono (X86.Entails.trans (libcxxStringSsoAt_push_back hlt22) (libcxxStringAt_of_sso block strPtr _))
              (X86.Entails.trans (X86.sepConj_mono_left _ hNoGrow) (X86.sepConj_elim_left _ _)))))

private theorem push_back_sso_grow {cfg : RunCfg} {pl : LinkPlacement} {ctx heapPre heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr retAddr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {cap : Nat} {rb rb11 : X86Regs} {slice : List (BitVec 8)} {canGrow : Prop}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat)
    (h264 : cap ≤ 2 ^ 64) (hge22 : ¬ bs.length < 22) (hcg : canGrow)
    (hsp11 : rb11.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdf11 : rb11.rflags.df = rb.rflags.df)
    (hrdi11 : rb11.readReg64 .rdi = strPtr) (hrsi11 : rb11.readReg64 .rsi = BitVec.zeroExtend 64 ch)
    (hr14_11 : rb11.readReg64 .r14 = strPtr)
    (hGrowBranch : GrowBranchCont cfg pl ctx heapPre heapPost block strPtr bs ch rb retAddr cap canGrow) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x11#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringSsoAt strPtr bs ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
        X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringSsoAt strPtr bs ∗ _)
    (sso_materialize_24 fun slack w0 w1 w2 hle22 hslack hw0b0 hTrip hParts => ?_)
  have hlen22 : bs.length = 22 := by omega
  have hsl0 : slack = [] := List.eq_nil_of_length_eq_zero (by omega); subst hsl0
  have hw0b0' : w0.truncate 8 = BitVec.ofNat 8 44 := by simpa [hlen22] using hw0b0
  have hSso24 : (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full w1 ∗ X86.ptsToU64 (strPtr + 16#64) .full w2) =
      (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 44) ∗ X86.ptsTo (strPtr + 1#64) .full bs ∗ X86.ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8) := by
    rw [← hTrip, hParts, hlen22]; simp only [X86.ptsTo_nil, X86.sepConj_emp]
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0, BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ X86.ptsToU8 (strPtr + 0#64) .full (w0.truncate 8) ∗ _)
    (k_movzx_r32_m8 (atom := pbAtom) (off := 0x11) (bs := [0x0f#8, 0xb6#8, 0x07#8]) (dst := .rax) (baseR := .rdi)
      (disp := 0#64) (vb := strPtr) (b := w0.truncate 8) (rb := rb11) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrdi11 ?_)
  rw [BitVec.add_zero]
  let rb14 := rb11.writeReg64 .rax ((w0.truncate 8).zeroExtend 64)
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 strPtr .full w0 ∗ _) ?_
  have hal14 : rb14.readReg8 .al = BitVec.ofNat 8 44 := by
    dsimp only [rb14]; rw [readReg8_lo_eq .rax rfl rfl (readReg64_writeReg64_eq _ _ _), trunc8_zeroExt64, hw0b0']
  refine k_test_r8_imm (atom := pbAtom) (off := 0x14) (bs := [0xa8#8, 0x01#8]) (r := .al) (imm := 1#64)
    (vr := BitVec.ofNat 8 44) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hal14 fun rb16 hregs16 _ hne16 hdf16 => ?_
  pb_jf 0x16, [0x75#8, 0x1a#8], .ne, 0x1a#64, (by rw [hne16]; rfl)
  have hrax16 : rb16.readReg64 .rax = 0x2c#64 := by
    rw [readReg64_of_regs_eq hregs16]; dsimp only [rb14]; rw [readReg64_writeReg64_eq, hw0b0']; rfl
  refine k_cmp_ri32 (atom := pbAtom) (off := 0x18) (bs := [0x83#8, 0xf8#8, 0x2c#8]) (dst := .rax) (imm := 0x2c#64)
    (vd := 0x2c#64) hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrax16 ?_
  pb_jf 0x1b, [0x0f#8, 0x85#8, 0xd8#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xd8#64,
    (by change evalCond .ne (computeSub .D32 (BitVec.zeroExtend 64 0x2c#32) (BitVec.zeroExtend 64 0x2c#32) false _).2 = false
        rw [evalCond_ne_sub32]; rfl)
  have hLoc : X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 =
      (X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 12#64) 4 ∗
       X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 16#64) 8) := by
    rw [show (24 : Nat) = 12 + (4 + 8) from rfl, X86.ptsToUninit_add (by omega),
      X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl]
  rw [hLoc]
  let rb21 : X86Regs := { rb16 with rflags := (computeSub .D32 ((((0x2c#64 : BitVec 64).truncate 32).zeroExtend 64))
      (0x2c#64 &&& opSizeMask .D32) false rb16.rflags.df).2 }
  have hsp21 : rb21.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
    dsimp only [rb21]; rw [readReg64_mk_flags, readReg64_of_regs_eq hregs16]; dsimp only [rb14]
    rw [readReg64_writeReg64_ne _ (by decide), hsp11]
  have hsi21 : (rb21.readReg64 .rsi).truncate 32 = BitVec.zeroExtend 32 ch := by
    dsimp only [rb21]; rw [readReg64_mk_flags, readReg64_of_regs_eq hregs16]; dsimp only [rb14]
    rw [readReg64_writeReg64_ne _ (by decide), hrsi11]; exact trunc32_zeroExt64 ch
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb21 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 12#64) 4 ∗ _)
    (k_store_u32_uninit (atom := pbAtom) (off := 0x21) (bs := [0x89#8, 0x74#8, 0x24#8, 0x0c#8]) (baseR := .rsp) (src := .rsi)
      (disp := 12#64) (vb := rb.readReg64 .rsp - 72#64) (vs := BitVec.zeroExtend 32 ch) (rb := rb21)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hsp21 hsi21 ?_)
  pb_movi32 0x25, [0x41#8, 0xbf#8, 0x16#8, 0x00#8, 0x00#8, 0x00#8], .r15, 22#64
  pb_movi32 0x2b, [0xb9#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8], .rcx, 23#64
  pb_jmp 0x30, 0x58, [0xeb#8, 0x26#8], 0x26#64
  let rb58 := (rb21.writeReg32 .r15 (BitVec.truncate 32 22#64)).writeReg32 .rcx (BitVec.truncate 32 23#64)
  refine X86.Reaches.mono_pre (by sep_perm)
    (hGrowBranch slice false 0 0#64 w0 w1 w2 rb58 X86.emp hcg hreal ⟨hlen22, hw0b0'⟩
      (by dsimp only [rb58]; rw [readReg64_writeReg32_ne _ _ (by decide), readReg64_writeReg32_ne _ _ (by decide), hsp21])
      (by simp [rb58, rb21, X86Regs.writeReg32, X86Regs.writeReg64, computeSub_df, hdf16, rb14, hdf11])
      (by dsimp only [rb58]; rw [readReg64_writeReg32_ne _ _ (by decide), readReg64_writeReg32_ne _ _ (by decide)]
          dsimp only [rb21]; rw [readReg64_mk_flags, readReg64_of_regs_eq hregs16]; dsimp only [rb14]
          rw [readReg64_writeReg64_ne _ (by decide), hr14_11])
      (by dsimp only [rb58]; rw [hlen22, readReg64_writeReg32_ne _ _ (by decide), readReg64_writeReg32_eq]; rfl)
      (by dsimp only [rb58]; rw [hlen22, readReg64_writeReg32_eq]; rfl)
      (by dsimp only [rb58]; rw [readReg8_writeReg32_ne _ _ _ _ (by decide), readReg8_writeReg32_ne _ _ _ _ (by decide)]
          dsimp only [rb21]; rw [readReg8_mk_flags, readReg8_of_regs_eq hregs16, hal14, hw0b0'])
      hAl hGe8 h264 ⟨rfl, hSso24⟩)

private theorem push_back_long {cfg : RunCfg} {pl : LinkPlacement} {ctx heapPre heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr dptr retAddr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {lcap cap : Nat} {rb rb11 : X86Regs} {slice : List (BitVec 8)} {canGrow : Prop}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice pbAtom pl slice = true)
    (hcap : 72 ≤ cap) (hAl : X86.rspAligned16 (rb.readReg64 .rsp - 72#64)) (hGe8 : 8 ≤ (rb.readReg64 .rsp - 72#64).toNat)
    (h264 : cap ≤ 2 ^ 64) (hLongCond : bs.length + 1 < lcap ∨ canGrow)
    (hsp11 : rb11.readReg64 .rsp = rb.readReg64 .rsp - 72#64) (hdf11 : rb11.rflags.df = rb.rflags.df)
    (hrdi11 : rb11.readReg64 .rdi = strPtr) (hrsi11 : rb11.readReg64 .rsi = BitVec.zeroExtend 64 ch)
    (hr14_11 : rb11.readReg64 .r14 = strPtr) (hNoGrow : heapPre ⊢ heapPost)
    (hGrowBranch : GrowBranchCont cfg pl ctx heapPre heapPost block strPtr bs ch rb retAddr cap canGrow) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id + 0x11#64)
      (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringLongAt block strPtr bs lcap dptr ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
        X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  unfold LibcxxStringLongAt
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜lcap % 2 = 0 ∧ 24 ≤ lcap ∧ bs.length < lcap ∧ dptr ≠ 0#64 ∧
        dptr.toNat + lcap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨heven, hge24, hlt, hdne, hva⟩ => ?_)
  have hlim : X86.X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  let w0 := BitVec.ofNat 64 lcap ||| 1#64
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0, BitVec.add_zero]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ X86.ptsToU8 (strPtr + 0#64) .full (w0.truncate 8) ∗ _)
    (k_movzx_r32_m8 (atom := pbAtom) (off := 0x11) (bs := [0x0f#8, 0xb6#8, 0x07#8]) (dst := .rax) (baseR := .rdi)
      (disp := 0#64) (vb := strPtr) (b := w0.truncate 8) (rb := rb11) (q := .full)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrdi11 ?_)
  rw [BitVec.add_zero]
  let rb14 := rb11.writeReg64 .rax ((w0.truncate 8).zeroExtend 64)
  refine X86.Reaches.mono_pre (by rw [ptsToU64_split_byte0 strPtr .full w0]; sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 strPtr .full w0 ∗ _) ?_
  have hal14 : rb14.readReg8 .al = w0.truncate 8 :=
    (readReg8_lo_eq .rax rfl rfl (readReg64_writeReg64_eq _ _ _)).trans (trunc8_zeroExt64 _)
  refine k_test_r8_imm (atom := pbAtom) (off := 0x14) (bs := [0xa8#8, 0x01#8]) (r := .al) (imm := 1#64)
    (vr := w0.truncate 8) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hal14 fun rb16 hregs16 _ hne16 hdf16 => ?_
  pb_jt 0x16, 0x32, [0x75#8, 0x1a#8], .ne, 0x1a#64,
    (by rw [hne16, show BitVec.truncate 8 1#64 = 1#8 from rfl, long_capWord_byte0_lsb]; rfl)
  have hr14_32 : rb16.readReg64 .r14 = strPtr := by
    rw [readReg64_of_regs_eq hregs16]; dsimp only [rb14]; rw [readReg64_writeReg64_ne _ (by decide), hr14_11]
  refine k_mov_rm64_0 (atom := pbAtom) (off := 0x32) (bs := [0x49#8, 0x8b#8, 0x0e#8]) (dst := .rcx) (baseR := .r14)
    (vb := strPtr) (v := w0) (q := .full) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hr14_32 ?_
  let rb35 := rb16.writeReg64 .rcx w0
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb35 ∗ X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ _)
    (k_mov_rm64 (atom := pbAtom) (off := 0x35) (bs := [0x49#8, 0x8b#8, 0x56#8, 0x08#8]) (dst := .rdx) (baseR := .r14)
      (disp := 8#64) (vb := strPtr) (v := BitVec.ofNat 64 bs.length) (rb := rb35) (q := .full) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb35]; rw [readReg64_writeReg64_ne _ (by decide), hr14_32]) ?_)
  refine k_and_ri64 (atom := pbAtom) (off := 0x39) (bs := [0x48#8, 0x83#8, 0xe1#8, 0xfe#8]) (dst := .rcx)
    (imm := 0xfffffffffffffffe#64) (vd := w0) hext hreal (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb35]; exact readReg64_writeReg64_eq _ _ _) fun rb3d hregs3d hdf3d => ?_
  have hrcx3d : rb3d.readReg64 .rcx = BitVec.ofNat 64 lcap := by
    rw [readReg64_of_regs_eq hregs3d, readReg64_writeReg64_eq]; exact long_capWord_mask heven
  pb_lea 0x3d, [0x4c#8, 0x8d#8, 0x79#8, 0xff#8], .r15, .rcx, 0xffffffffffffffff#64, (BitVec.ofNat 64 lcap), hrcx3d
  rw [bv64_add_neg1 (by omega) (by omega)]
  have hrdx3d : rb3d.readReg64 .rdx = BitVec.ofNat 64 bs.length := by
    rw [readReg64_of_regs_eq hregs3d, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  refine k_cmp_rr (atom := pbAtom) (off := 0x41) (bs := [0x4c#8, 0x39#8, 0xfa#8]) (a := .rdx) (b := .r15)
    (va := BitVec.ofNat 64 bs.length) (vb := BitVec.ofNat 64 (lcap - 1)) hext hreal (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_writeReg64_ne _ (by decide), hrdx3d]) (readReg64_writeReg64_eq _ _ _) ?_
  let rb44 : X86Regs := { rb3d.writeReg64 .r15 (BitVec.ofNat 64 (lcap - 1)) with
    rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (lcap - 1)) false
      (rb3d.writeReg64 .r15 (BitVec.ofNat 64 (lcap - 1))).rflags.df).2 }
  have hr14_44 : rb44.readReg64 .r14 = strPtr := by
    dsimp only [rb44]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs3d,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb35]
    rw [readReg64_writeReg64_ne _ (by decide), hr14_32]
  have hsp44 : rb44.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
    dsimp only [rb44]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs3d,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb35]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs16]; dsimp only [rb14]
    rw [readReg64_writeReg64_ne _ (by decide), hsp11]
  have hrsi44 : rb44.readReg64 .rsi = BitVec.zeroExtend 64 ch := by
    dsimp only [rb44]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs3d,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb35]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hregs16]; dsimp only [rb14]
    rw [readReg64_writeReg64_ne _ (by decide), hrsi11]
  by_cases hroom : bs.length + 1 < lcap
  · have hNeFull : evalCond .ne rb44.rflags = true := by
      dsimp only [rb44]; rw [evalCond_ne_sub64]
      have hne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 (lcap - 1) := by
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      simp only [bne, beq_eq_false_iff_ne.mpr hne]; rfl
    pb_jt 0x44, 0x10e, [0x0f#8, 0x85#8, 0xc4#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xc4#64, hNeFull
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb44 ∗ X86.ptsToU64 (strPtr + 16#64) .full dptr ∗ _)
      (k_mov_rm64 (atom := pbAtom) (off := 0x10e) (bs := [0x4d#8, 0x8b#8, 0x66#8, 0x10#8]) (dst := .r12) (baseR := .r14)
        (disp := 16#64) (vb := strPtr) (v := dptr) (rb := rb44) (q := .full) hext hreal (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (by decide) hr14_44 ?_)
    pb_mov 0x112, [0x49#8, 0x89#8, 0xd7#8], .r15, .rdx, (BitVec.ofNat 64 bs.length),
      (by rw [readReg64_writeReg64_ne _ (by decide)]; dsimp only [rb44]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx3d])
    pb_lea 0x115, [0x49#8, 0x8d#8, 0x47#8, 0x01#8], .rax, .r15, 1#64, (BitVec.ofNat 64 bs.length), (readReg64_writeReg64_eq _ _ _)
    rw [← BitVec.ofNat_add]
    let rb119 := ((rb44.writeReg64 .r12 dptr).writeReg64 .r15 (BitVec.ofNat 64 bs.length)).writeReg64 .rax (BitVec.ofNat 64 (bs.length + 1))
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb119 ∗ X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ _)
      (k_mov_mr64 (atom := pbAtom) (off := 0x119) (bs := [0x49#8, 0x89#8, 0x46#8, 0x08#8]) (baseR := .r14) (src := .rax)
        (disp := 8#64) (vb := strPtr) (vs := BitVec.ofNat 64 (bs.length + 1)) (rb := rb119)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hr14_44]) (readReg64_writeReg64_eq _ _ _) ?_)
    have ha2 : dptr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = dptr + BitVec.ofNat 64 (bs.length + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [X86.ptsTo_append (by simp only [List.length_singleton]; omega),
      show lcap - (bs.length + 1) = 1 + (lcap - (bs.length + 2)) by omega, X86.ptsToUninit_add (by omega), ha2]
    refine X86.Reaches.mono_pre (by unfold X86.ptsToU8; sep_perm)
      (push_back_tail_11d (bufPtr := dptr) (len := bs.length) (ch := ch) (oldB := 0#8)
        (rb := rb119) (rbOrig := rb) (retAddr := retAddr) (cap := cap) hext hreal hcap h264
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hsp44])
        (by dsimp only [rb119, rb44]; simp [rflags_writeReg64, computeSub_df, hdf3d, rb35, hdf16, rb14, hdf11])
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by refine (readReg8_lo_eq .rsi rfl rfl ?_).trans (trunc8_zeroExt64 ch)
            dsimp only [rb119]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), hrsi44])
        (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToU64 strPtr .full w0 ∗ X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            X86.ptsToU64 (strPtr + 16#64) .full dptr ∗ X86.ptsTo dptr .full bs ∗
            X86.ptsToU8 (dptr + BitVec.ofNat 64 bs.length) .full ch ∗
            X86.ptsToU8 (dptr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 2)) (lcap - (bs.length + 2)) ∗ block dptr lcap) ∗ heapPre ∗ ctx)
          (X86.sepConj_mono (X86.Entails.trans (libcxxStringLongAt_push_back heven hge24 hroom hdne hva)
              (libcxxStringAt_of_long block strPtr _ lcap dptr))
            (X86.Entails.trans (X86.sepConj_mono_left _ hNoGrow) (X86.sepConj_elim_left _ _)))))
  · have hcg : canGrow := hLongCond.resolve_left hroom
    have hfull : bs.length + 1 = lcap := by omega
    pb_jf 0x44, [0x0f#8, 0x85#8, 0xc4#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xc4#64,
      (by dsimp only [rb44]; rw [show lcap - 1 = bs.length by omega, evalCond_ne_sub64]; simp)
    have hLoc : X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 =
        (X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 12 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 12#64) 4 ∗
         X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 16#64) 8) := by
      rw [show (24 : Nat) = 12 + (4 + 8) from rfl, X86.ptsToUninit_add (by omega),
        X86.ptsToUninit_add (by omega), BitVec.add_assoc, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl]
    rw [hLoc]
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb44 ∗ X86.ptsToUninit (rb.readReg64 .rsp - 72#64 + 12#64) 4 ∗ _)
      (k_store_u32_uninit (atom := pbAtom) (off := 0x4a) (bs := [0x89#8, 0x74#8, 0x24#8, 0x0c#8]) (baseR := .rsp) (src := .rsi)
        (disp := 12#64) (vb := rb.readReg64 .rsp - 72#64) (vs := BitVec.zeroExtend 32 ch) (rb := rb44)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
        hsp44 (by rw [hrsi44]; exact trunc32_zeroExt64 ch) ?_)
    refine k_cmp_ri64 (atom := pbAtom) (off := 0x4e) (bs := [0x48#8, 0x83#8, 0xf9#8, 0xf7#8]) (r := .rcx)
      (imm := 0xfffffffffffffff7#64) (vr := BitVec.ofNat 64 lcap) hext hreal (by decide) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb44]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx3d]) ?_
    pb_jf 0x52, [0x0f#8, 0x83#8, 0xde#8, 0x00#8, 0x00#8, 0x00#8], .ae, 0xde#64, (evalCond_ae_sub64_neg9 lcap (by omega) _)
    let rb58 : X86Regs := { rb44 with rflags := (computeSub .Q64 (BitVec.ofNat 64 lcap) 0xfffffffffffffff7#64 false rb44.rflags.df).2 }
    refine X86.Reaches.mono_pre (by sep_perm)
      (hGrowBranch slice true lcap dptr w0 (BitVec.ofNat 64 bs.length) dptr rb58
        (X86.ptsTo dptr .full (bs ++ [0#8]) ∗ X86.ptsToUninit (dptr + BitVec.ofNat 64 (bs.length + 1)) (lcap - (bs.length + 1)) ∗ block dptr lcap)
        hcg hreal ⟨hge24, heven, hfull, rfl, rfl, rfl, hdne⟩
        (by dsimp only [rb58]; rw [readReg64_mk_flags, hsp44])
        (by dsimp only [rb58, rb44]; simp [computeSub_df, rflags_writeReg64, hdf3d, rb35, hdf16, rb14, hdf11])
        (by dsimp only [rb58]; rw [readReg64_mk_flags, hr14_44])
        (by dsimp only [rb58, rb44]; rw [readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_eq, show lcap - 1 = bs.length by omega])
        (by dsimp only [rb58, rb44]; rw [readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx3d, hfull])
        (by dsimp only [rb58, rb44]; rw [readReg8_mk_flags, readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide),
              readReg8_of_regs_eq hregs3d, readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide)]
            dsimp only [rb35]; rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_of_regs_eq hregs16, hal14])
        hAl hGe8 h264 rfl)

private theorem push_back_core {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {heapPre heapPost : X86.SepProp}
    {block : BitVec 64 → Nat → X86.SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {ch : BitVec 8} {stackNeed : Nat} {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {PreStr : X86.SepProp} {canGrow : Prop}
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded pbAtom pl)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hcap : stackNeed ≤ cap) (h80 : 80 ≤ stackNeed)
    (hrdi : rb.readReg64 .rdi = strPtr) (hrsi : rb.readReg64 .rsi = BitVec.zeroExtend 64 ch)
    (hNoGrow : heapPre ⊢ heapPost)
    (hCases : ∀ (Q : X86.SepProp),
      ((⌜bs.length < 22 ∨ canGrow⌝ ∗ LibcxxStringSsoAt strPtr bs) ⊢ Q) →
      (∀ lcap dptr, (⌜bs.length + 1 < lcap ∨ canGrow⌝ ∗ LibcxxStringLongAt block strPtr bs lcap dptr) ⊢ Q) →
      PreStr ⊢ Q)
    (hGrowBranch : GrowBranchCont cfg pl ctx heapPre heapPost block strPtr bs ch rb retAddr cap canGrow) :
    X86.Reaches cfg (pl.atomAddr pbAtom.id)
      (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PreStr ∗ heapPre)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb',
        ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (LibcxxStringAt block strPtr (bs ++ [ch]) ∗ heapPost)) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded pbAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (prologue6_sub_step (atom := pbAtom) (loc := 24) (locByte := 0x18#8) (rb := rb) (cap := cap)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by omega) hsp
      fun rb0e hregs0e hdf0e hAl hGe8 h264 => ?_)
  have hsp0e : rb0e.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by
    rw [readReg64_of_regs_eq hregs0e, readReg64_writeReg64_eq]
  have hreg0e : ∀ r, r ≠ .rsp → rb0e.readReg64 r = rb.readReg64 r := fun r hr => by
    rw [readReg64_of_regs_eq hregs0e, readReg64_writeReg64_ne _ hr.symm]
  pb_mov 0x0e, [0x49#8, 0x89#8, 0xfe#8], .r14, .rdi, strPtr, (by rw [hreg0e _ (by decide), hrdi])
  let rb11 := rb0e.writeReg64 .r14 strPtr
  have h48_24 : (48 : Nat) + 24 = 72 := rfl; rw [h48_24] at hAl hGe8 ⊢
  have hsp11 : rb11.readReg64 .rsp = rb.readReg64 .rsp - 72#64 := by dsimp only [rb11]; rw [readReg64_writeReg64_ne _ (by decide), hsp0e]
  have hdf11 : rb11.rflags.df = rb.rflags.df := by dsimp only [rb11]; rw [rflags_writeReg64, hdf0e]
  have hrdi11 : rb11.readReg64 .rdi = strPtr := by dsimp only [rb11]; rw [readReg64_writeReg64_ne _ (by decide), hreg0e _ (by decide), hrdi]
  have hrsi11 : rb11.readReg64 .rsi = BitVec.zeroExtend 64 ch := by dsimp only [rb11]; rw [readReg64_writeReg64_ne _ (by decide), hreg0e _ (by decide), hrsi]
  have hr14_11 : rb11.readReg64 .r14 = strPtr := readReg64_writeReg64_eq _ _ _
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm)
    (X86.sepConj_mono_left _ (hCases
      ((⌜bs.length < 22 ∨ canGrow⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
       (∃ₛ lcap dptr, ⌜bs.length + 1 < lcap ∨ canGrow⌝ ∗ LibcxxStringLongAt block strPtr bs lcap dptr))
      (X86.sepOr_intro_left _ _)
      (fun lcap dptr => X86.Entails.trans
        (X86.sepExists_intro (fun d => ⌜bs.length + 1 < lcap ∨ canGrow⌝ ∗ LibcxxStringLongAt block strPtr bs lcap d) dptr)
        (X86.Entails.trans
          (X86.sepExists_intro (fun c => ∃ₛ d, ⌜bs.length + 1 < c ∨ canGrow⌝ ∗ LibcxxStringLongAt block strPtr bs c d) lcap)
          (X86.sepOr_intro_right _ _)))))) ?_
  rw [X86.sepOr_sepConj_left]; refine X86.Reaches.or_left ?_ ?_
  · refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length < 22 ∨ canGrow⌝ ∗ _) (X86.reaches_pure_elim fun hSsoCond => ?_)
    by_cases hlt22 : bs.length < 22
    · exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringSsoAt strPtr bs ∗
            X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
            X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx) ∗ _)
          (X86.sepConj_elim_left _ _))
        (push_back_sso_inplace hext hreal (by omega) h264 hlt22 hsp11 hdf11 hrdi11 hrsi11 hr14_11 hNoGrow)
    · exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringSsoAt strPtr bs ∗
            X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
            X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx) ∗ _)
          (X86.sepConj_elim_left _ _))
        (push_back_sso_grow hext hreal hAl hGe8 h264 hlt22 (hSsoCond.resolve_left hlt22)
          hsp11 hdf11 hrdi11 hrsi11 hr14_11 hGrowBranch)
  · rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun lcap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dptr => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length + 1 < lcap ∨ canGrow⌝ ∗ _) (X86.reaches_pure_elim fun hLongCond => ?_)
    exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt (pl.atomAddr pbAtom.id) slice ∗ X86.regsOwn rb11 ∗ LibcxxStringLongAt block strPtr bs lcap dptr ∗
          X86.ptsToUninit (rb.readReg64 .rsp - 72#64) 24 ∗ Frame6Saved rb (rb.readReg64 .rsp) ∗
          X86.stackBytes (rb.readReg64 .rsp - 72#64) (cap - 72) ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ heapPre ∗ ctx) ∗ _)
        (X86.sepConj_elim_left _ _))
      (push_back_long (dptr := dptr) hext hreal (by omega) hAl hGe8 h264 hLongCond hsp11 hdf11 hrdi11 hrsi11 hr14_11 hNoGrow hGrowBranch)

/-! ## 6. Public `FnSpecAt` Theorems -/

/-- Zero-callee SysV x86-64 proof of `push_back(char)` when existing capacity suffices (`stackNeed := 80`). -/
theorem libcxx_string_push_back_inplace_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr : BitVec 64) (bs : List (BitVec 8)) (ch : BitVec 8)
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx (libcxxStringPushBackInplaceSpec block strPtr bs ch) := by
  intro rb retAddr cap hsp _ hcap
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 = [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [libcxxStringPushBackInplaceSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢; rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
        [Val.int .w64 strPtr, Val.int .w64 (BitVec.zeroExtend 64 ch)]⌝ ∗ _)
    (X86.reaches_pure_elim fun harg => ?_)
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h1; injection h1
  have hrsi : rb.readReg64 .rsi = BitVec.zeroExtend 64 ch := by injection harg with _ h2; injection h2 with h2'; injection h2'
  refine X86.Reaches.mono_pre (by sep_perm)
    (X86.Reaches.mono_post (fun _ => by simp only [X86.sepConj_emp]; exact X86.Entails.rfl)
      (push_back_core (heapPre := X86.emp) (heapPost := X86.emp) (block := block) (strPtr := strPtr) (bs := bs) (ch := ch)
        (stackNeed := 80) (retAddr := retAddr) (PreStr := LibcxxStringHasRoomAt block strPtr bs) (canGrow := False)
        hprog hcode hsp hcap (by omega) hrdi hrsi X86.Entails.rfl
        (fun Q h1 h2 => by
          unfold LibcxxStringHasRoomAt
          exact X86.sepOr_elim
            (X86.pure_sepConj_elim_left fun h => X86.Entails.trans (X86.pure_sepConj_intro_left (Or.inl h) X86.Entails.rfl) h1)
            (X86.sepExists_elim fun lcap => X86.sepExists_elim fun dptr =>
              X86.pure_sepConj_elim_left fun h => X86.Entails.trans (X86.pure_sepConj_intro_left (Or.inl h) X86.Entails.rfl) (h2 lcap dptr)))
        (fun _ _ _ _ _ _ _ _ _ hcg => False.elim hcg)))

/-- Full SysV x86-64 proof of `push_back(char)` covering both in-place and heap-growing paths. -/
theorem libcxx_string_push_back_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapMid heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) (ch : BitVec 8)
    (newStack memmoveStack delStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem) (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hdefDel : pl.isUndefWeakTarget (.sym "_ZdlPvm" false) = false)
    (hNoGrow : heapPre ⊢ heapPost) (hSsoGrow : heapMid ⊢ heapPost)
    (hnew : 22 ≤ bs.length → FnSpecAt cfg (pl.symAddr "_Znwm") ctx
      (cxxNewBlockSpec heapPre heapMid block (pushBackGrowCap bs.length) newStack))
    (hmemmove : 22 ≤ bs.length → ∀ dst src, FnSpecAt cfg (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dst src .full bs memmoveStack))
    (hdel : 22 ≤ bs.length → ∀ oldPtr, FnSpecAt cfg (pl.symAddr "_ZdlPvm") ctx
      (cxxDeleteBlockSpec heapMid heapPost block oldPtr (bs.length + 1) delStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_push_backAtom.id) ctx
      (libcxxStringPushBackSpec heapPre heapPost block strPtr bs ch (80 + max newStack (max memmoveStack delStack))) := by
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 = [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [libcxxStringPushBackSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢; rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
        [Val.int .w64 strPtr, Val.int .w64 (BitVec.zeroExtend 64 ch)] ∧ bs.length ≤ 0x7ffffffffffffff3⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨harg, hmaxLen⟩ => ?_)
  have hrdi : rb.readReg64 .rdi = strPtr := by injection harg with h1; injection h1
  have hrsi : rb.readReg64 .rsi = BitVec.zeroExtend 64 ch := by injection harg with _ h2; injection h2 with h2'; injection h2'
  refine X86.Reaches.mono_pre (by sep_perm)
    (push_back_core (heapPre := heapPre) (heapPost := heapPost) (block := block) (strPtr := strPtr) (bs := bs) (ch := ch)
      (stackNeed := 80 + max newStack (max memmoveStack delStack)) (retAddr := retAddr)
      (PreStr := LibcxxStringAt block strPtr bs) (canGrow := True)
      hprog hcode hsp hcap (by omega) hrdi hrsi hNoGrow
      (fun Q h1 h2 => libcxxStringAt_cases
        (X86.Entails.trans (X86.pure_sepConj_intro_left (Or.inr trivial) X86.Entails.rfl) h1)
        (fun lcap dptr => X86.Entails.trans (X86.pure_sepConj_intro_left (Or.inr trivial) X86.Entails.rfl) (h2 lcap dptr)))
      (fun _ _ _ _ _ _ _ _ _ _ hreal hInv hspG hdfG hr14G hr15G hrcxG halG hAl hGe8 h264 hSrc =>
        push_back_grow_058 hext hreal hdefNew hdefMem hdefDel hSsoGrow hmaxLen hdf hcap hnew hmemmove hdel
          hInv hspG hdfG hr14G hr15G hrcxG halG hAl hGe8 h264 hSrc))

end VerifiedLibraries.LibcxxX86
