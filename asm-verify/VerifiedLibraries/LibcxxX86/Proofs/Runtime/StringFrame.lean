/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps

/-!
# Shared Stack Frames, Callee Specs, & Capacity Arithmetic for `std::string` (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringFrame`)

Provides abstract SysV x86-64 callee `FnSpec`s (`cxxNewBlockSpec`, `memmoveUninitSpec`,
`memcpyUninitSpec`, `memsetUninitSpec`, `strlenCstrSpec`), the exact `alignAllocSize_x86`
arithmetic lemma, and reusable Frame3 / Frame5 / Frame6 prologue and epilogue combinators.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Callee `FnSpec`s for `std::string` Runtime Operations -/

/-- Parametric SysV x86-64 contract for `_Znwm(reqCap)` returning a fresh uninitialized block. -/
@[expose] def cxxNewBlockSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (reqCap : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 1 = [.int .w64 (BitVec.ofNat 64 reqCap)]⌝ ∗ heapPre
      post := fun _ rets =>
        ∃ₛ ptr : BitVec 64,
          ⌜rets = [.int .w64 ptr] ∧ ptr ≠ 0#64 ∧ ptr.toNat + reqCap ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit ptr reqCap ∗ block ptr reqCap ∗ heapPost }

/-- SysV x86-64 contract for `memmove(dst, src, bs.length)` copying into an uninitialized destination. -/
@[expose] def memmoveUninitSpec (dst src : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 3 = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
        X86.ptsTo src q bs ∗ X86.ptsToUninit dst bs.length
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo src q bs ∗ X86.ptsTo dst .full bs }

/-- SysV x86-64 contract for `memcpy(dst, src, bs.length)` copying into an uninitialized destination. -/
@[expose] def memcpyUninitSpec (dst src : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 3 = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
        X86.ptsTo src q bs ∗ X86.ptsToUninit dst bs.length
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo src q bs ∗ X86.ptsTo dst .full bs }

/-- SysV x86-64 contract for `memset(dst, ch, n)` filling an uninitialized destination. -/
@[expose] def memsetUninitSpec (dst : BitVec 64) (ch : BitVec 8) (n : Nat)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args[0]? = some (.int .w64 dst) ∧
          (∃ v : BitVec 64, args[1]? = some (.int .w64 v) ∧ v.truncate 8 = ch) ∧
          args[2]? = some (.int .w64 (BitVec.ofNat 64 n))⌝ ∗
        X86.ptsToUninit dst n
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n ch) }

/-- SysV x86-64 contract for `strlen(src)` on a NUL-terminated byte slice with no interior NULs. -/
@[expose] def strlenCstrSpec (src : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 1 = [.int .w64 src] ∧ (∀ b ∈ bs, b ≠ 0#8)⌝ ∗
        X86.ptsTo src q (bs ++ [0#8])
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 bs.length)]⌝ ∗
        X86.ptsTo src q (bs ++ [0#8]) }

/-! ## 2. Bit-Exact `alignAllocSize` Arithmetic -/

/-- Exact x86-64 bit-twiddling identity for `libc++` `alignAllocSize`:
    `a := (len &&& -8) + 8; if a == 24 then 26 else a` equals `alignAllocSize len.toNat`. -/
theorem alignAllocSize_x86 {len : BitVec 64} (hlt : len.toNat ≤ 2 ^ 64 - 9) :
    let a := (len &&& 0xfffffffffffffff8#64) + 8#64
    (if a == 24#64 then 26#64 else a) = BitVec.ofNat 64 (alignAllocSize len.toNat) := by
  intro a
  have haNat : a.toNat = (len.toNat / 8) * 8 + 8 := by
    have hmask : (len &&& 0xfffffffffffffff8#64).toNat = (len.toNat / 8) * 8 := by
      have h1 : (len &&& 0xfffffffffffffff8#64) = (len >>> 3) <<< 3 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h3 : i < 3
        · match i with
          | 0 => simp | 1 => simp | 2 => simp
        · have h7 : (7 : Nat).testBit i = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))]
            rfl
          have hnot : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = true := by
            rw [show (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 from rfl, BitVec.getLsbD_not,
              BitVec.getLsbD_ofNat, h7]; simp [hi]
          simp [hi, h3, hnot, show 3 + (i - 3) = i by omega]
      rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have := len.isLt; simp only [show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at *; omega
    simp only [a, BitVec.toNat_add, hmask, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hup : Libcxx.Pure.alignUp8 (len.toNat + 1) = (len.toNat / 8) * 8 + 8 := by unfold Libcxx.Pure.alignUp8; omega
  unfold alignAllocSize; rw [hup]
  by_cases h24 : (len.toNat / 8) * 8 + 8 = 24
  · have ha24 : a = 24#64 := BitVec.eq_of_toNat_eq (by rw [haNat, h24]; rfl)
    simp [ha24, h24]
  · have hne : (a == 24#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      apply h24; have := congrArg BitVec.toNat heq; rw [haNat] at this; exact this
    simp only [hne, Bool.false_eq_true, ↓reduceIte, h24]
    exact BitVec.eq_of_toNat_eq (by rw [haNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

/-! ## 3. Shared Stack-Frame Helpers & Prologue / Epilogue Combinators -/

private theorem bv64_sub_8 (x : BitVec 64) (a : Nat) :
    (x - BitVec.ofNat 64 a) - 8#64 = x - BitVec.ofNat 64 (a + 8) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
private theorem bv64_sub_add (x a b : BitVec 64) : (x - a) + b = x - (a - b) := by bv_omega
private theorem bv64_sub_add_cancel (x a : BitVec 64) : (x - a) + a = x := by bv_omega

private theorem codeAt_sub_of_slice {atom : CodeAtom} {pl : LinkPlacement} {slice full bs : List (BitVec 8)}
    {off d len : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off full.length = true)
    (hFull : (atom.bytes.drop off).take full.length = full)
    (hLen : off + full.length ≤ atom.bytes.length)
    (hle : d + len ≤ full.length) (hbs : (full.drop d).take len = bs) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (off + d)) bs := by
  have htk : (atom.bytes.drop (off + d)).take len = bs := by
    rw [← hbs, ← hFull]
    have h1 : ∀ (l : List (BitVec 8)), ((l.drop off).take full.length).drop d = (l.drop (off + d)).take (full.length - d) := by
      intro l; rw [List.drop_take, List.drop_drop, Nat.add_comm]
    rw [h1, List.take_take, Nat.min_eq_left (by omega)]
  exact codeAt_atom_noReloc_eq hreal (sliceHasNoReloc_sub hNo (by omega) (by omega)) (by omega) htk

private theorem split_stack_slot {rsp : BitVec 64} {cap : Nat} (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp cap = (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) :=
  split_stackBytes_k h8 h264

/-- One `popq %dst` instruction followed by reclaiming the popped 8-byte stack slot into `ptsToUninit`. -/
theorem step_pop_reclaim {cfg : RunCfg} {base pc : BitVec 64} {slice bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {sp v : BitVec 64} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hc : X86.codeAt base slice ⊢ X86.codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length))
    (hsp : rb.readReg64 .rsp = sp)
    (hk : X86.Reaches cfg (pc + BitVec.ofNat 64 bs.length)
      (X86.codeAt base slice ∗ X86.regsOwn ((rb.writeReg64 .rsp (sp + 8#64)).writeReg64 dst v) ∗
        X86.ptsToUninit sp 8 ∗ R) post) :
    X86.Reaches cfg pc (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 sp .full v ∗ R) post := by
  have hpop := X86.step_pop_reg64 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (rb := rb) (q := .full) (v := v)
    hext hpos hle15 hdec
  dsimp only at hpop; rw [hsp] at hpop
  refine step_bind hc hpop (by sep_perm) ?_
  refine X86.reaches_bupd (X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 sp .full v ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU64_to_uninit sp v)) (X86.bupd_frame_r _ _))) ?_
  exact X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn ((rb.writeReg64 .rsp (sp + 8#64)).writeReg64 dst v) ∗
        X86.ptsToUninit sp 8 ∗ R) ∗ _)
    (X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hk)

/-! ### Frame3: `push r14; push rbx; push rax` (24 bytes) -/

@[expose] def Frame3Saved (rb : X86Regs) (rsp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .rax)

/-- Step the 4-byte Frame3 prologue `push %r14; push %rbx; push %rax` at `base + 0`. -/
theorem prologue3_step {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {cap : Nat} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs 0 4 = true)
    (hBs : (atom.bytes.drop 0).take 4 = [0x41#8, 0x56#8, 0x53#8, 0x50#8])
    (hLen : 4 ≤ atom.bytes.length)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hcap : 32 ≤ cap)
    (hk : X86.rspAligned16 (rb.readReg64 .rsp - 24#64) →
      8 ≤ (rb.readReg64 .rsp - 24#64).toNat → cap ≤ 2 ^ 64 →
      X86.Reaches cfg (pl.atomAddr atom.id + 4#64)
        (X86.codeAt (pl.atomAddr atom.id) slice ∗
          X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp - 24#64)) ∗
          X86.stackBytes (rb.readReg64 .rsp - 24#64) (cap - 24) ∗
          Frame3Saved rb (rb.readReg64 .rsp) ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ R) post := by
  let base := pl.atomAddr atom.id; let rsp := rb.readReg64 .rsp
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x56#8] := by
    simpa [base, BitVec.add_zero] using codeAt_sub_of_slice (full := [0x41#8, 0x56#8, 0x53#8, 0x50#8])
      (off := 0) (d := 0) (len := 2) (bs := [0x41#8, 0x56#8]) hreal hNo hBs hLen (by decide) rfl
  have hc2 := codeAt_sub_of_slice (full := [0x41#8, 0x56#8, 0x53#8, 0x50#8]) (off := 0) (d := 2) (len := 1) (bs := [0x53#8]) hreal hNo hBs hLen (by decide) rfl
  have hc3 := codeAt_sub_of_slice (full := [0x41#8, 0x56#8, 0x53#8, 0x50#8]) (off := 0) (d := 3) (len := 1) (bs := [0x50#8]) hreal hNo hBs hLen (by decide) rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes rsp cap ∗ _) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  rw [split_stack_slot (by omega) h264, split_stack_slot (rsp := rsp - 8#64) (by omega) (by omega),
    bv64_sub_8 rsp 8, split_stack_slot (rsp := rsp - 16#64) (by omega) (by omega),
    bv64_sub_8 rsp 16]
  refine step_bind hc0 (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x56#8]) (src := .r14)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hp2 := X86.step_push_reg64 (cfg := cfg) (pc := base + 2#64) (bs := [0x53#8]) (src := .rbx)
    (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rsp = rsp - 8#64 from rfl, bv64_sub_8 rsp 8,
    show rb1.readReg64 .rbx = rb.readReg64 .rbx from readReg64_writeReg64_ne _ (by decide) _] at hp2
  refine step_bind hc2 hp2 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x53#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rsp (rsp - 16#64)
  have hp3 := X86.step_push_reg64 (cfg := cfg) (pc := base + 3#64) (bs := [0x50#8]) (src := .rax)
    (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [show rb2.readReg64 .rsp = rsp - 16#64 from rfl, bv64_sub_8 rsp 16,
    show rb2.readReg64 .rax = rb.readReg64 .rax from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp3
  refine step_bind hc3 hp3 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x50#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat]
  have hrb3 : rb2.writeReg64 .rsp (rsp - 24#64) = rb.writeReg64 .rsp (rsp - 24#64) := by
    dsimp only [rb2, rb1, X86Regs.writeReg64]; congr 1
  rw [hrb3]
  have hAl : X86.rspAligned16 (rsp - 24#64) := X86.rspAlignedEntry_sub_frame hsp (frame := 24) (by decide) (by omega)
  have hGe8 : 8 ≤ (rsp - 24#64).toNat := by have := rsp.isLt; rw [BitVec.toNat_sub]; simp; omega
  exact X86.Reaches.mono_pre (by
      dsimp only [Frame3Saved]
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp - 24#64)) ∗
          X86.stackBytes (rsp - 24#64) (cap - 24) ∗
          (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r14) ∗
           X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
           X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .rax)) ∗ R) ∗ _)
        (X86.sepConj_elim_left _ _))
    (hk hAl hGe8 h264)

/-- Step the 12-byte Frame3 epilogue `add $8, %rsp; pop %rbx; pop %r14; jmp sym` into `calleeSpec`. -/
theorem epilogue3_tail {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {slice : List (BitVec 8)} {off : Nat} {sym : String} {weak : Bool}
    {calleeSpec : FnSpec} {rb rbOrig : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off 8 = true)
    (hBs : (atom.bytes.drop off).take 8 = [0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0x5b#8, 0x41#8, 0x5e#8, 0xe9#8])
    (hLen : off + 12 ≤ atom.bytes.length)
    (hRel : { offset := off + 8, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hNotTls : notTlsPaired atom.relocs { offset := off + 8, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (hcc : calleeSpec.cc = sysv6Cc) (hlm : calleeSpec.lm = .erased) (htls : calleeSpec.tls = none)
    (hspOrig : X86.rspAlignedEntry (rbOrig.readReg64 .rsp))
    (hcap : 24 ≤ cap) (h264 : cap ≤ 2 ^ 64) (hcapC : calleeSpec.stackNeed ≤ cap)
    (hsp : rb.readReg64 .rsp = rbOrig.readReg64 .rsp - 24#64)
    (hdf : rb.rflags.df = false) (hdfOrig : rbOrig.rflags.df = false)
    (hrbp : rb.readReg64 .rbp = rbOrig.readReg64 .rbp)
    (hr12 : rb.readReg64 .r12 = rbOrig.readReg64 .r12)
    (hr13 : rb.readReg64 .r13 = rbOrig.readReg64 .r13)
    (hr15 : rb.readReg64 .r15 = rbOrig.readReg64 .r15)
    (hcallee : FnSpecAt cfg (pl.symAddr sym) ctx calleeSpec)
    (hPre : F ⊢ calleeSpec.spec.pre (readCallConvArgs sysv6Cc rb))
    (hpost : ∀ pc' rb',
      (⌜pc' = retAddr⌝ ∗ ⌜SysvPreserved sysv6Cc rbOrig rb'⌝ ∗ X86.regsOwn rb' ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗ X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗
        calleeSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb')) ⊢ post pc') :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rbOrig.readReg64 .rsp - 24#64) (cap - 24) ∗
        Frame3Saved rbOrig (rbOrig.readReg64 .rsp) ∗ F) post := by
  let base := pl.atomAddr atom.id; let rsp := rbOrig.readReg64 .rsp
  let epBs : List (BitVec 8) := [0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0x5b#8, 0x41#8, 0x5e#8, 0xe9#8]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] := by
    simpa [Nat.add_zero] using codeAt_sub_of_slice (full := epBs) (off := off) (d := 0) (len := 4)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) hreal hNo hBs (by simp only [epBs, List.length_cons, List.length_nil]; omega) (by decide) rfl
  have hc4 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 4) (len := 1) (bs := [0x5b#8]) hreal hNo hBs (by simp only [epBs, List.length_cons, List.length_nil]; omega) (by decide) rfl
  have hc5 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 5) (len := 2) (bs := [0x41#8, 0x5e#8]) hreal hNo hBs (by simp only [epBs, List.length_cons, List.length_nil]; omega) (by decide) rfl
  dsimp only [Frame3Saved]
  have hadd := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (imm := 8#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  dsimp only at hadd; rw [hsp, add64_compute_val, bv64_sub_add rsp 24#64 8#64] at hadd
  refine step_bind hc0 hadd (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xc4#8, 0x08#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
  let rb1 := { rb.writeReg64 .rsp (rsp - 16#64) with rflags := (computeAdd .Q64 (rsp - 24#64) 8#64 false rb.rflags.df).2 }
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 16#64) .full (rbOrig.readReg64 .rbx) ∗ _) ?_
  refine step_pop_reclaim (dst := .rbx) (hext _) hc4 (by decide) (by decide) (by decide)
    (by dsimp only [rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x5b#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 16#64 8#64]
  let rb2 := (rb1.writeReg64 .rsp (rsp - 8#64)).writeReg64 .rbx (rbOrig.readReg64 .rbx)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (rsp - 8#64) .full (rbOrig.readReg64 .r14) ∗ _) ?_
  refine step_pop_reclaim (dst := .r14) (hext _) hc5 (by decide) (by decide) (by decide)
    (by dsimp only [rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5e#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add_cancel rsp 8#64]
  let rb3 := (rb2.writeReg64 .rsp rsp).writeReg64 .r14 (rbOrig.readReg64 .r14)
  refine X86.reaches_bupd (X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp - 24#64) .full (rbOrig.readReg64 .rax) ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU64_to_uninit (rsp - 24#64) _)) (X86.bupd_frame_r _ _))) ?_
  have hRec : (X86.stackBytes (rsp - 24#64) (cap - 24) ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
      X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢ X86.stackBytes rsp cap := by
    have ha1 : (rsp - 24#64) + 8#64 = rsp - 16#64 := bv64_sub_add rsp 24#64 8#64
    have ha2 : (rsp - 24#64) + 16#64 = rsp - 8#64 := bv64_sub_add rsp 24#64 16#64
    rw [← ha1, ← ha2, ← X86.sepConj_assoc (X86.ptsToUninit _ 8),
      ← X86.ptsToUninit_add (by decide), ← X86.ptsToUninit_add (by decide)]
    exact reclaim_uninit_slot hcap h264
  have hreg3 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbx → r ≠ .r14 → rb3.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 => by
    dsimp only [rb3, rb2, rb1]
    rw [readReg64_writeReg64_ne _ h3.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm]
  have hsp3 : rb3.readReg64 .rsp = rsp := by
    dsimp only [rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hdf3 : rb3.rflags.df = false := by
    dsimp only [rb3, rb2, rb1]; rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, computeAdd_df, hdf]
  have hargsEq : readCallConvArgs sysv6Cc rb3 = readCallConvArgs sysv6Cc rb := by
    change [Val.int .w64 (rb3.readReg64 .rdi), Val.int .w64 (rb3.readReg64 .rsi),
      Val.int .w64 (rb3.readReg64 .rdx), Val.int .w64 (rb3.readReg64 .rcx),
      Val.int .w64 (rb3.readReg64 .r8), Val.int .w64 (rb3.readReg64 .r9)] = _
    rw [hreg3 .rdi (by decide) (by decide) (by decide), hreg3 .rsi (by decide) (by decide) (by decide),
      hreg3 .rdx (by decide) (by decide) (by decide), hreg3 .rcx (by decide) (by decide) (by decide),
      hreg3 .r8 (by decide) (by decide) (by decide), hreg3 .r9 (by decide) (by decide) (by decide)]
    rfl
  have hpres : ∀ rb', SysvPreserved sysv6Cc rb3 rb' → SysvPreserved sysv6Cc rbOrig rb' := fun rb' hp =>
    ⟨by rw [hp.1, hsp3], hp.2.1.trans (by rw [hdf3, hdfOrig]), fun loc hloc => by
      have hv := hp.2.2 loc hloc
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
      rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [x86LocEnv] at hv ⊢
        rw [show rb3.readReg64 .rbx = rbOrig.readReg64 .rbx from by
          dsimp only [rb3, rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]] at hv
        exact hv
      · simp only [x86LocEnv] at hv ⊢; rw [hreg3 .rbp (by decide) (by decide) (by decide), hrbp] at hv; exact hv
      · simp only [x86LocEnv] at hv ⊢; rw [hreg3 .r12 (by decide) (by decide) (by decide), hr12] at hv; exact hv
      · simp only [x86LocEnv] at hv ⊢; rw [hreg3 .r13 (by decide) (by decide) (by decide), hr13] at hv; exact hv
      · simp only [x86LocEnv] at hv ⊢
        rw [show rb3.readReg64 .r14 = rbOrig.readReg64 .r14 from readReg64_writeReg64_eq _ _ _] at hv; exact hv
      · simp only [x86LocEnv] at hv ⊢; rw [hreg3 .r15 (by decide) (by decide) (by decide), hr15] at hv; exact hv⟩
  have hJmpBs : (atom.bytes.drop (off + 7)).take 1 = [0xe9#8] := by
    have h1 : ((atom.bytes.drop off).take 8).drop 7 = (atom.bytes.drop (off + 7)).take (8 - 7) := by
      rw [List.drop_take, List.drop_drop, Nat.add_comm]
    simpa [hBs] using h1.symm
  rw [show off + 4 + 1 + 2 = off + 7 by omega]
  refine X86.Reaches.mono_pre ?_
    (tail_jmp_rel32_any (atom := atom) (off := off + 7) (sym := sym) (weak := weak)
      (calleeSpec := calleeSpec) (rb := rb3) (rbOrig := rbOrig) (retAddr := retAddr)
      (cap := cap) (F := X86.emp)
      hext hreal (sliceHasNoReloc_sub hNo (by omega) (by omega)) hJmpBs (by omega)
      hRel hNotTls hdef hcc hlm htls (by rw [hsp3]; exact hspOrig) hdf3 hcapC hcallee
      hsp3 hpres
      fun pc' rb' => by rw [hargsEq]; exact X86.Entails.trans (by sep_perm) (hpost pc' rb'))
  rw [hargsEq]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.stackBytes (rsp - 24#64) (cap - 24) ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
        X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗ F ∗
        (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp retAddr)) ∗ _)
    (X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (X86.sepConj_mono hRec (X86.sepConj_mono hPre X86.Entails.rfl)) (by sep_perm)))

/-! ### Frame5: `push r15; push r14; push r12; push rbx; push rax` (40 bytes) -/

@[expose] def Frame5Saved (rb : X86Regs) (rsp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r12) ∗
  X86.ptsToU64 (rsp - 32#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToU64 (rsp - 40#64) .full (rb.readReg64 .rax)

/-- Step the 8-byte Frame5 prologue `push %r15; push %r14; push %r12; push %rbx; push %rax` at `base + 0`. -/
theorem prologue5_step {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {cap : Nat} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs 0 8 = true)
    (hBs : (atom.bytes.drop 0).take 8 = [0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x54#8, 0x53#8, 0x50#8])
    (hLen : 8 ≤ atom.bytes.length)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hcap : 48 ≤ cap)
    (hk : X86.rspAligned16 (rb.readReg64 .rsp - 40#64) →
      8 ≤ (rb.readReg64 .rsp - 40#64).toNat → cap ≤ 2 ^ 64 →
      X86.Reaches cfg (pl.atomAddr atom.id + 8#64)
        (X86.codeAt (pl.atomAddr atom.id) slice ∗
          X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp - 40#64)) ∗
          X86.stackBytes (rb.readReg64 .rsp - 40#64) (cap - 40) ∗
          Frame5Saved rb (rb.readReg64 .rsp) ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ R) post := by
  let base := pl.atomAddr atom.id; let rsp := rb.readReg64 .rsp
  let pBs : List (BitVec 8) := [0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x54#8, 0x53#8, 0x50#8]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x57#8] := by
    simpa [base, BitVec.add_zero] using codeAt_sub_of_slice (full := pBs) (off := 0) (d := 0) (len := 2) (bs := [0x41#8, 0x57#8]) hreal hNo hBs hLen (by decide) rfl
  have hc2 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 2) (len := 2) (bs := [0x41#8, 0x56#8]) hreal hNo hBs hLen (by decide) rfl
  have hc4 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 4) (len := 2) (bs := [0x41#8, 0x54#8]) hreal hNo hBs hLen (by decide) rfl
  have hc6 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 6) (len := 1) (bs := [0x53#8]) hreal hNo hBs hLen (by decide) rfl
  have hc7 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 7) (len := 1) (bs := [0x50#8]) hreal hNo hBs hLen (by decide) rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes rsp cap ∗ _) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  rw [split_stack_slot (by omega) h264, split_stack_slot (rsp := rsp - 8#64) (by omega) (by omega),
    bv64_sub_8 rsp 8, split_stack_slot (rsp := rsp - 16#64) (by omega) (by omega),
    bv64_sub_8 rsp 16, split_stack_slot (rsp := rsp - 24#64) (by omega) (by omega),
    bv64_sub_8 rsp 24, split_stack_slot (rsp := rsp - 32#64) (by omega) (by omega),
    bv64_sub_8 rsp 32]
  refine step_bind hc0 (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x57#8]) (src := .r15)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hp2 := X86.step_push_reg64 (cfg := cfg) (pc := base + 2#64) (bs := [0x41#8, 0x56#8]) (src := .r14)
    (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rsp = rsp - 8#64 from rfl, bv64_sub_8 rsp 8,
    show rb1.readReg64 .r14 = rb.readReg64 .r14 from readReg64_writeReg64_ne _ (by decide) _] at hp2
  refine step_bind hc2 hp2 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x56#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rsp (rsp - 16#64)
  have hp3 := X86.step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x41#8, 0x54#8]) (src := .r12)
    (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [show rb2.readReg64 .rsp = rsp - 16#64 from rfl, bv64_sub_8 rsp 16,
    show rb2.readReg64 .r12 = rb.readReg64 .r12 from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp3
  refine step_bind hc4 hp3 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x54#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb3 := rb2.writeReg64 .rsp (rsp - 24#64)
  have hp4 := X86.step_push_reg64 (cfg := cfg) (pc := base + 6#64) (bs := [0x53#8]) (src := .rbx)
    (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [show rb3.readReg64 .rsp = rsp - 24#64 from rfl, bv64_sub_8 rsp 24,
    show rb3.readReg64 .rbx = rb.readReg64 .rbx from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp4
  refine step_bind hc6 hp4 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x53#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat]
  let rb4 := rb3.writeReg64 .rsp (rsp - 32#64)
  have hp5 := X86.step_push_reg64 (cfg := cfg) (pc := base + 7#64) (bs := [0x50#8]) (src := .rax)
    (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [show rb4.readReg64 .rsp = rsp - 32#64 from rfl, bv64_sub_8 rsp 32,
    show rb4.readReg64 .rax = rb.readReg64 .rax from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp5
  refine step_bind hc7 hp5 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x50#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat]
  have hrb5 : rb4.writeReg64 .rsp (rsp - 40#64) = rb.writeReg64 .rsp (rsp - 40#64) := by
    dsimp only [rb4, rb3, rb2, rb1, X86Regs.writeReg64]; congr 1
  rw [hrb5]
  have hAl : X86.rspAligned16 (rsp - 40#64) := X86.rspAlignedEntry_sub_frame hsp (frame := 40) (by decide) (by omega)
  have hGe8 : 8 ≤ (rsp - 40#64).toNat := by have := rsp.isLt; rw [BitVec.toNat_sub]; simp; omega
  exact X86.Reaches.mono_pre (by
      dsimp only [Frame5Saved]
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp - 40#64)) ∗
          X86.stackBytes (rsp - 40#64) (cap - 40) ∗
          (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r15) ∗
           X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r14) ∗
           X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r12) ∗
           X86.ptsToU64 (rsp - 32#64) .full (rb.readReg64 .rbx) ∗
           X86.ptsToU64 (rsp - 40#64) .full (rb.readReg64 .rax)) ∗ R) ∗ _)
        (X86.sepConj_elim_left _ _))
    (hk hAl hGe8 h264)

/-- Shared Frame5 unwind (`add $8, %rsp; pop %rbx; pop %r12; pop %r14; pop %r15`, 11 bytes),
    yielding restored `rbF` with `rsp = rbOrig.rsp` and all 6 callee-saved GPRs matching `rbOrig`. -/
theorem epilogue5_unwind {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rb rbOrig : X86Regs} {cap : Nat} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off 11 = true)
    (hBs : (atom.bytes.drop off).take 11 =
      [0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8])
    (hLen : off + 11 ≤ atom.bytes.length)
    (hcap : 40 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hsp : rb.readReg64 .rsp = rbOrig.readReg64 .rsp - 40#64)
    (hdf : rb.rflags.df = rbOrig.rflags.df)
    (hrbp : rb.readReg64 .rbp = rbOrig.readReg64 .rbp)
    (hr13 : rb.readReg64 .r13 = rbOrig.readReg64 .r13)
    (hk : ∀ rbF : X86Regs,
      rbF.readReg64 .rsp = rbOrig.readReg64 .rsp → rbF.rflags.df = rbOrig.rflags.df →
      rbF.readReg64 .rax = rb.readReg64 .rax →
      rbF.readReg64 .rdi = rb.readReg64 .rdi → rbF.readReg64 .rsi = rb.readReg64 .rsi →
      rbF.readReg64 .rdx = rb.readReg64 .rdx → rbF.readReg64 .rcx = rb.readReg64 .rcx →
      rbF.readReg64 .r8 = rb.readReg64 .r8 → rbF.readReg64 .r9 = rb.readReg64 .r9 →
      rbF.readReg64 .rbx = rbOrig.readReg64 .rbx → rbF.readReg64 .rbp = rbOrig.readReg64 .rbp →
      rbF.readReg64 .r12 = rbOrig.readReg64 .r12 → rbF.readReg64 .r13 = rbOrig.readReg64 .r13 →
      rbF.readReg64 .r14 = rbOrig.readReg64 .r14 → rbF.readReg64 .r15 = rbOrig.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 11))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rbF ∗
          X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.stackBytes (rbOrig.readReg64 .rsp - 40#64) (cap - 40) ∗
        Frame5Saved rbOrig (rbOrig.readReg64 .rsp) ∗ R) post := by
  let base := pl.atomAddr atom.id; let rsp := rbOrig.readReg64 .rsp
  let epBs : List (BitVec 8) :=
    [0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] := by
    simpa [Nat.add_zero] using codeAt_sub_of_slice (full := epBs) (off := off) (d := 0) (len := 4) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) hreal hNo hBs hLen (by decide) rfl
  have hc4 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 4) (len := 1) (bs := [0x5b#8]) hreal hNo hBs hLen (by decide) rfl
  have hc5 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 5) (len := 2) (bs := [0x41#8, 0x5c#8]) hreal hNo hBs hLen (by decide) rfl
  have hc7 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 7) (len := 2) (bs := [0x41#8, 0x5e#8]) hreal hNo hBs hLen (by decide) rfl
  have hc9 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 9) (len := 2) (bs := [0x41#8, 0x5f#8]) hreal hNo hBs hLen (by decide) rfl
  dsimp only [Frame5Saved]
  have hadd := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (imm := 8#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  dsimp only at hadd; rw [hsp, add64_compute_val, bv64_sub_add rsp 40#64 8#64] at hadd
  refine step_bind hc0 hadd (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xc4#8, 0x08#8] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
  let rb1 := { rb.writeReg64 .rsp (rsp - 32#64) with rflags := (computeAdd .Q64 (rsp - 40#64) 8#64 false rb.rflags.df).2 }
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 32#64) .full (rbOrig.readReg64 .rbx) ∗ _) ?_
  refine step_pop_reclaim (dst := .rbx) (hext _) hc4 (by decide) (by decide) (by decide)
    (by dsimp only [rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x5b#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 32#64 8#64]
  let rb2 := (rb1.writeReg64 .rsp (rsp - 24#64)).writeReg64 .rbx (rbOrig.readReg64 .rbx)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (rsp - 24#64) .full (rbOrig.readReg64 .r12) ∗ _) ?_
  refine step_pop_reclaim (dst := .r12) (hext _) hc5 (by decide) (by decide) (by decide)
    (by dsimp only [rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5c#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 24#64 8#64]
  let rb3 := (rb2.writeReg64 .rsp (rsp - 16#64)).writeReg64 .r12 (rbOrig.readReg64 .r12)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 (rsp - 16#64) .full (rbOrig.readReg64 .r14) ∗ _) ?_
  refine step_pop_reclaim (dst := .r14) (hext _) hc7 (by decide) (by decide) (by decide)
    (by dsimp only [rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5e#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 16#64 8#64]
  let rb4 := (rb3.writeReg64 .rsp (rsp - 8#64)).writeReg64 .r14 (rbOrig.readReg64 .r14)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 (rsp - 8#64) .full (rbOrig.readReg64 .r15) ∗ _) ?_
  refine step_pop_reclaim (dst := .r15) (hext _) hc9 (by decide) (by decide) (by decide)
    (by dsimp only [rb4]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5f#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat,
    bv64_sub_add_cancel rsp 8#64, show off + 4 + 1 + 2 + 2 + 2 = off + 11 by omega]
  let rb5 := (rb4.writeReg64 .rsp rsp).writeReg64 .r15 (rbOrig.readReg64 .r15)
  refine X86.reaches_bupd (X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (rsp - 40#64) .full (rbOrig.readReg64 .rax) ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU64_to_uninit (rsp - 40#64) _)) (X86.bupd_frame_r _ _))) ?_
  have hRec : (X86.stackBytes (rsp - 40#64) (cap - 40) ∗ X86.ptsToUninit (rsp - 40#64) 8 ∗
      X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
      X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢ X86.stackBytes rsp cap := by
    have ha1 : (rsp - 40#64) + 8#64 = rsp - 32#64 := bv64_sub_add rsp 40#64 8#64
    have ha2 : (rsp - 40#64) + 16#64 = rsp - 24#64 := bv64_sub_add rsp 40#64 16#64
    have ha3 : (rsp - 40#64) + 24#64 = rsp - 16#64 := bv64_sub_add rsp 40#64 24#64
    have ha4 : (rsp - 40#64) + 32#64 = rsp - 8#64 := bv64_sub_add rsp 40#64 32#64
    rw [← ha1, ← ha2, ← ha3, ← ha4,
      ← X86.sepConj_assoc (X86.ptsToUninit _ 8), ← X86.ptsToUninit_add (by decide),
      ← X86.sepConj_assoc (X86.ptsToUninit _ (8 + 8)), ← X86.ptsToUninit_add (by decide),
      ← X86.sepConj_assoc (X86.ptsToUninit _ (8 + 8 + 8)), ← X86.ptsToUninit_add (by decide),
      ← X86.ptsToUninit_add (by decide)]
    exact reclaim_uninit_slot hcap h264
  have hreg5 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbx → r ≠ .r12 → r ≠ .r14 → r ≠ .r15 →
      rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 h4 h5 => by
    dsimp only [rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_writeReg64_ne _ h5.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_writeReg64_ne _ h4.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_writeReg64_ne _ h3.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h1.symm,
      readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm]
  have hdf5 : rb5.rflags.df = rbOrig.rflags.df := by
    dsimp only [rb5, rb4, rb3, rb2, rb1]
    rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, computeAdd_df, hdf]
  refine X86.Reaches.mono_pre (by
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.stackBytes (rsp - 40#64) (cap - 40) ∗ X86.ptsToUninit (rsp - 40#64) 8 ∗
          X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
          X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗
          (X86.codeAt base slice ∗ X86.regsOwn rb5 ∗ R)) ∗ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.Entails.trans (X86.sepConj_mono_left _ hRec) (by sep_perm))))
    (hk rb5 (by dsimp only [rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) hdf5
      (hreg5 .rax (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .rdi (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .rsi (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .rdx (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .rcx (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .r8 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hreg5 .r9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by dsimp only [rb5, rb4, rb3, rb2]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by rw [hreg5 .rbp (by decide) (by decide) (by decide) (by decide) (by decide), hrbp])
      (by dsimp only [rb5, rb4, rb3]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by rw [hreg5 .r13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13])
      (by dsimp only [rb5, rb4]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (readReg64_writeReg64_eq _ _ _))

/-! ### Frame6: `push rbp; push r15..rbx` + `epilogue6_ret` -/

@[expose] def Frame6Saved (rb : X86Regs) (rsp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
  X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp - 32#64) .full (rb.readReg64 .r13) ∗
  X86.ptsToU64 (rsp - 40#64) .full (rb.readReg64 .r12) ∗
  X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rbx)

/-- Step the 10-byte 6-register push sequence `push %rbp; push %r15..%rbx` at `base + 0`. -/
theorem prologue6_pushes {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {cap : Nat} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs 0 10 = true)
    (hBs : (atom.bytes.drop 0).take 10 =
      [0x55#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8])
    (hLen : 10 ≤ atom.bytes.length) (hcap : 48 ≤ cap)
    (hk : cap ≤ 2 ^ 64 → cap ≤ (rb.readReg64 .rsp).toNat →
      X86.Reaches cfg (pl.atomAddr atom.id + 10#64)
        (X86.codeAt (pl.atomAddr atom.id) slice ∗
          X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp - 48#64)) ∗
          X86.stackBytes (rb.readReg64 .rsp - 48#64) (cap - 48) ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ R) post := by
  let base := pl.atomAddr atom.id; let rsp := rb.readReg64 .rsp
  let pBs : List (BitVec 8) := [0x55#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [base, BitVec.add_zero] using codeAt_sub_of_slice (full := pBs) (off := 0) (d := 0) (len := 1) (bs := [0x55#8]) hreal hNo hBs hLen (by decide) rfl
  have hc1 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 1) (len := 2) (bs := [0x41#8, 0x57#8]) hreal hNo hBs hLen (by decide) rfl
  have hc3 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 3) (len := 2) (bs := [0x41#8, 0x56#8]) hreal hNo hBs hLen (by decide) rfl
  have hc5 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 5) (len := 2) (bs := [0x41#8, 0x55#8]) hreal hNo hBs hLen (by decide) rfl
  have hc7 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 7) (len := 2) (bs := [0x41#8, 0x54#8]) hreal hNo hBs hLen (by decide) rfl
  have hc9 := codeAt_sub_of_slice (full := pBs) (off := 0) (d := 9) (len := 1) (bs := [0x53#8]) hreal hNo hBs hLen (by decide) rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes rsp cap ∗ _) ?_
  refine reaches_stackBytes_bounds (by omega) fun hrspGe h264 => ?_
  rw [split_stack_slot (by omega) h264, split_stack_slot (rsp := rsp - 8#64) (by omega) (by omega),
    bv64_sub_8 rsp 8, split_stack_slot (rsp := rsp - 16#64) (by omega) (by omega),
    bv64_sub_8 rsp 16, split_stack_slot (rsp := rsp - 24#64) (by omega) (by omega),
    bv64_sub_8 rsp 24, split_stack_slot (rsp := rsp - 32#64) (by omega) (by omega),
    bv64_sub_8 rsp 32, split_stack_slot (rsp := rsp - 40#64) (by omega) (by omega),
    bv64_sub_8 rsp 40]
  refine step_bind hc0 (X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp)
    (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hp2 := X86.step_push_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x41#8, 0x57#8]) (src := .r15)
    (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rsp = rsp - 8#64 from rfl, bv64_sub_8 rsp 8,
    show rb1.readReg64 .r15 = rb.readReg64 .r15 from readReg64_writeReg64_ne _ (by decide) _] at hp2
  refine step_bind hc1 hp2 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x57#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rsp (rsp - 16#64)
  have hp3 := X86.step_push_reg64 (cfg := cfg) (pc := base + 3#64) (bs := [0x41#8, 0x56#8]) (src := .r14)
    (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [show rb2.readReg64 .rsp = rsp - 16#64 from rfl, bv64_sub_8 rsp 16,
    show rb2.readReg64 .r14 = rb.readReg64 .r14 from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp3
  refine step_bind hc3 hp3 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x56#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb3 := rb2.writeReg64 .rsp (rsp - 24#64)
  have hp4 := X86.step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x41#8, 0x55#8]) (src := .r13)
    (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [show rb3.readReg64 .rsp = rsp - 24#64 from rfl, bv64_sub_8 rsp 24,
    show rb3.readReg64 .r13 = rb.readReg64 .r13 from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp4
  refine step_bind hc5 hp4 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x55#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb4 := rb3.writeReg64 .rsp (rsp - 32#64)
  have hp5 := X86.step_push_reg64 (cfg := cfg) (pc := base + 7#64) (bs := [0x41#8, 0x54#8]) (src := .r12)
    (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [show rb4.readReg64 .rsp = rsp - 32#64 from rfl, bv64_sub_8 rsp 32,
    show rb4.readReg64 .r12 = rb.readReg64 .r12 from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]] at hp5
  refine step_bind hc7 hp5 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x54#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat]
  let rb5 := rb4.writeReg64 .rsp (rsp - 40#64)
  have hp6 := X86.step_push_reg64 (cfg := cfg) (pc := base + 9#64) (bs := [0x53#8]) (src := .rbx)
    (rb := rb5) (hext _) (by decide) (by decide) (by decide)
  rw [show rb5.readReg64 .rsp = rsp - 40#64 from rfl, bv64_sub_8 rsp 40,
    show rb5.readReg64 .rbx = rb.readReg64 .rbx from by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]] at hp6
  refine step_bind hc9 hp6 (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x53#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat]
  have hrb6 : rb5.writeReg64 .rsp (rsp - 48#64) = rb.writeReg64 .rsp (rsp - 48#64) := by
    dsimp only [rb5, rb4, rb3, rb2, rb1, X86Regs.writeReg64]; congr 1
  rw [hrb6]
  exact X86.Reaches.mono_pre (by
      dsimp only [Frame6Saved]
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp - 48#64)) ∗
          X86.stackBytes (rsp - 48#64) (cap - 48) ∗
          (X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r15) ∗
           X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .r14) ∗
           X86.ptsToU64 (rsp - 32#64) .full (rb.readReg64 .r13) ∗
           X86.ptsToU64 (rsp - 40#64) .full (rb.readReg64 .r12) ∗
           X86.ptsToU64 (rsp - 48#64) .full (rb.readReg64 .rbx)) ∗ R) ∗ _)
        (X86.sepConj_elim_left _ _))
    (hk h264 hrspGe)

/-- Step the Frame6 epilogue `add $loc, %rsp; pop %rbx; pop %r12; pop %r13; pop %r14; pop %r15; pop %rbp; ret`
    (15 bytes) and finish the function return with `SysvPreserved`. -/
theorem epilogue6_ret {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off loc : Nat} {locByte : BitVec 8} {rb rbOrig : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {PostRes : X86.SepProp} {postFun : X86Regs → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off 15 = true)
    (hBs : (atom.bytes.drop off).take 15 =
      [0x48#8, 0x83#8, 0xc4#8, locByte, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5d#8,
       0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8])
    (hLen : off + 15 ≤ atom.bytes.length)
    (hDecAdd : X86.decode [0x48#8, 0x83#8, 0xc4#8, locByte] =
      some (.alu .add .Q64 (.reg .rsp) (.imm (BitVec.ofNat 64 loc)), 4))
    (hcap : 48 + loc ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hsp : rb.readReg64 .rsp = rbOrig.readReg64 .rsp - BitVec.ofNat 64 (48 + loc))
    (hdf : rb.rflags.df = rbOrig.rflags.df)
    (hPost : ∀ rbF : X86Regs, rbF.readReg64 .rax = rb.readReg64 .rax → PostRes ⊢ postFun rbF) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rbOrig.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)) (cap - (48 + loc)) ∗
        X86.ptsToUninit (rbOrig.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)) loc ∗
        Frame6Saved rbOrig (rbOrig.readReg64 .rsp) ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rbOrig rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗ postFun rb') := by
  let base := pl.atomAddr atom.id; let rsp := rbOrig.readReg64 .rsp
  let epBs : List (BitVec 8) :=
    [0x48#8, 0x83#8, 0xc4#8, locByte, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5d#8,
     0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x48#8, 0x83#8, 0xc4#8, locByte] := by
    simpa [Nat.add_zero] using codeAt_sub_of_slice (full := epBs) (off := off) (d := 0) (len := 4) (bs := [0x48#8, 0x83#8, 0xc4#8, locByte]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hc4 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 4) (len := 1) (bs := [0x5b#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hc5 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 5) (len := 2) (bs := [0x41#8, 0x5c#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hc7 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 7) (len := 2) (bs := [0x41#8, 0x5d#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hc9 := codeAt_sub_of_slice (full := epBs) (off := off) (d := 9) (len := 2) (bs := [0x41#8, 0x5e#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hcb := codeAt_sub_of_slice (full := epBs) (off := off) (d := 11) (len := 2) (bs := [0x41#8, 0x5f#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hcd := codeAt_sub_of_slice (full := epBs) (off := off) (d := 13) (len := 1) (bs := [0x5d#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hce := codeAt_sub_of_slice (full := epBs) (off := off) (d := 14) (len := 1) (bs := [0xc3#8]) hreal hNo hBs hLen (by simp [epBs]) rfl
  have hSubAdd : rsp - BitVec.ofNat 64 (48 + loc) + BitVec.ofNat 64 loc = rsp - 48#64 := by
    rw [bv64_sub_add]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  dsimp only [Frame6Saved]
  have hadd := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (imm := BitVec.ofNat 64 loc)
    (bs := [0x48#8, 0x83#8, 0xc4#8, locByte]) (r := .rsp) (rb := rb) (hext _) (by simp) (by simp) hDecAdd
  dsimp only at hadd; rw [hsp, add64_compute_val, hSubAdd] at hadd
  refine step_bind hc0 hadd (by sep_perm) ?_
  rw [show BitVec.ofNat 64 ([0x48#8, 0x83#8, 0xc4#8, locByte] : List (BitVec 8)).length = 4#64 from rfl, bv64_add_ofNat]
  let rb1 := { rb.writeReg64 .rsp (rsp - 48#64) with
    rflags := (computeAdd .Q64 (rsp - BitVec.ofNat 64 (48 + loc)) (BitVec.ofNat 64 loc) false rb.rflags.df).2 }
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 48#64) .full (rbOrig.readReg64 .rbx) ∗ _) ?_
  refine step_pop_reclaim (dst := .rbx) (hext _) hc4 (by decide) (by decide) (by decide)
    (by dsimp only [rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x5b#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 48#64 8#64]
  let rb2 := (rb1.writeReg64 .rsp (rsp - 40#64)).writeReg64 .rbx (rbOrig.readReg64 .rbx)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 (rsp - 40#64) .full (rbOrig.readReg64 .r12) ∗ _) ?_
  refine step_pop_reclaim (dst := .r12) (hext _) hc5 (by decide) (by decide) (by decide)
    (by dsimp only [rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5c#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 40#64 8#64]
  let rb3 := (rb2.writeReg64 .rsp (rsp - 32#64)).writeReg64 .r12 (rbOrig.readReg64 .r12)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 (rsp - 32#64) .full (rbOrig.readReg64 .r13) ∗ _) ?_
  refine step_pop_reclaim (dst := .r13) (hext _) hc7 (by decide) (by decide) (by decide)
    (by dsimp only [rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5d#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 32#64 8#64]
  let rb4 := (rb3.writeReg64 .rsp (rsp - 24#64)).writeReg64 .r13 (rbOrig.readReg64 .r13)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 (rsp - 24#64) .full (rbOrig.readReg64 .r14) ∗ _) ?_
  refine step_pop_reclaim (dst := .r14) (hext _) hc9 (by decide) (by decide) (by decide)
    (by dsimp only [rb4]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5e#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 24#64 8#64]
  let rb5 := (rb4.writeReg64 .rsp (rsp - 16#64)).writeReg64 .r14 (rbOrig.readReg64 .r14)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 (rsp - 16#64) .full (rbOrig.readReg64 .r15) ∗ _) ?_
  refine step_pop_reclaim (dst := .r15) (hext _) hcb (by decide) (by decide) (by decide)
    (by dsimp only [rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x41#8, 0x5f#8] : List (BitVec 8)).length = 2#64 from rfl, bv64_add_ofNat, bv64_sub_add rsp 16#64 8#64]
  let rb6 := (rb5.writeReg64 .rsp (rsp - 8#64)).writeReg64 .r15 (rbOrig.readReg64 .r15)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 (rsp - 8#64) .full (rbOrig.readReg64 .rbp) ∗ _) ?_
  refine step_pop_reclaim (dst := .rbp) (hext _) hcd (by decide) (by decide) (by decide)
    (by dsimp only [rb6]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
  rw [show BitVec.ofNat 64 ([0x5d#8] : List (BitVec 8)).length = 1#64 from rfl, bv64_add_ofNat,
    bv64_sub_add_cancel rsp 8#64, show off + 4 + 1 + 2 + 2 + 2 + 2 + 1 = off + 14 by omega]
  let rb7 := (rb6.writeReg64 .rsp rsp).writeReg64 .rbp (rbOrig.readReg64 .rbp)
  have hRec : (X86.stackBytes (rsp - BitVec.ofNat 64 (48 + loc)) (cap - (48 + loc)) ∗
      X86.ptsToUninit (rsp - BitVec.ofNat 64 (48 + loc)) loc ∗
      X86.ptsToUninit (rsp - 48#64) 8 ∗ X86.ptsToUninit (rsp - 40#64) 8 ∗
      X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
      X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢ X86.stackBytes rsp cap := by
    have ha1 : (rsp - 48#64) + 8#64 = rsp - 40#64 := bv64_sub_add rsp 48#64 8#64
    have ha2 : (rsp - 48#64) + 16#64 = rsp - 32#64 := bv64_sub_add rsp 48#64 16#64
    have ha3 : (rsp - 48#64) + 24#64 = rsp - 24#64 := bv64_sub_add rsp 48#64 24#64
    have ha4 : (rsp - 48#64) + 32#64 = rsp - 16#64 := bv64_sub_add rsp 48#64 32#64
    have ha5 : (rsp - 48#64) + 40#64 = rsp - 8#64 := bv64_sub_add rsp 48#64 40#64
    rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5,
      ← X86.sepConj_assoc (X86.ptsToUninit (rsp - 48#64) 8), ← X86.ptsToUninit_add (by decide),
      ← X86.sepConj_assoc (X86.ptsToUninit (rsp - 48#64) (8 + 8)), ← X86.ptsToUninit_add (by decide),
      ← X86.sepConj_assoc (X86.ptsToUninit (rsp - 48#64) (8 + 8 + 8)), ← X86.ptsToUninit_add (by decide),
      ← X86.sepConj_assoc (X86.ptsToUninit (rsp - 48#64) (8 + 8 + 8 + 8)), ← X86.ptsToUninit_add (by decide),
      ← X86.ptsToUninit_add (by decide)]
    rw [← hSubAdd, ← X86.ptsToUninit_add (by omega),
      show loc + (8 + 8 + 8 + 8 + 8 + 8) = 48 + loc by omega]
    exact reclaim_uninit_slot hcap h264
  have hrax7 : (rb7.writeReg64 .rsp (rsp + 8#64)).readReg64 .rax = rb.readReg64 .rax := by
    dsimp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)]
  have hdf7 : rb7.rflags.df = rbOrig.rflags.df := by
    dsimp only [rb7, rb6, rb5, rb4, rb3, rb2, rb1]
    rw [rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64, computeAdd_df, hdf]
  refine finish_ret_step (C := X86.codeAt base slice) (PostRes := PostRes) (hext _) hce
    (by dsimp only [rb7]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
    (sysvPreserved_ret hdf7
      (by dsimp only [rb7, rb6, rb5, rb4, rb3, rb2]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (readReg64_writeReg64_eq _ _ _)
      (by dsimp only [rb7, rb6, rb5, rb4, rb3]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by dsimp only [rb7, rb6, rb5, rb4]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by dsimp only [rb7, rb6, rb5]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by dsimp only [rb7, rb6]; rw [readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]))
    ?_ (hPost _ hrax7)
  exact X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.stackBytes (rsp - BitVec.ofNat 64 (48 + loc)) (cap - (48 + loc)) ∗
        X86.ptsToUninit (rsp - BitVec.ofNat 64 (48 + loc)) loc ∗
        X86.ptsToUninit (rsp - 48#64) 8 ∗ X86.ptsToUninit (rsp - 40#64) 8 ∗
        X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
        X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗
        (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp retAddr ∗ PostRes)) ∗ _)
    (X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ hRec) (by sep_perm)))

/-! ## 4. Growth Arithmetic, Remaining Step Shapes, & Compact `k_step` Combinators -/

/-- Exact x86-64 growth-capacity identity matching Clang's `recommend(max(req, 2 * curCap))`
    sequence when `curCap ≤ 0x7ffffffffffffff3` and `max(req, 2 * curCap) ≤ 2^64 - 9`. -/
theorem growCap_x86 {curCap req : BitVec 64}
    (hcur : curCap.toNat ≤ 0x7ffffffffffffff3)
    (hreq : req.toNat ≤ 2 ^ 64 - 9) :
    let dbl := curCap + curCap
    let mx := if req > dbl then req else dbl
    let a := (mx &&& 0xfffffffffffffff8#64) + 8#64
    let c := if curCap ≤ 0x7ffffffffffffff3#64 then a else 0xfffffffffffffff8#64
    (if c == 24#64 then 26#64 else c) =
      BitVec.ofNat 64 (alignAllocSize (max req.toNat (2 * curCap.toNat))) := by
  intro dbl mx a c
  have hdblNat : dbl.toNat = 2 * curCap.toNat := by
    dsimp only [dbl]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hmxNat : mx.toNat = max req.toNat (2 * curCap.toNat) := by
    dsimp only [mx]; by_cases h : req > dbl
    · simp only [h, ↓reduceIte]; have hlt : dbl.toNat < req.toNat := BitVec.lt_def.mp h; omega
    · simp only [h, ↓reduceIte]; have hle : req.toNat ≤ dbl.toNat := Nat.not_lt.mp (fun hlt => h (BitVec.lt_def.mpr hlt)); omega
  have hcurLe : curCap ≤ 0x7ffffffffffffff3#64 := by
    rw [BitVec.le_def]; exact hcur
  have hcEq : c = a := by dsimp only [c]; simp [hcurLe]
  rw [hcEq]
  have hmxLe : mx.toNat ≤ 2 ^ 64 - 9 := by rw [hmxNat]; omega
  simpa [a, hmxNat] using alignAllocSize_x86 hmxLe

theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    X86.ptsToU32 addr .full v ⊢ |==> X86.ptsToUninit addr 4 := by
  unfold X86.ptsToU32
  simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit addr (AsmCore.leBytes32 v)

/-- `movabsq $imm64, %dst`. -/
theorem step_movabs_reg64 {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) :=
  X86.Reaches.step_pure_det hext hpos hle hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, CpuState.writeReg64, X86Regs.ofState,
      X86Regs.writeReg64, CpuState.setRip, EvalResult.pure]

private theorem elim_agree_zero_sf {rb : X86Regs} {M : X86.SepProp} :
    ((∃ₛ rb', ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ M) ⊢
      (X86.regsOwn rb ∗ M) :=
  X86.sepConj_mono_left _
    (X86.sepExists_elim fun _ => X86.pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl)

/-- `movl %src32, %dst32`: zero-extending 32-bit register copy. -/
theorem step_mov_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) :=
  X86.Reaches.step_pure_det hext hpos hle hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize,
      CpuState.readReg32, CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState,
      X86Regs.readReg64, X86Regs.writeReg64, CpuState.setRip, EvalResult.pure]

/-- `movzbl %src8, %dst32`: zero-extend 8-bit register to 64-bit register. -/
theorem step_movzx_reg32_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src8 : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src8), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (BitVec.zeroExtend 64 (rb.readReg8 src8)))) :=
  X86.Reaches.step_pure_det hext hpos hle hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, readRmOperand, CpuState.readReg8, X86Regs.readReg8,
      CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState, X86Regs.writeReg64,
      CpuState.setRip, EvalResult.pure]

/-- `movl %src32, disp(%base)` initializing `ptsToUninit (rb.readReg64 base + disp) 4`. -/
theorem step_mov_mem32_uninit_reg32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem { base := some base, disp := disp }) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU32 addr .full ((rb.readReg64 src).truncate 32)) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero_sf)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 ((rb.readReg64 src).truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle hdec fun s hrun hrip hrb hcw => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hcan4 : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw
  have htr : ((s.regs.get src).truncate 32 |>.zeroExtend 64).truncate 32 = (s.regs.get src).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hwr : writeOpSize s.mem .D32 (s.regs.get base + disp) (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get src))) =
      some (s.mem.write32 (s.regs.get base + disp) (BitVec.setWidth 32 (s.regs.get src))) := by
    unfold writeOpSize; rw [htr]; simp [OpSize.bytes, hcan4, CpuState.readReg64] at *
  have hev : X86.execInstPure (.mov .D32 (.mem { base := some base, disp := disp }) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write32 (s.readReg64 base + disp) ((s.regs.get src).truncate 32))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize,
      CpuState.readReg32, CpuState.readReg64, haddr, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write32_mem_props s.mem (s.readReg64 base + disp) ((s.regs.get src).truncate 32)
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movl disp(%base), %dst32` loading `ptsToU32 (rb.readReg64 base + disp) q v` (zero-extended). -/
theorem step_mov_reg32_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {q : Dfrac} {v : BitVec 32} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem { base := some base, disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (BitVec.zeroExtend 64 v)) ∗ X86.ptsToU32 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero_sf)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (BitVec.zeroExtend 64 v)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hr32 : s.mem.read32 (s.readReg64 base + disp) = v := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead (s.readReg64 base + disp) 4 = true := hcr
  have htr : (v.zeroExtend 64).truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hrd : readOpSize s.mem .D32 (s.readReg64 base + disp) = some (v.zeroExtend 64) := by
    unfold readOpSize; simp [OpSize.bytes, hcr4, hr32]
  have hev : X86.execInstPure (.mov .D32 (.reg dst) (.mem { base := some base, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (v.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hrd,
      CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64, htr]
  dsimp only; rw [hev]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb %src8, disp(%base,%idx)` storing a byte into `ptsToU8 (base + idx + disp) .full old`. -/
theorem step_mov_mem8_sib1_r8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base idx : Reg64} {src8 : Reg8} {old : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, index := some (idx, .s1), disp := disp }) (.reg8 src8), bs.length)) :
    let addr := rb.readReg64 base + rb.readReg64 idx + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 addr .full old)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 addr .full (rb.readReg8 src8)) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero_sf)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := [old]) (bsNew := [rb.readReg8 src8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle hdec rfl fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, index := some (idx, .s1), disp := disp } bs.length =
      s.readReg64 base + s.readReg64 idx + disp := by
    simp [evalAddr, evalEffectiveOffset, Scale.shift, CpuState.readReg64]
  have hcan1 : s.mem.canWrite (s.readReg64 base + s.readReg64 idx + disp) 1 = true := hcw
  have htr : ((s.readReg8 src8).zeroExtend 64).truncate 8 = s.readReg8 src8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hwr : writeOpSize s.mem .B8 (s.readReg64 base + s.readReg64 idx + disp) ((s.readReg8 src8).zeroExtend 64) =
      some (s.mem.write8 (s.readReg64 base + s.readReg64 idx + disp) (s.readReg8 src8)) := by
    unfold writeOpSize; rw [htr]; simp [OpSize.bytes, hcan1]
  have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, index := some (idx, .s1), disp := disp }) (.reg8 src8)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + s.readReg64 idx + disp) (s.readReg8 src8))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + s.readReg64 idx + disp) (s.readReg8 src8)
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- Generic single-instruction continuation step with memory resource `M → M'`. -/
theorem k_step_mem {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {M M' R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    {rb rb' : X86Regs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off bs.length = true)
    (hBs : (atom.bytes.drop off).take bs.length = bs)
    (hLen : off + bs.length ≤ atom.bytes.length)
    (hstep : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs ∗ X86.regsOwn rb ∗ M)
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ M'))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb' ∗ M' ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ M ∗ R) post := by
  refine step_bind (codeAt_atom_noReloc_eq hreal hNo hLen hBs) hstep (by sep_perm) ?_
  rw [bv64_add_ofNat]
  exact X86.Reaches.mono_pre (by sep_perm) hk

/-- Generic single-instruction continuation step with no memory operand. -/
theorem k_step_reg {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    {rb rb' : X86Regs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs off bs.length = true)
    (hBs : (atom.bytes.drop off).take bs.length = bs)
    (hLen : off + bs.length ≤ atom.bytes.length)
    (hstep : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb'))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb' ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ R) post := by
  refine step_bind (codeAt_atom_noReloc_eq hreal hNo hLen hBs) hstep (by sep_perm) ?_
  rw [bv64_add_ofNat]
  exact X86.Reaches.mono_pre (by sep_perm) hk

/-- Frame6 prologue + `subq $loc, %rsp`: allocates `48 + loc` bytes (`loc = 24` or `40`),
    producing `Frame6Saved`, `ptsToUninit (rsp - (48 + loc)) loc`, and `rspAligned16`. -/
theorem prologue6_sub_step {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {loc : Nat} {locByte : BitVec 8} {rb : X86Regs} {cap : Nat} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hNo : sliceHasNoReloc atom.relocs 0 14 = true)
    (hBs : (atom.bytes.drop 0).take 14 =
      [0x55#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8,
       0x48#8, 0x83#8, 0xec#8, locByte])
    (hLen : 14 ≤ atom.bytes.length)
    (hDecSub : X86.decode [0x48#8, 0x83#8, 0xec#8, locByte] =
      some (.alu .sub .Q64 (.reg .rsp) (.imm (BitVec.ofNat 64 loc)), 4))
    (hloc16 : (48 + loc) % 16 = 8) (hcap : 48 + loc + 8 ≤ cap)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = (rb.writeReg64 .rsp (rb.readReg64 .rsp - BitVec.ofNat 64 (48 + loc))).regs →
      rb1.rflags.df = rb.rflags.df →
      X86.rspAligned16 (rb.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)) →
      8 ≤ (rb.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)).toNat →
      cap ≤ 2 ^ 64 →
      X86.Reaches cfg (pl.atomAddr atom.id + 14#64)
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗
          X86.stackBytes (rb.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)) (cap - (48 + loc)) ∗
          X86.ptsToUninit (rb.readReg64 .rsp - BitVec.ofNat 64 (48 + loc)) loc ∗
          Frame6Saved rb (rb.readReg64 .rsp) ∗ R) post) :
    X86.Reaches cfg (pl.atomAddr atom.id)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ R) post := by
  let rsp := rb.readReg64 .rsp
  have hBs10 : (atom.bytes.drop 0).take 10 =
      [0x55#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8] := by
    have h1 := congrArg (List.take 10) hBs; simpa [List.take_take] using h1
  have hBsSub : (atom.bytes.drop 10).take 4 = [0x48#8, 0x83#8, 0xec#8, locByte] := by
    have h1 := congrArg (List.drop 10) hBs
    rw [List.drop_take, List.drop_drop, Nat.zero_add] at h1; simpa using h1
  refine prologue6_pushes hext hreal (sliceHasNoReloc_sub hNo (by omega) (by omega)) hBs10 (by omega)
    (by omega) fun h264 hrspGe => ?_
  have hSubAdd : (rsp - 48#64) - BitVec.ofNat 64 loc = rsp - BitVec.ofNat 64 (48 + loc) := by
    apply BitVec.eq_of_toNat_eq; have := rsp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hstep := step_sub_reg64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + 10#64)
    (imm := BitVec.ofNat 64 loc) (bs := [0x48#8, 0x83#8, 0xec#8, locByte])
    (r := .rsp) (rb := rb.writeReg64 .rsp (rsp - 48#64)) (hext _) (by simp) (by simp) hDecSub
  dsimp only at hstep
  rw [show (rb.writeReg64 .rsp (rsp - 48#64)).readReg64 .rsp = rsp - 48#64 from rfl,
    sub64_compute_val, hSubAdd] at hstep
  have hSplit : X86.stackBytes (rsp - 48#64) (cap - 48) =
      X86.stackBytes (rsp - BitVec.ofNat 64 (48 + loc)) (cap - (48 + loc)) ∗
      X86.ptsToUninit (rsp - BitVec.ofNat 64 (48 + loc)) loc := by
    rw [split_stackBytes_k (rsp := rsp - 48#64) (cap := cap - 48) (k := loc) (by omega) (by omega),
      hSubAdd, show cap - 48 - loc = cap - (48 + loc) by omega]
  refine X86.Reaches.mono_pre (by
      change X86.codeAt _ _ ∗ X86.regsOwn _ ∗ X86.stackBytes (rsp - 48#64) (cap - 48) ∗ _ ⊢ _
      rw [hSplit]; sep_perm) ?_
  have hBsSub' : (atom.bytes.drop 10).take ([0x48#8, 0x83#8, 0xec#8, locByte] : List (BitVec 8)).length =
      [0x48#8, 0x83#8, 0xec#8, locByte] := hBsSub
  refine k_step_reg hreal (sliceHasNoReloc_sub hNo (by omega) (by simp)) hBsSub' (by simp; omega) hstep ?_
  rw [show 10 + ([0x48#8, 0x83#8, 0xec#8, locByte] : List (BitVec 8)).length = 14 from rfl]
  have hrspGe' : cap ≤ rsp.toNat := hrspGe
  have hAl : X86.rspAligned16 (rsp - BitVec.ofNat 64 (48 + loc)) :=
    X86.rspAlignedEntry_sub_frame hsp (frame := 48 + loc) hloc16 (by omega)
  have hGe8 : 8 ≤ (rsp - BitVec.ofNat 64 (48 + loc)).toNat := by
    have := rsp.isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; omega
  exact hk _ (by rfl)
    (by simp [computeSub_df, rflags_writeReg64]) hAl hGe8 h264

/-! ## Section 5: Continuation-Style Instruction & Capacity-Block Helpers -/

theorem k_cmp_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {r : Reg64} {imm vr : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length))
    (hr : rb.readReg64 r = vr)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 vr imm false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_cmp_reg64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (r := r) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hr] at hst
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_and_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = (rb.writeReg64 dst (vd &&& imm)).regs →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_and_reg64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, _, _, _, _⟩ := agreeExcept_af_all hag1
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 (by simpa [computeLogicFlags] using hdf1))

theorem k_or_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm vd : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .Q64 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd)
    (hk : ∀ rb1 : X86Regs,
      rb1.regs = (rb.writeReg64 dst (vd ||| imm)).regs →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hc := codeAt_atom_noReloc_eq hreal hno hoff hbs
  have hst := step_or_reg64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (dst := dst) (rb := rb) (vd := vd) (hext _) hpos hle15 hdec hd
  refine step_bind hc hst (by sep_perm) ?_
  rw [bv64_add_ofNat]
  refine reaches_step_agree_elim fun rb1 hag1 => ?_
  have ⟨hregs1, _, _, hdf1, _, _, _, _⟩ := agreeExcept_af_all hag1
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) (by sep_perm)))
    (hk rb1 hregs1 (by simpa [computeLogicFlags] using hdf1))

theorem k_add_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {r : Reg64} {imm vr : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length))
    (hr : rb.readReg64 r = vr)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb.writeReg64 r (vr + imm) with
          rflags := (computeAdd .Q64 vr imm false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_add_reg64_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (imm := imm) (bs := bs) (r := r) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hr, add64_compute_val] at hst
  exact k_step_reg hreal hno hbs hoff hst hk

theorem k_mov_ri32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg32 dst (imm.truncate 32)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q :=
  k_step_reg hreal hno hbs hoff
    (step_mov_reg32_imm (hext _) hpos hle15 hdec) hk

theorem k_mov_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst imm) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q :=
  k_step_reg hreal hno hbs hoff (step_mov_reg64_imm (hext _) hpos hle15 hdec) hk

theorem k_movabs_ri64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst imm) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q :=
  k_step_reg hreal hno hbs hoff (step_movabs_reg64 (hext _) hpos hle15 hdec) hk

theorem k_lea_r32_sib1 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR idxR : Reg64} {disp vb vi : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .D32 dst { base := some baseR, index := some (idxR, .s1), disp := disp }, bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg64 dst (BitVec.zeroExtend 64 ((vb + vi + disp).truncate 32))) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q :=
  k_step_reg hreal hno hbs hoff (step_lea_reg32_sib1 (hext _) hpos hle15 hdec hb hi) hk

theorem k_lea_r64_disp {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR : Reg64} {disp vb : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some baseR, disp := disp }, bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst (vb + disp)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_lea_baseDisp (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (hext _) hpos hle15 hdec
  rw [hb] at hst; exact k_step_reg hreal hno hbs hoff hst hk

theorem k_lea_r64_sib1 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR idxR : Reg64} {disp vb vi : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some baseR, index := some (idxR, .s1), disp := disp }, bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst (vb + vi + disp)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_lea_sib1 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseR) (idx := idxR) (rb := rb) (hext _) hpos hle15 hdec
  rw [hb, hi] at hst; exact k_step_reg hreal hno hbs hoff hst hk

theorem k_store_u64_uninit {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR src : Reg64} {disp vb vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some baseR, disp := disp }) (.reg src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (vb + disp) 8 ∗ F) Q := by
  have hst := step_mov_mem64_reg64_uninit (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  rw [hb, hs] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_store_u8_uninit_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {src : Reg8} {disp vb : BitVec 64} {vs : BitVec 8}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, disp := disp }) (.reg8 src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readReg8 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (vb + disp) 1 ∗ F) Q := by
  have hst := step_mov_mem8_uninit_r8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (vs := vs) (hext _) hpos hle15 hdec hs
  dsimp only at hst; rw [hb] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_movups_load {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : XmmReg} {baseR : Reg64} {disp vb : BitVec 64}
    {q : Dfrac} {v : BitVec 128} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.xmm dst) (.mem { base := some baseR, disp := disp }), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeXmm dst v) ∗
        X86.ptsToU128 (vb + disp) q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU128 (vb + disp) q v ∗ F) Q := by
  have hst := step_movups_load (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (q := q) (v := v) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb] at hst; exact k_step_mem hreal hno hbs hoff hst hk

theorem k_movups_store_uninit {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {src : XmmReg} {disp vb : BitVec 64}
    {v : BitVec 128} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem { base := some baseR, disp := disp }) (.xmm src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readXmm src = v)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU128 (vb + disp) .full v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToUninit (vb + disp) 16 ∗ F) Q := by
  have hst := step_movups_store_uninit (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [hb, hs] at hst; exact k_step_mem hreal hno hbs hoff hst hk

/-- Shared 5-instruction `alignAllocSize` block (`andq $-8, %rax; addq $8, %rax; cmpq $0x18, %rax;
    movl $0x1a, %dst; cmovneq %rax, %dst`) computing `alignAllocSize len` into `dst`. -/
theorem k_align_alloc {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {dst : Reg64} {bsMov bsCmov : List (BitVec 8)} {len : Nat}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hdstNe : dst ≠ .rax) (hlen : len ≤ 2 ^ 64 - 9)
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off (12 + bsMov.length + bsCmov.length) = true)
    (hoff : off + (12 + bsMov.length + bsCmov.length) ≤ atom.bytes.length)
    (hAnd : (atom.bytes.drop off).take 4 = [0x48#8, 0x83#8, 0xe0#8, 0xf8#8])
    (hAdd : (atom.bytes.drop (off + 4)).take 4 = [0x48#8, 0x83#8, 0xc0#8, 0x08#8])
    (hCmp : (atom.bytes.drop (off + 8)).take 4 = [0x48#8, 0x83#8, 0xf8#8, 0x18#8])
    (hMov : (atom.bytes.drop (off + 12)).take bsMov.length = bsMov)
    (hCmov : (atom.bytes.drop (off + 12 + bsMov.length)).take bsCmov.length = bsCmov)
    (hMovPos : 1 ≤ bsMov.length) (hMovLe : bsMov.length ≤ 15)
    (hDecMov : X86.decode bsMov = some (.mov .D32 (.reg dst) (.imm 26#64), bsMov.length))
    (hCmovPos : 1 ≤ bsCmov.length) (hCmovLe : bsCmov.length ≤ 15)
    (hDecCmov : X86.decode bsCmov = some (.cmovcc .ne .Q64 dst (.reg .rax), bsCmov.length))
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 len)
    (hk : ∀ rb1 : X86Regs,
      rb1.readReg64 dst = BitVec.ofNat 64 (alignAllocSize len) →
      (∀ r, r ≠ .rax → r ≠ dst → rb1.readReg64 r = rb.readReg64 r) →
      rb1.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 12 + bsMov.length + bsCmov.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb1 ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine k_and_ri64 (off := off) (bs := [0x48#8, 0x83#8, 0xe0#8, 0xf8#8]) (dst := .rax)
    (imm := 0xfffffffffffffff8#64) hext hreal
    (sliceHasNoReloc_sub hno (by omega) (by dsimp [List.length]; omega))
    (by dsimp [List.length]; omega) hAnd (by decide) (by decide) (by decide) hrax fun rb1 hregs1 hdf1 => ?_
  dsimp only [List.length]
  let m := BitVec.ofNat 64 len &&& 0xfffffffffffffff8#64
  refine k_add_ri64 (off := off + 4) (bs := [0x48#8, 0x83#8, 0xc0#8, 0x08#8]) (r := .rax) (imm := 8#64) (vr := m)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by dsimp [List.length]; omega))
    (by dsimp [List.length]; omega) hAdd (by decide) (by decide) (by decide)
    (by rw [X86Regs.readReg64, hregs1]; exact readReg64_writeReg64_eq _ _ _) ?_
  dsimp only [List.length]; rw [show off + 4 + 4 = off + 8 by omega]
  let a := m + 8#64
  refine k_cmp_ri64 (off := off + 8) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x18#8]) (r := .rax) (imm := 24#64) (vr := a)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by dsimp [List.length]; omega))
    (by dsimp [List.length]; omega) hCmp (by decide) (by decide) (by decide)
    (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
  dsimp only [List.length]; rw [show off + 8 + 4 = off + 12 by omega]
  refine k_mov_ri32 (off := off + 12) (bs := bsMov) (dst := dst) (imm := 26#64)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega))
    (by omega) hMov hMovPos hMovLe hDecMov ?_
  refine k_cmov_rr (off := off + 12 + bsMov.length) (bs := bsCmov) (cc := .ne) (dst := dst) (src := .rax)
    hext hreal (sliceHasNoReloc_sub hno (by omega) (by omega))
    (by omega) hCmov hCmovPos hCmovLe hDecCmov rfl rfl ?_
  have hAlloc : (if evalCond .ne (computeSub .Q64 a 24#64 false
      (computeAdd .Q64 m 8#64 false rb1.rflags.df).2.df).2
      then a else 26#64) = BitVec.ofNat 64 (alignAllocSize len) := by
    rw [evalCond_ne_sub64]
    have hlt : (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 - 9 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have h := alignAllocSize_x86 hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    dsimp only at h
    cases hEq : (a == 24#64) <;> simp [bne, a, m, hEq] at h ⊢ <;> exact h
  let rb2 : X86Regs := { rb1.writeReg64 .rax a with rflags := (computeAdd .Q64 m 8#64 false rb1.rflags.df).2 }
  let rb3 : X86Regs := { rb2 with rflags := (computeSub .Q64 a 24#64 false rb2.rflags.df).2 }
  let rb4 : X86Regs := rb3.writeReg32 dst (BitVec.truncate 32 26#64)
  have hSrc : rb4.readReg64 .rax = a := by
    change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 .rax = a
    rw [readReg64_writeReg64_ne _ hdstNe]; exact readReg64_writeReg64_eq rb1 .rax a
  have hDst : rb4.readReg64 dst = 26#64 := by
    change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 dst = 26#64
    rw [readReg64_writeReg64_eq]; rfl
  refine hk _ ?_ ?_ ?_
  · change (if evalCond .ne rb4.rflags then rb4.writeReg64 dst (rb4.readReg64 .rax) else rb4).readReg64 dst = _
    by_cases hc : evalCond .ne rb4.rflags = true
    · simp only [hc, ↓reduceIte, readReg64_writeReg64_eq, hSrc]
      have hc' : evalCond .ne (computeSub .Q64 a 24#64 false
          (computeAdd .Q64 m 8#64 false rb1.rflags.df).2.df).2 = true := hc
      simpa [hc'] using hAlloc
    · have hcf : evalCond .ne rb4.rflags = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hDst]
      have hc' : evalCond .ne (computeSub .Q64 a 24#64 false
          (computeAdd .Q64 m 8#64 false rb1.rflags.df).2.df).2 = false := hcf
      simpa [hc'] using hAlloc
  · intro r hrA hrD
    have hr3 : rb3.readReg64 r = rb.readReg64 r := by
      change (rb1.writeReg64 .rax a).readReg64 r = rb.readReg64 r
      rw [readReg64_writeReg64_ne _ hrA.symm, X86Regs.readReg64, hregs1]
      exact readReg64_writeReg64_ne _ hrA.symm _
    have hr4 : rb4.readReg64 r = rb.readReg64 r := by
      change (rb3.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64))).readReg64 r = rb.readReg64 r
      rw [readReg64_writeReg64_ne _ hrD.symm, hr3]
    change (if evalCond .ne rb4.rflags then rb4.writeReg64 dst (rb4.readReg64 .rax) else rb4).readReg64 r = _
    split
    · rw [readReg64_writeReg64_ne _ hrD.symm, hr4]
    · exact hr4
  · split <;> simp [X86Regs.writeReg64, X86Regs.writeReg32, computeSub_df, computeAdd_df, hdf1]

end

end VerifiedLibraries.LibcxxX86
