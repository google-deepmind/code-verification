/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `__copy_tls`
(`VerifiedLibraries.MuslRustX86.Proofs.TlsCopy`)

Proves `copy_tls_fnSpecAt` (`__copy_tls` when `tls_head = 0`, `tls_size = 0xe0`, `tls_align = 8`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open VerifiedLibraries.MuslRustX86.TlsHelpers
open scoped X86.SepNotation

/-! ## 1. Specifications for `__copy_tls` and `__init_tls` -/

/-- Contract for `__copy_tls(builtin_tls)` when `__libc` has `tls_head = 0`, `tls_size = 0xe0`,
    `tls_align = 8`, `tls_cnt = 0`. Returns `staticTp pl = pl.atomAddr builtin_tlsAtomId + 0x18#64`. -/
@[expose] def copyTlsFnSpec (pl : LinkPlacement) : FnSpec where
  cc := sysv6Cc
  stackNeed := 40
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 mem :: _ =>
          ⌜mem = pl.atomAddr builtin_tlsAtomId⌝ ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
          X86.ptsToU64 (pl.atomAddr builtin_tlsAtomId) .full 0#64 ∗
          X86.ptsToU64 (staticTp pl + 8#64) .full 0#64
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (staticTp pl)]⌝ }


/-! ## 2. Pure Bit-Vector & Slice Helpers -/

private theorem bv64_add_c8 (a : BitVec 64) :
    a + (0xe0#64 <<< 0) + 0xffffffffffffff38#64 = a + 0x18#64 := by
  rw [BitVec.add_assoc]; congr 1

private theorem bv64_align8_staticTp (a : BitVec 64) (h8 : a.toNat % 8 = 0) :
    (0#64 - 8#64) &&& (a + 0x18#64) = a + 0x18#64 := by
  have hmod : (a + 0x18#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlt3 : i < 3 ∨ 3 ≤ i := by omega
  rcases hlt3 with hlt | hge
  · have hmask : (0#64 - 8#64 : BitVec 64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hbit : (a + 0x18#64).getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hd : (a + 0x18#64).toNat = 8 * ((a + 0x18#64).toNat / 8) := by omega
      rw [hd]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
      · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
      · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    simp [hbit]
  · have hmask : (0#64 - 8#64 : BitVec 64).getLsbD i = true := by
      rw [show (0#64 - 8#64 : BitVec 64) = ~~~7#64 by decide]
      simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : (7#64 : BitVec 64).toNat < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) hge))
      rw [h7]; rfl
    rw [hmask]; simp


/-! ## 3. Proof of `copy_tls_fnSpecAt` -/

private theorem readReg64_setRFlags_tc (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem copy_tlsAtom_len : copy_tlsAtom.bytes.length = 127 := by decide +kernel

private theorem copy_tlsAtom_relocs : copy_tlsAtom.relocs = [
    { offset := 0x14, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 20 },
    { offset := 0x1b, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 28 },
    { offset := 0x22, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 12 },
    { offset := 0x58, kind := X86.Obj.RelocKind.plt32, target := .sym "memcpy" false, addend := (-4) },
    { offset := 0x64, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 36 }
  ] := rfl

private theorem copy_tls_epilogue
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb rb14 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {d0 d1 d2 d3 : BitVec 8}
    (hcap : 40 ≤ cap) (_hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hr14_r12 : rb14.readReg64 .r12 = staticTp pl)
    (hr14_r13 : rb14.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (hr14_rsp : rb14.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hr14_r14 : rb14.readReg64 .r14 = rb.readReg64 .r14)
    (hr14_r15 : rb14.readReg64 .r15 = rb.readReg64 .r15)
    (hr14_df : rb14.rflags.df = rb.rflags.df)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) +
      (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc61 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3])
    (hc68 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8])
    (hc6c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc6f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8])
    (hc74 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc78 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x78#64) [0x5b#8])
    (hc79 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x79#64) [0x5d#8])
    (hc7a : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7a#64) [0x41#8, 0x5c#8])
    (hc7c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7c#64) [0x41#8, 0x5d#8])
    (hc7e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7e#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr copy_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let rsp2 := rsp1 - 8#64
    let rsp3 := rsp2 - 8#64
    let rsp4 := rsp3 - 8#64
    let rsp5 := rsp4 - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x61#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb14 ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
        X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0x61: mov rax, [__libc + 0x28] (= 0)
  let rb15 := rb14.writeReg64 .rax 0#64
  have hs61 : X86.Reaches cfg (base + 0x61#64)
      (X86.codeAt (base + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] ∗ X86.regsOwn rb14 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x68#64⌝ ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x61#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3]) (dst := .rax) (rb := rb14) (q := .full) (v := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rax_rip d0 d1 d2 d3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt28] at h; simpa [rb15] using h
  refine step_bind_c hc61 hs61 (by sep_perm) ?_
  -- 0x68: mov [r13], rax
  have hs68 : X86.Reaches cfg (base + 0x68#64)
      (X86.codeAt (base + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8] ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 bTls .full 0#64)
      (fun pc' => ⌜pc' = base + 0x6c#64⌝ ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 bTls .full 0#64) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x68#64) (disp := 0#64)
      (bs := [0x49#8, 0x89#8, 0x45#8, 0x00#8]) (base := .r13) (src := .rax) (rb := rb15) (vOld := 0#64)
      (hext _) (by decide) (by decide) (by decide)
    have hr15 : rb15.readReg64 .r13 = bTls := hr14_r13
    have hr15a : rb15.readReg64 .rax = 0#64 := rfl
    rw [hr15, hr15a, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc68 hs68 (by sep_perm) ?_
  -- 0x6c: mov rax, r12 (= tp)
  let rb16 := rb15.writeReg64 .rax tp
  have hs6c : X86.Reaches cfg (base + 0x6c#64)
      (X86.codeAt (base + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 0x6f#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x6c#64) (bs := [0x4c#8, 0x89#8, 0xe0#8])
      (dst := .rax) (src := .r12) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
    have hr15 : rb15.readReg64 .r12 = tp := hr14_r12
    rw [hr15] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind_c hc6c hs6c (by sep_perm) ?_
  -- 0x6f: mov [r12 + 8], r13
  have hs6f : X86.Reaches cfg (base + 0x6f#64)
      (X86.codeAt (base + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8] ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x74#64⌝ ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 (tp + 8#64) .full bTls) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x6f#64) (disp := 8#64)
      (bs := [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8]) (base := .r12) (src := .r13) (rb := rb16) (vOld := 0#64)
      (hext _) (by decide) (by decide) (by decide)
    have hr16a : rb16.readReg64 .r12 = tp := hr14_r12
    have hr16b : rb16.readReg64 .r13 = bTls := hr14_r13
    rw [hr16a, hr16b] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc6f hs6f (by sep_perm) ?_
  -- 0x74: add rsp, 8
  have hrsp54 : rsp5 + 8#64 = rsp4 := BitVec.sub_add_cancel _ _
  have hrsp43 : rsp4 + 8#64 = rsp3 := BitVec.sub_add_cancel _ _
  have hrsp32 : rsp3 + 8#64 = rsp2 := BitVec.sub_add_cancel _ _
  have hrsp21 : rsp2 + 8#64 = rsp1 := BitVec.sub_add_cancel _ _
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb17 := (rb16.writeReg64 .rsp rsp4).setRFlags (computeAdd .Q64 rsp5 8#64 false rb16.rflags.df).2
  have hs74 : X86.Reaches cfg (base + 0x74#64)
      (X86.codeAt (base + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb16)
      (fun pc' => ⌜pc' = base + 0x78#64⌝ ∗ X86.regsOwn rb17) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x74#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb16)
      (hext _) (by decide) (by decide) (by decide)
    have hr16s : rb16.readReg64 .rsp = rsp5 := hr14_rsp
    rw [hr16s, hrsp54] at h; simpa [rb17, bv64_add_ofNat] using h
  refine step_bind_c hc74 hs74 (by sep_perm) ?_
  refine join_uninit_slot (rsp := rsp4) (cap := cap - 8 - 8 - 8 - 8) (by omega) (by omega) (by sep_perm) ?_
  -- 0x78: pop rbx
  let rb18 := (rb17.writeReg64 .rsp rsp3).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs78 : X86.Reaches cfg (base + 0x78#64)
      (X86.codeAt (base + 0x78#64) [0x5b#8] ∗ X86.regsOwn rb17 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x79#64⌝ ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x78#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb17) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    have hr17s : rb17.readReg64 .rsp = rsp4 := rfl
    dsimp only at h; rw [hr17s, hrsp43] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind hc78 hs78 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := rb.readReg64 .rbx) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by sep_perm) ?_
  -- 0x79: pop rbp
  let rb19 := (rb18.writeReg64 .rsp rsp2).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs79 : X86.Reaches cfg (base + 0x79#64)
      (X86.codeAt (base + 0x79#64) [0x5d#8] ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x7a#64⌝ ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x79#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb18) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    have hr18s : rb18.readReg64 .rsp = rsp3 := rfl
    dsimp only at h; rw [hr18s, hrsp32] at h; simpa [rb19, bv64_add_ofNat] using h
  refine step_bind hc79 hs79 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := rb.readReg64 .rbp) (cap := cap - 8 - 8)
    (by omega) (by omega) (by sep_perm) ?_
  -- 0x7a: pop r12
  let rb20 := (rb19.writeReg64 .rsp rsp1).writeReg64 .r12 (rb.readReg64 .r12)
  have hs7a : X86.Reaches cfg (base + 0x7a#64)
      (X86.codeAt (base + 0x7a#64) [0x41#8, 0x5c#8] ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12))
      (fun pc' => ⌜pc' = base + 0x7c#64⌝ ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x7a#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12)
      (rb := rb19) (q := .full) (v := rb.readReg64 .r12) (hext _) (by decide) (by decide) (by decide)
    have hr19s : rb19.readReg64 .rsp = rsp2 := rfl
    dsimp only at h; rw [hr19s, hrsp21] at h; simpa [rb20, bv64_add_ofNat] using h
  refine step_bind hc7a hs7a (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .r12) (cap := cap - 8)
    (by omega) (by omega) (by sep_perm) ?_
  -- 0x7c: pop r13
  let rb21 := (rb20.writeReg64 .rsp rsp).writeReg64 .r13 (rb.readReg64 .r13)
  have hs7c : X86.Reaches cfg (base + 0x7c#64)
      (X86.codeAt (base + 0x7c#64) [0x41#8, 0x5d#8] ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13))
      (fun pc' => ⌜pc' = base + 0x7e#64⌝ ∗ X86.regsOwn rb21 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x7c#64) (bs := [0x41#8, 0x5d#8]) (dst := .r13)
      (rb := rb20) (q := .full) (v := rb.readReg64 .r13) (hext _) (by decide) (by decide) (by decide)
    have hr20s : rb20.readReg64 .rsp = rsp1 := rfl
    dsimp only at h; rw [hr20s, hrsp10] at h; simpa [rb21, bv64_add_ofNat] using h
  refine step_bind hc7c hs7c (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .r13) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 0x7e: ret
  let rb22 := rb21.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 0x7e#64)
      (X86.codeAt (base + 0x7e#64) [0xc3#8] ∗ X86.regsOwn rb21 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb22 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x7e#64) (retAddr := retAddr) (rb := rb21)
      (q := .full) (hext _)
    have hr21s : rb21.readReg64 .rsp = rsp := rfl
    dsimp only [X86.retSlot] at h ⊢; rw [hr21s] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc7e hret))
  have hpres22 : SysvPreserved sysv6Cc rb rb22 := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ rfl rfl rfl rfl hr14_r14 hr14_r15
    change (computeAdd .Q64 rsp5 8#64 false rb16.rflags.df).2.df = rb.rflags.df
    simp only [computeAdd]; exact hr14_df
  have hret22 : readCallConvRets sysv6Cc rb22 = [.int .w64 tp] := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]; rfl
  refine X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.emp ∗ X86.regsOwn rb22 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.emp) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb22)
  exact X86.sepConj_mono (X86.pure_intro hpres22)
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.pure_intro hret22))))

private theorem decode_lea_sib_c8 :
    X86.decode [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8] =
      some (.lea .Q64 .rax { base := some .rdi, index := some (.rax, .s1), disp := 0xffffffffffffff38#64 },
        [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8].length) := rfl

private theorem decode_neg_r12 :
    X86.decode [0x49#8, 0xf7#8, 0xdc#8] = some (.unary .neg .Q64 (.reg .r12), [0x49#8, 0xf7#8, 0xdc#8].length) := rfl

private theorem copy_tls_mid_part2
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    {rb rb12 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {d0 d1 d2 d3 : BitVec 8}
    (hcap : 40 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (h12r12 : rb12.readReg64 .r12 = 0#64 - 8#64)
    (h12ax : rb12.readReg64 .rax = pl.atomAddr builtin_tlsAtomId + 0x18#64)
    (h12rbx : rb12.readReg64 .rbx = 0#64)
    (h12r13 : rb12.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (h12rsp : rb12.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (h12r14 : rb12.readReg64 .r14 = rb.readReg64 .r14)
    (h12r15 : rb12.readReg64 .r15 = rb.readReg64 .r15)
    (h12df : rb12.rflags.df = rb.rflags.df)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc31 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x31#64) [0x49#8, 0x21#8, 0xc4#8])
    (hc34 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x34#64) [0x48#8, 0x85#8, 0xdb#8])
    (hc37 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x37#64) [0x74#8, 0x28#8])
    (hc61 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3])
    (hc68 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8])
    (hc6c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc6f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8])
    (hc74 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc78 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x78#64) [0x5b#8])
    (hc79 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x79#64) [0x5d#8])
    (hc7a : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7a#64) [0x41#8, 0x5c#8])
    (hc7c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7c#64) [0x41#8, 0x5d#8])
    (hc7e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7e#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr copy_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let rsp2 := rsp1 - 8#64
    let rsp3 := rsp2 - 8#64
    let rsp4 := rsp3 - 8#64
    let rsp5 := rsp4 - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x31#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0x31: and r12, rax  -> r12 = staticTp pl
  refine step_bind_exists_pure_c hc31 (step_and_reg64_reg64 (cfg := cfg) (pc := base + 0x31#64)
    (bs := [0x49#8, 0x21#8, 0xc4#8]) (dst := .r12) (src := .rax) (rb := rb12)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb13 hag13 => ?_
  have hr13_regs : ∀ r, rb13.readReg64 r = (rb12.writeReg64 .r12 tp).readReg64 r := by
    intro r
    have h := agreeExcept_af_regs hag13 r
    have hAnd : rb12.readReg64 .r12 &&& rb12.readReg64 .rax = tp := by
      rw [h12r12, h12ax]; exact bv64_align8_staticTp bTls hpl.builtin_tls_align8
    simp only [X86Regs.readReg64, X86Regs.setRFlags] at h ⊢
    change rb13.readReg64 r = (rb12.writeReg64 .r12 (rb12.readReg64 .r12 &&& rb12.readReg64 .rax)).readReg64 r at h
    rw [hAnd] at h; exact h
  have hr13_r12 : rb13.readReg64 .r12 = tp := by
    rw [hr13_regs .r12]; simp only [readReg64_writeReg64_self]
  have hr13_rbx : rb13.readReg64 .rbx = 0#64 := by
    rw [hr13_regs .rbx]; simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12rbx]
  have hr13_r13 : rb13.readReg64 .r13 = bTls := by
    rw [hr13_regs .r13]; simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12r13, bTls]
  have hr13_rsp : rb13.readReg64 .rsp = rsp5 := by
    rw [hr13_regs .rsp]; simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12rsp, rsp5, rsp4, rsp3, rsp2, rsp1, rsp]
  have hr13_df : rb13.rflags.df = rb.rflags.df := by
    have h := agreeExcept_af_df hag13
    simp only [rflags_df_setRFlags, computeLogicFlags] at h
    rw [h]; exact h12df
  -- 0x34: test rbx, rbx
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure_c hc34 (step_test_reg64_self (cfg := cfg) (pc := base + 0x34#64)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rb13)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) fun rb14 hag14 => ?_
  have hr14_regs : ∀ r, rb14.readReg64 r = rb13.readReg64 r := fun r => agreeExcept_af_regs hag14 r
  have hr14_df : rb14.rflags.df = rb.rflags.df := by
    have h := agreeExcept_af_df hag14
    simp only [rflags_df_setRFlags, computeLogicFlags] at h; exact h.trans hr13_df
  have h14_je : evalCond .e rb14.rflags = true := by
    have hzf := agreeExcept_af_zf hag14
    dsimp only [evalCond]; rw [hzf]
    simp only [X86Regs.setRFlags, computeLogicFlags, hr13_rbx]; decide
  -- 0x37: je 0x61 (taken)
  have hs37 : X86.Reaches cfg (base + 0x37#64)
      (X86.codeAt (base + 0x37#64) [0x74#8, 0x28#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0x61#64⌝ ∗ X86.regsOwn rb14) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x37#64) (disp := 0x28#64)
      (bs := [0x74#8, 0x28#8]) (cc := .e) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
    have hpc : base + 0x37#64 + 2#64 + 0x28#64 = base + 0x61#64 := by
      rw [bv64_add_ofNat, bv64_add_ofNat]
    simpa [h14_je, hpc] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc37 hs37 (by sep_perm) ?_
  have hr14_r14 : rb14.readReg64 .r14 = rb.readReg64 .r14 := by
    rw [hr14_regs .r14, hr13_regs .r14]
    simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12r14]
  have hr14_r15 : rb14.readReg64 .r15 = rb.readReg64 .r15 := by
    rw [hr14_regs .r15, hr13_regs .r15]
    simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h12r15]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb14 ∗
            X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
            X86.ptsToUninit rsp5 8 ∗
            X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
            X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
            X86.ptsToU64 bTls .full 0#64 ∗
            X86.ptsToU64 (tp + 8#64) .full 0#64) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact copy_tls_epilogue (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    hcap hcapRsp h264
    ((hr14_regs .r12).trans hr13_r12) ((hr14_regs .r13).trans hr13_r13)
    ((hr14_regs .rsp).trans hr13_rsp) hr14_r14 hr14_r15 hr14_df
    hTgt28 hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e

private theorem copy_tls_step_26
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {base bTls : BitVec 64} {rb10 : X86Regs}
    (hr10_rdi : rb10.readReg64 .rdi = bTls) (hr10_rax : rb10.readReg64 .rax = 0xe0#64) :
    let cfg := pureMemCfg onExit oom onFault
    let rb11 := rb10.writeReg64 .rax (bTls + 0x18#64)
    X86.Reaches cfg (base + 0x26#64)
      (X86.codeAt (base + 0x26#64) [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8] ∗
        X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 0x2e#64⌝ ∗ X86.regsOwn rb11) := by
  intro cfg rb11
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have h := step_lea_sib (cfg := cfg) (pc := base + 0x26#64) (disp := 0xffffffffffffff38#64)
    (bs := [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .rax) (base := .rdi) (idx := .rax) (sc := .s1) (rb := rb10)
    (hext _) (by decide) (by decide) decode_lea_sib_c8
  rw [hr10_rdi, hr10_rax] at h
  dsimp only [List.length_cons, List.length_nil, Scale.shift] at h
  rw [bv64_add_ofNat, bv64_add_c8] at h; exact h

private theorem copy_tls_step_2e
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {base : BitVec 64} {rb rb11 : X86Regs}
    (hr11 : rb11.readReg64 .r12 = 8#64) (h11df : rb11.rflags.df = rb.rflags.df) :
    let cfg := pureMemCfg onExit oom onFault
    let rb12 := (rb11.writeReg64 .r12 (0#64 - 8#64)).setRFlags (computeSub .Q64 0#64 8#64 false rb.rflags.df).2
    X86.Reaches cfg (base + 0x2e#64)
      (X86.codeAt (base + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb12) := by
  intro cfg rb12
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have h := step_neg_reg64 (cfg := cfg) (pc := base + 0x2e#64) (bs := [0x49#8, 0xf7#8, 0xdc#8])
    (r := .r12) (rb := rb11) (hext _) (by decide) (by decide) decode_neg_r12
  dsimp only [List.length_cons, List.length_nil] at h
  rw [hr11, h11df, bv64_add_ofNat] at h; exact h

private theorem copy_tls_mid_2e
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    {rb rb11 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {d0 d1 d2 d3 : BitVec 8}
    (hcap : 40 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hr11_rax : rb11.readReg64 .rax = pl.atomAddr builtin_tlsAtomId + 0x18#64)
    (hr11_r12 : rb11.readReg64 .r12 = 8#64)
    (hr11_rbx : rb11.readReg64 .rbx = 0#64)
    (hr11_r13 : rb11.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (hr11_rsp : rb11.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hr11_r14 : rb11.readReg64 .r14 = rb.readReg64 .r14)
    (hr11_r15 : rb11.readReg64 .r15 = rb.readReg64 .r15)
    (hr11_df : rb11.rflags.df = rb.rflags.df)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc2e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8])
    (hc31 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x31#64) [0x49#8, 0x21#8, 0xc4#8])
    (hc34 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x34#64) [0x48#8, 0x85#8, 0xdb#8])
    (hc37 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x37#64) [0x74#8, 0x28#8])
    (hc61 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3])
    (hc68 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8])
    (hc6c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc6f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8])
    (hc74 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc78 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x78#64) [0x5b#8])
    (hc79 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x79#64) [0x5d#8])
    (hc7a : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7a#64) [0x41#8, 0x5c#8])
    (hc7c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7c#64) [0x41#8, 0x5d#8])
    (hc7e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7e#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr copy_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let rsp2 := rsp1 - 8#64
    let rsp3 := rsp2 - 8#64
    let rsp4 := rsp3 - 8#64
    let rsp5 := rsp4 - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x2e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 bTls tp
  have hs2e := copy_tls_step_2e (onExit := onExit) (oom := oom) (onFault := onFault) (base := base) hr11_r12 hr11_df
  refine step_bind_c hc2e hs2e (X86.Entails.refl _) ?_
  exact copy_tls_mid_part2 hpl hcap hcapRsp h264
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_self])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_rax])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_rbx])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_r13])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_rsp])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_r14])
    (by simp only [readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr11_r15])
    (by simp only [rflags_df_setRFlags, computeSub_df])
    hTgt28 hc31 hc34 hc37 hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e

private theorem copy_tls_mid
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    {rb rb10 : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {d0 d1 d2 d3 : BitVec 8}
    (hcap : 40 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hr10_rdi : rb10.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId)
    (hr10_rax : rb10.readReg64 .rax = 0xe0#64)
    (hr10_r12 : rb10.readReg64 .r12 = 8#64)
    (hr10_rbx : rb10.readReg64 .rbx = 0#64)
    (hr10_r13 : rb10.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (hr10_rsp : rb10.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hr10_r14 : rb10.readReg64 .r14 = rb.readReg64 .r14)
    (hr10_r15 : rb10.readReg64 .r15 = rb.readReg64 .r15)
    (hr10_df : rb10.rflags.df = rb.rflags.df)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc26 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x26#64) [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8])
    (hc2e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8])
    (hc31 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x31#64) [0x49#8, 0x21#8, 0xc4#8])
    (hc34 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x34#64) [0x48#8, 0x85#8, 0xdb#8])
    (hc37 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x37#64) [0x74#8, 0x28#8])
    (hc61 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3])
    (hc68 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8])
    (hc6c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc6f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8])
    (hc74 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc78 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x78#64) [0x5b#8])
    (hc79 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x79#64) [0x5d#8])
    (hc7a : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7a#64) [0x41#8, 0x5c#8])
    (hc7c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7c#64) [0x41#8, 0x5d#8])
    (hc7e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7e#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr copy_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let rsp1 := rsp - 8#64
    let rsp2 := rsp1 - 8#64
    let rsp3 := rsp2 - 8#64
    let rsp4 := rsp3 - 8#64
    let rsp5 := rsp4 - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg (base + 0x26#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 bTls tp
  -- 0x26: lea rax, [rdi + rax - 0xc8]
  have hs26 := copy_tls_step_26 (onExit := onExit) (oom := oom) (onFault := onFault) (base := base) hr10_rdi hr10_rax
  refine step_bind_c hc26 hs26 (X86.Entails.refl _) ?_
  exact copy_tls_mid_2e hpl hcap hcapRsp h264
    (by simp only [readReg64_writeReg64_self])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_r12])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_rbx])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_r13])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_rsp])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_r14])
    (by simp only [readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr10_r15])
    (by simp only [rflags_df_writeReg64, hr10_df])
    hTgt28 hc2e hc31 hc34 hc37 hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e

private theorem copy_tls_body
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl)
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 8}
    (hrdi : rb.readReg64 .rdi = pl.atomAddr builtin_tlsAtomId)
    (hcap : 40 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hTgt18 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x18) + (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = pl.symAddr "__libc" + 0x18#64)
    (hTgt20 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x1f) + (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.symAddr "__libc" + 0x20#64)
    (hTgt10 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x26) + (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 = pl.symAddr "__libc" + 0x10#64)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc0 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId) [0x41#8, 0x55#8])
    (hc2 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 2#64) [0x49#8, 0x89#8, 0xfd#8])
    (hc5 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 5#64) [0x41#8, 0x54#8])
    (hc7 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 7#64) [0x55#8])
    (hc8 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 8#64) [0x48#8, 0x8d#8, 0x6f#8, 0x08#8])
    (hcc : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0xc#64) [0x53#8])
    (hcd : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8])
    (hc11 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x11#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3])
    (hc18 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x18#64) [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3])
    (hc1f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x1f#64) [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3])
    (hc26 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x26#64) [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8])
    (hc2e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8])
    (hc31 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x31#64) [0x49#8, 0x21#8, 0xc4#8])
    (hc34 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x34#64) [0x48#8, 0x85#8, 0xdb#8])
    (hc37 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x37#64) [0x74#8, 0x28#8])
    (hc61 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3])
    (hc68 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8])
    (hc6c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc6f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8])
    (hc74 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc78 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x78#64) [0x5b#8])
    (hc79 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x79#64) [0x5d#8])
    (hc7a : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7a#64) [0x41#8, 0x5c#8])
    (hc7c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7c#64) [0x41#8, 0x5d#8])
    (hc7e : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢ X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x7e#64) [0xc3#8]) :
    let cfg := pureMemCfg onExit oom onFault
    let base := pl.atomAddr copy_tlsAtomId
    let rsp := rb.readReg64 .rsp
    let bTls := pl.atomAddr builtin_tlsAtomId
    let tp := staticTp pl
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝) := by
  intro cfg base rsp bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- Split 40 bytes of stack into 5 slots of 8 bytes
  let rsp1 := rsp - 8#64
  let rsp2 := rsp1 - 8#64
  let rsp3 := rsp2 - 8#64
  let rsp4 := rsp3 - 8#64
  let rsp5 := rsp4 - 8#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp2 (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp3 (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  -- 0x0: push r13
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 0x2: mov r13, rdi
  let rb2 := rb1.writeReg64 .r13 bTls
  have hs2 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x49#8, 0x89#8, 0xfd#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 2#64) (bs := [0x49#8, 0x89#8, 0xfd#8])
      (dst := .r13) (src := .rdi) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    have hr1 : rb1.readReg64 .rdi = bTls := by
      simp only [rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi, bTls]
    rw [hr1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind_c hc2 hs2 (by sep_perm) ?_
  -- 0x5: push r12
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs5 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x41#8, 0x54#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x41#8, 0x54#8])
      (src := .r12) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := by
      simp only [rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, rsp2]
    have hr12 : rb2.readReg64 .r12 = rb.readReg64 .r12 := by
      simp only [rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hsp, hr12] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind_c hc5 hs5 (by sep_perm) ?_
  -- 0x7: push rbp
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs7 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0x55#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 7#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp3 := by
      simp only [rb3, readReg64_writeReg64_self, rsp3]
    have hrbp : rb3.readReg64 .rbp = rb.readReg64 .rbp := by
      simp only [rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hsp, hrbp] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind_c hc7 hs7 (by sep_perm) ?_
  -- 0x8: lea rbp, [rdi + 8]
  let rb5 := rb4.writeReg64 .rbp (bTls + 8#64)
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x48#8, 0x8d#8, 0x6f#8, 0x08#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0xc#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 8#64) (disp := 8#64)
      (bs := [0x48#8, 0x8d#8, 0x6f#8, 0x08#8]) (dst := .rbp) (base := .rdi) (rb := rb4)
      (hext _) (by decide) (by decide) (by decide)
    have hr4 : rb4.readReg64 .rdi = bTls := by
      simp only [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi, bTls]
    rw [hr4] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind_c hc8 hs8 (by sep_perm) ?_
  -- 0xc: push rbx
  let rb6 := rb5.writeReg64 .rsp rsp4
  have hsc : X86.Reaches cfg (base + 0xc#64)
      (X86.codeAt (base + 0xc#64) [0x53#8] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = base + 0xd#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 0xc#64) (bs := [0x53#8])
      (src := .rbx) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    have hsp : rb5.readReg64 .rsp - 8#64 = rsp4 := by
      simp only [rb5, rb4, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, rsp4]
    have hrbx : rb5.readReg64 .rbx = rb.readReg64 .rbx := by
      simp only [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hsp, hrbx] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind_c hcc hsc (by sep_perm) ?_
  -- 0xd: sub rsp, 8
  have h6df : rb6.rflags.df = rb.rflags.df := by
    simp only [rb6, rb5, rb4, rb3, rb2, rb1, rflags_df_writeReg64]
  let rb7 := (rb6.writeReg64 .rsp rsp5).setRFlags (computeSub .Q64 rsp4 8#64 false rb.rflags.df).2
  have hsd : X86.Reaches cfg (base + 0xd#64)
      (X86.codeAt (base + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 0xd#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb6)
      (hext _) (by decide) (by decide) (by decide)
    have hsp : rb6.readReg64 .rsp = rsp4 := by simp only [rb6, readReg64_writeReg64_self]
    dsimp only at h; rw [hsp, h6df] at h; simpa [rb7, rsp5, bv64_add_ofNat] using h
  refine step_bind_c hcd hsd (by sep_perm) ?_
  -- 0x11: mov rax, [__libc + 0x18] (= 0xe0)
  let rb8 := rb7.writeReg64 .rax 0xe0#64
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] ∗ X86.regsOwn rb7 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64)
      (fun pc' => ⌜pc' = base + 0x18#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x11#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb7) (q := .full) (v := 0xe0#64)
      (hext _) (by simp) (by simp) (decode_mov_rax_rip a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt18] at h; simpa [rb8] using h
  refine step_bind_c hc11 hs11 (by sep_perm) ?_
  -- 0x18: mov r12, [__libc + 0x20] (= 8)
  let rb9 := rb8.writeReg64 .r12 8#64
  have hs18 : X86.Reaches cfg (base + 0x18#64)
      (X86.codeAt (base + 0x18#64) [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64)
      (fun pc' => ⌜pc' = base + 0x1f#64⌝ ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x18#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3]) (dst := .r12) (rb := rb8) (q := .full) (v := 8#64)
      (hext _) (by simp) (by simp) (decode_mov_r12_rip b0 b1 b2 b3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt20] at h; simpa [rb9] using h
  refine step_bind_c hc18 hs18 (by sep_perm) ?_
  -- 0x1f: mov rbx, [__libc + 0x10] (= 0)
  let rb10 := rb9.writeReg64 .rbx 0#64
  have hs1f : X86.Reaches cfg (base + 0x1f#64)
      (X86.codeAt (base + 0x1f#64) [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3] ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x26#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x1f#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3]) (dst := .rbx) (rb := rb9) (q := .full) (v := 0#64)
      (hext _) (by simp) (by simp) (decode_mov_rbx_rip c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt10] at h; simpa [rb10] using h
  refine step_bind_c hc1f hs1f (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp5 8 ∗
            X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
            X86.ptsToU64 bTls .full 0#64 ∗ X86.ptsToU64 (tp + 8#64) .full 0#64) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact copy_tls_mid hpl hcap hcapRsp h264
    (by simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1,
      readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi])
    (by simp only [rb10, rb9, rb8, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb10, rb9, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb10, readReg64_writeReg64_self])
    (by simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2,
      readReg64_setRFlags_tc, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, bTls])
    (by simp only [rb10, rb9, rb8, rb7,
      readReg64_setRFlags_tc, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      rsp5, rsp4, rsp3, rsp2, rsp1, rsp])
    (by simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1,
      readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1,
      readReg64_setRFlags_tc, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    (by simp only [rb10, rb9, rb8, rb7, rflags_df_writeReg64, rflags_df_setRFlags, computeSub])
    hTgt28 hc26 hc2e hc31 hc34 hc37 hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e

set_option maxHeartbeats 1600000 in
theorem copy_tls_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault)
      (pl.atomAddr copy_tlsAtomId)
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsFnSpec pl) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr copy_tlsAtomId
  let rsp := rb.readReg64 .rsp
  let bTls := pl.atomAddr builtin_tlsAtomId
  let tp := staticTp pl
  dsimp only [copyTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [show readCallConvArgs sysv6Cc rb =
    [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
     .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
     .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] from readCallConvArgs_sysv6 rb]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = bTls⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded copy_tlsAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 127 := hb.1.trans copy_tlsAtom_len
  have hnotTls : ∀ r : RelocSite, notTlsPaired copy_tlsAtom.relocs r := fun _ r1 hr1 => by
    rw [copy_tlsAtom_relocs] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl <;>
      exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  have hTgt18 : (base + BitVec.ofNat 64 0x18) + (X86.Obj.word32OfBytesLE slice 0x14).signExtend 64 =
      pl.symAddr "__libc" + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x14, kind := .pc32, target := .sym "__libc" false, addend := 0x14 })
      (by rw [copy_tlsAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x18
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgt20 : (base + BitVec.ofNat 64 0x1f) + (X86.Obj.word32OfBytesLE slice 0x1b).signExtend 64 =
      pl.symAddr "__libc" + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1b, kind := .pc32, target := .sym "__libc" false, addend := 0x1c })
      (by rw [copy_tlsAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x1f
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgt10 : (base + BitVec.ofNat 64 0x26) + (X86.Obj.word32OfBytesLE slice 0x22).signExtend 64 =
      pl.symAddr "__libc" + 0x10#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x22, kind := .pc32, target := .sym "__libc" false, addend := 0xc })
      (by rw [copy_tlsAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x26
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgt28 : (base + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE slice 0x64).signExtend 64 =
      pl.symAddr "__libc" + 0x28#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x64, kind := .pc32, target := .sym "__libc" false, addend := 0x24 })
      (by rw [copy_tlsAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x68
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x14) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 0x1b) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x22) (by omega)
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 0x64) (by omega)
  -- Instruction slices (use `rfl` / `omega` to avoid `decide` recursion on 127-byte lists)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0x0) (len := 2) (sub := [0x41#8, 0x55#8]) rfl (by rw [← hb.1]; omega) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x49#8, 0x89#8, 0xfd#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x2) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x41#8, 0x54#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x5) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x55#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x7) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x8d#8, 0x6f#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x8) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hcc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0xc) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  have hcd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0xd) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x11#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 0x11) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x11 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x11) (len := 3) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x11).take 3 = [0x48#8, 0x8b#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hABs] at h; exact h
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x18#64) [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 0x18) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x18 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x18) (len := 3) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x18).take 3 = [0x4c#8, 0x8b#8, 0x25#8] from rfl] at hp
    rw [hsp, hp, hBBs] at h; exact h
  have hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x1f) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x1f 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x1f) (len := 3) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x1f).take 3 = [0x48#8, 0x8b#8, 0x1d#8] from rfl] at hp
    rw [hsp, hp, hCBs] at h; exact h
  have hc26 : X86.codeAt base slice ⊢
      X86.codeAt (base + 0x26#64) [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x26) (len := 8) rfl (by rw [← hb.1]; omega) rfl
  have hc2e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x2e) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0x49#8, 0x21#8, 0xc4#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x31) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x34#64) [0x48#8, 0x85#8, 0xdb#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x34) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x37#64) [0x74#8, 0x28#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x37) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 0x61) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x61 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x61) (len := 3) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x61).take 3 = [0x48#8, 0x8b#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hDBs] at h; exact h
  have hc68 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x68) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc6c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x6c) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc6f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x6f) (len := 5) rfl (by rw [← hb.1]; omega) rfl
  have hc74 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x74) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc78 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x78#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x78) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  have hc79 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x79#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x79) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  have hc7a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7a#64) [0x41#8, 0x5c#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x7a) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc7c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7c#64) [0x41#8, 0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x7c) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc7e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7e#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x7e) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full 0xe0#64 ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 0#64 ∗
            X86.ptsToU64 bTls .full 0#64 ∗
            X86.ptsToU64 (tp + 8#64) .full 0#64)) ?_
  exact copy_tls_body hpl hrdi hcap hcapRsp h264
    (by rw [hAW]; exact hTgt18) (by rw [hBW]; exact hTgt20)
    (by rw [hCW]; exact hTgt10) (by rw [hDW]; exact hTgt28)
    hc0 hc2 hc5 hc7 hc8 hcc hcd hc11 hc18 hc1f hc26 hc2e hc31 hc34 hc37
    hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e


end VerifiedLibraries.MuslRustX86

end
