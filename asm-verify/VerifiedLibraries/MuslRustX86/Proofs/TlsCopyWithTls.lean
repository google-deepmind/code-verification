/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
import VerifiedLibraries.MuslRustX86.Proofs.MemOps
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `__copy_tls` with Static `PT_TLS`
(`VerifiedLibraries.MuslRustX86.Proofs.TlsCopyWithTls`)

Proves `copy_tls_with_tls_fnSpecAt` (`__copy_tls` when `tls_head = &main_tls`, `main_tls.next = 0`,
`tls_align = 8`, `tls_size = 0xe0 + memsz`, `memsz % 8 = 0`, `tdataBytes.length ≤ memsz ≤ 0x70`),
copying `.tdata` into `[builtin_tls + 0x18, builtin_tls + 0x18 + filesz)` via `memcpyAtom` and
returning `staticTpWithTls pl memsz = builtin_tls + 0x18 + memsz`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open VerifiedLibraries.MuslRustX86.TlsHelpers
open scoped X86.SepNotation

/-! ## 1. `PT_TLS` Placement Extension, Thread Pointer, & Contract -/

/-- Extended TLS placement obligations for static Rust binaries carrying a `PT_TLS` segment
    (requiring `memcpy` in `__copy_tls` and full 336-byte `builtin_tls` user-VA headroom). -/
structure MuslRustX86PtTlsPlacement (pl : LinkPlacement) extends MuslRustX86TlsPlacement pl where
  memcpy_addr : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId := by decide
  memcpy_def : pl.isUndefWeakTarget (.sym "memcpy" false) = false := by decide
  main_tls_ne_zero : pl.atomAddr main_tlsAtomId ≠ 0#64 := by decide
  builtin_tls_va_full :
    (pl.atomAddr builtin_tlsAtomId).toNat + 0x150 < X86.X86_USER_VA_LIMIT.toNat := by decide

/-- Canonical static thread pointer installed by `__init_tls` inside `builtin_tls` for a single
    static `PT_TLS` segment with `align = 8` and 8-byte-aligned `memsz ≤ 0x70`. -/
@[expose] def staticTpWithTls (pl : LinkPlacement) (memsz : Nat) : BitVec 64 :=
  pl.atomAddr builtin_tlsAtomId + BitVec.ofNat 64 (0x18 + memsz)

/-- Contract for `__copy_tls(builtin_tls)` with a single static `PT_TLS` module (`main_tls`)
    whose `.tdata` image (`tdataBytes`) and 8-byte-aligned `memsz ≤ 0x70` fit in `builtin_tls`. -/
@[expose] def copyTlsWithTlsFnSpec (pl : LinkPlacement) (tdataVaddr : BitVec 64)
    (tdataBytes : List (BitVec 8)) (memsz : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 48
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 mem :: _ =>
          ⌜mem = pl.atomAddr builtin_tlsAtomId ∧
           tdataBytes.length ≤ memsz ∧ memsz % 8 = 0 ∧ memsz ≤ 0x70 ∧
           tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full (pl.atomAddr main_tlsAtomId) ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz)) ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x20#64) .full 8#64 ∗
          X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
          X86.ptsToU64 (pl.atomAddr main_tlsAtomId) .full 0#64 ∗
          X86.ptsToU64 (pl.atomAddr main_tlsAtomId + 8#64) .full tdataVaddr ∗
          X86.ptsToU64 (pl.atomAddr main_tlsAtomId + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
          X86.ptsToU64 (pl.atomAddr main_tlsAtomId + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
          X86.ptsToU64 (pl.atomAddr builtin_tlsAtomId) .full 0#64 ∗
          X86.ptsToU64 (pl.atomAddr builtin_tlsAtomId + 8#64) .full 0#64 ∗
          X86.ptsTo (pl.atomAddr builtin_tlsAtomId + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
          X86.ptsToU64 (staticTpWithTls pl memsz + 8#64) .full 0#64 ∗
          X86.ptsTo tdataVaddr .discarded tdataBytes
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (staticTpWithTls pl memsz)]⌝ ∗
        X86.ptsTo (pl.atomAddr builtin_tlsAtomId + 0x18#64) .full tdataBytes }

/-! ## 2. Pure Bit-Vector Helpers -/

private theorem bv64_add_memsz_c8 (a : BitVec 64) (memsz : Nat) :
    a + (BitVec.ofNat 64 (0xe0 + memsz) <<< 0) + 0xffffffffffffff38#64 =
      a + BitVec.ofNat 64 (0x18 + memsz) := by
  have hsh : BitVec.ofNat 64 (0xe0 + memsz) <<< 0 = BitVec.ofNat 64 (0xe0 + memsz) := by simp
  have hadd : BitVec.ofNat 64 (0xe0 + memsz) = 0xe0#64 + BitVec.ofNat 64 memsz := by
    rw [← BitVec.ofNat_add]
  have hadd2 : BitVec.ofNat 64 (0x18 + memsz) = 0x18#64 + BitVec.ofNat 64 memsz := by
    rw [← BitVec.ofNat_add]
  rw [hsh, hadd, hadd2]; bv_omega

private theorem bv64_align8_staticTpWithTls (a : BitVec 64) (memsz : Nat)
    (h8 : a.toNat % 8 = 0) (hm8 : memsz % 8 = 0) :
    (0#64 - 8#64) &&& (a + BitVec.ofNat 64 (0x18 + memsz)) = a + BitVec.ofNat 64 (0x18 + memsz) := by
  have hmod : (a + BitVec.ofNat 64 (0x18 + memsz)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  have hlt3 : i < 3 ∨ 3 ≤ i := by omega
  rcases hlt3 with hlt | hge
  · have hbit : (a + BitVec.ofNat 64 (0x18 + memsz)).getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hd : (a + BitVec.ofNat 64 (0x18 + memsz)).toNat =
          8 * ((a + BitVec.ofNat 64 (0x18 + memsz)).toNat / 8) := by omega
      rw [hd]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> (simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega)
    simp [hbit]
  · have hmask : (0#64 - 8#64 : BitVec 64).getLsbD i = true := by
      rw [show (0#64 - 8#64 : BitVec 64) = ~~~7#64 from rfl]
      simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : (7#64 : BitVec 64).toNat < 2 ^ 3)
            (Nat.pow_le_pow_right (by decide) hge))
      rw [h7]; rfl
    rw [hmask]; simp

private theorem staticTpWithTls_sub_memsz (pl : LinkPlacement) (memsz : Nat) :
    staticTpWithTls pl memsz - BitVec.ofNat 64 memsz = pl.atomAddr builtin_tlsAtomId + 0x18#64 := by
  unfold staticTpWithTls
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem copy_tlsAtom_len_wt : copy_tlsAtom.bytes.length = 127 := by decide +kernel

private theorem copy_tlsAtom_relocs_wt : copy_tlsAtom.relocs = [
    { offset := 0x14, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 20 },
    { offset := 0x1b, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 28 },
    { offset := 0x22, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 12 },
    { offset := 0x58, kind := X86.Obj.RelocKind.plt32, target := .sym "memcpy" false, addend := (-4) },
    { offset := 0x64, kind := X86.Obj.RelocKind.pc32, target := .sym "__libc" false, addend := 36 }
  ] := rfl

private theorem readReg64_setRFlags_wt (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem rflags_df_writeReg64_wt (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_wt (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem computeSub_df_wt (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem computeAdd_df_wt (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

/-! ## 3. Epilogue Helper (`0x61`..`0x7e`) -/

private theorem copy_tls_wt_epilogue
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {rb rbE : X86Regs} {retAddr : BitVec 64} {cap memsz : Nat}
    {slice tdataBytes : List (BitVec 8)} {d0 d1 d2 d3 : BitVec 8}
    (hcap : 48 ≤ cap) (_hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hrE_r12 : rbE.readReg64 .r12 = staticTpWithTls pl memsz)
    (hrE_r13 : rbE.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (hrE_rsp : rbE.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hrE_r14 : rbE.readReg64 .r14 = rb.readReg64 .r14)
    (hrE_r15 : rbE.readReg64 .r15 = rb.readReg64 .r15)
    (hrE_df : rbE.rflags.df = rb.rflags.df)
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
    let tp := staticTpWithTls pl memsz
    X86.Reaches cfg (base + 0x61#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbE ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
        X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full tdataBytes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝ ∗
          X86.ptsTo (bTls + 0x18#64) .full tdataBytes) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 bTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0x61: mov rax, [__libc + 0x28] (= 1)
  let rb15 := rbE.writeReg64 .rax 1#64
  have hs61 : X86.Reaches cfg (base + 0x61#64)
      (X86.codeAt (base + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] ∗ X86.regsOwn rbE ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64)
      (fun pc' => ⌜pc' = base + 0x68#64⌝ ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x61#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3]) (dst := .rax) (rb := rbE) (q := .full) (v := 1#64)
      (hext _) (by simp) (by simp) (decode_mov_rax_rip d0 d1 d2 d3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgt28] at h; simpa [rb15] using h
  refine step_bind_c hc61 hs61 (by sep_perm) ?_
  -- 0x68: mov [r13], rax (`[bTls] := 1`)
  have hs68 : X86.Reaches cfg (base + 0x68#64)
      (X86.codeAt (base + 0x68#64) [0x49#8, 0x89#8, 0x45#8, 0x00#8] ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 bTls .full 0#64)
      (fun pc' => ⌜pc' = base + 0x6c#64⌝ ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 bTls .full 1#64) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x68#64) (disp := 0#64)
      (bs := [0x49#8, 0x89#8, 0x45#8, 0x00#8]) (base := .r13) (src := .rax) (rb := rb15) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hr15_13 : rb15.readReg64 .r13 + 0#64 = bTls := by
      rw [BitVec.add_zero]; change rbE.readReg64 .r13 = bTls; exact hrE_r13
    have hr15_ax : rb15.readReg64 .rax = 1#64 := rfl
    dsimp only at h; rw [hr15_13, hr15_ax] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc68 hs68 (by sep_perm) ?_
  -- 0x6c: mov rax, r12 (`rax := tp`)
  let rb16 := rb15.writeReg64 .rax tp
  have hs6c : X86.Reaches cfg (base + 0x6c#64)
      (X86.codeAt (base + 0x6c#64) [0x4c#8, 0x89#8, 0xe0#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 0x6f#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x6c#64) (bs := [0x4c#8, 0x89#8, 0xe0#8])
      (dst := .rax) (src := .r12) (rb := rb15) (hext _) (by decide) (by decide) rfl
    have hr15_12 : rb15.readReg64 .r12 = tp := by change rbE.readReg64 .r12 = tp; exact hrE_r12
    rw [hr15_12] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind_c hc6c hs6c (by sep_perm) ?_
  -- 0x6f: mov [r12 + 8], r13 (`[tp + 8] := bTls`)
  have hs6f : X86.Reaches cfg (base + 0x6f#64)
      (X86.codeAt (base + 0x6f#64) [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8] ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x74#64⌝ ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 (tp + 8#64) .full bTls) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x6f#64) (disp := 8#64)
      (bs := [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8]) (base := .r12) (src := .r13) (rb := rb16) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hr16_12 : rb16.readReg64 .r12 = tp := by change rbE.readReg64 .r12 = tp; exact hrE_r12
    have hr16_13 : rb16.readReg64 .r13 = bTls := by change rbE.readReg64 .r13 = bTls; exact hrE_r13
    dsimp only at h; rw [hr16_12, hr16_13] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc6f hs6f (by sep_perm) ?_
  -- 0x74: add rsp, 8
  have hrsp54 : rsp5 + 8#64 = rsp4 := BitVec.sub_add_cancel rsp4 8#64
  have hrsp43 : rsp4 + 8#64 = rsp3 := BitVec.sub_add_cancel rsp3 8#64
  have hrsp32 : rsp3 + 8#64 = rsp2 := BitVec.sub_add_cancel rsp2 8#64
  have hrsp21 : rsp2 + 8#64 = rsp1 := BitVec.sub_add_cancel rsp1 8#64
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel rsp 8#64
  let rb17 := (rb16.writeReg64 .rsp rsp4).setRFlags (computeAdd .Q64 rsp5 8#64 false rb16.rflags.df).2
  have hs74 : X86.Reaches cfg (base + 0x74#64)
      (X86.codeAt (base + 0x74#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb16)
      (fun pc' => ⌜pc' = base + 0x78#64⌝ ∗ X86.regsOwn rb17) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x74#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb16) (hext _) (by decide) (by decide) rfl
    have hr16_sp : rb16.readReg64 .rsp = rsp5 := hrE_rsp
    dsimp only at h; rw [hr16_sp, hrsp54] at h; simpa [rb17, bv64_add_ofNat] using h
  refine step_bind_c hc74 hs74 (by sep_perm) ?_
  -- 0x78..0x7c: pop rbx, rbp, r12, r13
  let rb18 := (rb17.writeReg64 .rsp rsp3).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs78 : X86.Reaches cfg (base + 0x78#64)
      (X86.codeAt (base + 0x78#64) [0x5b#8] ∗ X86.regsOwn rb17 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x79#64⌝ ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x78#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb17) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) rfl
    have hr17_sp : rb17.readReg64 .rsp = rsp4 := by
      simp only [rb17, readReg64_setRFlags_wt, readReg64_writeReg64_self]
    dsimp only at h; rw [hr17_sp, hrsp43] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind hc78 hs78 (by sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp rsp2).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs79 : X86.Reaches cfg (base + 0x79#64)
      (X86.codeAt (base + 0x79#64) [0x5d#8] ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x7a#64⌝ ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x79#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb18) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) rfl
    have hr18_sp : rb18.readReg64 .rsp = rsp3 := by
      simp only [rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hr18_sp, hrsp32] at h; simpa [rb19, bv64_add_ofNat] using h
  refine step_bind hc79 hs79 (by sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp rsp1).writeReg64 .r12 (rb.readReg64 .r12)
  have hs7a : X86.Reaches cfg (base + 0x7a#64)
      (X86.codeAt (base + 0x7a#64) [0x41#8, 0x5c#8] ∗ X86.regsOwn rb19 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12))
      (fun pc' => ⌜pc' = base + 0x7c#64⌝ ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x7a#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12)
      (rb := rb19) (q := .full) (v := rb.readReg64 .r12) (hext _) (by decide) (by decide) rfl
    have hr19_sp : rb19.readReg64 .rsp = rsp2 := by
      simp only [rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hr19_sp, hrsp21] at h; simpa [rb20, bv64_add_ofNat] using h
  refine step_bind hc7a hs7a (by sep_perm) ?_
  let rb21 := (rb20.writeReg64 .rsp rsp).writeReg64 .r13 (rb.readReg64 .r13)
  have hs7c : X86.Reaches cfg (base + 0x7c#64)
      (X86.codeAt (base + 0x7c#64) [0x41#8, 0x5d#8] ∗ X86.regsOwn rb20 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13))
      (fun pc' => ⌜pc' = base + 0x7e#64⌝ ∗ X86.regsOwn rb21 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x7c#64) (bs := [0x41#8, 0x5d#8]) (dst := .r13)
      (rb := rb20) (q := .full) (v := rb.readReg64 .r13) (hext _) (by decide) (by decide) rfl
    have hr20_sp : rb20.readReg64 .rsp = rsp1 := by
      simp only [rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [hr20_sp, hrsp10] at h; simpa [rb21, bv64_add_ofNat] using h
  refine step_bind hc7c hs7c (by sep_perm) ?_
  -- Reclaim 5 stack slots
  refine join_uninit_slot (rsp := rsp4) (cap := cap - 8 - 8 - 8 - 8) (by omega) (by omega) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := rb.readReg64 .rbx) (cap := cap - 8 - 8 - 8) (by omega) (by omega) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := rb.readReg64 .rbp) (cap := cap - 8 - 8) (by omega) (by omega) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .r12) (cap := cap - 8) (by omega) (by omega) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .r13) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 0x7e: ret
  let rb22 := rb21.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 0x7e#64)
      (X86.codeAt (base + 0x7e#64) [0xc3#8] ∗ X86.regsOwn rb21 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb22 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x7e#64) (retAddr := retAddr) (rb := rb21)
      (q := .full) (hext _)
    have hr21_sp : rb21.readReg64 .rsp = rsp := by
      simp only [rb21, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hr21_sp] at h; simpa [rb22, X86.retSlot] using h
  refine X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc7e hret))
  have hpres : SysvPreserved sysv6Cc rb rb22 :=
    sysvPreserved_of_same_calleeSaved
      (by simp only [rb22, readReg64_writeReg64_self, rsp])
      (by simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15,
            rflags_df_writeReg64_wt, rflags_df_setRFlags_wt, computeAdd_df_wt, hrE_df])
      (by simp only [rb22, rb21, rb20, rb19, rb18, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb22, rb21, rb20, rb19, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb22, rb21, rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb22, rb21, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrE_r14])
      (by simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrE_r15])
  have hrets : readCallConvRets sysv6Cc rb22 = [.int .w64 tp] := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    rw [show rb22.readReg64 .rax = tp by
      simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, readReg64_setRFlags_wt,
        readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]]
  rw [X86.sepConj_assoc]
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb22)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hrets)) ?_
  dsimp only [X86.retSlot]; sep_cancel

/-! ## 4. Loop Helper (`0x34`..`0x61`) -/

private theorem copy_tls_wt_loop
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    {rb rb13 : X86Regs} {retAddr tdataVaddr : BitVec 64} {cap memsz : Nat}
    {slice tdataBytes : List (BitVec 8)} {m0 m1 m2 m3 d0 d1 d2 d3 : BitVec 8}
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 48 ≤ cap) (hcapRsp : cap ≤ (rb.readReg64 .rsp).toNat) (h264 : cap ≤ 2 ^ 64)
    (hflLe : tdataBytes.length ≤ memsz) (hm70 : memsz ≤ 0x70)
    (hsrcLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (hr13_12 : rb13.readReg64 .r12 = staticTpWithTls pl memsz)
    (hr13_bx : rb13.readReg64 .rbx = pl.atomAddr main_tlsAtomId)
    (hr13_bp : rb13.readReg64 .rbp = pl.atomAddr builtin_tlsAtomId + 8#64)
    (hr13_13 : rb13.readReg64 .r13 = pl.atomAddr builtin_tlsAtomId)
    (hr13_sp : rb13.readReg64 .rsp = rb.readReg64 .rsp - 8#64 - 8#64 - 8#64 - 8#64 - 8#64)
    (hr13_14 : rb13.readReg64 .r14 = rb.readReg64 .r14)
    (hr13_15 : rb13.readReg64 .r15 = rb.readReg64 .r15)
    (hr13_df : rb13.rflags.df = rb.rflags.df)
    (hTgtMemcpy : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x5c) +
      (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64 = pl.atomAddr memcpyAtomId)
    (hTgt28 : (pl.atomAddr copy_tlsAtomId + BitVec.ofNat 64 0x68) +
      (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x28#64)
    (hc34 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x34#64) [0x48#8, 0x85#8, 0xdb#8])
    (hc37 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x37#64) [0x74#8, 0x28#8])
    (hc39 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x39#64) [0x4c#8, 0x89#8, 0xe0#8])
    (hc3c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x3c#64) [0x48#8, 0x2b#8, 0x43#8, 0x28#8])
    (hc40 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x40#64) [0x4c#8, 0x89#8, 0xe7#8])
    (hc43 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x43#64) [0x48#8, 0x83#8, 0xc5#8, 0x08#8])
    (hc47 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x47#64) [0x48#8, 0x89#8, 0x45#8, 0xf8#8])
    (hc4b : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x4b#64) [0x48#8, 0x8b#8, 0x53#8, 0x10#8])
    (hc4f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x4f#64) [0x48#8, 0x8b#8, 0x73#8, 0x08#8])
    (hc53 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x53#64) [0x48#8, 0x2b#8, 0x7b#8, 0x28#8])
    (hc57 : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x57#64) [0xe8#8, m0, m1, m2, m3])
    (hc5c : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x5c#64) [0x48#8, 0x8b#8, 0x1b#8])
    (hc5f : X86.codeAt (pl.atomAddr copy_tlsAtomId) slice ⊢
      X86.codeAt (pl.atomAddr copy_tlsAtomId + 0x5f#64) [0xeb#8, 0xd3#8])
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
    let rsp6 := rsp5 - 8#64
    let bTls := pl.atomAddr builtin_tlsAtomId
    let mTls := pl.atomAddr main_tlsAtomId
    let tp := staticTpWithTls pl memsz
    X86.Reaches cfg (base + 0x34#64)
      (X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb13 ∗
        X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        X86.ptsToUninit rsp6 8 ∗ X86.ptsToUninit rsp5 8 ∗
        X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
        X86.ptsToU64 mTls .full 0#64 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
        X86.ptsToU64 bTls .full 0#64 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
        X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
        X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 tp]⌝ ∗
          X86.ptsTo (bTls + 0x18#64) .full tdataBytes) := by
  intro cfg base rsp rsp1 rsp2 rsp3 rsp4 rsp5 rsp6 bTls mTls tp
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  -- 0x34: test rbx, rbx (iter 1: rbx = mTls ≠ 0)
  refine step_bind_exists_pure_c hc34 (step_test_reg64_self (cfg := cfg) (pc := base + 0x34#64)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rb13)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb14 hag14 => ?_
  have hr14_12 : rb14.readReg64 .r12 = tp := by rw [agreeExcept_af_regs hag14]; exact hr13_12
  have hr14_bx : rb14.readReg64 .rbx = mTls := by rw [agreeExcept_af_regs hag14]; exact hr13_bx
  have hr14_bp : rb14.readReg64 .rbp = bTls + 8#64 := by rw [agreeExcept_af_regs hag14]; exact hr13_bp
  have hr14_13 : rb14.readReg64 .r13 = bTls := by rw [agreeExcept_af_regs hag14]; exact hr13_13
  have hr14_sp : rb14.readReg64 .rsp = rsp5 := by rw [agreeExcept_af_regs hag14]; exact hr13_sp
  have hr14_14 : rb14.readReg64 .r14 = rb.readReg64 .r14 := by rw [agreeExcept_af_regs hag14]; exact hr13_14
  have hr14_15 : rb14.readReg64 .r15 = rb.readReg64 .r15 := by rw [agreeExcept_af_regs hag14]; exact hr13_15
  have hr14_df : rb14.rflags.df = rb.rflags.df := by rw [agreeExcept_af_df hag14]; exact hr13_df
  -- 0x37: je 0x61 (not taken since mTls ≠ 0)
  have hje1 : evalCond .e rb14.rflags = false := by
    have hzf : rb14.rflags.zf = (computeLogicFlags .Q64 mTls rb13.rflags.df).1.zf := by
      have h := agreeExcept_af_zf hag14; rw [hr13_bx] at h; exact h
    dsimp only [evalCond]; rw [hzf]
    simp only [computeLogicFlags, opSizeMask]
    rw [show mTls &&& 0xffffffffffffffff#64 = mTls from BitVec.and_allOnes]
    exact beq_eq_false_iff_ne.mpr hpl.main_tls_ne_zero
  have hs37_1 : X86.Reaches cfg (base + 0x37#64)
      (X86.codeAt (base + 0x37#64) [0x74#8, 0x28#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0x39#64⌝ ∗ X86.regsOwn rb14) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x37#64) (disp := 0x28#64)
      (bs := [0x74#8, 0x28#8]) (cc := .e) (rb := rb14) (hext _) (by decide) (by decide) rfl
    simpa [hje1, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc37 hs37_1 (by sep_perm) ?_
  -- 0x39: mov rax, r12 (= tp)
  let rb15 := rb14.writeReg64 .rax tp
  have hs39 : X86.Reaches cfg (base + 0x39#64)
      (X86.codeAt (base + 0x39#64) [0x4c#8, 0x89#8, 0xe0#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0x3c#64⌝ ∗ X86.regsOwn rb15) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x39#64) (bs := [0x4c#8, 0x89#8, 0xe0#8])
      (dst := .rax) (src := .r12) (rb := rb14) (hext _) (by decide) (by decide) rfl
    rw [hr14_12] at h; simpa [rb15, bv64_add_ofNat] using h
  refine step_bind_c hc39 hs39 (by sep_perm) ?_
  -- 0x3c: sub rax, [rbx + 0x28] -> rax = bTls + 0x18
  have hSubTp : tp - BitVec.ofNat 64 memsz = bTls + 0x18#64 := staticTpWithTls_sub_memsz pl memsz
  have h15df : rb15.rflags.df = false := hr14_df.trans hdf
  let rb16 := (rb15.writeReg64 .rax (bTls + 0x18#64)).setRFlags
    (computeSub .Q64 tp (BitVec.ofNat 64 memsz) false false).2
  have hs3c : X86.Reaches cfg (base + 0x3c#64)
      (X86.codeAt (base + 0x3c#64) [0x48#8, 0x2b#8, 0x43#8, 0x28#8] ∗ X86.regsOwn rb15 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz))
      (fun pc' => ⌜pc' = base + 0x40#64⌝ ∗ X86.regsOwn rb16 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz)) := by
    have h := step_sub_reg64_mem64 (cfg := cfg) (pc := base + 0x3c#64) (disp := 0x28#64)
      (bs := [0x48#8, 0x2b#8, 0x43#8, 0x28#8]) (dst := .rax) (base := .rbx) (rb := rb15)
      (q := .full) (v := BitVec.ofNat 64 memsz) (hext _) (by decide) (by decide) rfl
    have h15bx : rb15.readReg64 .rbx = mTls := hr14_bx
    have h15ax : rb15.readReg64 .rax = tp := rfl
    dsimp only at h; rw [h15bx, h15ax, h15df, hSubTp] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind_c hc3c hs3c (by sep_perm) ?_
  -- 0x40: mov rdi, r12 (= tp)
  let rb17 := rb16.writeReg64 .rdi tp
  have hs40 : X86.Reaches cfg (base + 0x40#64)
      (X86.codeAt (base + 0x40#64) [0x4c#8, 0x89#8, 0xe7#8] ∗ X86.regsOwn rb16)
      (fun pc' => ⌜pc' = base + 0x43#64⌝ ∗ X86.regsOwn rb17) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x40#64) (bs := [0x4c#8, 0x89#8, 0xe7#8])
      (dst := .rdi) (src := .r12) (rb := rb16) (hext _) (by decide) (by decide) rfl
    have h16_12 : rb16.readReg64 .r12 = tp := by
      simp only [rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hr14_12]
    rw [h16_12] at h; simpa [rb17, bv64_add_ofNat] using h
  refine step_bind_c hc40 hs40 (by sep_perm) ?_
  -- 0x43: add rbp, 8 -> rbp = bTls + 0x10
  have h17df : rb17.rflags.df = false := by
    simp only [rb17, rb16, rflags_df_writeReg64_wt, rflags_df_setRFlags_wt, computeSub_df_wt]
  let rb18 := (rb17.writeReg64 .rbp (bTls + 0x10#64)).setRFlags
    (computeAdd .Q64 (bTls + 8#64) 8#64 false false).2
  have hs43 : X86.Reaches cfg (base + 0x43#64)
      (X86.codeAt (base + 0x43#64) [0x48#8, 0x83#8, 0xc5#8, 0x08#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 0x47#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x43#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc5#8, 0x08#8]) (r := .rbp) (rb := rb17) (hext _) (by decide) (by decide) rfl
    have h17bp : rb17.readReg64 .rbp = bTls + 8#64 := by
      simp only [rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hr14_bp]
    have hadd10 : bTls + 8#64 + 8#64 = bTls + 0x10#64 := bv64_add_ofNat bTls 8 8
    dsimp only at h; rw [h17bp, h17df, hadd10] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind_c hc43 hs43 (by sep_perm) ?_
  -- 0x47: mov [rbp - 8], rax (`[bTls + 8] := bTls + 0x18`)
  have hs47 : X86.Reaches cfg (base + 0x47#64)
      (X86.codeAt (base + 0x47#64) [0x48#8, 0x89#8, 0x45#8, 0xf8#8] ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 (bTls + 8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x4b#64⌝ ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 (bTls + 8#64) .full (bTls + 0x18#64)) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x47#64) (disp := 0xfffffffffffffff8#64)
      (bs := [0x48#8, 0x89#8, 0x45#8, 0xf8#8]) (base := .rbp) (src := .rax) (rb := rb18) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have h18bp : rb18.readReg64 .rbp + 0xfffffffffffffff8#64 = bTls + 8#64 := by
      have hbp : rb18.readReg64 .rbp = bTls + 0x10#64 := by
        simp only [rb18, readReg64_setRFlags_wt, readReg64_writeReg64_self]
      rw [hbp, BitVec.add_assoc]; congr 1
    have h18ax : rb18.readReg64 .rax = bTls + 0x18#64 := by
      simp only [rb18, rb17, rb16, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [h18bp, h18ax] at h; simpa [bv64_add_ofNat] using h
  refine step_bind_c hc47 hs47 (by sep_perm) ?_
  -- 0x4b: mov rdx, [rbx + 0x10] (= filesz)
  let rb19 := rb18.writeReg64 .rdx (BitVec.ofNat 64 tdataBytes.length)
  have hs4b : X86.Reaches cfg (base + 0x4b#64)
      (X86.codeAt (base + 0x4b#64) [0x48#8, 0x8b#8, 0x53#8, 0x10#8] ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length))
      (fun pc' => ⌜pc' = base + 0x4f#64⌝ ∗ X86.regsOwn rb19 ∗
        X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length)) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x4b#64) (disp := 0x10#64)
      (bs := [0x48#8, 0x8b#8, 0x53#8, 0x10#8]) (dst := .rdx) (base := .rbx) (rb := rb18)
      (q := .full) (v := BitVec.ofNat 64 tdataBytes.length) (hext _) (by decide) (by decide) rfl
    have h18bx : rb18.readReg64 .rbx = mTls := by
      simp only [rb18, rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hr14_bx]
    dsimp only at h; rw [h18bx] at h; simpa [rb19, bv64_add_ofNat] using h
  refine step_bind_c hc4b hs4b (by sep_perm) ?_
  -- 0x4f: mov rsi, [rbx + 8] (= tdataVaddr)
  let rb20 := rb19.writeReg64 .rsi tdataVaddr
  have hs4f : X86.Reaches cfg (base + 0x4f#64)
      (X86.codeAt (base + 0x4f#64) [0x48#8, 0x8b#8, 0x73#8, 0x08#8] ∗ X86.regsOwn rb19 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr)
      (fun pc' => ⌜pc' = base + 0x53#64⌝ ∗ X86.regsOwn rb20 ∗
        X86.ptsToU64 (mTls + 8#64) .full tdataVaddr) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x4f#64) (disp := 8#64)
      (bs := [0x48#8, 0x8b#8, 0x73#8, 0x08#8]) (dst := .rsi) (base := .rbx) (rb := rb19)
      (q := .full) (v := tdataVaddr) (hext _) (by decide) (by decide) rfl
    have h19bx : rb19.readReg64 .rbx = mTls := by
      simp only [rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hr14_bx]
    dsimp only at h; rw [h19bx] at h; simpa [rb20, bv64_add_ofNat] using h
  refine step_bind_c hc4f hs4f (by sep_perm) ?_
  -- 0x53: sub rdi, [rbx + 0x28] -> rdi = bTls + 0x18
  have h20df : rb20.rflags.df = false := by
    simp only [rb20, rb19, rb18, rflags_df_writeReg64_wt, rflags_df_setRFlags_wt, computeAdd_df_wt]
  let rb21 := (rb20.writeReg64 .rdi (bTls + 0x18#64)).setRFlags
    (computeSub .Q64 tp (BitVec.ofNat 64 memsz) false false).2
  have hs53 : X86.Reaches cfg (base + 0x53#64)
      (X86.codeAt (base + 0x53#64) [0x48#8, 0x2b#8, 0x7b#8, 0x28#8] ∗ X86.regsOwn rb20 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz))
      (fun pc' => ⌜pc' = base + 0x57#64⌝ ∗ X86.regsOwn rb21 ∗
        X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz)) := by
    have h := step_sub_reg64_mem64 (cfg := cfg) (pc := base + 0x53#64) (disp := 0x28#64)
      (bs := [0x48#8, 0x2b#8, 0x7b#8, 0x28#8]) (dst := .rdi) (base := .rbx) (rb := rb20)
      (q := .full) (v := BitVec.ofNat 64 memsz) (hext _) (by decide) (by decide) rfl
    have h20bx : rb20.readReg64 .rbx = mTls := by
      simp only [rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hr14_bx]
    have h20di : rb20.readReg64 .rdi = tp := by
      simp only [rb20, rb19, rb18, rb17, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only at h; rw [h20bx, h20di, h20df, hSubTp] at h; simpa [rb21, bv64_add_ofNat] using h
  refine step_bind_c hc53 hs53 (by sep_perm) ?_
  -- 0x57: call memcpy(bTls + 0x18, tdataVaddr, filesz)
  let rb22 := rb21.writeReg64 .rsp rsp6
  have hCallM : X86.Reaches cfg (base + 0x57#64)
      (X86.codeAt (base + 0x57#64) [0xe8#8, m0, m1, m2, m3] ∗ X86.regsOwn rb21 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = pl.atomAddr memcpyAtomId⌝ ∗ X86.regsOwn rb22 ∗ X86.retSlot rsp6 (base + 0x5c#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x57#64)
      (disp := (X86.Obj.word32OfBytesLE [m0, m1, m2, m3] 0).signExtend 64)
      (bs := [0xe8#8, m0, m1, m2, m3]) (rb := rb21) (hext _) (by simp) (by simp) (decode_callRel_5 m0 m1 m2 m3)
    dsimp only [List.length_cons, List.length_nil] at h
    have h21sp : rb21.readReg64 .rsp - 8#64 = rsp6 := by
      have hsp : rb21.readReg64 .rsp = rsp5 := by
        simp only [rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
          readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_sp]
      rw [hsp]
    rw [h21sp, bv64_add_ofNat, hTgtMemcpy] at h; simpa [rb22, X86.retSlot] using h
  refine step_bind_c hc57 hCallM (by sep_perm) ?_
  have hAlign6 : X86.rspAlignedEntry rsp6 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hcapRsp' : cap ≤ rsp.toNat := hcapRsp
    have h6eq : rsp6 = rsp - 48#64 := by
      dsimp only [rsp6, rsp5, rsp4, rsp3, rsp2, rsp1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [h6eq, bv64_toNat_sub_of_le (by omega)]; omega
  have h22df : rb22.rflags.df = false := by
    simp only [rb22, rb21, rflags_df_writeReg64_wt, rflags_df_setRFlags_wt, computeSub_df_wt]
  have hMemRun := memcpy_fnSpecAt (cfg := cfg) (pl := pl)
    (bTls + 0x18#64) tdataVaddr .discarded tdataBytes (List.replicate tdataBytes.length 0#8) rfl
    rb22 (base + 0x5c#64) (cap - 8 - 8 - 8 - 8 - 8 - 8) hAlign6 h22df (Nat.zero_le _)
  have h22sp : rb22.readReg64 .rsp = rsp6 := readReg64_writeReg64_self _ _ _
  rw [h22sp] at hMemRun
  dsimp only [memcpyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hMemRun
  rw [show readCallConvArgs sysv6Cc rb22 =
    [.int .w64 (rb22.readReg64 .rdi), .int .w64 (rb22.readReg64 .rsi),
     .int .w64 (rb22.readReg64 .rdx), .int .w64 (rb22.readReg64 .rcx),
     .int .w64 (rb22.readReg64 .r8), .int .w64 (rb22.readReg64 .r9)] from rfl] at hMemRun
  simp only [X86.emp_sepConj] at hMemRun
  have hDstLim : (bTls + 0x18#64).toNat + tdataBytes.length ≤ 2 ^ 64 := by
    have hva : bTls.toNat + 0x150 < X86.X86_USER_VA_LIMIT.toNat := hpl.builtin_tls_va_full
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := X86.X86_USER_VA_LIMIT.isLt
    have hadd : (bTls + 0x18#64).toNat = bTls.toNat + 0x18 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      have : bTls.toNat + 0x18 < 2 ^ 64 := by omega
      exact Nat.mod_eq_of_lt this
    omega
  have h22di : rb22.readReg64 .rdi = bTls + 0x18#64 := by
    simp only [rb22, rb21, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have h22si : rb22.readReg64 .rsi = tdataVaddr := by
    simp only [rb22, rb21, rb20, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have h22dx : rb22.readReg64 .rdx = BitVec.ofNat 64 tdataBytes.length := by
    simp only [rb22, rb21, rb20, rb19, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hMemPure : X86.emp ⊢
      ⌜rb22.readReg64 .rdi = bTls + 0x18#64 ∧ rb22.readReg64 .rsi = tdataVaddr ∧
       (rb22.readReg64 .rdx).toNat = tdataBytes.length ∧
       (List.replicate tdataBytes.length 0#8).length = tdataBytes.length ∧
       (bTls + 0x18#64).toNat + tdataBytes.length ≤ 2 ^ 64 ∧
       tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ := by
    refine X86.pure_intro ⟨h22di, h22si, ?_, List.length_replicate, hDstLim, hsrcLim⟩
    rw [h22dx]; simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine X86.Reaches.bind_at (X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb22 ∗ X86.retSlot rsp6 (base + 0x5c#64) ∗
              X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
              (X86.emp ∗ X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
                X86.ptsTo tdataVaddr .discarded tdataBytes)) ∗ _))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hMemPure)))))))
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hMemRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb23 : X86Regs, ⌜SysvPreserved sysv6Cc rb22 rb23⌝ ∗ X86.regsOwn rb23 ∗
        X86.retSlot rsp6 (base + 0x5c#64) ∗ X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb23 = [.int .w64 (bTls + 0x18#64)]⌝ ∗
        X86.ptsTo (bTls + 0x18#64) .full tdataBytes ∗ X86.ptsTo tdataVaddr .discarded tdataBytes) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb23 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb22 rb23⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres23 => ?_
  have hr23_sp : rb23.readReg64 .rsp = rsp5 := by
    have h := hpres23.1; rw [h22sp] at h
    rw [h]; exact BitVec.sub_add_cancel rsp5 8#64
  have hr23_bx : rb23.readReg64 .rbx = mTls := by
    have h := hpres23.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb23.readReg64 .rbx = rb22.readReg64 .rbx := by injection h
    rw [h']
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_bx]
  have hr23_12 : rb23.readReg64 .r12 = tp := by
    have h := hpres23.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb23.readReg64 .r12 = rb22.readReg64 .r12 := by injection h
    rw [h']
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_12]
  have hr23_13 : rb23.readReg64 .r13 = bTls := by
    have h := hpres23.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb23.readReg64 .r13 = rb22.readReg64 .r13 := by injection h
    rw [h']
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_13]
  have hr23_14 : rb23.readReg64 .r14 = rb.readReg64 .r14 := by
    have h := hpres23.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb23.readReg64 .r14 = rb22.readReg64 .r14 := by injection h
    rw [h']
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_14]
  have hr23_15 : rb23.readReg64 .r15 = rb.readReg64 .r15 := by
    have h := hpres23.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h' : rb23.readReg64 .r15 = rb22.readReg64 .r15 := by injection h
    rw [h']
    simp only [rb22, rb21, rb20, rb19, rb18, rb17, rb16, rb15, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hr14_15]
  have hr23_df : rb23.rflags.df = rb.rflags.df := by
    rw [hpres23.2.1, h22df, hdf]
  -- Reclaim `retSlot rsp6` back into `stackBytes rsp5 (cap - 40)`
  refine reclaim_pushed_slot (rsp := rsp5) (v := base + 0x5c#64) (cap := cap - 8 - 8 - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; sep_perm) ?_
  -- 0x5c: mov rbx, [rbx] (`rbx := main_tls.next = 0`)
  let rb24 := rb23.writeReg64 .rbx 0#64
  have hs5c : X86.Reaches cfg (base + 0x5c#64)
      (X86.codeAt (base + 0x5c#64) [0x48#8, 0x8b#8, 0x1b#8] ∗ X86.regsOwn rb23 ∗
        X86.ptsToU64 mTls .full 0#64)
      (fun pc' => ⌜pc' = base + 0x5f#64⌝ ∗ X86.regsOwn rb24 ∗ X86.ptsToU64 mTls .full 0#64) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x5c#64) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x1b#8]) (dst := .rbx) (base := .rbx) (rb := rb23)
      (q := .full) (v := 0#64) (hext _) (by decide) (by decide) rfl
    rw [hr23_bx, BitVec.add_zero] at h; simpa [rb24, bv64_add_ofNat] using h
  refine step_bind hc5c hs5c (by sep_perm) ?_
  -- 0x5f: jmp 0x34
  have hs5f : X86.Reaches cfg (base + 0x5f#64)
      (X86.codeAt (base + 0x5f#64) [0xeb#8, 0xd3#8] ∗ X86.regsOwn rb24)
      (fun pc' => ⌜pc' = base + 0x34#64⌝ ∗ X86.regsOwn rb24) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 0x5f#64) (disp := 0xffffffffffffffd3#64)
      (bs := [0xeb#8, 0xd3#8]) (rb := rb24) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [BitVec.add_assoc, BitVec.add_assoc] at h
    have h34 : (0x5f#64 : BitVec 64) + (BitVec.ofNat 64 (0 + 1 + 1) + 0xffffffffffffffd3#64) = 0x34#64 := rfl
    rw [h34] at h; exact h
  refine step_bind_c hc5f hs5f (by sep_perm) ?_
  -- 0x34: test rbx, rbx (iter 2: rbx = 0)
  refine step_bind_exists_pure_c hc34 (step_test_reg64_self (cfg := cfg) (pc := base + 0x34#64)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rb24)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb25 hag25 => ?_
  have hje2 : evalCond .e rb25.rflags = true := by
    have hzf : rb25.rflags.zf = (computeLogicFlags .Q64 0#64 rb24.rflags.df).1.zf :=
      agreeExcept_af_zf hag25
    dsimp only [evalCond]; rw [hzf]; rfl
  have hs37_2 : X86.Reaches cfg (base + 0x37#64)
      (X86.codeAt (base + 0x37#64) [0x74#8, 0x28#8] ∗ X86.regsOwn rb25)
      (fun pc' => ⌜pc' = base + 0x61#64⌝ ∗ X86.regsOwn rb25) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x37#64) (disp := 0x28#64)
      (bs := [0x74#8, 0x28#8]) (cc := .e) (rb := rb25) (hext _) (by decide) (by decide) rfl
    simpa [hje2, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind_c hc37 hs37_2 (by sep_perm) ?_
  -- 0x61..0x7e: epilogue (drop consumed main_tls / tdata / bTls+8 / pure resources first)
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb25 ∗
            X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗
            X86.ptsToUninit rsp5 8 ∗
            X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
            X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
            X86.ptsToU64 bTls .full 0#64 ∗
            X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
            X86.ptsTo (bTls + 0x18#64) .full tdataBytes) ∗ _))
    (X86.sepConj_elim_left _ _))
    (copy_tls_wt_epilogue (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
      (rb := rb) (rbE := rb25) (retAddr := retAddr) (cap := cap) (memsz := memsz)
      (slice := slice) (tdataBytes := tdataBytes)
      hcap hcapRsp h264
      (by rw [agreeExcept_af_regs hag25]; exact hr23_12)
      (by rw [agreeExcept_af_regs hag25]; exact hr23_13)
      (by rw [agreeExcept_af_regs hag25]; exact hr23_sp)
      (by rw [agreeExcept_af_regs hag25]; exact hr23_14)
      (by rw [agreeExcept_af_regs hag25]; exact hr23_15)
      (by rw [agreeExcept_af_df hag25]; exact hr23_df)
      hTgt28
      hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e)

/-! ## 5. Main Proof of `copy_tls_with_tls_fnSpecAt` -/

set_option maxHeartbeats 1600000 in
/-- `__copy_tls(builtin_tls)` (`copy_tlsAtom`) with a single static `PT_TLS` module (`main_tls`):
    copies `tdataBytes` via `memcpyAtom` into `[builtin_tls + 0x18, builtin_tls + 0x18 + filesz)`
    and returns `staticTpWithTls pl memsz`. -/
theorem copy_tls_with_tls_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PtTlsPlacement pl)
    (tdataVaddr : BitVec 64) (tdataBytes : List (BitVec 8)) (memsz : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault)
      (pl.atomAddr copy_tlsAtomId)
      (CodeAtomLoaded copy_tlsAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (copyTlsWithTlsFnSpec pl tdataVaddr tdataBytes memsz) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr copy_tlsAtomId
  let rsp := rb.readReg64 .rsp
  let bTls := pl.atomAddr builtin_tlsAtomId
  let mTls := pl.atomAddr main_tlsAtomId
  let tp := staticTpWithTls pl memsz
  dsimp only [copyTlsWithTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [show readCallConvArgs sysv6Cc rb =
    [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
     .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
     .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] from rfl]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = bTls ∧ tdataBytes.length ≤ memsz ∧ memsz % 8 = 0 ∧ memsz ≤ 0x70 ∧
            tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hflLe, hm8, hm70, hsrcLim⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded copy_tlsAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 127 := hb.1.trans copy_tlsAtom_len_wt
  have hnotTls : ∀ r : RelocSite, notTlsPaired copy_tlsAtom.relocs r := fun _ r1 hr1 => by
    rw [copy_tlsAtom_relocs_wt] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl <;>
      exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  have hTgt18 : (base + BitVec.ofNat 64 0x18) + (X86.Obj.word32OfBytesLE slice 0x14).signExtend 64 =
      pl.symAddr "__libc" + 0x18#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x14, kind := .pc32, target := .sym "__libc" false, addend := 0x14 })
      (by rw [copy_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x18
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgt20 : (base + BitVec.ofNat 64 0x1f) + (X86.Obj.word32OfBytesLE slice 0x1b).signExtend 64 =
      pl.symAddr "__libc" + 0x20#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1b, kind := .pc32, target := .sym "__libc" false, addend := 0x1c })
      (by rw [copy_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x1f
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgt10 : (base + BitVec.ofNat 64 0x26) + (X86.Obj.word32OfBytesLE slice 0x22).signExtend 64 =
      pl.symAddr "__libc" + 0x10#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x22, kind := .pc32, target := .sym "__libc" false, addend := 0xc })
      (by rw [copy_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x26
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  have hTgtMemcpy : (base + BitVec.ofNat 64 0x5c) + (X86.Obj.word32OfBytesLE slice 0x58).signExtend 64 =
      pl.atomAddr memcpyAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x58, kind := .plt32, target := .sym "memcpy" false, addend := -4 })
      (by rw [copy_tlsAtom_relocs_wt]; simp) (Or.inr rfl) (hnotTls _) hpl.memcpy_def 0x5c
    refine h.trans ?_; simp [LinkPlacement.targetBase, hpl.memcpy_addr]
  have hTgt28 : (base + BitVec.ofNat 64 0x68) + (X86.Obj.word32OfBytesLE slice 0x64).signExtend 64 =
      pl.symAddr "__libc" + 0x28#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x64, kind := .pc32, target := .sym "__libc" false, addend := 0x24 })
      (by rw [copy_tlsAtom_relocs_wt]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x68
    refine h.trans ?_; simp [LinkPlacement.targetBase]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x14) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 0x1b) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x22) (by omega)
  obtain ⟨m0, m1, m2, m3, hMBs, hMW⟩ := slice_word32_take4 (slice := slice) (off := 0x58) (by omega)
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 0x64) (by omega)
  -- Code slices
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0x0) (len := 2) (sub := [0x41#8, 0x55#8]) rfl (by rw [← hb.1]; omega) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc2 := codeAt_atom_noReloc_eq hreal (off := 0x2) (len := 3) (sub := [0x49#8, 0x89#8, 0xfd#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc5 := codeAt_atom_noReloc_eq hreal (off := 0x5) (len := 2) (sub := [0x41#8, 0x54#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc7 := codeAt_atom_noReloc_eq hreal (off := 0x7) (len := 1) (sub := [0x55#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc8 := codeAt_atom_noReloc_eq hreal (off := 0x8) (len := 4) (sub := [0x48#8, 0x8d#8, 0x6f#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
  have hcc := codeAt_atom_noReloc_eq hreal (off := 0xc) (len := 1) (sub := [0x53#8]) rfl (by rw [← hb.1]; omega) rfl
  have hcd := codeAt_atom_noReloc_eq hreal (off := 0xd) (len := 4) (sub := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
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
  have hc26 := codeAt_atom_noReloc_eq hreal (off := 0x26) (len := 8) (sub := [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc2e := codeAt_atom_noReloc_eq hreal (off := 0x2e) (len := 3) (sub := [0x49#8, 0xf7#8, 0xdc#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc31 := codeAt_atom_noReloc_eq hreal (off := 0x31) (len := 3) (sub := [0x49#8, 0x21#8, 0xc4#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc34 := codeAt_atom_noReloc_eq hreal (off := 0x34) (len := 3) (sub := [0x48#8, 0x85#8, 0xdb#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc37 := codeAt_atom_noReloc_eq hreal (off := 0x37) (len := 2) (sub := [0x74#8, 0x28#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc39 := codeAt_atom_noReloc_eq hreal (off := 0x39) (len := 3) (sub := [0x4c#8, 0x89#8, 0xe0#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc3c := codeAt_atom_noReloc_eq hreal (off := 0x3c) (len := 4) (sub := [0x48#8, 0x2b#8, 0x43#8, 0x28#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc40 := codeAt_atom_noReloc_eq hreal (off := 0x40) (len := 3) (sub := [0x4c#8, 0x89#8, 0xe7#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc43 := codeAt_atom_noReloc_eq hreal (off := 0x43) (len := 4) (sub := [0x48#8, 0x83#8, 0xc5#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc47 := codeAt_atom_noReloc_eq hreal (off := 0x47) (len := 4) (sub := [0x48#8, 0x89#8, 0x45#8, 0xf8#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc4b := codeAt_atom_noReloc_eq hreal (off := 0x4b) (len := 4) (sub := [0x48#8, 0x8b#8, 0x53#8, 0x10#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc4f := codeAt_atom_noReloc_eq hreal (off := 0x4f) (len := 4) (sub := [0x48#8, 0x8b#8, 0x73#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc53 := codeAt_atom_noReloc_eq hreal (off := 0x53) (len := 4) (sub := [0x48#8, 0x2b#8, 0x7b#8, 0x28#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc57 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x57#64) [0xe8#8, m0, m1, m2, m3] := by
    have h := codeAt_atom_subslice hreal (off := 0x57) (len := 5) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x57 1 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x57) (len := 1) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x57).take 1 = [0xe8#8] from rfl] at hp
    rw [hsp, hp, hMBs] at h; exact h
  have hc5c := codeAt_atom_noReloc_eq hreal (off := 0x5c) (len := 3) (sub := [0x48#8, 0x8b#8, 0x1b#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc5f := codeAt_atom_noReloc_eq hreal (off := 0x5f) (len := 2) (sub := [0xeb#8, 0xd3#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x61#64) [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 0x61) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x61 3 4
    have hp := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x61) (len := 3) rfl
    rw [show (copy_tlsAtom.bytes.drop 0x61).take 3 = [0x48#8, 0x8b#8, 0x05#8] from rfl] at hp
    rw [hsp, hp, hDBs] at h; exact h
  have hc68 := codeAt_atom_noReloc_eq hreal (off := 0x68) (len := 4) (sub := [0x49#8, 0x89#8, 0x45#8, 0x00#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc6c := codeAt_atom_noReloc_eq hreal (off := 0x6c) (len := 3) (sub := [0x4c#8, 0x89#8, 0xe0#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc6f := codeAt_atom_noReloc_eq hreal (off := 0x6f) (len := 5) (sub := [0x4d#8, 0x89#8, 0x6c#8, 0x24#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc74 := codeAt_atom_noReloc_eq hreal (off := 0x74) (len := 4) (sub := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc78 := codeAt_atom_noReloc_eq hreal (off := 0x78) (len := 1) (sub := [0x5b#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc79 := codeAt_atom_noReloc_eq hreal (off := 0x79) (len := 1) (sub := [0x5d#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc7a := codeAt_atom_noReloc_eq hreal (off := 0x7a) (len := 2) (sub := [0x41#8, 0x5c#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc7c := codeAt_atom_noReloc_eq hreal (off := 0x7c) (len := 2) (sub := [0x41#8, 0x5d#8]) rfl (by rw [← hb.1]; omega) rfl
  have hc7e := codeAt_atom_noReloc_eq hreal (off := 0x7e) (len := 1) (sub := [0xc3#8]) rfl (by rw [← hb.1]; omega) rfl
  -- Split 6 stack slots (40B frame + 8B return slot for `call memcpy`)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp1 - 8#64
  let rsp3 := rsp2 - 8#64
  let rsp4 := rsp3 - 8#64
  let rsp5 := rsp4 - 8#64
  let rsp6 := rsp5 - 8#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp2 (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp3 (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp5 (cap - 8 - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega) (by omega) ?_
  -- 0x0..0x25: prologue & TLS metadata loads
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb) (hext _) (by decide) (by decide) rfl) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .r13 bTls
  have hs2 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x49#8, 0x89#8, 0xfd#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 2#64) (bs := [0x49#8, 0x89#8, 0xfd#8])
      (dst := .r13) (src := .rdi) (rb := rb1) (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rdi = bTls := hrdi
    rw [hr1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind_c hc2 hs2 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs5 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x41#8, 0x54#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x41#8, 0x54#8])
      (src := .r12) (rb := rb2) (hext _) (by decide) (by decide) rfl
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := rfl
    have hr12 : rb2.readReg64 .r12 = rb.readReg64 .r12 := rfl
    dsimp only at h; rw [hsp, hr12] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind_c hc5 hs5 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs7 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0x55#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 7#64) (bs := [0x55#8])
      (src := .rbp) (rb := rb3) (hext _) (by decide) (by decide) rfl
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp3 := rfl
    have hrbp : rb3.readReg64 .rbp = rb.readReg64 .rbp := rfl
    dsimp only at h; rw [hsp, hrbp] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind_c hc7 hs7 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rbp (bTls + 8#64)
  have hs8 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x48#8, 0x8d#8, 0x6f#8, 0x08#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0xc#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 8#64) (disp := 8#64)
      (bs := [0x48#8, 0x8d#8, 0x6f#8, 0x08#8]) (dst := .rbp) (base := .rdi) (rb := rb4)
      (hext _) (by decide) (by decide) rfl
    have hr4 : rb4.readReg64 .rdi = bTls := hrdi
    rw [hr4] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind_c hc8 hs8 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp rsp4
  have hsc : X86.Reaches cfg (base + 0xc#64)
      (X86.codeAt (base + 0xc#64) [0x53#8] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = base + 0xd#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 0xc#64) (bs := [0x53#8])
      (src := .rbx) (rb := rb5) (hext _) (by decide) (by decide) rfl
    have hsp : rb5.readReg64 .rsp - 8#64 = rsp4 := rfl
    have hrbx : rb5.readReg64 .rbx = rb.readReg64 .rbx := rfl
    dsimp only at h; rw [hsp, hrbx] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind_c hcc hsc (by sep_perm) ?_
  let rb7 := (rb6.writeReg64 .rsp rsp5).setRFlags (computeSub .Q64 rsp4 8#64 false rb.rflags.df).2
  have hsd : X86.Reaches cfg (base + 0xd#64)
      (X86.codeAt (base + 0xd#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 0xd#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb6) (hext _) (by decide) (by decide) rfl
    have hsp : rb6.readReg64 .rsp = rsp4 := rfl
    have h6df : rb6.rflags.df = rb.rflags.df := rfl
    dsimp only at h; rw [hsp, h6df] at h; simpa [rb7, rsp5, bv64_add_ofNat] using h
  refine step_bind_c hcd hsd (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rax (BitVec.ofNat 64 (0xe0 + memsz))
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] ∗ X86.regsOwn rb7 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz)))
      (fun pc' => ⌜pc' = base + 0x18#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x18#64) .full (BitVec.ofNat 64 (0xe0 + memsz))) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x11#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb7) (q := .full)
      (v := BitVec.ofNat 64 (0xe0 + memsz)) (hext _) (by simp) (by simp) (decode_mov_rax_rip a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hAW, hTgt18] at h; simpa [rb8] using h
  refine step_bind_c hc11 hs11 (by sep_perm) ?_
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
    rw [bv64_add_ofNat, hBW, hTgt20] at h; simpa [rb9] using h
  refine step_bind_c hc18 hs18 (by sep_perm) ?_
  let rb10 := rb9.writeReg64 .rbx mTls
  have hs1f : X86.Reaches cfg (base + 0x1f#64)
      (X86.codeAt (base + 0x1f#64) [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3] ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls)
      (fun pc' => ⌜pc' = base + 0x26#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (pl.symAddr "__libc" + 0x10#64) .full mTls) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x1f#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x1d#8, c0, c1, c2, c3]) (dst := .rbx) (rb := rb9) (q := .full) (v := mTls)
      (hext _) (by simp) (by simp) (decode_mov_rbx_rip c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hCW, hTgt10] at h; simpa [rb10] using h
  refine step_bind_c hc1f hs1f (by sep_perm) ?_
  -- 0x26: lea rax, [rdi + rax - 0xc8] = tp
  let rb11 := rb10.writeReg64 .rax tp
  have hs26 : X86.Reaches cfg (base + 0x26#64)
      (X86.codeAt (base + 0x26#64) [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8] ∗
        X86.regsOwn rb10)
      (fun pc' => ⌜pc' = base + 0x2e#64⌝ ∗ X86.regsOwn rb11) := by
    have h := step_lea_sib (cfg := cfg) (pc := base + 0x26#64) (disp := 0xffffffffffffff38#64)
      (bs := [0x48#8, 0x8d#8, 0x84#8, 0x07#8, 0x38#8, 0xff#8, 0xff#8, 0xff#8])
      (dst := .rax) (base := .rdi) (idx := .rax) (sc := .s1) (rb := rb10)
      (hext _) (by decide) (by decide) rfl
    have h10di : rb10.readReg64 .rdi = bTls := by
      simp only [rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags_wt,
        readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hrdi]
    have h10ax : rb10.readReg64 .rax = BitVec.ofNat 64 (0xe0 + memsz) := by
      simp only [rb10, rb9, rb8, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only [Scale.shift] at h
    rw [h10di, h10ax, bv64_add_memsz_c8] at h
    simpa [rb11, tp, staticTpWithTls, bv64_add_ofNat] using h
  refine step_bind_c hc26 hs26 (by sep_perm) ?_
  -- 0x2e: neg r12 -> -8
  let rb12 := (rb11.writeReg64 .r12 (0#64 - 8#64)).setRFlags (computeSub .Q64 0#64 8#64 false rb.rflags.df).2
  have hs2e : X86.Reaches cfg (base + 0x2e#64)
      (X86.codeAt (base + 0x2e#64) [0x49#8, 0xf7#8, 0xdc#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_neg_reg64 (cfg := cfg) (pc := base + 0x2e#64) (bs := [0x49#8, 0xf7#8, 0xdc#8])
      (r := .r12) (rb := rb11) (hext _) (by decide) (by decide) rfl
    have h11_12 : rb11.readReg64 .r12 = 8#64 := by
      simp only [rb11, rb10, rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true]
    have h11_df : rb11.rflags.df = rb.rflags.df := by
      simp only [rb11, rb10, rb9, rb8, rb7, rflags_df_writeReg64_wt, rflags_df_setRFlags_wt, computeSub_df_wt]
    dsimp only at h; rw [h11_12, h11_df] at h; simpa [rb12, bv64_add_ofNat] using h
  refine step_bind_c hc2e hs2e (by sep_perm) ?_
  -- 0x31: and r12, rax -> r12 = tp
  refine step_bind_exists_pure_c hc31 (step_and_reg64_reg64 (cfg := cfg) (pc := base + 0x31#64)
    (bs := [0x49#8, 0x21#8, 0xc4#8]) (dst := .r12) (src := .rax) (rb := rb12)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) fun rb13 hag13 => ?_
  have hr13_12 : rb13.readReg64 .r12 = tp := by
    rw [agreeExcept_af_regs hag13]
    have h12_12 : rb12.readReg64 .r12 = 0#64 - 8#64 := by
      simp only [rb12, readReg64_setRFlags_wt, readReg64_writeReg64_self]
    have h12_ax : rb12.readReg64 .rax = tp := by
      simp only [rb12, rb11, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [readReg64_setRFlags_wt, readReg64_writeReg64_self, h12_12, h12_ax]
    exact bv64_align8_staticTpWithTls bTls memsz hpl.builtin_tls_align8 hm8
  have hr13_bx : rb13.readReg64 .rbx = mTls := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, readReg64_setRFlags_wt, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_bp : rb13.readReg64 .rbp = bTls + 8#64 := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_13 : rb13.readReg64 .r13 = bTls := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_sp : rb13.readReg64 .rsp = rsp5 := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_14 : rb13.readReg64 .r14 = rb.readReg64 .r14 := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_15 : rb13.readReg64 .r15 = rb.readReg64 .r15 := by
    rw [agreeExcept_af_regs hag13]
    simp only [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_setRFlags_wt,
      readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  have hr13_df : rb13.rflags.df = rb.rflags.df := by
    rw [agreeExcept_af_df hag13]
    simp only [rb12, rflags_df_setRFlags_wt, computeSub_df_wt, computeLogicFlags]
  -- 0x34..0x7e: loop & epilogue (drop consumed __libc+0x10/0x18/0x20 slots first)
  rw [bv64_add_ofNat]
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded memcpyAtom pl ∗ X86.regsOwn rb13 ∗
            X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
            X86.ptsToUninit rsp6 8 ∗ X86.ptsToUninit rsp5 8 ∗
            X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
            X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 0x28#64) .full 1#64 ∗
            X86.ptsToU64 mTls .full 0#64 ∗
            X86.ptsToU64 (mTls + 8#64) .full tdataVaddr ∗
            X86.ptsToU64 (mTls + 0x10#64) .full (BitVec.ofNat 64 tdataBytes.length) ∗
            X86.ptsToU64 (mTls + 0x28#64) .full (BitVec.ofNat 64 memsz) ∗
            X86.ptsToU64 bTls .full 0#64 ∗
            X86.ptsToU64 (bTls + 8#64) .full 0#64 ∗
            X86.ptsTo (bTls + 0x18#64) .full (List.replicate tdataBytes.length 0#8) ∗
            X86.ptsToU64 (tp + 8#64) .full 0#64 ∗
            X86.ptsTo tdataVaddr .discarded tdataBytes) ∗ _))
    (X86.sepConj_elim_left _ _))
    (copy_tls_wt_loop (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl) hpl
      (rb := rb) (rb13 := rb13) (retAddr := retAddr) (tdataVaddr := tdataVaddr)
      (cap := cap) (memsz := memsz) (slice := slice) (tdataBytes := tdataBytes)
      halign hdf hcap hcapRsp h264 hflLe hm70 hsrcLim
      hr13_12 hr13_bx hr13_bp hr13_13 hr13_sp hr13_14 hr13_15 hr13_df
      (by rw [hMW]; exact hTgtMemcpy) (by rw [hDW]; exact hTgt28)
      hc34 hc37 hc39 hc3c hc40 hc43 hc47 hc4b hc4f hc53 hc57 hc5c hc5f
      hc61 hc68 hc6c hc6f hc74 hc78 hc79 hc7a hc7c hc7e)

end VerifiedLibraries.MuslRustX86

end
