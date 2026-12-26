/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Generated.RyuCliMainX86Atoms
public import CaseStudies.Ryu.Proofs.X86.RoTables
public import CaseStudies.Ryu.Proofs.X86.MainLoop

import CaseStudies.Ryu.Proofs.X86.MainSteps
import CaseStudies.Ryu.Proofs.X86.MainHelpers

/-!
# ProofLib V5 Proof of `main` (`CaseStudies.Ryu.Proofs.X86.Main`)

Verifies `mainAtom` (`ryu_cli.c`) over arbitrary `pl : LinkPlacement`, parameterized over
abstract `read`, `write`, `ryu_format_f64`, and `ryu_format_f32` `FnSpecAt` contracts
(with `read` and `write` matching `VerifiedLibraries.MuslX86` by `rfl`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AtomSep (Dfrac)
open _root_.X86 (X86Regs X86_USER_VA_LIMIT Reg64 XmmReg OpSize AluOp CondCode RFlagsMask
  MemAddr baseDispAddr)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded codeAtomRealizesSlice)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

/-! ## 1. Public Contracts -/

public section

/-- V4 contract for `main()`: streams tagged `f64`/`f32` records from `stdin` to `stdout`. -/
@[expose] def ryuCliMainSpec (stdin oldOut : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun _ => X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut
  post := fun _ rets =>
    let (ok, expected) := evalRyuStream stdin
    ∃ₛ rem : List (BitVec 8),
      ⌜rets = [.int .w64 (if ok then 0#64 else 1#64)] ∧ (ok = true → rem = [])⌝ ∗
      X86.stdinOwn rem ∗ X86.stdoutOwn (oldOut ++ expected)

/-- ABI `FnSpec` for `main()` (`sysv6Cc`, `stackNeed := 208`). -/
@[expose] def ryuCliMainFnSpec (stdin oldOut : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysv6Cc, stackNeed := 208, tls := tls, spec := ryuCliMainSpec stdin oldOut }

end

private theorem list_ge8 {α : Type} {xs : List α} (h : 8 ≤ xs.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 tail, xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | (simp at h; done) | exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, tail, rfl⟩

private theorem list_ge4 {α : Type} {xs : List α} (h : 4 ≤ xs.length) :
    ∃ b0 b1 b2 b3 tail, xs = b0 :: b1 :: b2 :: b3 :: tail := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩⟩ <;>
    first | (simp at h; done) | exact ⟨b0, b1, b2, b3, tail, rfl⟩

/-! ## 2. Main Theorem (`main_fnSpecAt`) -/

/-- `mainAtom` satisfies `ryuCliMainFnSpec` for any placement `pl : LinkPlacement`,
    parameterized over abstract `read`, `write`, `ryu_format_f64`, and `ryu_format_f32`
    `FnSpecAt` contracts. -/
public theorem main_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stdin oldOut : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hWriteDef : pl.isUndefWeakTarget (.sym "write" false) = false)
    (hF64Def : pl.isUndefWeakTarget (.sym "ryu_format_f64" false) = false)
    (hF32Def : pl.isUndefWeakTarget (.sym "ryu_format_f32" false) = false)
    (hRead : ∀ buf bufLen rem,
      FnSpecAt runCfg (pl.symAddr "read") ctx (readStdinUninitFnSpec buf bufLen rem))
    (hWrite : ∀ buf q bufBs out',
      FnSpecAt runCfg (pl.symAddr "write") ctx (writeStdoutFnSpec buf q bufBs out'))
    (hF64 : ∀ x buf0,
      FnSpecAt runCfg (pl.symAddr "ryu_format_f64") ctx (ryuFormatF64FnSpec x buf0))
    (hF32 : ∀ x buf0,
      FnSpecAt runCfg (pl.symAddr "ryu_format_f32") ctx (ryuFormatF32FnSpec x buf0)) :
    FnSpecAt runCfg (pl.atomAddr mainAtom.id) ctx (ryuCliMainFnSpec stdin oldOut) := by
  intro rb0 retAddr cap hAlign0 hDf0 hCap0
  let base := pl.atomAddr mainAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let rbp := rsp0 - 8#64
  let rspF := rbp - 80#64
  have hRspF_eq : rspF = rsp0 - 88#64 := by dsimp only [rspF, rbp]; bv_omega
  refine X86.Reaches.mono_pre
    (P' := (CodeAtomLoaded mainAtom pl ∗ ctx) ∗
      (X86.regsOwn rb0 ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗
        X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut))
    (by
      have h1 : ctx ⊢ (CodeAtomLoaded mainAtom pl ∗ ctx) := pers_extract hCode
      refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
      dsimp only [ryuCliMainFnSpec, ryuCliMainSpec, tlsRes, ProofLib.X86.V4.x86V4Arch, X86.retSlot]
      rw [X86.emp_sepConj]; sep_perm) ?_
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  change X86.Reaches runCfg base
    (((∃ₛ slice : List (BitVec 8), ⌜codeAtomRealizesSlice mainAtom pl slice = true⌝ ∗ X86.codeAt base slice) ∗ ctx) ∗ _) _
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun linkedBytes => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜codeAtomRealizesSlice mainAtom pl linkedBytes = true⌝ ∗
      (X86.stackBytes rsp0 cap ∗
        ((X86.codeAt base linkedBytes ∗ ctx) ∗ X86.regsOwn rb0 ∗
          X86.ptsToU64 rsp0 .full retAddr ∗ X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut))) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hReal => ?_
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  refine reaches_extract_pure (X86.stackBytes_length_le rsp0 cap) fun hCap64 => ?_
  have hCapGe88 : 88 ≤ cap := by dsimp only [ryuCliMainFnSpec] at hCap0; omega
  have hRemCap : 120 ≤ cap - 88 := by dsimp only [ryuCliMainFnSpec] at hCap0; omega
  refine X86.Reaches.mono_pre
    (P' := X86.stackBytes rspF (cap - 88) ∗
      (X86.ptsToUninit rspF 88 ∗ C ∗ X86.regsOwn rb0 ∗ X86.ptsToU64 rsp0 .full retAddr ∗
        X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut))
    (by rw [X86.stackBytes_split_eq hCapGe88 hCap64, ← hRspF_eq]; dsimp only [C]; sep_perm) ?_
  refine reaches_extract_pure (X86.stackBytes_va_bound (by omega : 0 < cap - 88)) fun hLowVa => ?_
  refine X86.Reaches.mono_pre
    (P' := X86.ptsToUninit rspF 88 ∗
      (X86.stackBytes rspF (cap - 88) ∗ C ∗ X86.regsOwn rb0 ∗ X86.ptsToU64 rsp0 .full retAddr ∗
        X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut)) (by sep_perm) ?_
  refine reaches_extract_pure (X86.ptsToUninit_va_bound (by omega : 0 < 88)) fun hFrameVa => ?_
  have hLim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  have hRspF_toNat : rspF.toNat + 88 ≤ X86_USER_VA_LIMIT.toNat := hFrameVa
  have hRspF_ge8 : 8 ≤ rspF.toNat := by
    have h1 : (rspF - BitVec.ofNat 64 (cap - 88)).toNat + (cap - 88) ≤ X86_USER_VA_LIMIT.toNat := hLowVa
    have hEq : (rspF - BitVec.ofNat 64 (cap - 88)) + BitVec.ofNat 64 (cap - 88) = rspF := by bv_omega
    have h2 : ((rspF - BitVec.ofNat 64 (cap - 88)) + BitVec.ofNat 64 (cap - 88)).toNat =
        (rspF - BitVec.ofNat 64 (cap - 88)).toNat + (cap - 88) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap - 88 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rspF - BitVec.ofNat 64 (cap - 88)).toNat + (cap - 88) < 2 ^ 64)]
    rw [hEq] at h2; omega
  have hRspF_align : X86.rspAligned16 rspF := by rw [hRspF_eq]; exact rspAligned16_sub_88 hAlign0
  have hBufVa : (rbp - 80#64).toNat + 24 ≤ X86_USER_VA_LIMIT.toNat := by dsimp only [rspF] at hRspF_toNat; omega
  have hRawVa : (rbp - 56#64).toNat + 8 ≤ X86_USER_VA_LIMIT.toNat := by
    have : (rbp - 56#64).toNat = rspF.toNat + 24 := by
      have : rbp - 56#64 = rspF + 24#64 := by dsimp only [rspF]; bv_omega
      rw [this, BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : rspF.toNat + 24 < 2 ^ 64)]
    omega
  have hTagVa : (rbp - 42#64).toNat + 1 ≤ X86_USER_VA_LIMIT.toNat := by
    have : (rbp - 42#64).toNat = rspF.toNat + 38 := by
      have : rbp - 42#64 = rspF + 38#64 := by dsimp only [rspF]; bv_omega
      rw [this, BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : rspF.toNat + 38 < 2 ^ 64)]
    omega
  have hNlVa : (rbp - 41#64).toNat + 1 ≤ X86_USER_VA_LIMIT.toNat := by
    have : (rbp - 41#64).toNat = rspF.toNat + 39 := by
      have : rbp - 41#64 = rspF + 39#64 := by dsimp only [rspF]; bv_omega
      rw [this, BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : rspF.toNat + 39 < 2 ^ 64)]
    omega
  have hSlice : ∀ off len bs,
      sliceHasNoReloc mainAtom.relocs off len = true →
      (mainAtom.bytes.drop off).take len = bs → off + len ≤ mainAtom.bytes.length →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off len bs h1 h2 h3 => main_code_slice off len bs hReal h1 h2 h3
  rw [show rspF = rbp - 80#64 from rfl, stack88_carve rbp]
  refine X86.Reaches.mono_pre
    (P' := X86.ptsToUninit (rbp - 80#64) 24 ∗
      (X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 48#64) 6 ∗
       X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗
       X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗
       X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗
       X86.ptsToUninit (rbp - 8#64) 8 ∗ X86.ptsToUninit rbp 8 ∗
       X86.stackBytes rspF (cap - 88) ∗ C ∗ X86.regsOwn rb0 ∗
       X86.ptsToU64 rsp0 .full retAddr ∗ X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut)) (by sep_perm) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo (rbp - 80#64) 24 fun bufInit hBufInitLen => ?_
  let vP := rb0.readReg64 .rbp; let v15 := rb0.readReg64 .r15; let v14 := rb0.readReg64 .r14
  let v13 := rb0.readReg64 .r13; let v12 := rb0.readReg64 .r12; let vB := rb0.readReg64 .rbx
  let Saved : X86.SepProp :=
    X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
    X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
    X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
    X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr
  let Post : BitVec 64 → X86.SepProp := fun pc' =>
    ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
      (ryuCliMainSpec stdin oldOut).post (readCallConvArgs sysv6Cc rb0) (readCallConvRets sysv6Cc rb')
  have hEpilogue : ∀ (rb : X86Regs) (bufBs remOut : List (BitVec 8)) (code : BitVec 64),
      rb.readReg64 .rsp = rspF → rb.readReg64 .r12 = code →
      (code.truncate 32).zeroExtend 64 = code → rb.rflags.df = false → bufBs.length = 24 →
      code = (if (evalRyuStream stdin).1 then 0#64 else 1#64) →
      ((evalRyuStream stdin).1 = true → remOut = []) →
      X86.Reaches runCfg (base + 0x158#64)
        (X86.regsOwn rb ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
          X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.stdinOwn remOut ∗ X86.stdoutOwn (oldOut ++ (evalRyuStream stdin).2) ∗ Saved) Post := by
    intro rb bufBs remOut code hRsp hR12 hCode32 hDf hBufLen hExit hOkRem
    refine X86.Reaches.mono_pre (P' := X86.regsOwn rb ∗ (X86.codeAt base linkedBytes ∗ ctx) ∗
      X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗
      X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
      X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
      X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
      X86.ptsToU64 (rbp - 40#64) .full vB ∗ X86.ptsToU64 (rbp - 32#64) .full v12 ∗
      X86.ptsToU64 (rbp - 24#64) .full v13 ∗ X86.ptsToU64 (rbp - 16#64) .full v14 ∗
      X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗
      X86.ptsToU64 rsp0 .full retAddr ∗ (X86.stdinOwn remOut ∗ X86.stdoutOwn (oldOut ++ (evalRyuStream stdin).2)))
      (by rw [← hRspF_eq]; dsimp only [C, Saved]; sep_perm) ?_
    refine main_epilogue hReal hNoExt hDf0 hCapGe88 hCap64 (hRsp.trans hRspF_eq) hR12 hCode32 hDf hBufLen
      fun rbEnd hRaxEnd hPresEnd => ?_
    have hRets : readCallConvRets sysv6Cc rbEnd = [.int .w64 (if (evalRyuStream stdin).1 then 0#64 else 1#64)] := by
      simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, hRaxEnd, hExit]
    refine X86.Entails.trans (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
      (X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rbEnd)))
    refine X86.pure_sepConj_intro_left hPresEnd ?_
    dsimp only [ryuCliMainSpec]; rw [hRets]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepExists_intro _ remOut))))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left ⟨rfl, hOkRem⟩ X86.Entails.rfl))))
    sep_perm
  have hLoop : ∀ (n : Nat) (rem curOut bufBs : List (BitVec 8)) (rb : X86Regs),
      rem.length ≤ n →
      curOut ++ (evalRyuStream rem).2 = oldOut ++ (evalRyuStream stdin).2 →
      (evalRyuStream rem).1 = (evalRyuStream stdin).1 →
      bufBs.length = 24 →
      rb.readReg64 .rsp = rspF → rb.readReg64 .rbp = rbp →
      rb.readReg64 .rbx = rbp - 42#64 → rb.rflags.df = false →
      X86.Reaches runCfg (base + 0x19#64)
        (X86.regsOwn rb ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
          X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.stdinOwn rem ∗ X86.stdoutOwn curOut ∗ Saved) Post := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rem curOut bufBs rb hLen hOut hOk hBufLen hRsp hRbp hRbx hDf
      refine reaches_step_det (hSlice 0x19 5 [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
        (step_mov_imm32 (dst := .rdx) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
      refine reaches_step_ex (hSlice 0x1e 2 [0x31#8, 0xff#8] (by decide) (by decide +kernel) (by decide +kernel))
        (step_xor_self32 (dst := .rdi) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb1 hrb1 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
      refine reaches_step_det (hSlice 0x20 3 [0x48#8, 0x89#8, 0xde#8] (by decide) (by decide +kernel) (by decide +kernel))
        (step_mov_rr64 (dst := .rsi) (src := .rbx) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
      have hrb1_rsp : rb1.readReg64 .rsp = rspF := by rw [regs_get_eq hrb1.1]; simp [hRsp]
      have hrb1_rbp : rb1.readReg64 .rbp = rbp := by rw [regs_get_eq hrb1.1]; simp [hRbp]
      have hrb1_rbx : rb1.readReg64 .rbx = rbp - 42#64 := by rw [regs_get_eq hrb1.1]; simp [hRbx]
      have hrb1_rdx : rb1.readReg64 .rdx = 1#64 := by rw [regs_get_eq hrb1.1]; simp
      have hrb1_rdi : rb1.readReg64 .rdi = 0#64 := by rw [regs_get_eq hrb1.1]; simp
      have hrb1_df : rb1.rflags.df = false := by rw [hrb1.2.2, rflags_writeReg64, hDf]
      let rb1s := rb1.writeReg64 .rsi (rb1.readReg64 .rbx)
      have h1s_rsp : rb1s.readReg64 .rsp = rspF := by simp [rb1s, hrb1_rsp]
      have h1s_rbp : rb1s.readReg64 .rbp = rbp := by simp [rb1s, hrb1_rbp]
      have h1s_rbx : rb1s.readReg64 .rbx = rbp - 42#64 := by simp [rb1s, hrb1_rbx]
      have h1s_df : rb1s.rflags.df = false := by rw [rflags_writeReg64, hrb1_df]
      have hPreTag : (X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.stdinOwn rem) ⊢
          (readStdinUninitFnSpec (rbp - 42#64) 1 rem).spec.pre (readCallConvArgs sysv6Cc rb1s) := by
        simp only [rb1s, readStdinUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, List.map_cons, List.map_nil,
          x86LocEnv, readReg64_writeReg64, reduceCtorEq, ↓reduceIte, hrb1_rdi, hrb1_rbx, hrb1_rdx]
        exact X86.pure_sepConj_intro_left ⟨rfl, trivial, rfl, by decide, hTagVa⟩ X86.Entails.rfl
      refine X86.Reaches.mono_pre
        (P' := X86.regsOwn rb1s ∗ X86.stackBytes (rb1s.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
          (readStdinUninitFnSpec (rbp - 42#64) 1 rem).spec.pre (readCallConvArgs sysv6Cc rb1s) ∗
          C ∗ (X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
            X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ Saved))
        (by
          rw [h1s_rsp]; dsimp only [tlsRes, C, base]
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_left _ hPreTag))))
          rw [X86.emp_sepConj]; sep_perm) ?_
      refine reaches_call_plt32 hReal hNoExt (by decide +kernel) (by decide) (by decide) hReadDef rfl sysv6_rsp_not_arg
        (by rw [h1s_rsp]; exact hRspF_align) (by rw [h1s_rsp]; exact hRspF_ge8) h1s_df
        (by dsimp only [readStdinUninitFnSpec]; omega) (hRead (rbp - 42#64) 1 rem) fun rb2 hRsp2 hPres2 => ?_
      have hRsp2' : rb2.readReg64 .rsp = rspF := hRsp2.trans h1s_rsp
      have hRbp2' : rb2.readReg64 .rbp = rbp := (sysvPres_reg hPres2 sysv6_pres_rbp).trans h1s_rbp
      have hRbx2' : rb2.readReg64 .rbx = rbp - 42#64 := (sysvPres_reg hPres2 sysv6_pres_rbx).trans h1s_rbx
      have hDf2' : rb2.rflags.df = false := hPres2.2.1.trans h1s_df
      cases rem with
      | nil =>
        simp only [evalRyuStream, List.append_nil] at hOut hOk
        refine X86.Reaches.mono_pre
          (P' := ⌜readCallConvRets sysv6Cc rb2 = [.int .w64 0#64]⌝ ∗
            (X86.regsOwn rb2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
              X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
              X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
              X86.stdinOwn [] ∗ X86.stdoutOwn curOut ∗ Saved))
          (by
            rw [h1s_rsp]; simp only [readStdinUninitFnSpec, List.length_nil, Nat.min_zero, List.take_zero,
              X86.ptsTo_nil, BitVec.add_zero, Nat.sub_zero, List.drop_zero, C, base]
            rw [X86.emp_sepConj]; sep_perm) ?_
        refine X86.Reaches.pure_left fun hRet2 => ?_
        have hRax2 : rb2.readReg64 .rax = 0#64 := ret_rax_eq hRet2
        refine reaches_step_ex (hSlice 0x28 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_test_self64 (r := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb3 hrb3 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        refine reaches_step_det (hSlice 0x2b 6 [0x0f#8, 0x84#8, 0x24#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_jcc (cc := .e) (disp := 0x124#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
        have hJe : X86.evalCond .e rb3.rflags = true := by simp [X86.evalCond, hrb3.2.2.2.1, hRax2]
        simp only [hJe, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x155 (by decide)]
        refine reaches_step_ex (hSlice 0x155 3 [0x45#8, 0x31#8, 0xe4#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_xor_self32 (dst := .r12) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb4 hrb4 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        rw [hOut]
        exact hEpilogue rb4 bufBs [] 0#64
          (by rw [regs_get_eq hrb4.1]; simp [regs_get_eq hrb3.1, hRsp2'])
          (by rw [regs_get_eq hrb4.1]; simp) rfl
          (by rw [hrb4.2.2, hrb3.2.2.1, hDf2']) hBufLen (by rw [← hOk]; rfl) (fun _ => rfl)
      | cons tag rest =>
        have hWriteAndLoop : ∀ (rbW : X86Regs) (ptr : BitVec 64) (dq : Dfrac)
            (outBs buf1 remNext : List (BitVec 8)),
            remNext.length < n →
            (curOut ++ outBs ++ [0x0a#8]) ++ (evalRyuStream remNext).2 = oldOut ++ (evalRyuStream stdin).2 →
            (evalRyuStream remNext).1 = (evalRyuStream stdin).1 →
            buf1.length = 24 → outBs.length ≤ 24 →
            ptr.toNat + outBs.length ≤ X86_USER_VA_LIMIT.toNat →
            rbW.readReg64 .rsp = rspF → rbW.readReg64 .rbp = rbp →
            rbW.readReg64 .rbx = rbp - 42#64 → rbW.readReg64 .rax = ptr →
            rbW.readReg64 .rdx = BitVec.ofNat 64 outBs.length → rbW.rflags.df = false →
            X86.Reaches runCfg (base + 0xee#64)
              (X86.regsOwn rbW ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                X86.ptsTo ptr dq outBs ∗ (X86.ptsTo ptr dq outBs -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
                X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn remNext ∗ X86.stdoutOwn curOut ∗ Saved) Post := by
          intro rbW ptr dq outBs buf1 remNext hLenN hOutN hOkN hBuf1Len hOutLe hPtrVa
            hRspW hRbpW hRbxW hRaxW hRdxW hDfW
          refine X86.Reaches.mono_pre
            (P' := X86.regsOwn rbW ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
              X86.ptsTo ptr dq outBs ∗ (X86.ptsTo ptr dq outBs -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
              X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗
              (X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.stdinOwn remNext ∗ Saved))
            (by sep_perm) ?_
          refine main_write_and_loop hReal hNoExt hWriteDef hWrite hRspF_align hRspF_ge8 hRemCap hNlVa
            hOutLe hPtrVa hRspW hRbpW hRbxW hRaxW hRdxW hDfW fun rbN hRspN hRbpN hRbxN hDfN => ?_
          refine X86.Reaches.mono_pre
            (P' := X86.regsOwn rbN ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
              X86.ptsTo (rbp - 80#64) .full buf1 ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
              X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
              X86.stdinOwn remNext ∗ X86.stdoutOwn (curOut ++ outBs ++ [0x0a#8]) ∗ Saved)
            (by dsimp only [C, base]; sep_perm) ?_
          exact ih remNext.length hLenN remNext (curOut ++ outBs ++ [0x0a#8]) buf1 rbN (Nat.le_refl _)
            hOutN hOkN hBuf1Len hRspN hRbpN hRbxN hDfN
        refine X86.Reaches.mono_pre
          (P' := ⌜readCallConvRets sysv6Cc rb2 = [.int .w64 1#64]⌝ ∗
            (X86.regsOwn rb2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
              X86.ptsTo (rbp - 42#64) .full [tag] ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗
              X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
              X86.stdinOwn rest ∗ X86.stdoutOwn curOut ∗ Saved))
          (by
            have hMin1 : Nat.min 1 (tag :: rest).length = 1 := by simp
            rw [h1s_rsp]; simp only [readStdinUninitFnSpec, hMin1, List.take_succ_cons, List.take_zero,
              Nat.sub_self, X86.ptsToUninit_zero, List.drop_succ_cons, List.drop_zero, C, base]
            rw [X86.emp_sepConj]; sep_perm) ?_
        refine X86.Reaches.pure_left fun hRet2 => ?_
        have hRax2 : rb2.readReg64 .rax = 1#64 := ret_rax_eq hRet2
        refine reaches_step_ex (hSlice 0x28 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_test_self64 (r := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb3 hrb3 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        refine reaches_step_det (hSlice 0x2b 6 [0x0f#8, 0x84#8, 0x24#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_jcc (cc := .e) (disp := 0x124#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
        have hJeF : X86.evalCond .e rb3.rflags = false := by simp [X86.evalCond, hrb3.2.2.2.1, hRax2]
        simp only [hJeF, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        refine reaches_step_det (hSlice 0x31 6 [0x41#8, 0xbc#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_mov_imm32 (dst := .r12) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        refine reaches_step_det (hSlice 0x37 6 [0x0f#8, 0x88#8, 0x1b#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_jcc (cc := .s) (disp := 0x11b#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
        have hJsF : X86.evalCond .s (rb3.writeReg64 .r12 ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).rflags = false := by
          rw [rflags_writeReg64]; simp [X86.evalCond, hrb3.2.2.2.2.1, hRax2]
        simp only [hJsF, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        let rb3r := rb3.writeReg64 .r12 ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
        let rb3t := rb3r.writeReg64 .rax (tag.zeroExtend 64)
        have h3r_rsp : rb3r.readReg64 .rsp = rspF := by simp [rb3r, regs_get_eq hrb3.1, hRsp2']
        have h3r_rbp : rb3r.readReg64 .rbp = rbp := by simp [rb3r, regs_get_eq hrb3.1, hRbp2']
        have h3r_rbx : rb3r.readReg64 .rbx = rbp - 42#64 := by simp [rb3r, regs_get_eq hrb3.1, hRbx2']
        have h3r_r12 : rb3r.readReg64 .r12 = 1#64 := by simp [rb3r]
        have h3r_df : rb3r.rflags.df = false := by rw [rflags_writeReg64, hrb3.2.2.1, hDf2']
        refine X86.Reaches.mono_pre
          (P' := X86.regsOwn rb3r ∗ X86.ptsTo (rbp - 42#64) .full [tag] ∗ C ∗
            (X86.stackBytes rspF (cap - 88) ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
             X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn rest ∗ X86.stdoutOwn curOut ∗ Saved)) (by sep_perm) ?_
        refine reaches_step_mem (hSlice 0x3d 4 [0x0f#8, 0xb6#8, 0x45#8, 0xd6#8] (by decide) (by decide +kernel) (by decide +kernel))
          (by
            have h := step_movzx8_load (pc := base + 0x3d#64) (bs := [0x0f#8, 0xb6#8, 0x45#8, 0xd6#8])
              (dst := .rax) (base := .rbp) (disp := 0xffffffffffffffd6#64) (rb := rb3r) (q := .full) (b := tag)
              (hNoExt _) (by decide) (by decide) (by decide +kernel)
            dsimp only at h
            have hSub42 : rbp + 0xffffffffffffffd6#64 = rbp - 42#64 := (BitVec.sub_eq_add_neg rbp 42#64).symm
            rwa [h3r_rbp, hSub42] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        have h3t_rsp : rb3t.readReg64 .rsp = rspF := by simp [rb3t, h3r_rsp]
        have h3t_rbp : rb3t.readReg64 .rbp = rbp := by simp [rb3t, h3r_rbp]
        have h3t_rbx : rb3t.readReg64 .rbx = rbp - 42#64 := by simp [rb3t, h3r_rbx]
        have h3t_r12 : rb3t.readReg64 .r12 = 1#64 := by simp [rb3t, h3r_r12]
        have h3t_rax : rb3t.readReg64 .rax = tag.zeroExtend 64 := by simp [rb3t]
        have h3t_df : rb3t.rflags.df = false := by rw [rflags_writeReg64, h3r_df]
        refine X86.Reaches.mono_pre
          (P' := X86.ptsTo (rbp - 42#64) .full [tag] ∗
            (X86.regsOwn rb3t ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
             X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
             X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn rest ∗ X86.stdoutOwn curOut ∗ Saved))
          (by dsimp only [rb3t]; sep_perm) ?_
        refine reaches_reuninit_ptsTo ?_
        refine X86.Reaches.mono_pre
          (P' := X86.regsOwn rb3t ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
            X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
            X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
            X86.stdinOwn rest ∗ X86.stdoutOwn curOut ∗ Saved) (by sep_perm) ?_
        refine reaches_step_det (hSlice 0x41 3 [0x83#8, 0xf8#8, 0x64#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_cmp_imm32 (r := .rax) (imm := 0x64#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
        refine reaches_step_det (hSlice 0x44 2 [0x74#8, 0x4a#8] (by decide) (by decide +kernel) (by decide +kernel))
          (step_jcc (cc := .e) (disp := 0x4a#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
        have hCmpD : X86.evalCond .e (X86.computeSub .D32 (((rb3t.readReg64 .rax).truncate 32).zeroExtend 64)
            (0x64#64 &&& X86.opSizeMask .D32) false rb3t.rflags.df).2 = decide (tag = 0x64#8) := by
          rw [h3t_rax, evalCond_eq_sub32_byte tag 0x64#64 (by decide)]
          by_cases h : tag = 0x64#8
          · subst h; decide
          · have : tag.toNat ≠ 0x64 := fun heq => h (BitVec.eq_of_toNat_eq heq); simp [h, this]
        simp only [hCmpD]
        by_cases hTagD : tag = 0x64#8
        · -- 'd' record (f64): jump to 0x90
          simp only [hTagD, decide_true, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x90 (by decide)]
          refine reaches_step_ex (hSlice 0x90 3 [0x45#8, 0x31#8, 0xf6#8] (by decide) (by decide +kernel) (by decide +kernel))
            (step_xor_self32 (dst := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rbD1 hrbD1 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
          refine reaches_step_det (hSlice 0x93 10 [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
            (step_nop (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
          refine reaches_step_det (hSlice 0x9d 3 [0x0f#8, 0x1f#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
            (step_nop (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
          refine X86.Reaches.mono_pre
            (P' := X86.regsOwn rbD1 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
              X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 0) (8 - 0) ∗ X86.stdinOwn rest ∗
              (X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
               X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ Saved))
            (by simp only [BitVec.add_zero, Nat.sub_zero]; sep_perm) ?_
          refine main_read_payload_step hReal hNoExt hReadDef hRead hRspF_align hRspF_ge8 hRemCap hRawVa hLim64
            0xa0 8 0x08#8 0x2a#8 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) 0 (by omega) rest rbD1 _
            (by rw [regs_get_eq hrbD1.1]; simp [h3t_rsp])
            (by rw [regs_get_eq hrbD1.1]; simp [h3t_rbp])
            (by rw [regs_get_eq hrbD1.1]; simp [h3t_rbx])
            (by rw [regs_get_eq hrbD1.1]; simp [h3t_r12])
            (by rw [regs_get_eq hrbD1.1]; simp)
            (by rw [hrbD1.2.2]; simpa [X86.computeSub] using h3t_df)
            fun rbD2 hD2_rsp hD2_rbp hD2_rbx hD2_r12 hD2_r14 hD2_df => ?_
          by_cases hD8 : 8 ≤ rest.length
          · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, tail, rfl⟩ := list_ge8 hD8
            have hk8 : Nat.min (8 - 0) (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail).length = 8 := by simp
            simp only [hk8, show 0 < 8 by omega, ↓reduceIte, Nat.zero_add, Nat.sub_self, X86.ptsToUninit_zero,
              BitVec.add_zero, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at *
            refine reaches_step_det (hSlice 0xa0 4 [0x49#8, 0x83#8, 0xfe#8, 0x07#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_cmp_imm64 (r := .r14) (imm := 7#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            refine reaches_step_det (hSlice 0xa4 2 [0x77#8, 0x2a#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_jcc (cc := .a) (disp := 0x2a#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
            have hJa8 : X86.evalCond .a (X86.computeSub .Q64 (rbD2.readReg64 .r14) 7#64 false rbD2.rflags.df).2 = true := by
              rw [evalCond_a_sub64, hD2_r14]; decide
            simp only [hJa8, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0xd0 (by decide)]
            let rawBs := [b0, b1, b2, b3, b4, b5, b6, b7]
            let rbD2c : X86Regs := { rbD2 with rflags := (X86.computeSub .Q64 (rbD2.readReg64 .r14) 7#64 false rbD2.rflags.df).2 }
            let x64 := u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7
            let rbD2m := rbD2c.writeXmm .xmm0 (x64.zeroExtend 128)
            let rbD2a := rbD2m.writeReg64 .rdi (rbp - 80#64)
            have hD2a_rsp : rbD2a.readReg64 .rsp = rspF := by simp [rbD2a, rbD2m, rbD2c, hD2_rsp]
            have hD2a_rbp : rbD2a.readReg64 .rbp = rbp := by simp [rbD2a, rbD2m, rbD2c, hD2_rbp]
            have hD2a_rbx : rbD2a.readReg64 .rbx = rbp - 42#64 := by simp [rbD2a, rbD2m, rbD2c, hD2_rbx]
            have hD2a_df : rbD2a.rflags.df = false := by
              rw [rflags_writeReg64, rflags_writeXmm]; simpa [rbD2c, X86.computeSub] using hD2_df
            refine X86.Reaches.mono_pre (P' := X86.regsOwn rbD2c ∗ X86.ptsTo (rbp - 56#64) .full rawBs ∗ C ∗
              (X86.stackBytes rspF (cap - 88) ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
               X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
              (by dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
            refine reaches_step_mem (hSlice 0xd0 5 [0xf2#8, 0x0f#8, 0x10#8, 0x45#8, 0xc8#8] (by decide) (by decide +kernel) (by decide +kernel))
              (by
                have h := step_movsd_load (pc := base + 0xd0#64) (bs := [0xf2#8, 0x0f#8, 0x10#8, 0x45#8, 0xc8#8])
                  (dst := .xmm0) (base := .rbp) (disp := 0xffffffffffffffc8#64) (rb := rbD2c) (memBs := rawBs) (q := .full)
                  (hNoExt _) (by decide) (by decide) (by decide +kernel) rfl
                dsimp only at h
                have hSub56 : rbp + 0xffffffffffffffc8#64 = rbp - 56#64 := (BitVec.sub_eq_add_neg rbp 56#64).symm
                have hRbpC : rbD2c.readReg64 .rbp = rbp := hD2_rbp
                rwa [hRbpC, hSub56, word64_le_eq] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            refine X86.Reaches.mono_pre (P' := X86.ptsTo (rbp - 56#64) .full rawBs ∗
              (X86.regsOwn rbD2m ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
               X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
               X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved)) (by sep_perm) ?_
            refine reaches_reuninit_ptsTo ?_
            refine X86.Reaches.mono_pre
              (P' := X86.regsOwn rbD2m ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved) (by sep_perm) ?_
            refine reaches_step_det (hSlice 0xd5 4 [0x48#8, 0x8d#8, 0x7d#8, 0xb0#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_lea_baseDisp (dst := .rdi) (base := .rbp) (disp := 0xffffffffffffffb0#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            have hPreF64 : X86.ptsTo (rbp - 80#64) .full bufBs ⊢
                (ryuFormatF64FnSpec x64 bufBs).spec.pre (readCallConvArgs sysvFloat1Ret2Cc rbD2a) := by
              simp only [rbD2a, rbD2m, ryuFormatF64FnSpec, ryuFormatF64Spec, readCallConvArgs, sysvFloat1Ret2Cc,
                mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
                readReg64_writeReg64, readXmm_writeReg64, readXmm_writeXmm_eq, ↓reduceIte, ryuBufferBytes]
              have hTr : (x64.zeroExtend 128).truncate 64 = x64 := by apply BitVec.eq_of_toNat_eq; simp
              exact X86.pure_sepConj_intro_left ⟨hTr, hBufLen, hBufVa⟩ X86.Entails.rfl
            refine X86.Reaches.mono_pre
              (P' := X86.regsOwn rbD2a ∗ X86.stackBytes (rbD2a.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
                (ryuFormatF64FnSpec x64 bufBs).spec.pre (readCallConvArgs sysvFloat1Ret2Cc rbD2a) ∗
                C ∗ (X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                  X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
              (by
                have hSub80 : rbp + 0xffffffffffffffb0#64 = rbp - 80#64 := (BitVec.sub_eq_add_neg rbp 80#64).symm
                have hEqA : rbD2m.writeReg64 .rdi (rbD2m.readReg64 .rbp + 0xffffffffffffffb0#64) = rbD2a := by
                  simp only [rbD2a, rbD2m, rbD2c, readReg64_writeXmm, readReg64_with_rflags, hD2_rbp, hSub80]
                rw [hEqA, hD2a_rsp]; dsimp only [tlsRes, C, base]
                refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                  (X86.sepConj_mono_left _ hPreF64))))
                rw [X86.emp_sepConj]; sep_perm) ?_
            refine reaches_call_plt32 hReal hNoExt (by decide +kernel) (by decide) (by decide) hF64Def rfl sysvF_rsp_not_arg
              (by rw [hD2a_rsp]; exact hRspF_align) (by rw [hD2a_rsp]; exact hRspF_ge8) hD2a_df
              (by dsimp only [ryuFormatF64FnSpec]; omega) (hF64 x64 bufBs) fun rbF hRspF' hPresF => ?_
            have hF_rsp : rbF.readReg64 .rsp = rspF := hRspF'.trans hD2a_rsp
            have hF_rbp : rbF.readReg64 .rbp = rbp := (sysvPres_reg hPresF sysvF_pres_rbp).trans hD2a_rbp
            have hF_rbx : rbF.readReg64 .rbx = rbp - 42#64 := (sysvPres_reg hPresF sysvF_pres_rbx).trans hD2a_rbx
            have hF_df : rbF.rflags.df = false := hPresF.2.1.trans hD2a_df
            refine X86.Reaches.mono_pre
              (P' := (∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
                ⌜buf1.length = ryuBufferBytes ∧ (rbF.readReg64 .rdx).toNat = (render64 x64).length ∧
                  (rbF.readReg64 .rdx).toNat ≤ ryuMaxF64Len ∧
                  (rbF.readReg64 .rax).toNat + (rbF.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                X86.ptsTo (rbF.readReg64 .rax) dq (render64 x64) ∗
                (X86.ptsTo (rbF.readReg64 .rax) dq (render64 x64) -∗ X86.ptsTo (rbp - 80#64) .full buf1)) ∗
                (X86.regsOwn rbF ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                  X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                  X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
              (by
                rw [hD2a_rsp]
                simp only [ryuFormatF64FnSpec, ryuFormatF64Spec, readCallConvArgs, readCallConvRets, sysvFloat1Ret2Cc,
                  mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
                  rbD2a, rbD2m, rbD2c, readReg64_writeReg64, readXmm_writeReg64, readXmm_writeXmm_eq, ↓reduceIte, C, base]
                sep_perm) ?_
            rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun dq => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun buf1 => ?_
            refine X86.Reaches.mono_pre
              (P' := ⌜buf1.length = ryuBufferBytes ∧ (rbF.readReg64 .rdx).toNat = (render64 x64).length ∧
                (rbF.readReg64 .rdx).toNat ≤ ryuMaxF64Len ∧
                (rbF.readReg64 .rax).toNat + (rbF.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                (X86.regsOwn rbF ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                  X86.ptsTo (rbF.readReg64 .rax) dq (render64 x64) ∗
                  (X86.ptsTo (rbF.readReg64 .rax) dq (render64 x64) -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
                  X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                  X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved)) (by sep_perm) ?_
            refine X86.Reaches.pure_left fun ⟨hB1, hRLen, hRMax, hRVa⟩ => ?_
            refine reaches_step_det (hSlice 0xde 2 [0xeb#8, 0x0e#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_jmp (disp := 0x0e#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0xee (by decide)]
            have hEvalD : evalRyuStream (tag :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) =
                ((evalRyuStream tail).1, render64 x64 ++ [0x0a#8] ++ (evalRyuStream tail).2) := by subst hTagD; rfl
            rw [hEvalD] at hOut hOk
            exact hWriteAndLoop rbF (rbF.readReg64 .rax) dq (render64 x64) buf1 tail
              (by simp only [List.length_cons] at hLen; omega)
              (by simpa [List.append_assoc] using hOut) hOk hB1 (by dsimp only [ryuMaxF64Len] at hRMax; omega)
              (by simpa [hRLen] using hRVa) hF_rsp hF_rbp hF_rbx rfl
              (by apply BitVec.eq_of_toNat_eq; simp [hRLen, Nat.mod_eq_of_lt (by dsimp only [ryuMaxF64Len] at hRMax; omega : (render64 x64).length < 2 ^ 64)])
              hF_df
          · have hRestLt : rest.length < 8 := by omega
            cases rest with
            | nil =>
              simp only [List.length_nil, Nat.sub_zero, Nat.min_zero, Nat.lt_irrefl, ↓reduceIte,
                Nat.add_zero, BitVec.add_zero, List.take_zero, X86.ptsTo_nil, List.drop_zero] at *
              refine reaches_step_det (hSlice 0xc5 5 [0xe9#8, 0x8e#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
                (step_jmp (disp := 0x8e#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
              dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x158 (by decide)]
              have hEvalD : evalRyuStream (tag :: []) = (false, []) := by subst hTagD; rfl
              simp only [hEvalD, List.append_nil] at hOut hOk; rw [hOut]
              refine X86.Reaches.mono_pre (P' := X86.regsOwn rbD2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                X86.stdinOwn [] ∗ X86.stdoutOwn (oldOut ++ (evalRyuStream stdin).2) ∗ Saved)
                (by dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
              exact hEpilogue rbD2 bufBs [] 1#64 hD2_rsp hD2_r12 rfl hD2_df hBufLen
                (by rw [← hOk]; rfl) (fun h => Bool.noConfusion (hOk.trans h))
            | cons b0 tail0 =>
              let k := (b0 :: tail0).length
              have hkEq : Nat.min (8 - 0) (b0 :: tail0).length = k := Nat.min_eq_right (by omega)
              have hTk : List.take k (b0 :: tail0) = b0 :: tail0 := List.take_of_length_le (Nat.le_refl _)
              have hDr : List.drop k (b0 :: tail0) = [] := List.drop_of_length_le (Nat.le_refl _)
              simp only [hkEq, show 0 < k by dsimp only [k]; simp, ↓reduceIte, Nat.zero_add,
                BitVec.add_zero, hTk, hDr] at *
              refine X86.Reaches.mono_pre
                (P' := X86.regsOwn rbD2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                  X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 k) (8 - k) ∗ X86.stdinOwn [] ∗
                  (X86.ptsTo (rbp - 56#64) .full (b0 :: tail0) ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗
                   X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ Saved))
                (by dsimp only [C, base]; sep_perm) ?_
              refine main_read_payload_step hReal hNoExt hReadDef hRead hRspF_align hRspF_ge8 hRemCap hRawVa hLim64
                0xa0 8 0x08#8 0x2a#8 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) k hRestLt [] rbD2 _
                hD2_rsp hD2_rbp hD2_rbx hD2_r12 hD2_r14 hD2_df fun rbD3 hD3_rsp _ _ hD3_r12 _ hD3_df => ?_
              simp only [List.length_nil, Nat.min_zero, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero,
                List.take_zero, X86.ptsTo_nil, List.drop_zero] at *
              refine X86.Reaches.mono_pre (P' := X86.ptsTo (rbp - 56#64) .full (b0 :: tail0) ∗
                (X86.regsOwn rbD3 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                 X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 k) (8 - k) ∗
                 X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                 X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn [] ∗ X86.stdoutOwn curOut ∗ Saved))
                (by dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
              refine reaches_reuninit_ptsTo ?_
              have hRejoin : (X86.ptsToUninit (rbp - 56#64) k ∗ X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 k) (8 - k)) =
                  X86.ptsToUninit (rbp - 56#64) 8 := by
                rw [← X86.ptsToUninit_add (by omega : k + (8 - k) ≤ 2 ^ 64), Nat.add_sub_of_le (by omega : k ≤ 8)]
              refine X86.Reaches.mono_pre
                (P' := X86.regsOwn rbD3 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                  X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                  X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                  X86.stdinOwn [] ∗ X86.stdoutOwn curOut ∗ Saved) (by rw [← hRejoin]; dsimp only [k]; sep_perm) ?_
              refine reaches_step_det (hSlice 0xc5 5 [0xe9#8, 0x8e#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
                (step_jmp (disp := 0x8e#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x158 (by decide)]
              have hEvalD : evalRyuStream (tag :: b0 :: tail0) = (false, []) := by
                subst hTagD; unfold evalRyuStream; simp only [↓reduceIte]
                cases tail0 with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 =>
                  cases t2 with | nil => rfl | cons _ t3 => cases t3 with | nil => rfl | cons _ t4 =>
                    cases t4 with | nil => rfl | cons _ t5 => cases t5 with | nil => rfl | cons _ t6 =>
                      cases t6 with | nil => rfl | cons _ _ => simp at hRestLt; omega
              simp only [hEvalD, List.append_nil] at hOut hOk; rw [hOut]
              exact hEpilogue rbD3 bufBs [] 1#64 hD3_rsp hD3_r12 rfl hD3_df hBufLen
                (by rw [← hOk]; rfl) (fun h => Bool.noConfusion (hOk.trans h))
        · -- tag ≠ 'd': 0x46 cmp $0x66, %eax; 0x49 jne 0x158
          simp only [hTagD, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
          refine reaches_step_det (hSlice 0x46 3 [0x83#8, 0xf8#8, 0x66#8] (by decide) (by decide +kernel) (by decide +kernel))
            (step_cmp_imm32 (r := .rax) (imm := 0x66#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
          refine reaches_step_det (hSlice 0x49 6 [0x0f#8, 0x85#8, 0x09#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
            (step_jcc (cc := .ne) (disp := 0x109#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
          have hCmpF : ∀ df, X86.evalCond .ne (X86.computeSub .D32 (((rb3t.readReg64 .rax).truncate 32).zeroExtend 64)
              (0x66#64 &&& X86.opSizeMask .D32) false df).2 = decide (tag ≠ 0x66#8) := by
            intro df
            rw [h3t_rax, evalCond_ne_sub32_byte tag 0x66#64 (by decide)]
            by_cases h : tag = 0x66#8
            · subst h; decide
            · have : tag.toNat ≠ 0x66 := fun heq => h (BitVec.eq_of_toNat_eq heq); simp [h, this]
          simp only [readReg64_with_rflags, hCmpF]
          by_cases hTagF : tag = 0x66#8
          · -- 'f' record (f32): fall through to 0x4f
            simp only [hTagF, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            have hSplitRaw : X86.ptsToUninit (rbp - 56#64) 8 =
                (X86.ptsToUninit (rbp - 56#64) 4 ∗ X86.ptsToUninit (rbp - 52#64) 4) := by
              simpa [show rbp - 56#64 + 4#64 = rbp - 52#64 by bv_omega] using
                X86.ptsToUninit_add (addr := rbp - 56#64) (n := 4) (m := 4) (by decide)
            refine reaches_step_ex (hSlice 0x4f 3 [0x45#8, 0x31#8, 0xf6#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_xor_self32 (dst := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rbF1 hrbF1 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            refine reaches_step_det (hSlice 0x52 10 [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_nop (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            refine reaches_step_det (hSlice 0x5c 4 [0x0f#8, 0x1f#8, 0x40#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
              (step_nop (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
            refine X86.Reaches.mono_pre
              (P' := X86.regsOwn rbF1 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 0) (4 - 0) ∗ X86.stdinOwn rest ∗
                (X86.ptsToUninit (rbp - 52#64) 4 ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗
                 X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ Saved))
              (by rw [hSplitRaw]; simp only [BitVec.add_zero, Nat.sub_zero]; sep_perm) ?_
            refine main_read_payload_step hReal hNoExt hReadDef hRead hRspF_align hRspF_ge8 hRemCap hRawVa hLim64
              0x60 4 0x04#8 0x7a#8 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) 0 (by omega) rest rbF1 _
              (by rw [regs_get_eq hrbF1.1]; simp [h3t_rsp])
              (by rw [regs_get_eq hrbF1.1]; simp [h3t_rbp])
              (by rw [regs_get_eq hrbF1.1]; simp [h3t_rbx])
              (by rw [regs_get_eq hrbF1.1]; simp [h3t_r12])
              (by rw [regs_get_eq hrbF1.1]; simp)
              (by rw [hrbF1.2.2]; simpa [X86.computeSub] using h3t_df)
              fun rbF2 hF2_rsp hF2_rbp hF2_rbx hF2_r12 hF2_r14 hF2_df => ?_
            by_cases hF4 : 4 ≤ rest.length
            · obtain ⟨b0, b1, b2, b3, tail, rfl⟩ := list_ge4 hF4
              have hk4 : Nat.min (4 - 0) (b0 :: b1 :: b2 :: b3 :: tail).length = 4 := by simp
              simp only [hk4, show 0 < 4 by omega, ↓reduceIte, Nat.zero_add, Nat.sub_self, X86.ptsToUninit_zero,
                BitVec.add_zero, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at *
              refine reaches_step_det (hSlice 0x60 4 [0x49#8, 0x83#8, 0xfe#8, 0x03#8] (by decide) (by decide +kernel) (by decide +kernel))
                (step_cmp_imm64 (r := .r14) (imm := 3#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
              refine reaches_step_det (hSlice 0x64 2 [0x77#8, 0x7a#8] (by decide) (by decide +kernel) (by decide +kernel))
                (step_jcc (cc := .a) (disp := 0x7a#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
              have hJa4 : X86.evalCond .a (X86.computeSub .Q64 (rbF2.readReg64 .r14) 3#64 false rbF2.rflags.df).2 = true := by
                rw [evalCond_a_sub64, hF2_r14]; decide
              simp only [hJa4, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0xe0 (by decide)]
              let rawBs := [b0, b1, b2, b3]
              let rbF2c : X86Regs := { rbF2 with rflags := (X86.computeSub .Q64 (rbF2.readReg64 .r14) 3#64 false rbF2.rflags.df).2 }
              let x32 := u32OfLeBytes b0 b1 b2 b3
              let rbF2m := rbF2c.writeXmm .xmm0 ((x32.zeroExtend 64).zeroExtend 128)
              let rbF2a := rbF2m.writeReg64 .rdi (rbp - 80#64)
              have hF2a_rsp : rbF2a.readReg64 .rsp = rspF := by simp [rbF2a, rbF2m, rbF2c, hF2_rsp]
              have hF2a_rbp : rbF2a.readReg64 .rbp = rbp := by simp [rbF2a, rbF2m, rbF2c, hF2_rbp]
              have hF2a_rbx : rbF2a.readReg64 .rbx = rbp - 42#64 := by simp [rbF2a, rbF2m, rbF2c, hF2_rbx]
              have hF2a_df : rbF2a.rflags.df = false := by
                rw [rflags_writeReg64, rflags_writeXmm]; simpa [rbF2c, X86.computeSub] using hF2_df
              refine X86.Reaches.mono_pre (P' := X86.regsOwn rbF2c ∗ X86.ptsTo (rbp - 56#64) .full rawBs ∗ C ∗
                (X86.stackBytes rspF (cap - 88) ∗ X86.ptsToUninit (rbp - 52#64) 4 ∗
                 X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                 X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
                (by dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
              refine reaches_step_mem (hSlice 0xe0 5 [0xf3#8, 0x0f#8, 0x10#8, 0x45#8, 0xc8#8] (by decide) (by decide +kernel) (by decide +kernel))
                (by
                  have h := step_movss_load (pc := base + 0xe0#64) (bs := [0xf3#8, 0x0f#8, 0x10#8, 0x45#8, 0xc8#8])
                    (dst := .xmm0) (base := .rbp) (disp := 0xffffffffffffffc8#64) (rb := rbF2c) (memBs := rawBs) (q := .full)
                    (hNoExt _) (by decide) (by decide) (by decide +kernel) rfl
                  dsimp only at h
                  have hSub56 : rbp + 0xffffffffffffffc8#64 = rbp - 56#64 := (BitVec.sub_eq_add_neg rbp 56#64).symm
                  have hRbpC : rbF2c.readReg64 .rbp = rbp := hF2_rbp
                  rwa [hRbpC, hSub56, word32_le_eq] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
              refine X86.Reaches.mono_pre (P' := X86.ptsTo (rbp - 56#64) .full rawBs ∗
                (X86.regsOwn rbF2m ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗ X86.ptsToUninit (rbp - 52#64) 4 ∗
                 X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                 X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved)) (by sep_perm) ?_
              refine reaches_reuninit_ptsTo ?_
              refine X86.Reaches.mono_pre
                (P' := X86.regsOwn rbF2m ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                  X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                  X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                  X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved)
                (by rw [hSplitRaw]; dsimp only [rawBs, List.length_cons, List.length_nil]; sep_perm) ?_
              refine reaches_step_det (hSlice 0xe5 4 [0x48#8, 0x8d#8, 0x7d#8, 0xb0#8] (by decide) (by decide +kernel) (by decide +kernel))
                (step_lea_baseDisp (dst := .rdi) (base := .rbp) (disp := 0xffffffffffffffb0#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
              have hPreF32 : X86.ptsTo (rbp - 80#64) .full bufBs ⊢
                  (ryuFormatF32FnSpec x32 bufBs).spec.pre (readCallConvArgs sysvFloat1Ret2Cc rbF2a) := by
                simp only [rbF2a, rbF2m, ryuFormatF32FnSpec, ryuFormatF32Spec, readCallConvArgs, sysvFloat1Ret2Cc,
                  mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
                  readReg64_writeReg64, readXmm_writeReg64, readXmm_writeXmm_eq, ↓reduceIte, ryuBufferBytes]
                have hTr : ((x32.zeroExtend 64).zeroExtend 128).truncate 32 = x32 := by apply BitVec.eq_of_toNat_eq; simp
                exact X86.pure_sepConj_intro_left ⟨hTr, hBufLen, hBufVa⟩ X86.Entails.rfl
              refine X86.Reaches.mono_pre
                (P' := X86.regsOwn rbF2a ∗ X86.stackBytes (rbF2a.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
                  (ryuFormatF32FnSpec x32 bufBs).spec.pre (readCallConvArgs sysvFloat1Ret2Cc rbF2a) ∗
                  C ∗ (X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                    X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
                (by
                  have hSub80 : rbp + 0xffffffffffffffb0#64 = rbp - 80#64 := (BitVec.sub_eq_add_neg rbp 80#64).symm
                  have hEqA : rbF2m.writeReg64 .rdi (rbF2m.readReg64 .rbp + 0xffffffffffffffb0#64) = rbF2a := by
                    simp only [rbF2a, rbF2m, rbF2c, readReg64_writeXmm, readReg64_with_rflags, hF2_rbp, hSub80]
                  rw [hEqA, hF2a_rsp]; dsimp only [tlsRes, C, base]
                  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.sepConj_mono_left _ hPreF32))))
                  rw [X86.emp_sepConj]; sep_perm) ?_
              refine reaches_call_plt32 hReal hNoExt (by decide +kernel) (by decide) (by decide) hF32Def rfl sysvF_rsp_not_arg
                (by rw [hF2a_rsp]; exact hRspF_align) (by rw [hF2a_rsp]; exact hRspF_ge8) hF2a_df
                (by dsimp only [ryuFormatF32FnSpec]; omega) (hF32 x32 bufBs) fun rbF hRspF' hPresF => ?_
              have hF_rsp : rbF.readReg64 .rsp = rspF := hRspF'.trans hF2a_rsp
              have hF_rbp : rbF.readReg64 .rbp = rbp := (sysvPres_reg hPresF sysvF_pres_rbp).trans hF2a_rbp
              have hF_rbx : rbF.readReg64 .rbx = rbp - 42#64 := (sysvPres_reg hPresF sysvF_pres_rbx).trans hF2a_rbx
              have hF_df : rbF.rflags.df = false := hPresF.2.1.trans hF2a_df
              refine X86.Reaches.mono_pre
                (P' := (∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
                  ⌜buf1.length = ryuBufferBytes ∧ (rbF.readReg64 .rdx).toNat = (render32 x32).length ∧
                    (rbF.readReg64 .rdx).toNat ≤ ryuMaxF32Len ∧
                    (rbF.readReg64 .rax).toNat + (rbF.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                  X86.ptsTo (rbF.readReg64 .rax) dq (render32 x32) ∗
                  (X86.ptsTo (rbF.readReg64 .rax) dq (render32 x32) -∗ X86.ptsTo (rbp - 80#64) .full buf1)) ∗
                  (X86.regsOwn rbF ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                    X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                    X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved))
                (by
                  rw [hF2a_rsp]
                  simp only [ryuFormatF32FnSpec, ryuFormatF32Spec, readCallConvArgs, readCallConvRets, sysvFloat1Ret2Cc,
                    mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
                    rbF2a, rbF2m, rbF2c, readReg64_writeReg64, readXmm_writeReg64, readXmm_writeXmm_eq, ↓reduceIte, C, base]
                  sep_perm) ?_
              rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun dq => ?_
              rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun buf1 => ?_
              refine X86.Reaches.mono_pre
                (P' := ⌜buf1.length = ryuBufferBytes ∧ (rbF.readReg64 .rdx).toNat = (render32 x32).length ∧
                  (rbF.readReg64 .rdx).toNat ≤ ryuMaxF32Len ∧
                  (rbF.readReg64 .rax).toNat + (rbF.readReg64 .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                  (X86.regsOwn rbF ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                    X86.ptsTo (rbF.readReg64 .rax) dq (render32 x32) ∗
                    (X86.ptsTo (rbF.readReg64 .rax) dq (render32 x32) -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
                    X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                    X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn tail ∗ X86.stdoutOwn curOut ∗ Saved)) (by sep_perm) ?_
              refine X86.Reaches.pure_left fun ⟨hB1, hRLen, hRMax, hRVa⟩ => ?_
              have hEvalF : evalRyuStream (tag :: b0 :: b1 :: b2 :: b3 :: tail) =
                  ((evalRyuStream tail).1, render32 x32 ++ [0x0a#8] ++ (evalRyuStream tail).2) := by
                subst hTagF; conv => lhs; unfold evalRyuStream
                simp only [show (0x66#8 : BitVec 8) ≠ asciic!"d" by decide, ↓reduceIte]; rfl
              rw [hEvalF] at hOut hOk
              exact hWriteAndLoop rbF (rbF.readReg64 .rax) dq (render32 x32) buf1 tail
                (by simp only [List.length_cons] at hLen; omega)
                (by simpa [List.append_assoc] using hOut) hOk hB1 (by dsimp only [ryuMaxF32Len] at hRMax; omega)
                (by simpa [hRLen] using hRVa) hF_rsp hF_rbp hF_rbx rfl
                (by apply BitVec.eq_of_toNat_eq; simp [hRLen, Nat.mod_eq_of_lt (by dsimp only [ryuMaxF32Len] at hRMax; omega : (render32 x32).length < 2 ^ 64)])
                hF_df
            · have hRestLt : rest.length < 4 := by omega
              cases rest with
              | nil =>
                simp only [List.length_nil, Nat.sub_zero, Nat.min_zero, Nat.lt_irrefl, ↓reduceIte,
                  Nat.add_zero, BitVec.add_zero, List.take_zero, X86.ptsTo_nil, List.drop_zero] at *
                refine reaches_step_det (hSlice 0x85 5 [0xe9#8, 0xce#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
                  (step_jmp (disp := 0xce#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x158 (by decide)]
                have hEvalF : evalRyuStream (tag :: []) = (false, []) := by
                  subst hTagF; unfold evalRyuStream
                  simp only [show (0x66#8 : BitVec 8) ≠ asciic!"d" by decide, ↓reduceIte]
                simp only [hEvalF, List.append_nil] at hOut hOk; rw [hOut]
                refine X86.Reaches.mono_pre (P' := X86.regsOwn rbF2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                  X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                  X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                  X86.stdinOwn [] ∗ X86.stdoutOwn (oldOut ++ (evalRyuStream stdin).2) ∗ Saved)
                  (by rw [hSplitRaw]; dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
                exact hEpilogue rbF2 bufBs [] 1#64 hF2_rsp hF2_r12 rfl hF2_df hBufLen
                  (by rw [← hOk]; rfl) (fun h => Bool.noConfusion (hOk.trans h))
              | cons b0 tail0 =>
                let kf := (b0 :: tail0).length
                have hkEq : Nat.min (4 - 0) (b0 :: tail0).length = kf := Nat.min_eq_right (by omega)
                have hTk : List.take kf (b0 :: tail0) = b0 :: tail0 := List.take_of_length_le (Nat.le_refl _)
                have hDr : List.drop kf (b0 :: tail0) = [] := List.drop_of_length_le (Nat.le_refl _)
                simp only [hkEq, show 0 < kf by dsimp only [kf]; simp, ↓reduceIte, Nat.zero_add,
                  BitVec.add_zero, hTk, hDr] at *
                refine X86.Reaches.mono_pre
                  (P' := X86.regsOwn rbF2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                    X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 kf) (4 - kf) ∗ X86.stdinOwn [] ∗
                    (X86.ptsTo (rbp - 56#64) .full (b0 :: tail0) ∗ X86.ptsToUninit (rbp - 52#64) 4 ∗
                     X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                     X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ Saved))
                  (by dsimp only [C, base]; sep_perm) ?_
                refine main_read_payload_step hReal hNoExt hReadDef hRead hRspF_align hRspF_ge8 hRemCap hRawVa hLim64
                  0x60 4 0x04#8 0x7a#8 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) kf hRestLt [] rbF2 _
                  hF2_rsp hF2_rbp hF2_rbx hF2_r12 hF2_r14 hF2_df fun rbF3 hF3_rsp _ _ hF3_r12 _ hF3_df => ?_
                simp only [List.length_nil, Nat.min_zero, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero,
                  List.take_zero, X86.ptsTo_nil, List.drop_zero] at *
                refine X86.Reaches.mono_pre (P' := X86.ptsTo (rbp - 56#64) .full (b0 :: tail0) ∗
                  (X86.regsOwn rbF3 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                   X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 kf) (4 - kf) ∗ X86.ptsToUninit (rbp - 52#64) 4 ∗
                   X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
                   X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdinOwn [] ∗ X86.stdoutOwn curOut ∗ Saved))
                  (by dsimp only [C, base]; rw [X86.emp_sepConj]; sep_perm) ?_
                refine reaches_reuninit_ptsTo ?_
                have hRejoin4 : (X86.ptsToUninit (rbp - 56#64) kf ∗ X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 kf) (4 - kf)) =
                    X86.ptsToUninit (rbp - 56#64) 4 := by
                  rw [← X86.ptsToUninit_add (by omega : kf + (4 - kf) ≤ 2 ^ 64), Nat.add_sub_of_le (by omega : kf ≤ 4)]
                refine X86.Reaches.mono_pre
                  (P' := X86.regsOwn rbF3 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
                    X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
                    X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
                    X86.stdinOwn [] ∗ X86.stdoutOwn curOut ∗ Saved) (by rw [hSplitRaw, ← hRejoin4]; dsimp only [kf]; sep_perm) ?_
                refine reaches_step_det (hSlice 0x85 5 [0xe9#8, 0xce#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
                  (step_jmp (disp := 0xce#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x158 (by decide)]
                have hEvalF : evalRyuStream (tag :: b0 :: tail0) = (false, []) := by
                  subst hTagF; unfold evalRyuStream
                  simp only [show (0x66#8 : BitVec 8) ≠ asciic!"d" by decide, ↓reduceIte]
                  cases tail0 with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 =>
                    cases t2 with | nil => rfl | cons _ _ => simp at hRestLt; omega
                simp only [hEvalF, List.append_nil] at hOut hOk; rw [hOut]
                exact hEpilogue rbF3 bufBs [] 1#64 hF3_rsp hF3_r12 rfl hF3_df hBufLen
                  (by rw [← hOk]; rfl) (fun h => Bool.noConfusion (hOk.trans h))
          · -- Unknown tag: jne 0x158 TAKEN -> hEpilogue with r12 = 1
            simp only [decide_eq_true hTagF, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x158 (by decide)]
            have hEvalU : evalRyuStream (tag :: rest) = (false, []) := by
              unfold evalRyuStream; simp [show tag ≠ asciic!"d" from hTagD, show tag ≠ asciic!"f" from hTagF]
            simp only [hEvalU, List.append_nil] at hOut hOk; rw [hOut]
            exact hEpilogue _ bufBs rest 1#64 h3t_rsp h3t_r12 rfl
              (by simpa [X86.computeSub] using h3t_df) hBufLen
              (by rw [← hOk]; rfl) (fun h => by rw [← hOk] at h; cases h)
  refine X86.Reaches.mono_pre
    (P' := X86.regsOwn rb0 ∗ (X86.codeAt base linkedBytes ∗ ctx) ∗
      X86.ptsToUninit (rbp - 41#64) 1 ∗
      X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗
      X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗
      X86.ptsToUninit (rbp - 8#64) 8 ∗ X86.ptsToUninit rbp 8 ∗
      (X86.stackBytes rspF (cap - 88) ∗ X86.ptsTo (rbp - 80#64) .full bufInit ∗
       X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 48#64) 6 ∗
       X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsToU64 rsp0 .full retAddr ∗
       X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut)) (by dsimp only [C]; sep_perm) ?_
  refine main_prologue hReal hNoExt hDf0 fun rbP hP_rsp hP_rbp hP_rbx hP_df => ?_
  refine X86.Reaches.mono_pre
    (P' := X86.regsOwn rbP ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
      X86.ptsTo (rbp - 80#64) .full bufInit ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
      X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
      X86.stdinOwn stdin ∗ X86.stdoutOwn oldOut ∗ Saved) (by dsimp only [C, Saved, vB, v12, v13, v14, v15, vP]; sep_perm) ?_
  exact hLoop stdin.length stdin oldOut bufInit rbP (Nat.le_refl _) rfl rfl hBufInitLen hP_rsp hP_rbp hP_rbx hP_df

end CaseStudies.Ryu.X86
