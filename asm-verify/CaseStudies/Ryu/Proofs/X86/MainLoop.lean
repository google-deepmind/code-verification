/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Generated.RyuCliMainX86Atoms
public import CaseStudies.Ryu.Proofs.X86.RoTables
public import CaseStudies.Ryu.Proofs.X86.MainSteps
public import CaseStudies.Ryu.Proofs.X86.MainHelpers

/-!
# I/O Contracts & Inner Loop Proofs for `CaseStudies.Ryu.Proofs.X86.Main`

Provides `readStdinUninitFnSpec`, `writeStdoutFnSpec`, the shared payload-read step
(`main_read_payload_step`, handling `0x60` for `f32` and `0xa0` for `f64`), and the
shared formatted-output + newline write loop (`main_write_and_loop`, `0xee..0x158`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AtomSep (Dfrac)
open _root_.X86 (X86Regs X86_USER_VA_LIMIT Reg64 XmmReg OpSize AluOp CondCode RFlagsMask
  MemAddr baseDispAddr)
open _root_.X86.ObjLink (LinkPlacement RelocSite codeAtomRealizesSlice)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

/-- Contract for `read(0, buf, bufLen)` matching `VerifiedLibraries.MuslX86.readStdinUninitFnSpec` by `rfl`. -/
@[expose] def readStdinUninitFnSpec (buf : BitVec 64) (bufLen : Nat) (rem : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc; stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 0#32 ∧ ptr = buf ∧ cnt.toNat = bufLen ∧
           bufLen ≤ AsmCore.MAX_RW_COUNT ∧ buf.toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem
        | _ => ⌜False⌝
      post := fun _ rets =>
        let n := Nat.min bufLen rem.length
        ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗ X86.ptsTo buf .full (rem.take n) ∗
        X86.ptsToUninit (buf + BitVec.ofNat 64 n) (bufLen - n) ∗ X86.stdinOwn (rem.drop n) }

/-- Contract for `write(1, buf, len)` matching `VerifiedLibraries.MuslX86.writeStdoutFnSpec` by `rfl`. -/
@[expose] def writeStdoutFnSpec (buf : BitVec 64) (q : Dfrac) (bufBs oldOut : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc; stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 1#32 ∧ ptr = buf ∧ cnt.toNat = bufBs.length ∧
           bufBs.length ≤ AsmCore.MAX_RW_COUNT ∧ buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 bufBs.length)]⌝ ∗ X86.ptsTo buf q bufBs ∗ X86.stdoutOwn (oldOut ++ bufBs) }

@[simp] theorem readReg64_with_rflags (rb : X86Regs) (f : X86.RFlags) (r : Reg64) :
    ({ rb with rflags := f } : X86Regs).readReg64 r = rb.readReg64 r := rfl

@[simp] theorem readReg64_with_regs_rflags (rb : X86Regs) (r r' : Reg64) (v : BitVec 64) (f : X86.RFlags) :
    ({ rb with regs := rb.regs.set r v, rflags := f } : X86Regs).readReg64 r' =
      if r' = r then v else rb.readReg64 r' := by
  cases r <;> cases r' <;> rfl

@[simp] theorem rflags_with_regs_rflags (rb : X86Regs) (r : Reg64) (v : BitVec 64) (f : X86.RFlags) :
    ({ rb with regs := rb.regs.set r v, rflags := f } : X86Regs).rflags = f := rfl

theorem regs_get_eq {rb rb' : X86Regs} (h : rb'.regs = rb.regs) (r : Reg64) :
    rb'.readReg64 r = rb.readReg64 r :=
  congrArg (fun rf => rf.get r) h

theorem ret_rax_eq {rb : X86Regs} {v : BitVec 64}
    (h : readCallConvRets sysv6Cc rb = [.int .w64 v]) : rb.readReg64 .rax = v := by
  simp only [readCallConvRets, sysv6Cc] at h
  exact eq_of_heq (ProofLib.V4.Val.int.inj (List.cons.inj h).1).2

theorem sysv6_rsp_not_arg : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  simp [sysv6Cc, mkX86Cc]

theorem sysv6_pres_rbp : X86Loc.gpr .rbp ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
theorem sysv6_pres_rbx : X86Loc.gpr .rbx ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
theorem sysv6_pres_r12 : X86Loc.gpr .r12 ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
theorem sysv6_pres_r14 : X86Loc.gpr .r14 ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
theorem sysv6_pres_r15 : X86Loc.gpr .r15 ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
theorem sysvF_rsp_not_arg : X86Loc.gpr .rsp ∉ sysvFloat1Ret2Cc.argLocs := by simp [sysvFloat1Ret2Cc, mkX86Cc]
theorem sysvF_pres_rbp : X86Loc.gpr .rbp ∈ sysvFloat1Ret2Cc.preservedLocs := by simp [sysvFloat1Ret2Cc, mkX86Cc, x86PreservedLocs]
theorem sysvF_pres_rbx : X86Loc.gpr .rbx ∈ sysvFloat1Ret2Cc.preservedLocs := by simp [sysvFloat1Ret2Cc, mkX86Cc, x86PreservedLocs]

/-- One iteration of the payload-read loop (`0x60` for `f32`, `total = 4`; or `0xa0` for `f64`, `total = 8`). -/
theorem main_read_payload_step {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rbp rspF : BitVec 64} {cap : Nat} {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (hRead : ∀ buf bufLen rem,
      FnSpecAt runCfg (pl.symAddr "read") ctx (readStdinUninitFnSpec buf bufLen rem))
    (hRspF_align : X86.rspAligned16 rspF) (hRspF_ge8 : 8 ≤ rspF.toNat) (hRemCap : 120 ≤ cap - 88)
    (hRawVa : (rbp - 56#64).toNat + 8 ≤ X86_USER_VA_LIMIT.toNat)
    (_hLim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64)
    (off total : Nat) (totByte jaDisp : BitVec 8)
    (hOff : (off = 0x60 ∧ total = 4 ∧ totByte = 0x04#8 ∧ jaDisp = 0x7a#8) ∨
            (off = 0xa0 ∧ total = 8 ∧ totByte = 0x08#8 ∧ jaDisp = 0x2a#8))
    (k : Nat) (hk : k < total) (remIn : List (BitVec 8)) (rb : X86Regs) (F : X86.SepProp)
    (hRsp : rb.readReg64 .rsp = rspF) (hRbp : rb.readReg64 .rbp = rbp)
    (hRbx : rb.readReg64 .rbx = rbp - 42#64) (hR12 : rb.readReg64 .r12 = 1#64)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 k) (hDf : rb.rflags.df = false)
    (hCont : ∀ (rb' : X86Regs),
      let n := Nat.min (total - k) remIn.length
      let nextOff := if 0 < n then off else off + 0x25
      rb'.readReg64 .rsp = rspF → rb'.readReg64 .rbp = rbp → rb'.readReg64 .rbx = rbp - 42#64 →
      rb'.readReg64 .r12 = 1#64 → rb'.readReg64 .r14 = BitVec.ofNat 64 (k + n) → rb'.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + BitVec.ofNat 64 nextOff)
        (X86.regsOwn rb' ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
          X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 56#64 + BitVec.ofNat 64 k) .full (remIn.take n) ∗
          X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 (k + n)) (total - (k + n)) ∗
          X86.stdinOwn (remIn.drop n) ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + BitVec.ofNat 64 off)
      (X86.regsOwn rb ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.stackBytes rspF (cap - 88) ∗
        X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 k) (total - k) ∗
        X86.stdinOwn remIn ∗ F) Post := by
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  have hSlice : ∀ o len bs, sliceHasNoReloc mainAtom.relocs o len = true →
      (mainAtom.bytes.drop o).take len = bs → o + len ≤ mainAtom.bytes.length →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 o) bs :=
    fun o len bs h1 h2 h3 => main_code_slice o len bs hReal h1 h2 h3
  have hSl : ∀ (d len : Nat) (bs : List (BitVec 8)),
      ((off = 0x60 → sliceHasNoReloc mainAtom.relocs (0x60 + d) len = true ∧
        (mainAtom.bytes.drop (0x60 + d)).take len = bs ∧ 0x60 + d + len ≤ mainAtom.bytes.length) ∧
       (off = 0xa0 → sliceHasNoReloc mainAtom.relocs (0xa0 + d) len = true ∧
        (mainAtom.bytes.drop (0xa0 + d)).take len = bs ∧ 0xa0 + d + len ≤ mainAtom.bytes.length)) →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + d)) bs := by
    intro d len bs h; rcases hOff with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hSlice _ _ _ (h.1 rfl).1 (h.1 rfl).2.1 (h.1 rfl).2.2
    · exact hSlice _ _ _ (h.2 rfl).1 (h.2 rfl).2.1 (h.2 rfl).2.2
  have hCmpSl : C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0x49#8, 0x83#8, 0xfe#8, BitVec.ofNat 8 (total - 1)] := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hSlice 0x60 4 _ (by decide) (by decide +kernel) (by decide +kernel)
    · exact hSlice 0xa0 4 _ (by decide) (by decide +kernel) (by decide +kernel)
  have hCmpDec : X86.decode [0x49#8, 0x83#8, 0xfe#8, BitVec.ofNat 8 (total - 1)] =
      some (.alu .cmp .Q64 (.reg .r14) (.imm (BitVec.ofNat 64 (total - 1))), [0x49#8, 0x83#8, 0xfe#8, BitVec.ofNat 8 (total - 1)].length) := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  refine reaches_step_det hCmpSl
    (step_cmp_imm64 (r := .r14) (imm := BitVec.ofNat 64 (total - 1)) (hNoExt _) (by simp) (by simp) hCmpDec) ?_
  rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hJaSl : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 4)) [0x77#8, jaDisp] := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hSlice 0x64 2 _ (by decide) (by decide +kernel) (by decide +kernel)
    · exact hSlice 0xa4 2 _ (by decide) (by decide +kernel) (by decide +kernel)
  have hJaDec : X86.decode [0x77#8, jaDisp] = some (.jccRel .a (jaDisp.signExtend 64), [0x77#8, jaDisp].length) := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  refine reaches_step_det hJaSl
    (step_jcc (cc := .a) (disp := jaDisp.signExtend 64) (hNoExt _) (by simp) (by simp) hJaDec) ?_
  have hTot8 : total ≤ 8 := by rcases hOff with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hJaF : X86.evalCond .a (X86.computeSub .Q64 (rb.readReg64 .r14) (BitVec.ofNat 64 (total - 1)) false rb.rflags.df).2 = false := by
    rw [evalCond_a_sub64, hR14]
    simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : total - 1 < 2 ^ 64)]; omega
  simp only [hJaF, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSl 6 4 [0x49#8, 0x8d#8, 0x34#8, 0x2e#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_lea_sib1 (dst := .rsi) (base := .r14) (idx := .rbp) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_ex (hSl 10 4 [0x48#8, 0x83#8, 0xc6#8, 0xc8#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_alu_imm64 (op := .add) (dst := .rsi) (imm := 0xffffffffffffffc8#64) (hNoExt _) (by decide) (by decide) (by decide +kernel) (Or.inl rfl))
    fun rb2 hrb2 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hMovSl : C ⊢ X86.codeAt (base + BitVec.ofNat 64 (off + 14)) [0xba#8, totByte, 0x00#8, 0x00#8, 0x00#8] := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hSlice 0x6e 5 _ (by decide) (by decide +kernel) (by decide +kernel)
    · exact hSlice 0xae 5 _ (by decide) (by decide +kernel) (by decide +kernel)
  have hMovDec : X86.decode [0xba#8, totByte, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .D32 (.reg .rdx) (.imm (BitVec.ofNat 64 total)), [0xba#8, totByte, 0x00#8, 0x00#8, 0x00#8].length) := by
    rcases hOff with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  refine reaches_step_det hMovSl
    (step_mov_imm32 (dst := .rdx) (imm := BitVec.ofNat 64 total) (hNoExt _) (by simp) (by simp) hMovDec) ?_
  rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSl 19 3 [0x4c#8, 0x29#8, 0xf2#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_sub_rr64 (dst := .rdx) (src := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_ex (hSl 22 2 [0x31#8, 0xff#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_xor_self32 (dst := .rdi) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb3 hrb3 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hEq2 : ∀ r, rb2.readReg64 r =
      ((rb.writeReg64 .rsi (rb.readReg64 .r14 + rb.readReg64 .rbp)).writeReg64 .rsi
        ((rb.readReg64 .r14 + rb.readReg64 .rbp) + 0xffffffffffffffc8#64)).readReg64 r := by
    intro r
    have h := regs_get_eq hrb2.1 r
    simp only [↓reduceIte, readReg64_writeReg64, readReg64_with_rflags] at h ⊢
    exact h
  have h2_rsp : rb2.readReg64 .rsp = rspF := by rw [hEq2]; simp [hRsp]
  have h2_rbp : rb2.readReg64 .rbp = rbp := by rw [hEq2]; simp [hRbp]
  have h2_rbx : rb2.readReg64 .rbx = rbp - 42#64 := by rw [hEq2]; simp [hRbx]
  have h2_r12 : rb2.readReg64 .r12 = 1#64 := by rw [hEq2]; simp [hR12]
  have h2_r14 : rb2.readReg64 .r14 = BitVec.ofNat 64 k := by rw [hEq2]; simp [hR14]
  have h2_rsi : rb2.readReg64 .rsi = rbp - 56#64 + BitVec.ofNat 64 k := by
    rw [hEq2]; simp only [readReg64_writeReg64, ↓reduceIte, hR14, hRbp]
    have hSub56 : rbp + 0xffffffffffffffc8#64 = rbp - 56#64 := (BitVec.sub_eq_add_neg rbp 56#64).symm
    rw [BitVec.add_comm (BitVec.ofNat 64 k), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc, hSub56]
  have h3_rsp : rb3.readReg64 .rsp = rspF := by rw [regs_get_eq hrb3.1]; simp [h2_rsp]
  have h3_rbp : rb3.readReg64 .rbp = rbp := by rw [regs_get_eq hrb3.1]; simp [h2_rbp]
  have h3_rbx : rb3.readReg64 .rbx = rbp - 42#64 := by rw [regs_get_eq hrb3.1]; simp [h2_rbx]
  have h3_r12 : rb3.readReg64 .r12 = 1#64 := by rw [regs_get_eq hrb3.1]; simp [h2_r12]
  have h3_r14 : rb3.readReg64 .r14 = BitVec.ofNat 64 k := by rw [regs_get_eq hrb3.1]; simp [h2_r14]
  have h3_rsi : rb3.readReg64 .rsi = rbp - 56#64 + BitVec.ofNat 64 k := by rw [regs_get_eq hrb3.1]; simp [h2_rsi]
  have h3_rdx : rb3.readReg64 .rdx = BitVec.ofNat 64 (total - k) := by
    rw [regs_get_eq hrb3.1]
    simp only [readReg64_writeReg64, readReg64_with_regs_rflags, reduceCtorEq, ↓reduceIte, h2_r14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (by omega : total < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : total - k < 2 ^ 64)]; omega
  have h3_rdi : rb3.readReg64 .rdi = 0#64 := by rw [regs_get_eq hrb3.1]; simp
  have h3_df : rb3.rflags.df = false := by
    have h2df : rb2.rflags.df = false := by
      rw [hrb2.2.2, rflags_writeReg64]; simpa [X86.computeSub] using hDf
    rw [hrb3.2.2, rflags_with_regs_rflags]; simpa [X86.computeSub, rflags_writeReg64] using h2df
  have hKVa : (rbp - 56#64 + BitVec.ofNat 64 k).toNat + (total - k) ≤ X86_USER_VA_LIMIT.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rbp - 56#64).toNat + k < 2 ^ 64)]; omega
  have hPreR : (X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 k) (total - k) ∗ X86.stdinOwn remIn) ⊢
      (readStdinUninitFnSpec (rbp - 56#64 + BitVec.ofNat 64 k) (total - k) remIn).spec.pre (readCallConvArgs sysv6Cc rb3) := by
    simp only [readStdinUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, List.map_cons, List.map_nil, x86LocEnv, h3_rdi, h3_rsi, h3_rdx]
    have hCnt : (BitVec.ofNat 64 (total - k)).toNat = total - k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact X86.pure_sepConj_intro_left ⟨rfl, trivial, hCnt, by dsimp only [AsmCore.MAX_RW_COUNT]; omega, hKVa⟩ X86.Entails.rfl
  refine X86.Reaches.mono_pre
    (P' := X86.regsOwn rb3 ∗ X86.stackBytes (rb3.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
      (readStdinUninitFnSpec (rbp - 56#64 + BitVec.ofNat 64 k) (total - k) remIn).spec.pre (readCallConvArgs sysv6Cc rb3) ∗
      C ∗ F)
    (by
      rw [h3_rsp]; dsimp only [tlsRes, C, base]
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ hPreR))))
      rw [X86.emp_sepConj]; sep_perm) ?_
  have hCallOp : mainAtom.bytes[off + 24]? = some 0xe8#8 := by rcases hOff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
  have hCallNoRel : sliceHasNoReloc mainAtom.relocs (off + 24) 1 = true := by rcases hOff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hCallRel : ({ offset := off + 24 + 1, kind := .plt32, target := .sym "read" false, addend := (-4) } : RelocSite) ∈ mainAtom.relocs := by
    rcases hOff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  refine reaches_call_plt32 hReal hNoExt hCallOp hCallNoRel hCallRel hReadDef rfl sysv6_rsp_not_arg
    (by rw [h3_rsp]; exact hRspF_align) (by rw [h3_rsp]; exact hRspF_ge8) h3_df
    (by dsimp only [readStdinUninitFnSpec]; omega) (hRead _ (total - k) remIn) fun rb4 hRsp4 hPres4 => ?_
  let n := Nat.min (total - k) remIn.length
  have hAddrKN : rbp - 56#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 n = rbp - 56#64 + BitVec.ofNat 64 (k + n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSubKN : total - k - n = total - (k + n) := Nat.sub_sub total k n
  refine X86.Reaches.mono_pre
    (P' := ⌜readCallConvRets sysv6Cc rb4 = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
      (X86.regsOwn rb4 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
        X86.ptsTo (rbp - 56#64 + BitVec.ofNat 64 k) .full (remIn.take n) ∗
        X86.ptsToUninit (rbp - 56#64 + BitVec.ofNat 64 (k + n)) (total - (k + n)) ∗
        X86.stdinOwn (remIn.drop n) ∗ F))
    (by rw [h3_rsp, ← hAddrKN, ← hSubKN]; dsimp only [readStdinUninitFnSpec, n, C, base]; sep_perm) ?_
  refine X86.Reaches.pure_left fun hRet4 => ?_
  have hRax4 : rb4.readReg64 .rax = BitVec.ofNat 64 n := ret_rax_eq hRet4
  have h4_r14 : rb4.readReg64 .r14 = BitVec.ofNat 64 k := (sysvPres_reg hPres4 sysv6_pres_r14).trans h3_r14
  have h4_rbp : rb4.readReg64 .rbp = rbp := (sysvPres_reg hPres4 sysv6_pres_rbp).trans h3_rbp
  have h4_rbx : rb4.readReg64 .rbx = rbp - 42#64 := (sysvPres_reg hPres4 sysv6_pres_rbx).trans h3_rbx
  have h4_r12 : rb4.readReg64 .r12 = 1#64 := (sysvPres_reg hPres4 sysv6_pres_r12).trans h3_r12
  have h4_rsp : rb4.readReg64 .rsp = rspF := hRsp4.trans h3_rsp
  refine reaches_step_det (hSl 29 3 [0x49#8, 0x01#8, 0xc6#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_add_rr64 (dst := .r14) (src := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_ex (hSl 32 3 [0x48#8, 0x85#8, 0xc0#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_test_self64 (r := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rb5 hrb5 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSl 35 2 [0x7f#8, 0xdb#8] ⟨fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩, fun _ => ⟨by decide, by decide +kernel, by decide +kernel⟩⟩)
    (step_jcc (cc := .g) (disp := 0xffffffffffffffdb#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
  have hJg : X86.evalCond .g rb5.rflags = decide (0 < n) := by
    simp only [X86.evalCond, hrb5.2.2.2.1, hrb5.2.2.2.2.1, hrb5.2.2.2.2.2.1, readReg64_with_regs_rflags, reduceCtorEq, ↓reduceIte, hRax4]
    exact evalCond_g_small (Nat.le_trans (Nat.min_le_left (total - k) remIn.length) (by omega))
  have hNextPc : (if X86.evalCond .g rb5.rflags then
      base + BitVec.ofNat 64 (off + 35) + BitVec.ofNat 64 2 + 0xffffffffffffffdb#64
    else base + BitVec.ofNat 64 (off + 35) + BitVec.ofNat 64 2) =
    base + BitVec.ofNat 64 (if 0 < n then off else off + 0x25) := by
    rw [hJg]; by_cases hn : 0 < n
    · simp only [hn, decide_true, ↓reduceIte]
      rw [pc_jcc_add _ _ _ _ off (by rcases hOff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel)]
    · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]
  dsimp only [List.length_cons, List.length_nil]; rw [hNextPc]
  exact hCont rb5
    (by rw [regs_get_eq hrb5.1]; simp [h4_rsp])
    (by rw [regs_get_eq hrb5.1]; simp [h4_rbp])
    (by rw [regs_get_eq hrb5.1]; simp [h4_rbx])
    (by rw [regs_get_eq hrb5.1]; simp [h4_r12])
    (by rw [regs_get_eq hrb5.1]; simp [n, h4_r14, hRax4, ← BitVec.ofNat_add])
    (by rw [hrb5.2.2.1, rflags_with_regs_rflags]; simpa [X86.computeAdd] using hPres4.2.1.trans h3_df)

/-- Write `outBs` (`0xee..0x130`), write the trailing `'\n'` (`0x130..0x153`), and jump back to `0x19`. -/
theorem main_write_and_loop {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rbp rspF ptr : BitVec 64} {cap : Nat} {dq : Dfrac}
    {outBs buf1 curOut : List (BitVec 8)} {rbW : X86Regs} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym "write" false) = false)
    (hWrite : ∀ buf q bufBs out',
      FnSpecAt runCfg (pl.symAddr "write") ctx (writeStdoutFnSpec buf q bufBs out'))
    (hRspF_align : X86.rspAligned16 rspF) (hRspF_ge8 : 8 ≤ rspF.toNat) (hRemCap : 120 ≤ cap - 88)
    (hNlVa : (rbp - 41#64).toNat + 1 ≤ X86_USER_VA_LIMIT.toNat)
    (hOutLe : outBs.length ≤ 24) (hPtrVa : ptr.toNat + outBs.length ≤ X86_USER_VA_LIMIT.toNat)
    (hRspW : rbW.readReg64 .rsp = rspF) (hRbpW : rbW.readReg64 .rbp = rbp)
    (hRbxW : rbW.readReg64 .rbx = rbp - 42#64) (hRaxW : rbW.readReg64 .rax = ptr)
    (hRdxW : rbW.readReg64 .rdx = BitVec.ofNat 64 outBs.length) (hDfW : rbW.rflags.df = false)
    (hNext : ∀ rbN : X86Regs,
      rbN.readReg64 .rsp = rspF → rbN.readReg64 .rbp = rbp →
      rbN.readReg64 .rbx = rbp - 42#64 → rbN.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x19#64)
        (X86.regsOwn rbN ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
          X86.stackBytes rspF (cap - 88) ∗ X86.ptsTo (rbp - 80#64) .full buf1 ∗
          X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn (curOut ++ outBs ++ [0x0a#8]) ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0xee#64)
      (X86.regsOwn rbW ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.stackBytes rspF (cap - 88) ∗
        X86.ptsTo ptr dq outBs ∗ (X86.ptsTo ptr dq outBs -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
        X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn curOut ∗ F) Post := by
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  have hSlice : ∀ o len bs, sliceHasNoReloc mainAtom.relocs o len = true →
      (mainAtom.bytes.drop o).take len = bs → o + len ≤ mainAtom.bytes.length →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 o) bs :=
    fun o len bs h1 h2 h3 => main_code_slice o len bs hReal h1 h2 h3
  have hWriteNl : ∀ (rbN : X86Regs),
      rbN.readReg64 .rsp = rspF → rbN.readReg64 .rbp = rbp → rbN.readReg64 .rbx = rbp - 42#64 →
      rbN.rflags.df = false →
      X86.Reaches runCfg (base + 0x130#64)
        (X86.regsOwn rbN ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 80#64) .full buf1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.stdoutOwn (curOut ++ outBs) ∗ F) Post := by
    intro rbN hRspN hRbpN hRbxN hDfN
    refine reaches_step_det (hSlice 0x130 6 [0x41#8, 0xbc#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_imm32 (dst := .r12) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x136 5 [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_imm32 (dst := .rdx) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x13b 5 [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_imm32 (dst := .rdi) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x140 4 [0x48#8, 0x8d#8, 0x75#8, 0xd7#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_lea_baseDisp (dst := .rsi) (base := .rbp) (disp := 0xffffffffffffffd7#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    let rbNs := (((rbN.writeReg64 .r12 1#64).writeReg64 .rdx 1#64).writeReg64 .rdi 1#64).writeReg64 .rsi (rbp - 41#64)
    have hPreNl : (X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.stdoutOwn (curOut ++ outBs)) ⊢
        (writeStdoutFnSpec (rbp - 41#64) .full [0x0a#8] (curOut ++ outBs)).spec.pre (readCallConvArgs sysv6Cc rbNs) := by
      simp only [rbNs, writeStdoutFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
        readReg64_writeReg64, reduceCtorEq, ↓reduceIte]
      exact X86.pure_sepConj_intro_left ⟨rfl, trivial, rfl, by decide, hNlVa⟩ X86.Entails.rfl
    have hNs_rsp : rbNs.readReg64 .rsp = rspF := by simp [rbNs, hRspN]
    have hNs_rbp : rbNs.readReg64 .rbp = rbp := by simp [rbNs, hRbpN]
    have hNs_rbx : rbNs.readReg64 .rbx = rbp - 42#64 := by simp [rbNs, hRbxN]
    have hNs_df : rbNs.rflags.df = false := by simp only [rbNs, rflags_writeReg64, hDfN]
    refine X86.Reaches.mono_pre
      (P' := X86.regsOwn rbNs ∗ X86.stackBytes (rbNs.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
        (writeStdoutFnSpec (rbp - 41#64) .full [0x0a#8] (curOut ++ outBs)).spec.pre (readCallConvArgs sysv6Cc rbNs) ∗
        C ∗ (X86.ptsTo (rbp - 80#64) .full buf1 ∗ F))
      (by
        have hEqNs : (((rbN.writeReg64 .r12 ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rdx ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rdi ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rsi
            ((((rbN.writeReg64 .r12 ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rdx ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).writeReg64 .rdi ((1#64 : BitVec 64).truncate 32 |>.zeroExtend 64)).readReg64 .rbp + 0xffffffffffffffd7#64) = rbNs := by
          have hSub41 : rbp + 0xffffffffffffffd7#64 = rbp - 41#64 := (BitVec.sub_eq_add_neg rbp 41#64).symm
          have h1 : ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 := rfl
          rw [h1]; simp only [rbNs, readReg64_writeReg64, reduceCtorEq, ↓reduceIte, hRbpN, hSub41]
        rw [hEqNs, hNs_rsp]; dsimp only [tlsRes, C, base]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ hPreNl))))
        rw [X86.emp_sepConj]; sep_perm) ?_
    refine reaches_call_plt32 hReal hNoExt (by decide +kernel) (by decide) (by decide) hWriteDef rfl sysv6_rsp_not_arg
      (by rw [hNs_rsp]; exact hRspF_align) (by rw [hNs_rsp]; exact hRspF_ge8) hNs_df
      (by dsimp only [writeStdoutFnSpec]; omega) (hWrite (rbp - 41#64) .full [0x0a#8] (curOut ++ outBs)) fun rbN2 hRspN2 hPresN2 => ?_
    refine X86.Reaches.mono_pre
      (P' := ⌜readCallConvRets sysv6Cc rbN2 = [.int .w64 1#64]⌝ ∗
        (X86.regsOwn rbN2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 80#64) .full buf1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.stdoutOwn (curOut ++ outBs ++ [0x0a#8]) ∗ F))
      (by rw [hNs_rsp]; dsimp only [writeStdoutFnSpec, List.length_singleton, C, base]; sep_perm) ?_
    refine X86.Reaches.pure_left fun hRetN2 => ?_
    have hRaxN2 : rbN2.readReg64 .rax = 1#64 := ret_rax_eq hRetN2
    refine reaches_step_det (hSlice 0x149 4 [0x48#8, 0x83#8, 0xf8#8, 0x01#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_cmp_imm64 (r := .rax) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x14d 6 [0x0f#8, 0x84#8, 0xc6#8, 0xfe#8, 0xff#8, 0xff#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_jcc (cc := .e) (disp := 0xfffffffffffffec6#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
    have hJeN : X86.evalCond .e (X86.computeSub .Q64 (rbN2.readReg64 .rax) 1#64 false rbN2.rflags.df).2 = true := by
      rw [evalCond_eq_sub64, hRaxN2]; rfl
    simp only [hJeN, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x19 (by decide)]
    exact hNext _ (hRspN2.trans hNs_rsp) ((sysvPres_reg hPresN2 sysv6_pres_rbp).trans hNs_rbp)
      ((sysvPres_reg hPresN2 sysv6_pres_rbx).trans hNs_rbx)
      (by simpa [X86.computeSub] using hPresN2.2.1.trans hNs_df)
  refine reaches_step_det (hSlice 0xee 3 [0x49#8, 0x89#8, 0xc5#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_mov_rr64 (dst := .r13) (src := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSlice 0xf1 3 [0x49#8, 0x89#8, 0xd7#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_mov_rr64 (dst := .r15) (src := .rdx) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_ex (hSlice 0xf4 3 [0x45#8, 0x31#8, 0xf6#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_xor_self32 (dst := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rbW1 hrbW1 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSlice 0xf7 9 [0x66#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_nop (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSlice 0x100 3 [0x4c#8, 0x89#8, 0xfa#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_mov_rr64 (dst := .rdx) (src := .r15) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSlice 0x103 3 [0x4c#8, 0x29#8, 0xf2#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_sub_rr64 (dst := .rdx) (src := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_det (hSlice 0x106 2 [0x76#8, 0x28#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_jcc (cc := .be) (disp := 0x28#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
  have hW1_r15 : rbW1.readReg64 .r15 = BitVec.ofNat 64 outBs.length := by rw [regs_get_eq hrbW1.1]; simp [hRdxW]
  have hW1_r14 : rbW1.readReg64 .r14 = 0#64 := by rw [regs_get_eq hrbW1.1]; simp
  have hW1_r13 : rbW1.readReg64 .r13 = ptr := by rw [regs_get_eq hrbW1.1]; simp [hRaxW]
  have hW1_rsp : rbW1.readReg64 .rsp = rspF := by rw [regs_get_eq hrbW1.1]; simp [hRspW]
  have hW1_rbp : rbW1.readReg64 .rbp = rbp := by rw [regs_get_eq hrbW1.1]; simp [hRbpW]
  have hW1_rbx : rbW1.readReg64 .rbx = rbp - 42#64 := by rw [regs_get_eq hrbW1.1]; simp [hRbxW]
  have hW1_df : rbW1.rflags.df = false := by rw [hrbW1.2.2, rflags_writeReg64, rflags_writeReg64, hDfW]
  have hJbe1 : X86.evalCond .be (X86.computeSub .Q64
      ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .rdx)
      ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .r14) false
      (rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).rflags.df).2 =
      decide (outBs.length = 0) := by
    rw [evalCond_be_sub64]; simp only [readReg64_writeReg64, reduceCtorEq, ↓reduceIte, hW1_r15, hW1_r14]
    simp [Nat.mod_eq_of_lt (by omega : outBs.length < 2 ^ 64)]
  simp only [hJbe1]
  let rbWsub : X86Regs :=
    { rbW1 with
      regs := (rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).regs.set .rdx
        ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .rdx -
          (rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .r14),
      rflags := (X86.computeSub .Q64 ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .rdx)
        ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).readReg64 .r14) false
        (rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).rflags.df).2 }
  have hSub_rsp : rbWsub.readReg64 .rsp = rspF := by
    have h : rbWsub.readReg64 .rsp = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .rsp := rfl
    rw [h]; simp [hW1_rsp]
  have hSub_rbp : rbWsub.readReg64 .rbp = rbp := by
    have h : rbWsub.readReg64 .rbp = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .rbp := rfl
    rw [h]; simp [hW1_rbp]
  have hSub_rbx : rbWsub.readReg64 .rbx = rbp - 42#64 := by
    have h : rbWsub.readReg64 .rbx = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .rbx := rfl
    rw [h]; simp [hW1_rbx]
  have hSub_df : rbWsub.rflags.df = false := by simpa [rbWsub, X86.computeSub, rflags_writeReg64] using hW1_df
  by_cases hOutZero : outBs.length = 0
  · simp only [hOutZero, decide_true, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x130 (by decide)]
    have hOutNil : outBs = [] := List.eq_nil_of_length_eq_zero hOutZero
    refine X86.Reaches.mono_pre
      (P' := X86.regsOwn rbWsub ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
        X86.ptsTo (rbp - 80#64) .full buf1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
        X86.stdoutOwn (curOut ++ outBs) ∗ F)
      (by
        rw [hOutNil, List.append_nil]; dsimp only [rbWsub, C, base]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.sepImp_mp_symm (X86.ptsTo ptr dq []) (X86.ptsTo (rbp - 80#64) .full buf1))))))
        sep_perm) ?_
    exact hWriteNl rbWsub hSub_rsp hSub_rbp hSub_rbx hSub_df
  · simp only [hOutZero, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x108 4 [0x4b#8, 0x8d#8, 0x34#8, 0x2e#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_lea_sib1 (dst := .rsi) (base := .r14) (idx := .r13) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x10c 6 [0x41#8, 0xbc#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_imm32 (dst := .r12) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x112 5 [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_imm32 (dst := .rdi) (imm := 1#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    have hSub_r14 : rbWsub.readReg64 .r14 = 0#64 := by
      have h : rbWsub.readReg64 .r14 = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .r14 := rfl
      rw [h]; simp [hW1_r14]
    have hSub_r13 : rbWsub.readReg64 .r13 = ptr := by
      have h : rbWsub.readReg64 .r13 = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .r13 := rfl
      rw [h]; simp [hW1_r13]
    have hSub_r15 : rbWsub.readReg64 .r15 = BitVec.ofNat 64 outBs.length := by
      have h : rbWsub.readReg64 .r15 = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .r15 := rfl
      rw [h]; simp [hW1_r15]
    have hSub_rdx : rbWsub.readReg64 .rdx = BitVec.ofNat 64 outBs.length := by
      have h : rbWsub.readReg64 .rdx = ((rbW1.writeReg64 .rdx (rbW1.readReg64 .r15)).writeReg64 .rdx _).readReg64 .rdx := rfl
      rw [h]; simp [hW1_r15, hW1_r14]
    let rbWs := ((rbWsub.writeReg64 .rsi ptr).writeReg64 .r12 1#64).writeReg64 .rdi 1#64
    have hWs_rsp : rbWs.readReg64 .rsp = rspF := by simp [rbWs, hSub_rsp]
    have hWs_rbp : rbWs.readReg64 .rbp = rbp := by simp [rbWs, hSub_rbp]
    have hWs_rbx : rbWs.readReg64 .rbx = rbp - 42#64 := by simp [rbWs, hSub_rbx]
    have hWs_r14 : rbWs.readReg64 .r14 = 0#64 := by simp [rbWs, hSub_r14]
    have hWs_r15 : rbWs.readReg64 .r15 = BitVec.ofNat 64 outBs.length := by simp [rbWs, hSub_r15]
    have hWs_df : rbWs.rflags.df = false := by simp only [rbWs, rflags_writeReg64, hSub_df]
    have hPreW : (X86.ptsTo ptr dq outBs ∗ X86.stdoutOwn curOut) ⊢
        (writeStdoutFnSpec ptr dq outBs curOut).spec.pre (readCallConvArgs sysv6Cc rbWs) := by
      simp only [rbWs, writeStdoutFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, List.map_cons, List.map_nil, x86LocEnv,
        readReg64_writeReg64, reduceCtorEq, ↓reduceIte, hSub_rdx]
      have hCnt : (BitVec.ofNat 64 outBs.length).toNat = outBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact X86.pure_sepConj_intro_left ⟨rfl, trivial, hCnt, by dsimp only [AsmCore.MAX_RW_COUNT]; omega, hPtrVa⟩ X86.Entails.rfl
    refine X86.Reaches.mono_pre
      (P' := X86.regsOwn rbWs ∗ X86.stackBytes (rbWs.readReg64 .rsp) (cap - 88) ∗ tlsRes none ∗
        (writeStdoutFnSpec ptr dq outBs curOut).spec.pre (readCallConvArgs sysv6Cc rbWs) ∗
        C ∗ ((X86.ptsTo ptr dq outBs -∗ X86.ptsTo (rbp - 80#64) .full buf1) ∗
          X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ F))
      (by
        have hPtrAdd : rbWsub.readReg64 .r14 + rbWsub.readReg64 .r13 = ptr := by rw [hSub_r14, hSub_r13, BitVec.zero_add]
        have h1 : ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 := rfl
        change X86.regsOwn (((rbWsub.writeReg64 .rsi (rbWsub.readReg64 .r14 + rbWsub.readReg64 .r13)).writeReg64 .r12 _).writeReg64 .rdi _) ∗ _ ⊢ _
        rw [hPtrAdd, h1, hWs_rsp]; dsimp only [rbWs, tlsRes, C, base]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ hPreW))))
        rw [X86.emp_sepConj]; sep_perm) ?_
    refine reaches_call_plt32 hReal hNoExt (by decide +kernel) (by decide) (by decide) hWriteDef rfl sysv6_rsp_not_arg
      (by rw [hWs_rsp]; exact hRspF_align) (by rw [hWs_rsp]; exact hRspF_ge8) hWs_df
      (by dsimp only [writeStdoutFnSpec]; omega) (hWrite ptr dq outBs curOut) fun rbW2 hRspW2 hPresW2 => ?_
    refine X86.Reaches.mono_pre
      (P' := ⌜readCallConvRets sysv6Cc rbW2 = [.int .w64 (BitVec.ofNat 64 outBs.length)]⌝ ∗
        (X86.regsOwn rbW2 ∗ C ∗ X86.stackBytes rspF (cap - 88) ∗
          X86.ptsTo (rbp - 80#64) .full buf1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.stdoutOwn (curOut ++ outBs) ∗ F))
      (by
        rw [hWs_rsp]; dsimp only [writeStdoutFnSpec, C, base]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.sepImp_mp_symm (X86.ptsTo ptr dq outBs) (X86.ptsTo (rbp - 80#64) .full buf1)))))))
        sep_perm) ?_
    refine X86.Reaches.pure_left fun hRetW2 => ?_
    have hRaxW2 : rbW2.readReg64 .rax = BitVec.ofNat 64 outBs.length := ret_rax_eq hRetW2
    have hW2_r14 : rbW2.readReg64 .r14 = 0#64 := (sysvPres_reg hPresW2 sysv6_pres_r14).trans hWs_r14
    have hW2_r15 : rbW2.readReg64 .r15 = BitVec.ofNat 64 outBs.length := (sysvPres_reg hPresW2 sysv6_pres_r15).trans hWs_r15
    have hW2_rsp : rbW2.readReg64 .rsp = rspF := hRspW2.trans hWs_rsp
    have hW2_rbp : rbW2.readReg64 .rbp = rbp := (sysvPres_reg hPresW2 sysv6_pres_rbp).trans hWs_rbp
    have hW2_rbx : rbW2.readReg64 .rbx = rbp - 42#64 := (sysvPres_reg hPresW2 sysv6_pres_rbx).trans hWs_rbx
    have hW2_df : rbW2.rflags.df = false := hPresW2.2.1.trans hWs_df
    refine reaches_step_det (hSlice 0x11c 3 [0x49#8, 0x01#8, 0xc6#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_add_rr64 (dst := .r14) (src := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_ex (hSlice 0x11f 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_test_self64 (r := .rax) (hNoExt _) (by decide) (by decide) (by decide +kernel)) fun rbW3 hrbW3 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x122 2 [0x7f#8, 0xdc#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_jcc (cc := .g) (disp := 0xffffffffffffffdc#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
    have hJgW : X86.evalCond .g rbW3.rflags = true := by
      simp only [X86.evalCond, hrbW3.2.2.2.1, hrbW3.2.2.2.2.1, hrbW3.2.2.2.2.2.1, readReg64_with_regs_rflags, reduceCtorEq, ↓reduceIte, hRaxW2]
      rw [evalCond_g_small hOutLe]; exact decide_eq_true (by omega)
    simp only [hJgW, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x100 (by decide)]
    refine reaches_step_det (hSlice 0x100 3 [0x4c#8, 0x89#8, 0xfa#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_mov_rr64 (dst := .rdx) (src := .r15) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x103 3 [0x4c#8, 0x29#8, 0xf2#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_sub_rr64 (dst := .rdx) (src := .r14) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
    refine reaches_step_det (hSlice 0x106 2 [0x76#8, 0x28#8] (by decide) (by decide +kernel) (by decide +kernel))
      (step_jcc (cc := .be) (disp := 0x28#64) (hNoExt _) (by decide) (by decide) (by decide +kernel)) ?_
    have hW3_r15 : rbW3.readReg64 .r15 = BitVec.ofNat 64 outBs.length := by rw [regs_get_eq hrbW3.1]; simp [hW2_r15]
    have hW3_r14 : rbW3.readReg64 .r14 = BitVec.ofNat 64 outBs.length := by rw [regs_get_eq hrbW3.1]; simp [hW2_r14, hRaxW2]
    have hW3_rsp : rbW3.readReg64 .rsp = rspF := by rw [regs_get_eq hrbW3.1]; simp [hW2_rsp]
    have hW3_rbp : rbW3.readReg64 .rbp = rbp := by rw [regs_get_eq hrbW3.1]; simp [hW2_rbp]
    have hW3_rbx : rbW3.readReg64 .rbx = rbp - 42#64 := by rw [regs_get_eq hrbW3.1]; simp [hW2_rbx]
    have hW3_df : rbW3.rflags.df = false := by rw [hrbW3.2.2.1, rflags_with_regs_rflags]; simpa [X86.computeAdd] using hW2_df
    have hJbe2 : X86.evalCond .be (X86.computeSub .Q64
        ((rbW3.writeReg64 .rdx (rbW3.readReg64 .r15)).readReg64 .rdx)
        ((rbW3.writeReg64 .rdx (rbW3.readReg64 .r15)).readReg64 .r14) false
        (rbW3.writeReg64 .rdx (rbW3.readReg64 .r15)).rflags.df).2 = true := by
      rw [evalCond_be_sub64]; simp [hW3_r15, hW3_r14]
    simp only [hJbe2, ↓reduceIte]; dsimp only [List.length_cons, List.length_nil]; rw [pc_jcc_add _ _ _ _ 0x130 (by decide)]
    exact hWriteNl _ (by simp [hW3_rsp]) (by simp [hW3_rbp]) (by simp [hW3_rbx])
      (by rw [rflags_with_regs_rflags]; simpa [X86.computeSub, rflags_writeReg64] using hW3_df)

end

end CaseStudies.Ryu.X86
