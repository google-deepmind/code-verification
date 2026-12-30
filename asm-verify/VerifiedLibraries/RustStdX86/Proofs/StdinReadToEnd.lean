/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultReadDefs
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepCommon

/-!
# Verified x86-64 `Stdin::lock`, `BufReader<StdinRaw>::read_to_end`, & `<Stdin as Read>::read_to_end`

Compositional `FnSpecAt` proofs for the three upper atoms of the Rust `std::io::stdin().read_to_end`
call chain on x86-64 Linux:
1. `stdinLock_fnSpecAt`: `std::io::stdio::Stdin::lock` (uncontended futex fast path).
2. `bufReaderStdinReadToEnd_fnSpecAt`: `<BufReader<StdinRaw> as Read>::read_to_end` (empty internal
   buffer path, resetting `(pos, filled) := (0, 0)` and delegating to `default_read_to_end::<Stdin>`).
3. `stdinReadToEnd_fnSpecAt` & `stdinReadToEnd_ok_fnSpecAt`: `<Stdin as Read>::read_to_end`
   (uncontended futex lock/unlock fast path), with `stdinReadToEndOkFnSpec` matching downstream
   whole-binary CLI proofs verbatim.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

local macro "fast_sep" : tactic =>
  `(tactic| first
    | exact X86.Entails.rfl
    | exact X86.Entails.of_eq (X86.sepConj_assoc _ _ _)
    | exact X86.Entails.of_eq (X86.sepConj_assoc _ _ _).symm
    | sep_perm)

public section

/-- `ABI.FnSpec` for `std::io::stdio::Stdin::lock(&self)` on the uncontended fast path:
    acquires the `Stdin` futex mutex (`0 → 1`) and returns `stdinHandle`. -/
@[expose] def stdinLockOkFnSpec (handlePtr stdinHandle : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aH :: _ =>
          ⌜aH = handlePtr⌝ ∗
          X86.ptsToU64 handlePtr .full stdinHandle ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 stdinHandle]⌝ ∗
        X86.ptsToU64 handlePtr .full stdinHandle ∗ Q }

/-- `ABI.FnSpec` for `<BufReader<StdinRaw> as Read>::read_to_end(&mut self, &mut Vec<u8>)` when
    the internal `BufReader` buffer is empty (`pos = filled`). -/
@[expose] def bufReaderStdinReadToEndOkFnSpec (bufReaderPtr vecPtr : BitVec 64)
    (initCap : Nat) (initPtr : BitVec 64) (bsInit readBytes : List (BitVec 8))
    (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6Ret2StdinId
      pre := fun args =>
        match args with
        | .int .w64 aB :: .int .w64 aV :: _ =>
          ⌜aB = bufReaderPtr ∧ aV = vecPtr⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsTo initPtr .full bsInit ∗
          X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
            bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
          X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
            (vecCap - (bsInit.length + readBytes.length)) ∗
          Q vecCap bufPtr }

/-- Two-return `ABI.FnSpec` for `<Stdin as Read>::read_to_end(&mut Stdin, &mut Vec<u8>)` on the `Ok`
    path, returning `(0, readBytes.length)`. -/
@[expose] def stdinReadToEndRet2OkFnSpec (handlePtr vecPtr stdinHandle : BitVec 64)
    (initCap : Nat) (initPtr : BitVec 64) (bsInit readBytes : List (BitVec 8))
    (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6Ret2StdinId
      pre := fun args =>
        match args with
        | .int .w64 aH :: .int .w64 aV :: _ =>
          ⌜aH = handlePtr ∧ aV = vecPtr⌝ ∗
          X86.ptsToU64 handlePtr .full stdinHandle ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
          X86.ptsTo initPtr .full bsInit ∗
          X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
            bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
          X86.ptsToU64 handlePtr .full stdinHandle ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
          X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
            (vecCap - (bsInit.length + readBytes.length)) ∗
          Q vecCap bufPtr }

/-- Canonical `ABI.FnSpec` for `<Stdin as Read>::read_to_end(&mut Stdin, &mut Vec<u8>)` starting
    from an empty `Vec::new()` `(0, 1, 0)` and returning `rax = 0`. -/
@[expose] def stdinReadToEndOkFnSpec (handlePtr vecPtr stdinHandle : BitVec 64)
    (stdinBs : List (BitVec 8)) (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aH :: .int .w64 aV :: _ =>
          ⌜aH = handlePtr ∧ aV = vecPtr⌝ ∗
          X86.ptsToU64 handlePtr .full stdinHandle ∗
          X86.ptsToU64 vecPtr .full 0#64 ∗
          X86.ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
          X86.ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜rets = [.int .w64 0#64] ∧ stdinBs.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
          X86.ptsToU64 handlePtr .full stdinHandle ∗
          X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
          X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 stdinBs.length) ∗
          X86.ptsTo bufPtr .full stdinBs ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdinBs.length) (vecCap - stdinBs.length) ∗
          Q vecCap bufPtr }

end

/-! ## Private Helpers -/

private theorem bv64_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  have : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  rw [BitVec.add_assoc, this]

private theorem bv64_add3_const (x a b c d : BitVec 64) (h : a + b + c = d) :
    x + a + b + c = x + d := by
  rw [← h, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

private theorem bv64_sub_sub_const (x a b c : BitVec 64) (h : a + b = c) :
    x - a - b = x - c := by
  rw [← h]; bv_omega

private theorem le128_pow64 : 128 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 64))

private theorem readReg64_writeReg64_ite (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = if r1 = r2 then v else rb.readReg64 r2 := by
  by_cases h : r1 = r2
  · subst h; simp [readReg64_writeReg64_self]
  · simp [h, readReg64_writeReg64_of_ne _ h]

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem rflags_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).rflags = rb.rflags := rfl

private theorem readReg64_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) (r : Reg64) :
    (rb.writeXmm x v).readReg64 r = rb.readReg64 r := rfl

private theorem readReg64_of_agree0 {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (hag : X86Regs.agreeExcept 0#16 fm rb1 rb2) (r : Reg64) :
    rb1.readReg64 r = rb2.readReg64 r :=
  hag.1 r (by cases r <;> decide)

private theorem rflags_df_of_agree {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (hag : X86Regs.agreeExcept 0#16 fm rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df := hag.2.2.1.2.2.2.2.2.2

private theorem rflags_zf_of_agree_af {rb1 rb2 : X86Regs}
    (hag : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    rb1.rflags.zf = rb2.rflags.zf := hag.2.2.1.2.2.2.1 (by decide)

private theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := rfl

private theorem computeLogicFlags_zf (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.zf = ((v &&& opSizeMask sz) == 0#64) := rfl

private theorem rflags_df_computeAdd (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem rflags_df_computeSub (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem readCallConvArgs_sysv6Ret2 (rb : X86Regs) :
    readCallConvArgs sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

private theorem readCallConvRets_sysv6Ret2 (rb : X86Regs) :
    readCallConvRets sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rax), .int .w64 (rb.readReg64 .rdx)] := rfl

private theorem step_bind_c {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C S P F Q : X86.SepProp} {Post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    {A : X86.SepProp}
    (hsub : C ⊢ S)
    (hstep : X86.Reaches cfg pc (S ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : A ⊢ P ∗ F)
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ A) Post :=
  step_bind hsub hstep (X86.Entails.trans (X86.sepConj_mono_right _ hpre) (by fast_sep)) hcont

private theorem step_bind_exists_pure_c {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C S P F A : X86.SepProp} {α : Type} {Φ : α → Prop} {R : α → X86.SepProp}
    {Post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hsub : C ⊢ S)
    (hstep : X86.Reaches cfg pc (S ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ (∃ₛ x : α, ⌜Φ x⌝ ∗ R x)))
    (hpre : A ⊢ P ∗ F)
    (hcont : ∀ x, Φ x → X86.Reaches cfg nextPc (C ∗ R x ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ A) Post :=
  step_bind_exists_pure hsub hstep
    (X86.Entails.trans (X86.sepConj_mono_right _ hpre) (by fast_sep)) hcont

private theorem reaches_abstract_rb {cfg : RunCfg} {pc : BitVec 64}
    {C F : X86.SepProp} {rb : X86Regs} {Post : BitVec 64 → X86.SepProp}
    (h : ∀ rb', rb' = rb → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) Post := h rb rfl

private theorem reaches_abstract_rb_pair {cfg : RunCfg} {pc : BitVec 64}
    {C M F : X86.SepProp} {rb : X86Regs} {Post : BitVec 64 → X86.SepProp}
    (h : ∀ rb', rb' = rb → X86.Reaches cfg pc (C ∗ (X86.regsOwn rb' ∗ M) ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ (X86.regsOwn rb ∗ M) ∗ F) Post := h rb rfl

private theorem step_call_bind_frame {cfg : RunCfg} {pc nextPc : BitVec 64}
    {P F A : X86.SepProp} {Q : X86Regs → X86.SepProp} {Post : BitVec 64 → X86.SepProp}
    (hcall : X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rbOut : X86Regs, X86.regsOwn rbOut ∗ Q rbOut))
    (hpre : A ⊢ P ∗ F)
    (hcont : ∀ rbOut, X86.Reaches cfg nextPc (X86.regsOwn rbOut ∗ Q rbOut ∗ F) Post) :
    X86.Reaches cfg pc A Post := by
  refine X86.Reaches.mono_pre hpre ?_
  refine X86.Reaches.bind_at (nextPc := nextPc)
    (Q := (∃ₛ rbOut : X86Regs, X86.regsOwn rbOut ∗ Q rbOut) ∗ F) ?_ ?_
  · exact X86.Reaches.conseq (X86.Entails.refl _) (fun _ => by sep_perm) (X86.Reaches.frame F hcall)
  · rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rbOut => ?_
    exact X86.Reaches.mono_pre (by fast_sep) (hcont rbOut)

private theorem rspAlignedEntry_sub8_aligned16 {rsp0 : BitVec 64}
    (hEntry : X86.rspAlignedEntry rsp0) (hGe8 : 8 ≤ rsp0.toNat) :
    X86.rspAligned16 (rsp0 - 8#64) := by
  unfold X86.rspAlignedEntry at hEntry
  unfold X86.rspAligned16
  have hSub : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using hGe8)]; rfl
  omega

private theorem rspAligned16_sub_aligned16 {rsp : BitVec 64} {k : Nat}
    (hAl : X86.rspAligned16 rsp) (hk16 : k % 16 = 0) (hkLe : k ≤ rsp.toNat) :
    X86.rspAligned16 (rsp - BitVec.ofNat 64 k) := by
  unfold X86.rspAligned16 at hAl ⊢
  have hkLt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe rsp.isLt
  have hSub : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := by
    rw [BitVec.toNat_sub_of_le (by show (BitVec.ofNat 64 k).toNat ≤ rsp.toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]; exact hkLe),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]
  omega

private theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  simp only [X86.Obj.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem slice_word32_take4 {slice : List (BitVec 8)} {off : Nat}
    (hBound : off + 4 ≤ slice.length) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (slice.drop off).take 4 = [b0, b1, b2, b3] ∧
      X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice off := by
  have hlen : (slice.drop off).length ≥ 4 := by simp [List.length_drop]; omega
  cases h : slice.drop off with
  | nil => simp [h] at hlen
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [h] at hlen
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [h] at hlen
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [h] at hlen
        | cons b3 t3 =>
          refine ⟨b0, b1, b2, b3, rfl, ?_⟩
          have h0 : slice[off]? = some b0 := by
            have := congrArg (fun l => l[0]?) h; simpa [List.getElem?_drop] using this
          have h1 : slice[off + 1]? = some b1 := by
            have := congrArg (fun l => l[1]?) h; simpa [List.getElem?_drop] using this
          have h2 : slice[off + 2]? = some b2 := by
            have := congrArg (fun l => l[2]?) h; simpa [List.getElem?_drop] using this
          have h3 : slice[off + 3]? = some b3 := by
            have := congrArg (fun l => l[3]?) h; simpa [List.getElem?_drop] using this
          simp only [X86.Obj.word32OfBytesLE, List.getD, h0, h1, h2, h3,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem step_plt32_call {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : RelocSite}
    {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice atom pl slice = true)
    (hLen : slice.length = atom.bytes.length)
    (hr : r ∈ atom.relocs)
    (hrKind : r.kind = .plt32)
    (hrOff : r.offset = off + 1)
    (hrAdd : r.addend = -4)
    (hrNotTls : notTlsPaired atom.relocs r)
    (hDef : pl.isUndefWeakTarget r.target = false)
    (hBound : off + 5 ≤ atom.bytes.length)
    (hOpE8 : (slice.drop off).take 1 = [0xe8#8])
    (hNoExt : runCfg.prog.externAt? (pl.atomAddr atom.id + BitVec.ofNat 64 off) = none)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hGe8 : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec) :
    X86.Reaches runCfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5)⌝ ∗
        ∃ₛ rbOut : X86Regs,
          X86.regsOwn rbOut ∗
          ⌜rbOut.readReg64 .rsp = rb.readReg64 .rsp ∧
            SysvPreserved fnSpec.cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rbOut⌝ ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rbOut)) := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let nextRip := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5)
  have h1 : (slice.drop off).take 5 =
      ((slice.drop off).take 1) ++ ((slice.drop (off + 1)).take 4) := by
    have := List.take_add (l := slice.drop off) (i := 1) (j := 4)
    rw [List.drop_drop] at this; exact this
  rcases slice_word32_take4 (slice := slice) (off := off + 1) (by omega) with ⟨b0, b1, b2, b3, hb4, hw4⟩
  have hbs5 : (slice.drop off).take 5 = [0xe8#8, b0, b1, b2, b3] := by
    rw [h1, hOpE8, hb4]; rfl
  have hdec : X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64), 5) := by
    have hw : X86.Obj.word32OfBytesLE slice (off + 1) = (b3 ++ b2 ++ b1 ++ b0) := by
      rw [← hw4]; exact (bv32_append_eq_word32OfBytesLE b0 b1 b2 b3).symm
    rw [hw]
    exact decode_call_rel32 b0 b1 b2 b3
  have hTarget : pc + BitVec.ofNat 64 5 +
      (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64 = pl.codeTargetBase r.target := by
    have hplt := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hr (Or.inr hrKind) hrNotTls hDef
    rw [hrOff, hrAdd] at hplt
    have hpc5 : pc + BitVec.ofNat 64 5 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5) :=
      bv64_add_ofNat (pl.atomAddr atom.id) off 5
    rw [hpc5]
    have hplt' := hplt (off + 5)
    have hzero : (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 := by omega
    rw [hzero] at hplt'
    simpa [LinkPlacement.codeTargetBase, hDef, BitVec.add_zero] using hplt'
  have hpc5 : pc + BitVec.ofNat 64 5 = nextRip := bv64_add_ofNat (pl.atomAddr atom.id) off 5
  have hsub := codeAt_atom_subslice hReal (off := off) (len := 5) hBound
  rw [hbs5] at hsub
  have hcall := FnSpecAt.call_rel (bs := [0xe8#8, b0, b1, b2, b3])
    (disp := (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    hNoExt (by simp) (by simp) hdec hNoRsp hAlign hGe8 hDf hCap
    (by
      change FnSpecAt runCfg (pc + BitVec.ofNat 64 5 +
        (X86.Obj.word32OfBytesLE slice (off + 1)).signExtend 64) ctx fnSpec
      rw [hTarget]; exact hCallee)
  dsimp only [List.length] at hcall
  rw [hpc5] at hcall
  refine X86.Reaches.conseq (X86.sepConj_mono_left _ hsub) (fun pc' => ?_) hcall
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  sep_perm

private theorem step_jcc_rel_cond {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs} {taken : Bool}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length))
    (hcc : X86.evalCond cc rb.rflags = taken) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = if taken then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb) := by
  have h := step_jcc_rel hext hpos hle15 hdec (rb := rb)
  simpa [hcc] using h

private theorem decode_gotMov_unrelaxed_eq {rex modrm : BitVec 8} {dst : Reg64}
    (hRex : rex = 0x48#8 ∨ rex = 0x4c#8) (hMod : (modrm &&& 0xc7#8) = 0x05#8)
    (hDst : Reg64.ofRexBit (rex == 0x4c#8) ((modrm >>> 3).extractLsb' 0 3) = dst)
    (s3 s4 s5 s6 : BitVec 8) :
    X86.decode [rex, 0x8b#8, modrm, s3, s4, s5, s6] =
      some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64 }), 7) := by
  have h := decode_gotMov_unrelaxed (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) hRex hMod
  rw [hDst, reloc_word32OfBytesLE_eq] at h
  exact h

private theorem decode_gotMov_lea_eq {rex modrm : BitVec 8} {dst : Reg64}
    (hRex : rex = 0x48#8 ∨ rex = 0x4c#8) (hMod : (modrm &&& 0xc7#8) = 0x05#8)
    (hDst : Reg64.ofRexBit (rex == 0x4c#8) ((modrm >>> 3).extractLsb' 0 3) = dst)
    (s3 s4 s5 s6 : BitVec 8) :
    X86.decode [rex, 0x8d#8, modrm, s3, s4, s5, s6] =
      some (.lea .Q64 dst { ripRel := true, disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64 }, 7) := by
  have h := decode_gotMov_lea (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) hRex hMod
  rw [hDst, reloc_word32OfBytesLE_eq] at h
  exact h

private theorem decode_gotMov_imm32_eq {rex modrm : BitVec 8} {dst : Reg64}
    (hRex : rex = 0x48#8 ∨ rex = 0x4c#8)
    (hDst : Reg64.ofRexBit (rex == 0x4c#8) ((modrm >>> 3).extractLsb' 0 3) = dst)
    (s3 s4 s5 s6 : BitVec 8) :
    X86.decode [X86.ObjLink.expectedMovImmRex rex, 0xc7#8,
      0xc0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6] =
      some (.mov .Q64 (.reg dst) (.imm ((s6 ++ s5 ++ s4 ++ s3).signExtend 64)), 7) := by
  have h := decode_gotMov_imm32 (modrm := modrm) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) hRex
  rw [hDst, reloc_word32OfBytesLE_eq] at h
  exact h

/-! ## Section 1: `std::io::stdio::Stdin::lock` (80 bytes, uncontended fast path) -/

public abbrev stdinLockAtom : CodeAtom :=
  rNvMs1_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5Stdin4lockAtom

private abbrev lockRelocPanic : RelocSite :=
  { offset := 0x19, kind := .gotpcrel
    target := .sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false
    addend := -4 }

private theorem lock_relocs_sorted : sortRelocsByOffset stdinLockAtom.relocs = stdinLockAtom.relocs := by decide
private theorem lock_relocs_pairwise : List.Pairwise (fun x y => x.offset < y.offset) stdinLockAtom.relocs := by decide
private theorem lock_relocs_noTls : ∀ r' ∈ stdinLockAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
private theorem lock_relocs_gap3 : ∀ r' ∈ stdinLockAtom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide
private theorem lock_relocs_clear :
    ∀ r1 ∈ stdinLockAtom.relocs, ∀ r2 ∈ stdinLockAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide
private theorem lock_rPanic_mem : lockRelocPanic ∈ stdinLockAtom.relocs := by decide
private theorem lock_rPanic_orig : (stdinLockAtom.bytes.drop (0x19 - 3)).take 3 = [0x48#8, 0x8b#8, 0x05#8] := by decide
private theorem lock_rPanic_len : 0x19 + 4 ≤ stdinLockAtom.bytes.length := by decide

private theorem lock_code {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdinLockAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hno : sliceHasNoReloc stdinLockAtom.relocs off len = true)
    (hb : off + len ≤ stdinLockAtom.bytes.length)
    (heq : (stdinLockAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr stdinLockAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hReal hno hb heq

/-- `std::io::stdio::Stdin::lock(&self)` on the uncontended fast path (`futex = 0 → 1`,
    `GLOBAL_PANIC_COUNT = 0`): returns `stdinHandle`. -/
public theorem stdinLock_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {handlePtr stdinHandle : BitVec 64} {poisonByte : BitVec 8}
    {qPanic qPoison : Dfrac} {Rest : X86.SepProp}
    (hCtxAtom : ctx ⊢ CodeAtomLoaded stdinLockAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) = false)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) :
    FnSpecAt runCfg (pl.atomAddr stdinLockAtom.id) ctx
      (stdinLockOkFnSpec handlePtr stdinHandle
        (X86.ptsToU32 stdinHandle .full 0#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Rest)
        (X86.ptsToU32 stdinHandle .full 1#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Rest)
        32) := by
  intro rb0 retAddr cap _hAlignEntry hDf0 hCap
  dsimp only [stdinLockOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.bupd_post ?_
  have hCtxBoth : ctx ⊢ CodeAtomLoaded stdinLockAtom pl ∗ GotSlotFrozen pl lockRelocPanic.target :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono hCtxAtom hPanicGot)
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxBoth) ?_
    sep_perm : _ ⊢ (CodeAtomLoaded stdinLockAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun _hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.readReg64 .rdi = handlePtr⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRdi0 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hRsp0 : rb0.readReg64 .rsp = rsp0 := rfl
  have h24 : 24 ≤ cap := by omega
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.stackBytes (rsp0 - 24#64) (cap - 24) := by
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 24) h24) ?_
    have h24eq : X86.ptsToUninit (rsp0 - 24#64) 24 =
        (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl, h24eq]; sep_perm
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStackSplit) ?_
    sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr stdinLockAtom.id) slice ∗ _)) ?_
  -- 0x00: push rbp; 0x01: mov rbp, rsp; 0x04: push rbx; 0x05: push rax
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00; rw [hRsp0] at h00
  have hc0 := lock_code hReal 0 1 [0x55#8] (by decide) (by decide) (by decide)
  rw [show pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0 = pl.atomAddr stdinLockAtom.id from BitVec.add_zero _] at hc0
  refine step_bind_c hc0 h00 (by fast_sep) ?_
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb0.writeReg64 .rsp (rsp0 - 8#64))
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (lock_code hReal 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide) (by decide)) h01 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb04 hrb04 => ?_
  have hRsp04 : rb04.readReg64 .rsp = rsp0 - 8#64 := by
    rw [hrb04, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hPres04 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → rb04.readReg64 r = rb0.readReg64 r := fun r h1 h2 => by
    rw [hrb04, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 4)
    (bs := [0x53#8]) (src := .rbx) (rb := rb04) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [hRsp04, bv64_sub_sub_const rsp0 8#64 8#64 16#64 rfl, hPres04 .rbx (by decide) (by decide)] at h04
  refine step_bind_c (lock_code hReal 4 1 [0x53#8] (by decide) (by decide) (by decide)) h04 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h05 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 5)
    (bs := [0x50#8]) (src := .rax) (rb := rb04.writeReg64 .rsp (rsp0 - 16#64)) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h05
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 16#64 8#64 24#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres04 .rax (by decide) (by decide)] at h05
  refine step_bind_c (lock_code hReal 5 1 [0x50#8] (by decide) (by decide) (by decide)) h05 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb06 hrb06 => ?_
  have hRsp06 : rb06.readReg64 .rsp = rsp0 - 24#64 := by rw [hrb06, readReg64_writeReg64_self]
  have hPres06 : ∀ r : Reg64, r ≠ .rsp → rb06.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb06, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have hRdi06 : rb06.readReg64 .rdi = handlePtr := by rw [hPres06 .rdi (by decide), hPres04 .rdi (by decide) (by decide), hRdi0]
  have hDf06 : rb06.rflags.df = false := by
    rw [hrb06, rflags_writeReg64, rflags_writeReg64, hrb04, rflags_writeReg64, rflags_writeReg64]; exact hDf0
  -- 0x06: mov rbx, [rdi]; 0x09: mov ecx, 1; 0x0e: xor eax, eax
  have h06 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 6)
    (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x1f#8]) (dst := .rbx) (base := .rdi)
    (rb := rb06) (q := .full) (v := stdinHandle) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06; rw [hRdi06, BitVec.add_zero] at h06
  refine step_bind_c (lock_code hReal 6 3 [0x48#8, 0x8b#8, 0x1f#8] (by decide) (by decide) (by decide)) h06 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h09 := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 9)
    (imm := 1#64) (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx)
    (rb := rb06.writeReg64 .rbx stdinHandle) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (lock_code hReal 9 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)) h09 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h0e := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0xe)
    (bs := [0x31#8, 0xc0#8]) (r := .rax)
    (rb := (rb06.writeReg64 .rbx stdinHandle).writeReg64 .rcx (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (lock_code hReal 0xe 2 [0x31#8, 0xc0#8] (by decide) (by decide) (by decide))
    h0e (by fast_sep) fun rb10 hrb10 => ?_
  rw [bv64_add_ofNat]
  have hRbx10 : rb10.readReg64 .rbx = stdinHandle := by
    rw [← readReg64_of_agree0 hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hRcx10 : rb10.readReg64 .rcx = 1#64 := by
    rw [← readReg64_of_agree0 hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]; rfl
  have hRax10 : rb10.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrb10, readReg64_setRFlags, readReg64_writeReg64_self]
  have hPres10 : ∀ r : Reg64, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → rb10.readReg64 r = rb06.readReg64 r := fun r h1 h2 h3 => by
    rw [← readReg64_of_agree0 hrb10, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm,
      readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm]
  have hDf10 : rb10.rflags.df = false := by
    rw [← rflags_df_of_agree hrb10, rflags_setRFlags, computeLogicFlags_df]; exact hDf06
  -- 0x10: lock cmpxchg DWORD [rbx], ecx (f0 0f b1 0b)
  have h10 := step_lock_cmpxchg_mem32_eq (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x10)
    (disp := 0#64) (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8]) (base := .rbx) (src := .rcx)
    (rb := rb10) (oldVal := 0#32) (hNoExt _) (by decide) (by decide) (by decide) (by rw [hRax10]; rfl)
  dsimp only [List.length] at h10
  rw [hRbx10, BitVec.add_zero, hRcx10, show BitVec.truncate 32 1#64 = 1#32 from rfl] at h10
  refine step_bind_c (lock_code hReal 0x10 4 [0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8] (by decide) (by decide) (by decide)) h10 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  -- 0x14: jne 0x38 (75 22) NOT taken
  have hcc14 : evalCond .ne (computeSub .D32 (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) false rb10.rflags.df).2 = false := by
    rw [evalCond, hDf10]; decide
  have h14 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x14)
    (disp := 0x22#64) (bs := [0x75#8, 0x22#8]) (cc := .ne) (taken := false)
    (rb := rb10.setRFlags (computeSub .D32 (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) false rb10.rflags.df).2)
    (hNoExt _) (by decide) (by decide) (by decide) hcc14
  simp only [Bool.false_eq_true, ↓reduceIte] at h14
  refine step_bind_c (lock_code hReal 0x14 2 [0x75#8, 0x22#8] (by decide) (by decide) (by decide)) h14 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb16 hrb16 => ?_
  -- 0x16: mov rax, [rip+0] (GLOBAL_PANIC_COUNT via step_got_mov)
  have h16 := step_got_mov (cfg := runCfg) (atom := stdinLockAtom) (pl := pl) (slice := slice)
    (r := lockRelocPanic) (rex := 0x48#8) (modrm := 0x05#8) (rb := rb16) (dst := .rax)
    hNoExt hReal lock_relocs_sorted lock_relocs_pairwise lock_relocs_noTls lock_relocs_gap3
    lock_relocs_clear lock_rPanic_mem rfl rfl hPanicDef (by decide)
    (decode_gotMov_unrelaxed_eq (Or.inl rfl) (by decide) rfl)
    (decode_gotMov_lea_eq (Or.inl rfl) (by decide) rfl)
    (decode_gotMov_imm32_eq (Or.inl rfl) rfl)
    (by decide) lock_rPanic_orig lock_rPanic_len
  dsimp only [lockRelocPanic] at h16
  rw [show (25 - 3 : Nat) = 0x16 from rfl,
    show pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x16 + 7#64 =
      pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x1d from bv64_add_ofNat _ 0x16 7] at h16
  refine step_bind_c (X86.Entails.refl _) h16 (by fast_sep) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr stdinLockAtom.id) slice ∗ _)) ?_
  -- 0x1d: mov rax, [rax] (48 8b 00); 0x20: shl rax, 1 (48 d1 e0); 0x23: test rax, rax (48 85 c0); 0x26: jne 0x43 (75 1b)
  have h1d := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x1d)
    (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x00#8]) (dst := .rax) (base := .rax)
    (rb := rb16.writeReg64 .rax (pl.codeTargetBase lockRelocPanic.target)) (q := qPanic) (v := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h1d; rw [readReg64_writeReg64_self, BitVec.add_zero] at h1d
  refine step_bind_c (lock_code hReal 0x1d 3 [0x48#8, 0x8b#8, 0x00#8] (by decide) (by decide) (by decide)) h1d (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h20 := step_shl_reg64_one (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x20)
    (bs := [0x48#8, 0xd1#8, 0xe0#8]) (dst := .rax)
    (rb := (rb16.writeReg64 .rax (pl.codeTargetBase lockRelocPanic.target)).writeReg64 .rax 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (lock_code hReal 0x20 3 [0x48#8, 0xd1#8, 0xe0#8] (by decide) (by decide) (by decide))
    h20 (by fast_sep) fun rb23 hrb23 => ?_
  rw [bv64_add_ofNat]
  have hRax23 : rb23.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrb23, readReg64_writeReg64_self, readReg64_writeReg64_self]; rfl
  have hPres23 : ∀ r : Reg64, r ≠ .rax → rb23.readReg64 r = rb10.readReg64 r := fun r hne => by
    rw [← readReg64_of_agree0 hrb23, readReg64_writeReg64_of_ne _ hne.symm,
      readReg64_writeReg64_of_ne _ hne.symm, readReg64_writeReg64_of_ne _ hne.symm,
      hrb16, readReg64_setRFlags]
  have hDf23 : rb23.rflags.df = false := by
    rw [← rflags_df_of_agree hrb23, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      hrb16, rflags_setRFlags, rflags_df_computeSub]; exact hDf10
  have h23 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x23)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb23)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (lock_code hReal 0x23 3 [0x48#8, 0x85#8, 0xc0#8] (by decide) (by decide) (by decide))
    h23 (by fast_sep) fun rb26 hrb26 => ?_
  rw [bv64_add_ofNat]
  have hcc26 : evalCond .ne rb26.rflags = false := by
    rw [evalCond, ← rflags_zf_of_agree_af hrb26, rflags_setRFlags, hRax23, computeLogicFlags_zf]; decide
  have h26 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x26)
    (disp := 0x1b#64) (bs := [0x75#8, 0x1b#8]) (cc := .ne) (taken := false)
    (rb := rb26) (hNoExt _) (by decide) (by decide) (by decide) hcc26
  simp only [Bool.false_eq_true, ↓reduceIte] at h26
  refine step_bind_c (lock_code hReal 0x26 2 [0x75#8, 0x1b#8] (by decide) (by decide) (by decide)) h26 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  -- 0x28: xor edx, edx; 0x2a: movzx eax, BYTE [rbx+4]; 0x2e: mov rax, rbx; 0x31: add rsp, 8; 0x35: pop rbx; 0x36: pop rbp; 0x37: ret
  have h28 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x28)
    (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb26) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (lock_code hReal 0x28 2 [0x31#8, 0xd2#8] (by decide) (by decide) (by decide))
    h28 (by fast_sep) fun rb2a hrb2a => ?_
  rw [bv64_add_ofNat]
  have hPres2a : ∀ r : Reg64, r ≠ .rax → r ≠ .rdx → rb2a.readReg64 r = rb10.readReg64 r := fun r h1 h2 => by
    rw [← readReg64_of_agree0 hrb2a, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
      ← readReg64_of_agree0 hrb26, readReg64_setRFlags, hPres23 r h1]
  have hRbx2a : rb2a.readReg64 .rbx = stdinHandle := by rw [hPres2a .rbx (by decide) (by decide), hRbx10]
  have hRsp2a : rb2a.readReg64 .rsp = rsp0 - 24#64 := by
    rw [hPres2a .rsp (by decide) (by decide), hPres10 .rsp (by decide) (by decide) (by decide), hRsp06]
  have hDf2a : rb2a.rflags.df = false := by
    rw [← rflags_df_of_agree hrb2a, rflags_setRFlags, computeLogicFlags_df,
      ← rflags_df_of_agree hrb26, rflags_setRFlags, computeLogicFlags_df]; exact hDf23
  have h2a := step_movzx_reg32_mem8 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x2a)
    (disp := 4#64) (bs := [0x0f#8, 0xb6#8, 0x43#8, 0x04#8]) (dst := .rax) (base := .rbx)
    (rb := rb2a) (q := qPoison) (b := poisonByte) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h2a; rw [hRbx2a] at h2a
  refine step_bind_c (lock_code hReal 0x2a 4 [0x0f#8, 0xb6#8, 0x43#8, 0x04#8] (by decide) (by decide) (by decide)) h2a (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h2e := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x2e)
    (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx)
    (rb := rb2a.writeReg64 .rax (poisonByte.zeroExtend 64)) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (lock_code hReal 0x2e 3 [0x48#8, 0x89#8, 0xd8#8] (by decide) (by decide) (by decide)) h2e (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb31 hrb31 => ?_
  have hRax31 : rb31.readReg64 .rax = stdinHandle := by
    rw [hrb31, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hRbx2a]
  have hPres31 : ∀ r : Reg64, r ≠ .rax → rb31.readReg64 r = rb2a.readReg64 r := fun r h1 => by
    rw [hrb31, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have h31 := step_add_reg64_imm (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x31)
    (imm := 8#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb31)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (lock_code hReal 0x31 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] (by decide) (by decide) (by decide)) h31 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb35 hrb35 => ?_
  have hRsp35 : rb35.readReg64 .rsp = rsp0 - 16#64 := by
    rw [hrb35, readReg64_setRFlags, readReg64_writeReg64_self, hPres31 .rsp (by decide), hRsp2a]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h35 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x35)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb35) (v := rb0.readReg64 .rbx)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h35; rw [hRsp35] at h35
  refine step_bind_c (lock_code hReal 0x35 1 [0x5b#8] (by decide) (by decide) (by decide)) h35 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h36 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x36)
    (bs := [0x5d#8]) (dst := .rbp)
    (rb := (rb35.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx))
    (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h36
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h36
  rw [bv64_sub_add_const rsp0 16#64 8#64 8#64] at h36 ⊢
  refine step_bind_c (lock_code hReal 0x36 1 [0x5d#8] (by decide) (by decide) (by decide)) h36 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb37 hrb37 => ?_
  have hRsp37 : rb37.readReg64 .rsp = rsp0 := by
    rw [hrb37, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; exact bv64_sub_add_cancel _ _
  have h37 := X86.step_ret (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinLockAtom.id + BitVec.ofNat 64 0x37)
    (rb := rb37) (retAddr := retAddr) (hNoExt _)
  dsimp only at h37; rw [hRsp37] at h37
  let rbOut := rb37.writeReg64 .rsp (rsp0 + 8#64)
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    refine ⟨by simp [rbOut, readReg64_writeReg64_self, rsp0],
      by
        have hDfOut : rbOut.rflags.df = false := by
          rw [show rbOut.rflags = rb37.rflags from rfl, hrb37, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb35, rflags_setRFlags, rflags_df_computeAdd,
            hrb31, rflags_writeReg64, rflags_writeReg64]; exact hDf2a
        exact hDfOut.trans hDf0.symm,
      fun loc hloc => ?_⟩
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37, hrb35,
        readReg64_setRFlags, hPres31 .r12 (by decide), hPres2a .r12 (by decide) (by decide),
        hPres10 .r12 (by decide) (by decide) (by decide), hPres06 .r12 (by decide),
        hPres04 .r12 (by decide) (by decide)]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37, hrb35,
        readReg64_setRFlags, hPres31 .r13 (by decide), hPres2a .r13 (by decide) (by decide),
        hPres10 .r13 (by decide) (by decide) (by decide), hPres06 .r13 (by decide),
        hPres04 .r13 (by decide) (by decide)]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37, hrb35,
        readReg64_setRFlags, hPres31 .r14 (by decide), hPres2a .r14 (by decide) (by decide),
        hPres10 .r14 (by decide) (by decide) (by decide), hPres06 .r14 (by decide),
        hPres04 .r14 (by decide) (by decide)]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb37, hrb35,
        readReg64_setRFlags, hPres31 .r15 (by decide), hPres2a .r15 (by decide) (by decide),
        hPres10 .r15 (by decide) (by decide) (by decide), hPres06 .r15 (by decide),
        hPres04 .r15 (by decide) (by decide)]
  have hRetOut : readCallConvRets sysv6Cc rbOut = [.int .w64 stdinHandle] := by
    rw [Helpers.readCallConvRets_sysv6]
    have hRaxOut : rbOut.readReg64 .rax = stdinHandle := by
      simp [rbOut, readReg64_writeReg64_ite, hrb37, hrb35, readReg64_setRFlags, hRax31]
    rw [hRaxOut]
  refine X86.Reaches.conseq (by
    dsimp only [X86.retSlot]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt (pl.atomAddr stdinLockAtom.id) slice ∗ X86.regsOwn rb37 ∗ X86.ptsToU64 rsp0 .full retAddr) ∗ _)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (lock_code hReal 0x37 1 [0xc3#8] (by decide) (by decide) (by decide))))
    (fun pc' => ?_) (X86.Reaches.frame _ h37)
  refine X86.Entails.trans (by sep_perm : (⌜pc' = retAddr⌝ ∗ _) ∗ _ ⊢ ⌜pc' = retAddr⌝ ∗ _) ?_
  refine X86.pure_sepConj_elim_left fun hpc => ?_
  subst pc'
  have hu24 := ptsToU64_to_uninit (rsp0 - 24#64) (rb0.readReg64 .rax)
  have hu16 := ptsToU64_to_uninit (rsp0 - 16#64) (rb0.readReg64 .rbx)
  have hu08 := ptsToU64_to_uninit (rsp0 - 8#64) (rb0.readReg64 .rbp)
  have h3u : X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rax) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢
      |==> X86.ptsToUninit (rsp0 - 24#64) 24 := by
    refine X86.Entails.trans (X86.sepConj_mono hu24 (X86.Entails.trans (X86.sepConj_mono hu16 hu08)
      (X86.bupd_sepConj _ _))) (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
    have h24eq : X86.ptsToUninit (rsp0 - 24#64) 24 =
        (X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    rw [h24eq]; exact X86.Entails.refl _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rax) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ h3u) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have hMerge : X86.ptsToUninit (rsp0 - 24#64) 24 ∗ X86.stackBytes (rsp0 - 24#64) (cap - 24) ⊢
      X86.stackBytes rsp0 cap := by
    have hsp := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 24) h24 hCapLe64
    rw [show BitVec.ofNat 64 24 = 24#64 from rfl] at hsp
    exact X86.Entails.trans (by fast_sep) hsp
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 24#64) 24 ∗ X86.stackBytes (rsp0 - 24#64) (cap - 24)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hMerge) ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPresOut ?_
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗
      X86.ptsToU64 handlePtr .full stdinHandle ∗
      X86.ptsToU32 stdinHandle .full 1#32 ∗ X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
      X86.ptsToU64 (pl.codeTargetBase lockRelocPanic.target) qPanic 0#64 ∗ Rest)) ?_
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.pure_sepConj_intro_left hRetOut (by fast_sep))))

/-! ## Section 2: `<BufReader<StdinRaw> as Read>::read_to_end` (349 bytes, empty-buffer path) -/

public abbrev bufReaderAtom : CodeAtom :=
  rNvXs3_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtom

private abbrev bufReaderRelocDre : RelocSite :=
  { offset := 0x109, kind := .plt32
    target := .atom rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4AtomId 0
    addend := -4 }

private theorem br_relocs_noTls : ∀ r' ∈ bufReaderAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
private theorem br_rDre_mem : bufReaderRelocDre ∈ bufReaderAtom.relocs := by decide
private theorem br_bytes_len : bufReaderAtom.bytes.length = 349 := by decide +kernel
private theorem br_bound_108 : 0x108 + 5 ≤ bufReaderAtom.bytes.length := by
  rw [br_bytes_len]; decide
private theorem br_noReloc_108_1 : sliceHasNoReloc bufReaderAtom.relocs 0x108 1 = true := by decide
private theorem br_op_108_1 : (bufReaderAtom.bytes.drop 0x108).take 1 = [0xe8#8] := by decide +kernel

private theorem br_notTls (r : RelocSite) : notTlsPaired bufReaderAtom.relocs r := fun r1 hr1 =>
  ⟨fun h => absurd h (br_relocs_noTls r1 hr1).1, fun h => absurd h (br_relocs_noTls r1 hr1).2⟩

private theorem br_dre_targetBase (pl : LinkPlacement) :
    pl.codeTargetBase bufReaderRelocDre.target =
      pl.atomAddr rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id := by
  simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
    Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  rfl

private theorem list_drop_take_of_chunk {xs chunk sub : List (BitVec 8)}
    {cOff cLen off len : Nat}
    (hChunk : (xs.drop cOff).take cLen = chunk)
    (hge : cOff ≤ off) (hle : off + len ≤ cOff + cLen)
    (hSub : (chunk.drop (off - cOff)).take len = sub) :
    (xs.drop off).take len = sub := by
  rw [← hSub, ← hChunk, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  · omega
  · congr 1; omega

private theorem sliceHasNoReloc_sub {relocs : List RelocSite}
    {cOff cLen off len : Nat}
    (hChunk : sliceHasNoReloc relocs cOff cLen = true)
    (hge : cOff ≤ off) (hle : off + len ≤ cOff + cLen) :
    sliceHasNoReloc relocs off len = true := by
  simp only [sliceHasNoReloc, List.all_eq_true, decide_eq_true_eq] at hChunk ⊢
  intro r hr
  rcases hChunk r hr with h1 | h2
  · left; omega
  · right; omega

private abbrev brChunk0 : List (BitVec 8) :=
  [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8, 0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x38#8, 0x4c#8, 0x8b#8, 0x07#8, 0x4c#8, 0x8b#8, 0x67#8, 0x10#8, 0x4c#8, 0x8b#8, 0x6f#8, 0x18#8, 0x4c#8, 0x89#8, 0xeb#8, 0x4c#8, 0x29#8, 0xe3#8, 0x48#8, 0x8b#8, 0x0e#8, 0x4c#8, 0x8b#8, 0x7e#8, 0x10#8, 0x48#8, 0x89#8, 0xc8#8, 0x4c#8, 0x29#8, 0xf8#8, 0x48#8, 0x39#8, 0xc3#8, 0x0f#8, 0x86#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8]
private abbrev brChunk1 : List (BitVec 8) :=
  [0x48#8, 0x83#8, 0xc7#8, 0x10#8, 0x4d#8, 0x39#8, 0xe5#8, 0x74#8, 0x25#8]
private abbrev brChunk2 : List (BitVec 8) :=
  [0x49#8, 0x01#8, 0xdf#8, 0x4c#8, 0x89#8, 0x7e#8, 0x10#8, 0x0f#8, 0x57#8, 0xc0#8, 0x0f#8, 0x11#8, 0x07#8, 0x48#8, 0x89#8, 0xf7#8, 0x31#8, 0xf6#8]
private abbrev brChunk3 : List (BitVec 8) :=
  [0xa8#8, 0x01#8, 0x74#8, 0x2f#8]
private abbrev brChunk4 : List (BitVec 8) :=
  [0x31#8, 0xc0#8, 0xeb#8, 0x07#8]
private abbrev brChunk5 : List (BitVec 8) :=
  [0x48#8, 0x01#8, 0xda#8, 0x48#8, 0x83#8, 0xc4#8, 0x38#8, 0x5b#8, 0x41#8, 0x5c#8, 0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]

private theorem brChunk0_noRel : sliceHasNoReloc bufReaderAtom.relocs 0x0 0x38 = true := by decide
private theorem brChunk1_noRel : sliceHasNoReloc bufReaderAtom.relocs 0xc8 0x9 = true := by decide
private theorem brChunk2_noRel : sliceHasNoReloc bufReaderAtom.relocs 0xf6 0x12 = true := by decide
private theorem brChunk3_noRel : sliceHasNoReloc bufReaderAtom.relocs 0x10d 0x4 = true := by decide
private theorem brChunk4_noRel : sliceHasNoReloc bufReaderAtom.relocs 0x140 0x4 = true := by decide
private theorem brChunk5_noRel : sliceHasNoReloc bufReaderAtom.relocs 0x14b 0x12 = true := by decide

private theorem brChunk0_eq : (bufReaderAtom.bytes.drop 0x0).take 0x38 = brChunk0 := by decide +kernel
private theorem brChunk1_eq : (bufReaderAtom.bytes.drop 0xc8).take 0x9 = brChunk1 := by decide +kernel
private theorem brChunk2_eq : (bufReaderAtom.bytes.drop 0xf6).take 0x12 = brChunk2 := by decide +kernel
private theorem brChunk3_eq : (bufReaderAtom.bytes.drop 0x10d).take 0x4 = brChunk3 := by decide +kernel
private theorem brChunk4_eq : (bufReaderAtom.bytes.drop 0x140).take 0x4 = brChunk4 := by decide +kernel
private theorem brChunk5_eq : (bufReaderAtom.bytes.drop 0x14b).take 0x12 = brChunk5 := by decide +kernel

private def brLookupChunk (off len : Nat) : Option (List (BitVec 8)) :=
  if off + len ≤ 0x38 then some ((brChunk0.drop off).take len)
  else if 0xc8 ≤ off ∧ off + len ≤ 0xd1 then some ((brChunk1.drop (off - 0xc8)).take len)
  else if 0xf6 ≤ off ∧ off + len ≤ 0x108 then some ((brChunk2.drop (off - 0xf6)).take len)
  else if 0x10d ≤ off ∧ off + len ≤ 0x111 then some ((brChunk3.drop (off - 0x10d)).take len)
  else if 0x140 ≤ off ∧ off + len ≤ 0x144 then some ((brChunk4.drop (off - 0x140)).take len)
  else if 0x14b ≤ off ∧ off + len ≤ 0x15d then some ((brChunk5.drop (off - 0x14b)).take len)
  else none

private theorem br_code_of_chunk {pl : LinkPlacement} {slice chunk sub : List (BitVec 8)}
    {cOff cLen off len : Nat}
    (hReal : codeAtomRealizesSlice bufReaderAtom pl slice = true)
    (hNoRel : sliceHasNoReloc bufReaderAtom.relocs cOff cLen = true)
    (hBound : cOff + cLen ≤ 349)
    (hChunk : (bufReaderAtom.bytes.drop cOff).take cLen = chunk)
    (hge : cOff ≤ off) (hle : off + len ≤ cOff + cLen)
    (hSub : (chunk.drop (off - cOff)).take len = sub) :
    X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hReal
    (sliceHasNoReloc_sub hNoRel hge hle)
    (br_bytes_len.symm ▸ Nat.le_trans hle hBound)
    (list_drop_take_of_chunk hChunk hge hle hSub)

private theorem br_code {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice bufReaderAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (h : brLookupChunk off len = some sub) :
    X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 off) sub := by
  unfold brLookupChunk at h
  split at h
  · exact br_code_of_chunk hReal brChunk0_noRel (by decide) brChunk0_eq (Nat.zero_le _) (by omega) (Option.some.inj h)
  · split at h
    · exact br_code_of_chunk hReal brChunk1_noRel (by decide) brChunk1_eq (by omega) (by omega) (Option.some.inj h)
    · split at h
      · exact br_code_of_chunk hReal brChunk2_noRel (by decide) brChunk2_eq (by omega) (by omega) (Option.some.inj h)
      · split at h
        · exact br_code_of_chunk hReal brChunk3_noRel (by decide) brChunk3_eq (by omega) (by omega) (Option.some.inj h)
        · split at h
          · exact br_code_of_chunk hReal brChunk4_noRel (by decide) brChunk4_eq (by omega) (by omega) (Option.some.inj h)
          · split at h
            · exact br_code_of_chunk hReal brChunk5_noRel (by decide) brChunk5_eq (by omega) (by omega) (Option.some.inj h)
            · cases h

private def brSavedFrame (rsp0 retAddr : BitVec 64) (rb : X86Regs) : X86.SepProp :=
  X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
  X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .r13) ∗
  X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .r12) ∗
  X86.ptsToU64 (rsp0 - 48#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToUninit (rsp0 - 104#64) 56 ∗
  X86.ptsToU64 rsp0 .full retAddr

private theorem evalCond_be_zero (x : BitVec 64) (df : Bool) :
    evalCond .be (computeSub .Q64 0#64 x false df).2 = true := by
  unfold evalCond computeSub
  simp only [opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hlt : (0#64 : BitVec 64).toNat < (x &&& 0xffffffffffffffff#64).toNat := by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
      have hne : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    have hcf : decide ((0#64 &&& 0xffffffffffffffff#64 : BitVec 64).toNat < (x &&& 0xffffffffffffffff#64).toNat) = true := by
      rw [show (0#64 &&& 0xffffffffffffffff#64 : BitVec 64) = 0#64 from rfl]
      exact decide_eq_true hlt
    rw [hcf]; rfl

/-- `<BufReader<StdinRaw> as Read>::read_to_end(&mut self, &mut Vec<u8>)` when the internal buffer
    is empty (`pos = filled`): resets `(pos, filled) := (0, 0)` and delegates to
    `default_read_to_end::<Stdin>`. -/
public theorem bufReaderStdinReadToEnd_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {bufReaderPtr vecPtr rawBufPtr pos initPtr : BitVec 64}
    {qBuf : Dfrac} {initCap calleeStack : Nat}
    {bsInit readBytes : List (BitVec 8)}
    {Pinner : X86.SepProp} {Qinner : Nat → BitVec 64 → X86.SepProp}
    (hCtxAtom : ctx ⊢ CodeAtomLoaded bufReaderAtom pl)
    (hNoExt : ∀ off < bufReaderAtom.bytes.length,
      runCfg.prog.externAt? (pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 off) = none)
    (hDefaultRead : FnSpecAt runCfg
      (pl.atomAddr rINvNtCsiaXzZB6mOEP_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom.id)
      ctx
      (defaultReadToEndOkFnSpec vecPtr initCap initPtr bsInit readBytes Pinner Qinner calleeStack)) :
    FnSpecAt runCfg (pl.atomAddr bufReaderAtom.id) ctx
      (bufReaderStdinReadToEndOkFnSpec bufReaderPtr vecPtr initCap initPtr bsInit readBytes
        (X86.ptsToU64 bufReaderPtr qBuf rawBufPtr ∗
         X86.ptsToU64 (bufReaderPtr + 0x10#64) .full pos ∗
         X86.ptsToU64 (bufReaderPtr + 0x18#64) .full pos ∗ Pinner)
        (fun c p =>
         X86.ptsToU64 bufReaderPtr qBuf rawBufPtr ∗
         X86.ptsToU64 (bufReaderPtr + 0x10#64) .full 0#64 ∗
         X86.ptsToU64 (bufReaderPtr + 0x18#64) .full 0#64 ∗ Qinner c p)
        (112 + calleeStack)) := by
  have hNoExt' : ∀ off < 349,
      runCfg.prog.externAt? (pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 off) = none :=
    fun off h => hNoExt off (br_bytes_len.symm ▸ h)
  intro rb0 retAddr cap hAlignEntry hDf0 hCap
  dsimp only [bufReaderStdinReadToEndOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCap ⊢
  rw [readCallConvArgs_sysv6Ret2]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.bupd_post ?_
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCtxAtom)))
      (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = bufReaderPtr ∧ rb0.readReg64 .rsi = vecPtr⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0⟩ => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hRsp0 : rb0.readReg64 .rsp = rsp0 := rfl
  have hRspGeCap' : cap ≤ rsp0.toNat := hRspGeCap
  have h104 : 104 ≤ cap := by omega
  have hAlign104 : X86.rspAligned16 (rsp0 - 104#64) := by
    have hAlignRbp : X86.rspAligned16 (rsp0 - 8#64) :=
      rspAlignedEntry_sub8_aligned16 (rsp0 := rsp0) hAlignEntry (by omega)
    have h1 := rspAligned16_sub_aligned16 (k := 96) hAlignRbp (by decide) (by
      have hSub : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 8 ≤ rsp0.toNat by omega))]; rfl
      omega)
    simpa [bv64_sub_sub_const rsp0 8#64 96#64 104#64 rfl] using h1
  have hRsp104Ge8 : 8 ≤ (rsp0 - 104#64).toNat := by
    have hSub : (rsp0 - 104#64).toNat = rsp0.toNat - 104 := by
      rw [BitVec.toNat_sub_of_le (by show (104#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 104 ≤ rsp0.toNat by omega))]; rfl
    omega
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104) := by
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 104) h104) ?_
    have h104eq : X86.ptsToUninit (rsp0 - 104#64) 104 =
        (X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 104#64) (n := 56) (m := 48) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 104#64 56 48#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 48#64 8 40#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 40#64 8 32#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 32#64 8 24#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    rw [show BitVec.ofNat 64 104 = 104#64 from rfl, h104eq]; sep_perm
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStackSplit) ?_
    sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ _)) ?_
  -- 0x00..0x0d: push rbp, mov rbp rsp, push r15..rbx, sub rsp 0x38
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (by simpa using hNoExt' 0 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00; rw [hRsp0] at h00
  have hc0 := br_code hReal 0 1 [0x55#8] rfl
  rw [show pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0 = pl.atomAddr bufReaderAtom.id from BitVec.add_zero _] at hc0
  refine step_bind_c hc0 h00 (by fast_sep) ?_
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb0.writeReg64 .rsp (rsp0 - 8#64))
    (hNoExt' 1 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 1 3 [0x48#8, 0x89#8, 0xe5#8] rfl) h01 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb04 hrb04 => ?_
  have hRsp04 : rb04.readReg64 .rsp = rsp0 - 8#64 := by
    rw [hrb04, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hPres04 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → rb04.readReg64 r = rb0.readReg64 r := fun r h1 h2 => by
    rw [hrb04, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 4)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb04) (hNoExt' 4 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [hRsp04, bv64_sub_sub_const rsp0 8#64 8#64 16#64 rfl, hPres04 .r15 (by decide) (by decide)] at h04
  refine step_bind_c (br_code hReal 4 2 [0x41#8, 0x57#8] rfl) h04 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 6)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb04.writeReg64 .rsp (rsp0 - 16#64))
    (hNoExt' 6 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 16#64 8#64 24#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres04 .r14 (by decide) (by decide)] at h06
  refine step_bind_c (br_code hReal 6 2 [0x41#8, 0x56#8] rfl) h06 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 8)
    (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := (rb04.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rsp (rsp0 - 24#64))
    (hNoExt' 8 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h08
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 24#64 8#64 32#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
    hPres04 .r13 (by decide) (by decide)] at h08
  refine step_bind_c (br_code hReal 8 2 [0x41#8, 0x55#8] rfl) h08 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb0a hrb0a => ?_
  have hRsp0a : rb0a.readReg64 .rsp = rsp0 - 32#64 := by rw [hrb0a, readReg64_writeReg64_self]
  have hPres0a : ∀ r : Reg64, r ≠ .rsp → rb0a.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb0a, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
  have h0a := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xa)
    (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb0a) (hNoExt' 0xa (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0a
  rw [hRsp0a, bv64_sub_sub_const rsp0 32#64 8#64 40#64 rfl, hPres0a .r12 (by decide),
    hPres04 .r12 (by decide) (by decide)] at h0a
  refine step_bind_c (br_code hReal 0xa 2 [0x41#8, 0x54#8] rfl) h0a (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xc)
    (bs := [0x53#8]) (src := .rbx) (rb := rb0a.writeReg64 .rsp (rsp0 - 40#64))
    (hNoExt' 0xc (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0c
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 40#64 8#64 48#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres0a .rbx (by decide),
    hPres04 .rbx (by decide) (by decide)] at h0c
  refine step_bind_c (br_code hReal 0xc 1 [0x53#8] rfl) h0c (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb0d hrb0d => ?_
  have hRsp0d : rb0d.readReg64 .rsp = rsp0 - 48#64 := by rw [hrb0d, readReg64_writeReg64_self]
  have hPres0d : ∀ r : Reg64, r ≠ .rsp → rb0d.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb0d, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm, hPres0a r h1]
  have hDf0d : rb0d.rflags.df = false := by
    rw [hrb0d, rflags_writeReg64, rflags_writeReg64, hrb0a, rflags_writeReg64, rflags_writeReg64,
      rflags_writeReg64, hrb04, rflags_writeReg64, rflags_writeReg64]; exact hDf0
  have h0d := step_sub_reg64_imm (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xd)
    (imm := 0x38#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8]) (r := .rsp) (rb := rb0d)
    (hNoExt' 0xd (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0xd 4 [0x48#8, 0x83#8, 0xec#8, 0x38#8] rfl) h0d (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb11 hrb11 => ?_
  refine X86.Reaches.mono_pre (by
    unfold brSavedFrame X86.retSlot; sep_perm :
    _ ⊢ (X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ X86.regsOwn rb11 ∗ brSavedFrame rsp0 retAddr rb0 ∗ _)) ?_
  have hRsp11 : rb11.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_self, hRsp0d]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have hPres11 : ∀ r : Reg64, r ≠ .rsp → rb11.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, hPres0d r h1]
  have hRdi11 : rb11.readReg64 .rdi = bufReaderPtr := by rw [hPres11 .rdi (by decide), hPres04 .rdi (by decide) (by decide), hRdi0]
  have hRsi11 : rb11.readReg64 .rsi = vecPtr := by rw [hPres11 .rsi (by decide), hPres04 .rsi (by decide) (by decide), hRsi0]
  have hDf11 : rb11.rflags.df = false := by rw [hrb11, rflags_setRFlags, rflags_df_computeSub]; exact hDf0d
  -- 0x11: mov r8, [rdi]; 0x14: mov r12, [rdi+0x10]; 0x18: mov r13, [rdi+0x18]
  have h11 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x11)
    (disp := 0#64) (bs := [0x4c#8, 0x8b#8, 0x07#8]) (dst := .r8) (base := .rdi)
    (rb := rb11) (q := qBuf) (v := rawBufPtr) (hNoExt' 0x11 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h11; rw [hRdi11, BitVec.add_zero] at h11
  refine step_bind_c (br_code hReal 0x11 3 [0x4c#8, 0x8b#8, 0x07#8] rfl) h11 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h14 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x14)
    (disp := 0x10#64) (bs := [0x4c#8, 0x8b#8, 0x67#8, 0x10#8]) (dst := .r12) (base := .rdi)
    (rb := rb11.writeReg64 .r8 rawBufPtr) (q := .full) (v := pos)
    (hNoExt' 0x14 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h14; rw [readReg64_writeReg64_of_ne _ (by decide), hRdi11] at h14
  refine step_bind_c (br_code hReal 0x14 4 [0x4c#8, 0x8b#8, 0x67#8, 0x10#8] rfl) h14 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h18 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x18)
    (disp := 0x18#64) (bs := [0x4c#8, 0x8b#8, 0x6f#8, 0x18#8]) (dst := .r13) (base := .rdi)
    (rb := (rb11.writeReg64 .r8 rawBufPtr).writeReg64 .r12 pos) (q := .full) (v := pos)
    (hNoExt' 0x18 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h18
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRdi11] at h18
  refine step_bind_c (br_code hReal 0x18 4 [0x4c#8, 0x8b#8, 0x6f#8, 0x18#8] rfl) h18 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb1c hrb1c => ?_
  -- 0x1c: mov rbx, r13; 0x1f: sub rbx, r12 -> rbx = 0
  have h1c := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x1c)
    (bs := [0x4c#8, 0x89#8, 0xeb#8]) (dst := .rbx) (src := .r13) (rb := rb1c)
    (hNoExt' 0x1c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x1c 3 [0x4c#8, 0x89#8, 0xeb#8] rfl) h1c (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h1f := step_sub_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x1f)
    (bs := [0x4c#8, 0x29#8, 0xe3#8]) (dst := .rbx) (src := .r12) (rb := rb1c.writeReg64 .rbx (rb1c.readReg64 .r13))
    (hNoExt' 0x1f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x1f 3 [0x4c#8, 0x29#8, 0xe3#8] rfl) h1f (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb22 hrb22 => ?_
  have hRbx22 : rb22.readReg64 .rbx = 0#64 := by
    rw [hrb22, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ (by decide), hrb1c, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, BitVec.sub_self]
  have hPres22 : ∀ r : Reg64, r ≠ .r8 → r ≠ .r12 → r ≠ .r13 → r ≠ .rbx → rb22.readReg64 r = rb11.readReg64 r :=
    fun r h1 h2 h3 h4 => by
      rw [hrb22, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h4.symm, readReg64_writeReg64_of_ne _ h4.symm,
        hrb1c, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
        readReg64_writeReg64_of_ne _ h1.symm]
  have hR1222 : rb22.readReg64 .r12 = pos := by
    rw [hrb22, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb1c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hR1322 : rb22.readReg64 .r13 = pos := by
    rw [hrb22, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb1c, readReg64_writeReg64_self]
  have hRsi22 : rb22.readReg64 .rsi = vecPtr := by
    rw [hPres22 .rsi (by decide) (by decide) (by decide) (by decide), hRsi11]
  have hDf22 : rb22.rflags.df = false := by
    rw [hrb22, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64, hrb1c,
      rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]; exact hDf11
  -- 0x22: mov rcx, [rsi]; 0x25: mov r15, [rsi+0x10]; 0x29: mov rax, rcx; 0x2c: sub rax, r15; 0x2f: cmp rbx, rax; 0x32: jbe 0xc8
  have h22 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x22)
    (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x0e#8]) (dst := .rcx) (base := .rsi)
    (rb := rb22) (q := .full) (v := BitVec.ofNat 64 initCap)
    (hNoExt' 0x22 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h22; rw [hRsi22, BitVec.add_zero] at h22
  refine step_bind_c (br_code hReal 0x22 3 [0x48#8, 0x8b#8, 0x0e#8] rfl) h22 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h25 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x25)
    (disp := 0x10#64) (bs := [0x4c#8, 0x8b#8, 0x7e#8, 0x10#8]) (dst := .r15) (base := .rsi)
    (rb := rb22.writeReg64 .rcx (BitVec.ofNat 64 initCap)) (q := .full) (v := BitVec.ofNat 64 bsInit.length)
    (hNoExt' 0x25 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h25; rw [readReg64_writeReg64_of_ne _ (by decide), hRsi22] at h25
  refine step_bind_c (br_code hReal 0x25 4 [0x4c#8, 0x8b#8, 0x7e#8, 0x10#8] rfl) h25 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb29 hrb29 => ?_
  have h29 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x29)
    (bs := [0x48#8, 0x89#8, 0xc8#8]) (dst := .rax) (src := .rcx) (rb := rb29)
    (hNoExt' 0x29 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x29 3 [0x48#8, 0x89#8, 0xc8#8] rfl) h29 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h2c := step_sub_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x2c)
    (bs := [0x4c#8, 0x29#8, 0xf8#8]) (dst := .rax) (src := .r15) (rb := rb29.writeReg64 .rax (rb29.readReg64 .rcx))
    (hNoExt' 0x2c (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x2c 3 [0x4c#8, 0x29#8, 0xf8#8] rfl) h2c (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb2f hrb2f => ?_
  have hPres2f : ∀ r : Reg64, r ≠ .rcx → r ≠ .r15 → r ≠ .rax → rb2f.readReg64 r = rb22.readReg64 r :=
    fun r h1 h2 h3 => by
      rw [hrb2f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h3.symm,
        hrb29, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have hRbx2f : rb2f.readReg64 .rbx = 0#64 := by rw [hPres2f .rbx (by decide) (by decide) (by decide), hRbx22]
  have hR152f : rb2f.readReg64 .r15 = BitVec.ofNat 64 bsInit.length := by
    rw [hrb2f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb29, readReg64_writeReg64_self]
  have hDf2f : rb2f.rflags.df = false := by
    rw [hrb2f, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64, hrb29,
      rflags_writeReg64, rflags_writeReg64]; exact hDf22
  have h2f := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x2f)
    (bs := [0x48#8, 0x39#8, 0xc3#8]) (r1 := .rbx) (r2 := .rax) (rb := rb2f)
    (hNoExt' 0x2f (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x2f 3 [0x48#8, 0x39#8, 0xc3#8] rfl) h2f (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hcc32 : evalCond .be (computeSub .Q64 (rb2f.readReg64 .rbx) (rb2f.readReg64 .rax) false rb2f.rflags.df).2 = true := by
    rw [hRbx2f]; exact evalCond_be_zero _ _
  have h32 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x32)
    (disp := 0x90#64) (bs := [0x0f#8, 0x86#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8]) (cc := .be) (taken := true)
    (rb := rb2f.setRFlags (computeSub .Q64 (rb2f.readReg64 .rbx) (rb2f.readReg64 .rax) false rb2f.rflags.df).2)
    (hNoExt' 0x32 (by decide)) (by decide) (by decide) (by decide) hcc32
  simp only [↓reduceIte] at h32
  refine step_bind_c (br_code hReal 0x32 6 [0x0f#8, 0x86#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8] rfl) h32 (by fast_sep) ?_
  dsimp only [List.length]
  rw [bv64_add3_const (pl.atomAddr bufReaderAtom.id) (BitVec.ofNat 64 0x32) (BitVec.ofNat 64 6) 0x90#64 (BitVec.ofNat 64 0xc8) rfl]
  refine reaches_abstract_rb fun rbc8 hrbc8 => ?_
  -- 0xc8: add rdi, 0x10; 0xcc: cmp r13, r12; 0xcf: je 0xf6 TAKEN
  have hc8 := step_add_reg64_imm (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xc8)
    (imm := 0x10#64) (bs := [0x48#8, 0x83#8, 0xc7#8, 0x10#8]) (r := .rdi) (rb := rbc8)
    (hNoExt' 0xc8 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0xc8 4 [0x48#8, 0x83#8, 0xc7#8, 0x10#8] rfl) hc8 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rbcc hrbcc => ?_
  have hRdi_cc : rbcc.readReg64 .rdi = bufReaderPtr + 0x10#64 := by
    rw [hrbcc, readReg64_setRFlags, readReg64_writeReg64_self, hrbc8, readReg64_setRFlags,
      hPres2f .rdi (by decide) (by decide) (by decide), hPres22 .rdi (by decide) (by decide) (by decide) (by decide), hRdi11]
  have hPres_cc : ∀ r : Reg64, r ≠ .rdi → rbcc.readReg64 r = rb2f.readReg64 r := fun r hne => by
    rw [hrbcc, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm, hrbc8, readReg64_setRFlags]
  have hR12_cc : rbcc.readReg64 .r12 = pos := by
    rw [hPres_cc .r12 (by decide), hPres2f .r12 (by decide) (by decide) (by decide), hR1222]
  have hR13_cc : rbcc.readReg64 .r13 = pos := by
    rw [hPres_cc .r13 (by decide), hPres2f .r13 (by decide) (by decide) (by decide), hR1322]
  have hDf_cc : rbcc.rflags.df = false := by
    rw [hrbcc, rflags_setRFlags, rflags_df_computeAdd, hrbc8, rflags_setRFlags, rflags_df_computeSub]; exact hDf2f
  have hcc := step_cmp_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xcc)
    (bs := [0x4d#8, 0x39#8, 0xe5#8]) (r1 := .r13) (r2 := .r12) (rb := rbcc)
    (hNoExt' 0xcc (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0xcc 3 [0x4d#8, 0x39#8, 0xe5#8] rfl) hcc (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hcccf : evalCond .e (computeSub .Q64 (rbcc.readReg64 .r13) (rbcc.readReg64 .r12) false rbcc.rflags.df).2 = true := by
    rw [evalCond, hR13_cc, hR12_cc]
    simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.sub_self]
    decide
  have hcf := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xcf)
    (disp := 0x25#64) (bs := [0x74#8, 0x25#8]) (cc := .e) (taken := true)
    (rb := rbcc.setRFlags (computeSub .Q64 (rbcc.readReg64 .r13) (rbcc.readReg64 .r12) false rbcc.rflags.df).2)
    (hNoExt' 0xcf (by decide)) (by decide) (by decide) (by decide) hcccf
  simp only [↓reduceIte] at hcf
  refine step_bind_c (br_code hReal 0xcf 2 [0x74#8, 0x25#8] rfl) hcf (by fast_sep) ?_
  dsimp only [List.length]
  rw [bv64_add3_const (pl.atomAddr bufReaderAtom.id) (BitVec.ofNat 64 0xcf) (BitVec.ofNat 64 2) 0x25#64 (BitVec.ofNat 64 0xf6) rfl]
  refine reaches_abstract_rb fun rbf6 hrbf6 => ?_
  -- 0xf6: add r15, rbx; 0xf9: mov [rsi+0x10], r15; 0xfd: xorps xmm0, xmm0; 0x100: movups [rdi], xmm0
  have hf6 := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xf6)
    (bs := [0x49#8, 0x01#8, 0xdf#8]) (dst := .r15) (src := .rbx) (rb := rbf6)
    (hNoExt' 0xf6 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0xf6 3 [0x49#8, 0x01#8, 0xdf#8] rfl) hf6 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rbf9 hrbf9 => ?_
  have hR15f9 : rbf9.readReg64 .r15 = BitVec.ofNat 64 bsInit.length := by
    simp only [hrbf9, readReg64_setRFlags, readReg64_writeReg64_self, hrbf6]
    rw [hPres_cc .r15 (by decide), hR152f, hPres_cc .rbx (by decide), hRbx2f, BitVec.add_zero]
  have hPresf9 : ∀ r : Reg64, r ≠ .r15 → rbf9.readReg64 r = rbcc.readReg64 r := fun r hne => by
    rw [hrbf9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hne.symm, hrbf6, readReg64_setRFlags]
  have hRsif9 : rbf9.readReg64 .rsi = vecPtr := by
    rw [hPresf9 .rsi (by decide), hPres_cc .rsi (by decide), hPres2f .rsi (by decide) (by decide) (by decide), hRsi22]
  have hRdif9 : rbf9.readReg64 .rdi = bufReaderPtr + 0x10#64 := by rw [hPresf9 .rdi (by decide), hRdi_cc]
  have hDff9 : rbf9.rflags.df = false := by
    rw [hrbf9, rflags_setRFlags, rflags_df_computeAdd, hrbf6, rflags_setRFlags, rflags_df_computeSub]; exact hDf_cc
  have hf9 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xf9)
    (disp := 0x10#64) (bs := [0x4c#8, 0x89#8, 0x7e#8, 0x10#8]) (base := .rsi) (src := .r15)
    (rb := rbf9) (vOld := BitVec.ofNat 64 bsInit.length)
    (hNoExt' 0xf9 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hf9; rw [hRsif9, hR15f9] at hf9
  refine step_bind_c (br_code hReal 0xf9 4 [0x4c#8, 0x89#8, 0x7e#8, 0x10#8] rfl) hf9 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hfd := step_xorps_self (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0xfd)
    (bs := [0x0f#8, 0x57#8, 0xc0#8]) (x := .xmm0) (rb := rbf9)
    (hNoExt' 0xfd (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0xfd 3 [0x0f#8, 0x57#8, 0xc0#8] rfl) hfd (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h100 := step_movups_mem128_u64x2 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x100)
    (disp := 0#64) (bs := [0x0f#8, 0x11#8, 0x07#8]) (base := .rdi) (src := .xmm0)
    (rb := rbf9.writeXmm .xmm0 0#128) (v0Old := pos) (v1Old := pos) (v0New := 0#64) (v1New := 0#64)
    (hNoExt' 0x100 (by decide)) (by decide) (by decide) (by decide)
    (by simp [X86Regs.readXmm, X86Regs.writeXmm, XmmRegFile.get, XmmRegFile.set])
    (by simp [X86Regs.readXmm, X86Regs.writeXmm, XmmRegFile.get, XmmRegFile.set])
  dsimp only [List.length] at h100
  rw [readReg64_writeXmm, hRdif9, BitVec.add_zero, bv64_add_add_const bufReaderPtr 0x10#64 8#64 0x18#64] at h100
  refine step_bind_c (br_code hReal 0x100 3 [0x0f#8, 0x11#8, 0x07#8] rfl) h100 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  -- 0x103: mov rdi, rsi; 0x106: xor esi, esi; 0x108: call default_read_to_end
  have h103 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x103)
    (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rbf9.writeXmm .xmm0 0#128)
    (hNoExt' 0x103 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x103 3 [0x48#8, 0x89#8, 0xf7#8] rfl) h103 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h106 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x106)
    (bs := [0x31#8, 0xf6#8]) (r := .rsi)
    (rb := (rbf9.writeXmm .xmm0 0#128).writeReg64 .rdi ((rbf9.writeXmm .xmm0 0#128).readReg64 .rsi))
    (hNoExt' 0x106 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (br_code hReal 0x106 2 [0x31#8, 0xf6#8] rfl)
    h106 (by fast_sep) fun rb108 hrb108 => ?_
  rw [bv64_add_ofNat]
  have hRsp108 : rb108.readReg64 .rsp = rsp0 - 104#64 := by
    rw [← readReg64_of_agree0 hrb108, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeXmm, hPresf9 .rsp (by decide),
      hPres_cc .rsp (by decide), hPres2f .rsp (by decide) (by decide) (by decide),
      hPres22 .rsp (by decide) (by decide) (by decide) (by decide), hRsp11]
  have hRbx108 : rb108.readReg64 .rbx = 0#64 := by
    rw [← readReg64_of_agree0 hrb108, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeXmm, hPresf9 .rbx (by decide),
      hPres_cc .rbx (by decide), hRbx2f]
  have hDf108 : rb108.rflags.df = false := by
    rw [← rflags_df_of_agree hrb108, rflags_setRFlags, computeLogicFlags_df, rflags_writeReg64,
      rflags_writeXmm]; exact hDff9
  have hDreArgs : rb108.readReg64 .rdi = vecPtr ∧ rb108.readReg64 .rsi = 0#64 := by
    refine ⟨?_, ?_⟩
    · rw [← readReg64_of_agree0 hrb108, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_self, readReg64_writeXmm, hRsif9]
    · rw [← readReg64_of_agree0 hrb108, readReg64_setRFlags, readReg64_writeReg64_self]
  have hDreCall := step_plt32_call (runCfg := runCfg) (atom := bufReaderAtom) (pl := pl) (slice := slice)
    (off := 0x108) (r := bufReaderRelocDre) (ctx := ctx)
    (fnSpec := defaultReadToEndOkFnSpec vecPtr initCap initPtr bsInit readBytes Pinner Qinner calleeStack)
    (rb := rb108) (cap := cap - 104)
    hReal (codeAtomRealizesSlice_bounds hReal).1 br_rDre_mem rfl rfl rfl (br_notTls _) rfl
    br_bound_108 (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal br_noReloc_108_1, br_op_108_1])
    (hNoExt' 0x108 (by decide))
    (by simp [defaultReadToEndOkFnSpec, sysv6Ret2Cc, mkX86Cc])
    (by rw [hRsp108]; exact hAlign104) (by rw [hRsp108]; exact hRsp104Ge8)
    hDf108 (by dsimp only [defaultReadToEndOkFnSpec]; omega)
    (by rw [br_dre_targetBase]; exact hDefaultRead)
  rw [hRsp108] at hDreCall
  dsimp only [defaultReadToEndOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hDreCall
  rw [readCallConvArgs_sysv6Ret2] at hDreCall
  simp only [X86.emp_sepConj] at hDreCall
  refine step_call_bind_frame hDreCall
    (by
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr bufReaderAtom.id) slice))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ ctx ∗ X86.regsOwn rb108 ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
           X86.ptsTo initPtr .full bsInit ∗
           X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ Pinner)) ∗
          (X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ brSavedFrame rsp0 retAddr rb0 ∗
           X86.ptsToU64 bufReaderPtr qBuf rawBufPtr ∗
           X86.ptsToU64 (bufReaderPtr + 0x10#64) .full 0#64 ∗
           X86.ptsToU64 (bufReaderPtr + 0x18#64) .full 0#64))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hDreArgs (X86.Entails.refl _)))))))
    fun rb10d => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb10d.readReg64 .rsp = rsp0 - 104#64 ∧ SysvPreserved sysv6Ret2Cc (rb108.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb10d⌝ ∗
      (∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜readCallConvRets sysv6Ret2Cc rb10d = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
          bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
        X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
        X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
          (vecCap - (bsInit.length + readBytes.length)) ∗ Qinner vecCap bufPtr) ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost10d => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun vecCap => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun bufPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜readCallConvRets sysv6Ret2Cc rb10d = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
      bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRet10d, hVecLe, hVecLt⟩ => ?_
  have hRsp10d : rb10d.readReg64 .rsp = rsp0 - 104#64 := hPost10d.1
  have hRbx10d : rb10d.readReg64 .rbx = 0#64 := by
    have := hPost10d.2.2.2 (.gpr .rbx) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx108] using this
  have hDf10d : rb10d.rflags.df = false := hPost10d.2.2.1.trans hDf108
  have hRetPair : rb10d.readReg64 .rax = 0#64 ∧ rb10d.readReg64 .rdx = BitVec.ofNat 64 readBytes.length := by
    rw [readCallConvRets_sysv6Ret2] at hRet10d
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet10d
    exact hRet10d
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ _)) ?_
  -- 0x10d: test al, 1; 0x10f: je 0x140 TAKEN; 0x140: xor eax, eax; 0x142: jmp 0x14b; 0x14b: add rdx, rbx
  have h10d := step_test_reg8_imm (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x10d)
    (imm := 1#64) (bs := [0xa8#8, 0x01#8]) (r := .al) (rb := rb10d)
    (hNoExt' 0x10d (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (br_code hReal 0x10d 2 [0xa8#8, 0x01#8] rfl)
    h10d (by fast_sep) fun rb10f hrb10f => ?_
  rw [bv64_add_ofNat]
  have hAl10d : rb10d.readReg8 .al = 0#8 := by
    simp only [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true, ↓reduceIte]
    have h0 : rb10d.regs.get .rax = 0#64 := hRetPair.1
    rw [h0]; rfl
  have hcc10f : evalCond .e rb10f.rflags = true := by
    rw [evalCond, ← rflags_zf_of_agree_af hrb10f, rflags_setRFlags, hAl10d, computeLogicFlags_zf]; decide
  have h10f := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x10f)
    (disp := 0x2f#64) (bs := [0x74#8, 0x2f#8]) (cc := .e) (taken := true)
    (rb := rb10f) (hNoExt' 0x10f (by decide)) (by decide) (by decide) (by decide) hcc10f
  simp only [↓reduceIte] at h10f
  refine step_bind_c (br_code hReal 0x10f 2 [0x74#8, 0x2f#8] rfl) h10f (by fast_sep) ?_
  dsimp only [List.length]
  rw [bv64_add3_const (pl.atomAddr bufReaderAtom.id) (BitVec.ofNat 64 0x10f) (BitVec.ofNat 64 2) 0x2f#64 (BitVec.ofNat 64 0x140) rfl]
  have h140 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x140)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb10f) (hNoExt' 0x140 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (br_code hReal 0x140 2 [0x31#8, 0xc0#8] rfl)
    h140 (by fast_sep) fun rb142 hrb142 => ?_
  rw [bv64_add_ofNat]
  have h142 := step_jmp_rel (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x142)
    (disp := 7#64) (bs := [0xeb#8, 0x07#8]) (rb := rb142)
    (hNoExt' 0x142 (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x142 2 [0xeb#8, 0x07#8] rfl) h142 (by fast_sep) ?_
  dsimp only [List.length]
  rw [bv64_add3_const (pl.atomAddr bufReaderAtom.id) (BitVec.ofNat 64 0x142) (BitVec.ofNat 64 2) 7#64 (BitVec.ofNat 64 0x14b) rfl]
  have h14b := step_add_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x14b)
    (bs := [0x48#8, 0x01#8, 0xda#8]) (dst := .rdx) (src := .rbx) (rb := rb142)
    (hNoExt' 0x14b (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x14b 3 [0x48#8, 0x01#8, 0xda#8] rfl) h14b (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb14e hrb14e => ?_
  have hRax14e : rb14e.readReg64 .rax = 0#64 := by
    rw [hrb14e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb142, readReg64_setRFlags, readReg64_writeReg64_self]
  have hRdx14e : rb14e.readReg64 .rdx = BitVec.ofNat 64 readBytes.length := by
    rw [hrb14e, readReg64_setRFlags, readReg64_writeReg64_self,
      ← readReg64_of_agree0 hrb142, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb10f, readReg64_setRFlags, hRetPair.2,
      ← readReg64_of_agree0 hrb142, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb10f, readReg64_setRFlags, hRbx10d, BitVec.add_zero]
  have hRsp14e : rb14e.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb14e, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb142, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb10f, readReg64_setRFlags, hRsp10d]
  have hDf14e : rb14e.rflags.df = false := by
    rw [hrb14e, rflags_setRFlags, rflags_df_computeAdd, ← rflags_df_of_agree hrb142, rflags_setRFlags,
      computeLogicFlags_df, ← rflags_df_of_agree hrb10f, rflags_setRFlags, computeLogicFlags_df]; exact hDf10d
  -- 0x14e..0x15c: add rsp, 0x38; pop rbx, r12, r13, r14, r15, rbp; ret
  have h14e := step_add_reg64_imm (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x14e)
    (imm := 0x38#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x38#8]) (r := .rsp) (rb := rb14e)
    (hNoExt' 0x14e (by decide)) (by decide) (by decide) (by decide)
  refine step_bind_c (br_code hReal 0x14e 4 [0x48#8, 0x83#8, 0xc4#8, 0x38#8] rfl) h14e (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb152 hrb152 => ?_
  refine X86.Reaches.mono_pre (by unfold brSavedFrame; sep_perm) ?_
  have hRsp152 : rb152.readReg64 .rsp = rsp0 - 48#64 := by
    rw [hrb152, readReg64_setRFlags, readReg64_writeReg64_self, hRsp14e]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h152 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x152)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb152) (v := rb0.readReg64 .rbx)
    (hNoExt' 0x152 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h152; rw [hRsp152] at h152
  refine step_bind_c (br_code hReal 0x152 1 [0x5b#8] rfl) h152 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h153 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x153)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12)
    (rb := (rb152.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx))
    (v := rb0.readReg64 .r12) (hNoExt' 0x153 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h153
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h153
  rw [bv64_sub_add_const rsp0 48#64 8#64 40#64] at h153 ⊢
  refine step_bind_c (br_code hReal 0x153 2 [0x41#8, 0x5c#8] rfl) h153 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb155 hrb155 => ?_
  have hRsp155 : rb155.readReg64 .rsp = rsp0 - 32#64 := by
    rw [hrb155, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h155 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x155)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb155) (v := rb0.readReg64 .r13)
    (hNoExt' 0x155 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h155; rw [hRsp155] at h155
  refine step_bind_c (br_code hReal 0x155 2 [0x41#8, 0x5d#8] rfl) h155 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h157 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x157)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14)
    (rb := (rb155.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13))
    (v := rb0.readReg64 .r14) (hNoExt' 0x157 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h157
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h157
  rw [bv64_sub_add_const rsp0 32#64 8#64 24#64] at h157 ⊢
  refine step_bind_c (br_code hReal 0x157 2 [0x41#8, 0x5e#8] rfl) h157 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb159 hrb159 => ?_
  have hRsp159 : rb159.readReg64 .rsp = rsp0 - 16#64 := by
    rw [hrb159, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h159 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x159)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb159) (v := rb0.readReg64 .r15)
    (hNoExt' 0x159 (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h159; rw [hRsp159] at h159
  refine step_bind_c (br_code hReal 0x159 2 [0x41#8, 0x5f#8] rfl) h159 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h15b := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x15b)
    (bs := [0x5d#8]) (dst := .rbp)
    (rb := (rb159.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15))
    (v := rb0.readReg64 .rbp) (hNoExt' 0x15b (by decide)) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h15b
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h15b
  rw [bv64_sub_add_const rsp0 16#64 8#64 8#64] at h15b ⊢
  refine step_bind_c (br_code hReal 0x15b 1 [0x5d#8] rfl) h15b (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb15c hrb15c => ?_
  have hRsp15c : rb15c.readReg64 .rsp = rsp0 := by
    rw [hrb15c, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; exact bv64_sub_add_cancel _ _
  have h15c := X86.step_ret (q := .full) (cfg := runCfg) (pc := pl.atomAddr bufReaderAtom.id + BitVec.ofNat 64 0x15c)
    (rb := rb15c) (retAddr := retAddr) (hNoExt' 0x15c (by decide))
  dsimp only at h15c; rw [hRsp15c] at h15c
  let rbOut := rb15c.writeReg64 .rsp (rsp0 + 8#64)
  have hPresOut : SysvPreserved sysv6Ret2Cc rb0 rbOut := by
    refine ⟨by simp [rbOut, readReg64_writeReg64_self, rsp0],
      by
        have hDfOut : rbOut.rflags.df = false := by
          rw [show rbOut.rflags = rb15c.rflags from rfl, hrb15c, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb159, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb155, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb152, rflags_setRFlags, rflags_df_computeAdd]; exact hDf14e
        exact hDfOut.trans hDf0.symm,
      fun loc hloc => ?_⟩
    simp only [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb15c, hrb159, hrb155]
  have hRetOut : readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] := by
    rw [readCallConvRets_sysv6Ret2]
    have hRaxOut : rbOut.readReg64 .rax = 0#64 := by
      simp [rbOut, readReg64_writeReg64_ite, hrb15c, hrb159, hrb155, hrb152,
        readReg64_setRFlags, hRax14e]
    have hRdxOut : rbOut.readReg64 .rdx = BitVec.ofNat 64 readBytes.length := by
      simp [rbOut, readReg64_writeReg64_ite, hrb15c, hrb159, hrb155, hrb152,
        readReg64_setRFlags, hRdx14e]
    rw [hRaxOut, hRdxOut]
  refine X86.Reaches.conseq (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt (pl.atomAddr bufReaderAtom.id) slice ∗ X86.regsOwn rb15c ∗ X86.ptsToU64 rsp0 .full retAddr) ∗ _)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (br_code hReal 0x15c 1 [0xc3#8] rfl)))
    (fun pc' => ?_) (X86.Reaches.frame _ h15c)
  refine X86.Entails.trans (by sep_perm : (⌜pc' = retAddr⌝ ∗ _) ∗ _ ⊢ ⌜pc' = retAddr⌝ ∗ _) ?_
  refine X86.pure_sepConj_elim_left fun hpc => ?_
  subst pc'
  have hu48 := ptsToU64_to_uninit (rsp0 - 48#64) (rb0.readReg64 .rbx)
  have hu40 := ptsToU64_to_uninit (rsp0 - 40#64) (rb0.readReg64 .r12)
  have hu32 := ptsToU64_to_uninit (rsp0 - 32#64) (rb0.readReg64 .r13)
  have hu24 := ptsToU64_to_uninit (rsp0 - 24#64) (rb0.readReg64 .r14)
  have hu16 := ptsToU64_to_uninit (rsp0 - 16#64) (rb0.readReg64 .r15)
  have hu08 := ptsToU64_to_uninit (rsp0 - 8#64) (rb0.readReg64 .rbp)
  have h6u : X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢
      |==> (X86.ptsToUninit (rsp0 - 48#64) 8 ∗ X86.ptsToUninit (rsp0 - 40#64) 8 ∗
        X86.ptsToUninit (rsp0 - 32#64) 8 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
        X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) :=
    X86.Entails.trans (X86.sepConj_mono hu48 (X86.Entails.trans (X86.sepConj_mono hu40
      (X86.Entails.trans (X86.sepConj_mono hu32 (X86.Entails.trans (X86.sepConj_mono hu24
        (X86.Entails.trans (X86.sepConj_mono hu16 hu08) (X86.bupd_sepConj _ _)))
        (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ h6u) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have hMerge : X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104) ⊢
      X86.stackBytes rsp0 cap := by
    have h104eq : X86.ptsToUninit (rsp0 - 104#64) 104 =
        (X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 104#64) (n := 56) (m := 48) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 104#64 56 48#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 48#64 8 40#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 40#64 8 32#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 32#64 8 24#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    have hsp := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 104) h104 hCapLe64
    rw [show BitVec.ofNat 64 104 = 104#64 from rfl, h104eq] at hsp
    exact X86.Entails.trans (by fast_sep) hsp
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 104#64) 56 ∗ X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hMerge) ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPresOut ?_
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ vecCap)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.pure_sepConj_intro_left ⟨hRetOut, hVecLe, hVecLt⟩ ?_
  sep_perm

/-! ## Section 3: `<Stdin as Read>::read_to_end` (234 bytes, uncontended fast path) -/

public abbrev stdinReadToEndAtom : CodeAtom :=
  rNvXs3_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_endAtom

private abbrev sreRelocPanic : RelocSite :=
  { offset := 0x1d, kind := .gotpcrel
    target := .sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false
    addend := -4 }

private abbrev sreRelocBufReader : RelocSite :=
  { offset := 0x38, kind := .plt32
    target := .atom rNvXs3_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtomId 0
    addend := -4 }

private theorem sre_relocs_sorted : sortRelocsByOffset stdinReadToEndAtom.relocs = stdinReadToEndAtom.relocs := by decide
private theorem sre_relocs_pairwise : List.Pairwise (fun x y => x.offset < y.offset) stdinReadToEndAtom.relocs := by decide
private theorem sre_relocs_noTls : ∀ r' ∈ stdinReadToEndAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
private theorem sre_relocs_gap3 : ∀ r' ∈ stdinReadToEndAtom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide
private theorem sre_relocs_clear :
    ∀ r1 ∈ stdinReadToEndAtom.relocs, ∀ r2 ∈ stdinReadToEndAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide
private theorem sre_rPanic_mem : sreRelocPanic ∈ stdinReadToEndAtom.relocs := by decide
private theorem sre_rBuf_mem : sreRelocBufReader ∈ stdinReadToEndAtom.relocs := by decide
private theorem sre_bytes_ge : 103 ≤ stdinReadToEndAtom.bytes.length := by decide +kernel
private theorem sre_rPanic_orig : (stdinReadToEndAtom.bytes.drop (0x1d - 3)).take 3 = [0x4c#8, 0x8b#8, 0x3d#8] := by decide +kernel
private theorem sre_rPanic_len : 0x1d + 4 ≤ stdinReadToEndAtom.bytes.length :=
  Nat.le_trans (by decide) sre_bytes_ge
private theorem sre_bound_37 : 0x37 + 5 ≤ stdinReadToEndAtom.bytes.length :=
  Nat.le_trans (by decide) sre_bytes_ge
private theorem sre_noReloc_37_1 : sliceHasNoReloc stdinReadToEndAtom.relocs 0x37 1 = true := by decide
private theorem sre_op_37_1 : (stdinReadToEndAtom.bytes.drop 0x37).take 1 = [0xe8#8] := by decide +kernel

private theorem sre_notTls (r : RelocSite) : notTlsPaired stdinReadToEndAtom.relocs r := fun r1 hr1 =>
  ⟨fun h => absurd h (sre_relocs_noTls r1 hr1).1, fun h => absurd h (sre_relocs_noTls r1 hr1).2⟩

private theorem sre_buf_targetBase (pl : LinkPlacement) :
    pl.codeTargetBase sreRelocBufReader.target = pl.atomAddr bufReaderAtom.id := by
  simp only [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase,
    Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
  rfl

private abbrev sreChunk0 : List (BitVec 8) :=
  [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x53#8, 0x50#8, 0x48#8, 0x8b#8, 0x1f#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x31#8, 0xc0#8, 0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8, 0x75#8, 0x4d#8]
private abbrev sreChunk1 : List (BitVec 8) :=
  [0x49#8, 0x8b#8, 0x07#8, 0x48#8, 0xd1#8, 0xe0#8, 0x48#8, 0x85#8, 0xc0#8, 0x75#8, 0x4c#8, 0x45#8, 0x31#8, 0xf6#8, 0x0f#8, 0xb6#8, 0x43#8, 0x04#8, 0x48#8, 0x8d#8, 0x7b#8, 0x08#8]
private abbrev sreChunk2 : List (BitVec 8) :=
  [0x45#8, 0x84#8, 0xf6#8, 0x75#8, 0x12#8, 0x48#8, 0xb9#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8, 0x49#8, 0x8b#8, 0x37#8, 0x48#8, 0x85#8, 0xce#8, 0x75#8, 0x62#8, 0x31#8, 0xc9#8, 0x87#8, 0x0b#8, 0x83#8, 0xf9#8, 0x02#8, 0x74#8, 0x31#8, 0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0x5b#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]

private theorem sreChunk0_noRel : sliceHasNoReloc stdinReadToEndAtom.relocs 0x0 0x1a = true := by decide
private theorem sreChunk1_noRel : sliceHasNoReloc stdinReadToEndAtom.relocs 0x21 0x16 = true := by decide
private theorem sreChunk2_noRel : sliceHasNoReloc stdinReadToEndAtom.relocs 0x3c 0x2b = true := by decide

private theorem sreChunk0_eq : (stdinReadToEndAtom.bytes.drop 0x0).take 0x1a = sreChunk0 := by decide +kernel
private theorem sreChunk1_eq : (stdinReadToEndAtom.bytes.drop 0x21).take 0x16 = sreChunk1 := by decide +kernel
private theorem sreChunk2_eq : (stdinReadToEndAtom.bytes.drop 0x3c).take 0x2b = sreChunk2 := by decide +kernel

private def sreLookupChunk (off len : Nat) : Option (List (BitVec 8)) :=
  if off + len ≤ 0x1a then some ((sreChunk0.drop off).take len)
  else if 0x21 ≤ off ∧ off + len ≤ 0x37 then some ((sreChunk1.drop (off - 0x21)).take len)
  else if 0x3c ≤ off ∧ off + len ≤ 0x67 then some ((sreChunk2.drop (off - 0x3c)).take len)
  else none

private theorem sre_code_of_chunk {pl : LinkPlacement} {slice chunk sub : List (BitVec 8)}
    {cOff cLen off len : Nat}
    (hReal : codeAtomRealizesSlice stdinReadToEndAtom pl slice = true)
    (hNoRel : sliceHasNoReloc stdinReadToEndAtom.relocs cOff cLen = true)
    (hBound : cOff + cLen ≤ 103)
    (hChunk : (stdinReadToEndAtom.bytes.drop cOff).take cLen = chunk)
    (hge : cOff ≤ off) (hle : off + len ≤ cOff + cLen)
    (hSub : (chunk.drop (off - cOff)).take len = sub) :
    X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hReal
    (sliceHasNoReloc_sub hNoRel hge hle)
    (Nat.le_trans (Nat.le_trans hle hBound) sre_bytes_ge)
    (list_drop_take_of_chunk hChunk hge hle hSub)

private theorem sre_code {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice stdinReadToEndAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (h : sreLookupChunk off len = some sub) :
    X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 off) sub := by
  unfold sreLookupChunk at h
  split at h
  · exact sre_code_of_chunk hReal sreChunk0_noRel (by decide) sreChunk0_eq (Nat.zero_le _) (by omega) (Option.some.inj h)
  · split at h
    · exact sre_code_of_chunk hReal sreChunk1_noRel (by decide) sreChunk1_eq (by omega) (by omega) (Option.some.inj h)
    · split at h
      · exact sre_code_of_chunk hReal sreChunk2_noRel (by decide) sreChunk2_eq (by omega) (by omega) (Option.some.inj h)
      · cases h

private def sreSavedFrame (rsp0 retAddr : BitVec 64) (rb : X86Regs) : X86.SepProp :=
  X86.ptsToU64 (rsp0 - 8#64) .full (rb.readReg64 .rbp) ∗
  X86.ptsToU64 (rsp0 - 16#64) .full (rb.readReg64 .r15) ∗
  X86.ptsToU64 (rsp0 - 24#64) .full (rb.readReg64 .r14) ∗
  X86.ptsToU64 (rsp0 - 32#64) .full (rb.readReg64 .rbx) ∗
  X86.ptsToU64 (rsp0 - 40#64) .full (rb.readReg64 .rax) ∗
  X86.ptsToU64 rsp0 .full retAddr

private theorem computeSub_D32_one_two_zf (df : Bool) :
    (computeSub .D32 (1#64 &&& 0xffffffff#64) (2#64 &&& 0xffffffff#64) false df).2.zf = false := by
  simp only [computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide

/-- `<Stdin as Read>::read_to_end(&mut Stdin, &mut Vec<u8>)` on the uncontended fast path:
    acquires the futex (`0 → 1`), invokes `<BufReader<StdinRaw> as Read>::read_to_end`, releases
    the futex (`1 → 0`), and returns `(0, readBytes.length)`. -/
public theorem stdinReadToEnd_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {handlePtr vecPtr stdinHandle initPtr : BitVec 64} {poisonByte : BitVec 8}
    {qPanic qPoison : Dfrac} {initCap calleeStack : Nat}
    {bsInit readBytes : List (BitVec 8)}
    {Pinner : X86.SepProp} {Qinner : Nat → BitVec 64 → X86.SepProp}
    (hCtxAtom : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) = false)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
    (hBufReader : FnSpecAt runCfg (pl.atomAddr bufReaderAtom.id) ctx
      (bufReaderStdinReadToEndOkFnSpec (stdinHandle + 8#64) vecPtr initCap initPtr bsInit readBytes
        Pinner Qinner calleeStack)) :
    FnSpecAt runCfg (pl.atomAddr stdinReadToEndAtom.id) ctx
      (stdinReadToEndRet2OkFnSpec handlePtr vecPtr stdinHandle initCap initPtr bsInit readBytes
        (X86.ptsToU32 stdinHandle .full 0#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Pinner)
        (fun c p =>
         X86.ptsToU32 stdinHandle .full 0#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Qinner c p)
        (48 + calleeStack)) := by
  intro rb0 retAddr cap hAlignEntry hDf0 hCap
  dsimp only [stdinReadToEndRet2OkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hCap ⊢
  rw [readCallConvArgs_sysv6Ret2]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.bupd_post ?_
  have hCtxBoth : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl ∗ GotSlotFrozen pl sreRelocPanic.target ∗ ctx := by
    have h1 := X86.Entails.of_eq (X86.pers_dup ctx)
    have h2 := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans h1 (X86.sepConj_mono hCtxAtom (X86.Entails.trans h2 (X86.sepConj_mono_left _ hPanicGot)))
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxBoth) ?_
    sep_perm : _ ⊢ (CodeAtomLoaded stdinReadToEndAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = handlePtr ∧ rb0.readReg64 .rsi = vecPtr⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0⟩ => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hRsp0 : rb0.readReg64 .rsp = rsp0 := rfl
  have hRspGeCap' : cap ≤ rsp0.toNat := hRspGeCap
  have h40 : 40 ≤ cap := by omega
  have hAlign40 : X86.rspAligned16 (rsp0 - 40#64) := by
    have hAlignRbp : X86.rspAligned16 (rsp0 - 8#64) :=
      rspAlignedEntry_sub8_aligned16 (rsp0 := rsp0) hAlignEntry (by omega)
    have h1 := rspAligned16_sub_aligned16 (k := 32) hAlignRbp (by decide) (by
      have hSub : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 8 ≤ rsp0.toNat by omega))]; rfl
      omega)
    simpa [bv64_sub_sub_const rsp0 8#64 32#64 40#64 rfl] using h1
  have hRsp40Ge8 : 8 ≤ (rsp0 - 40#64).toNat := by
    have hSub : (rsp0 - 40#64).toNat = rsp0.toNat - 40 := by
      rw [BitVec.toNat_sub_of_le (by show (40#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 40 ≤ rsp0.toNat by omega))]; rfl
    omega
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) := by
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 40) h40) ?_
    have h40eq : X86.ptsToUninit (rsp0 - 40#64) 40 =
        (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 40#64 8 32#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 32#64 8 24#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    rw [show BitVec.ofNat 64 40 = 40#64 from rfl, h40eq]; sep_perm
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStackSplit) ?_
    sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ _)) ?_
  -- 0x00..0x09: push rbp; mov rbp, rsp; push r15, r14, rbx, rax
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00; rw [hRsp0] at h00
  have hc0 := sre_code hReal 0 1 [0x55#8] rfl
  rw [show pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0 = pl.atomAddr stdinReadToEndAtom.id from BitVec.add_zero _] at hc0
  refine step_bind_c hc0 h00 (by fast_sep) ?_
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb0.writeReg64 .rsp (rsp0 - 8#64))
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 1 3 [0x48#8, 0x89#8, 0xe5#8] rfl) h01 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb04 hrb04 => ?_
  have hRsp04 : rb04.readReg64 .rsp = rsp0 - 8#64 := by
    rw [hrb04, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hPres04 : ∀ r : Reg64, r ≠ .rsp → r ≠ .rbp → rb04.readReg64 r = rb0.readReg64 r := fun r h1 h2 => by
    rw [hrb04, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm]
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 4)
    (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [hRsp04, bv64_sub_sub_const rsp0 8#64 8#64 16#64 rfl, hPres04 .r15 (by decide) (by decide)] at h04
  refine step_bind_c (sre_code hReal 4 2 [0x41#8, 0x57#8] rfl) h04 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 6)
    (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb04.writeReg64 .rsp (rsp0 - 16#64))
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 16#64 8#64 24#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), hPres04 .r14 (by decide) (by decide)] at h06
  refine step_bind_c (sre_code hReal 6 2 [0x41#8, 0x56#8] rfl) h06 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 8)
    (bs := [0x53#8]) (src := .rbx) (rb := (rb04.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rsp (rsp0 - 24#64))
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h08
  rw [readReg64_writeReg64_self, bv64_sub_sub_const rsp0 24#64 8#64 32#64 rfl,
    readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
    hPres04 .rbx (by decide) (by decide)] at h08
  refine step_bind_c (sre_code hReal 8 1 [0x53#8] rfl) h08 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb09 hrb09 => ?_
  have hRsp09 : rb09.readReg64 .rsp = rsp0 - 32#64 := by rw [hrb09, readReg64_writeReg64_self]
  have hPres09 : ∀ r : Reg64, r ≠ .rsp → rb09.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb09, readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h1.symm,
      readReg64_writeReg64_of_ne _ h1.symm]
  have h09 := X86.step_push_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 9)
    (bs := [0x50#8]) (src := .rax) (rb := rb09) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h09
  rw [hRsp09, bv64_sub_sub_const rsp0 32#64 8#64 40#64 rfl, hPres09 .rax (by decide),
    hPres04 .rax (by decide) (by decide)] at h09
  refine step_bind_c (sre_code hReal 9 1 [0x50#8] rfl) h09 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb0a hrb0a => ?_
  refine X86.Reaches.mono_pre (by
    unfold sreSavedFrame X86.retSlot; sep_perm :
    _ ⊢ (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ X86.regsOwn rb0a ∗ sreSavedFrame rsp0 retAddr rb0 ∗ _)) ?_
  have hRsp0a : rb0a.readReg64 .rsp = rsp0 - 40#64 := by rw [hrb0a, readReg64_writeReg64_self]
  have hPres0a : ∀ r : Reg64, r ≠ .rsp → rb0a.readReg64 r = rb04.readReg64 r := fun r h1 => by
    rw [hrb0a, readReg64_writeReg64_of_ne _ h1.symm, hPres09 r h1]
  have hRdi0a : rb0a.readReg64 .rdi = handlePtr := by rw [hPres0a .rdi (by decide), hPres04 .rdi (by decide) (by decide), hRdi0]
  have hRsi0a : rb0a.readReg64 .rsi = vecPtr := by rw [hPres0a .rsi (by decide), hPres04 .rsi (by decide) (by decide), hRsi0]
  have hDf0a : rb0a.rflags.df = false := by
    rw [hrb0a, rflags_writeReg64, hrb09, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      hrb04, rflags_writeReg64, rflags_writeReg64]; exact hDf0
  -- 0x0a: mov rbx, [rdi]; 0x0d: mov ecx, 1; 0x12: xor eax, eax; 0x14: lock cmpxchg DWORD [rbx], ecx; 0x18: jne 0x67
  have h0a := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0xa)
    (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x1f#8]) (dst := .rbx) (base := .rdi)
    (rb := rb0a) (q := .full) (v := stdinHandle) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0a; rw [hRdi0a, BitVec.add_zero] at h0a
  refine step_bind_c (sre_code hReal 0xa 3 [0x48#8, 0x8b#8, 0x1f#8] rfl) h0a (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h0d := step_mov_reg32_imm (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0xd)
    (imm := 1#64) (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx)
    (rb := rb0a.writeReg64 .rbx stdinHandle) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 0xd 5 [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] rfl) h0d (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h12 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x12)
    (bs := [0x31#8, 0xc0#8]) (r := .rax)
    (rb := (rb0a.writeReg64 .rbx stdinHandle).writeReg64 .rcx (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x12 2 [0x31#8, 0xc0#8] rfl)
    h12 (by fast_sep) fun rb14 hrb14 => ?_
  rw [bv64_add_ofNat]
  have hRbx14 : rb14.readReg64 .rbx = stdinHandle := by
    rw [← readReg64_of_agree0 hrb14, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hRcx14 : rb14.readReg64 .rcx = 1#64 := by
    rw [← readReg64_of_agree0 hrb14, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]; rfl
  have hRax14 : rb14.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrb14, readReg64_setRFlags, readReg64_writeReg64_self]
  have hPres14 : ∀ r : Reg64, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → rb14.readReg64 r = rb0a.readReg64 r :=
    fun r h1 h2 h3 => by
      rw [← readReg64_of_agree0 hrb14, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm,
        readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm]
  have hDf14 : rb14.rflags.df = false := by
    rw [← rflags_df_of_agree hrb14, rflags_setRFlags, computeLogicFlags_df]; exact hDf0a
  have h14 := step_lock_cmpxchg_mem32_eq (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x14)
    (disp := 0#64) (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8]) (base := .rbx) (src := .rcx)
    (rb := rb14) (oldVal := 0#32) (hNoExt _) (by decide) (by decide) (by decide) (by rw [hRax14]; rfl)
  dsimp only [List.length] at h14
  rw [hRbx14, BitVec.add_zero, hRcx14, show BitVec.truncate 32 1#64 = 1#32 from rfl] at h14
  refine step_bind_c (sre_code hReal 0x14 4 [0xf0#8, 0x0f#8, 0xb1#8, 0x0b#8] rfl) h14 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hcc18 : evalCond .ne (computeSub .D32 (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) false rb14.rflags.df).2 = false := by
    rw [evalCond, hDf14]; decide
  have h18 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x18)
    (disp := 0x4d#64) (bs := [0x75#8, 0x4d#8]) (cc := .ne) (taken := false)
    (rb := rb14.setRFlags (computeSub .D32 (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) false rb14.rflags.df).2)
    (hNoExt _) (by decide) (by decide) (by decide) hcc18
  simp only [Bool.false_eq_true, ↓reduceIte] at h18
  refine step_bind_c (sre_code hReal 0x18 2 [0x75#8, 0x4d#8] rfl) h18 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb1a hrb1a => ?_
  -- 0x1a: mov r15, [rip+0] (GLOBAL_PANIC_COUNT via step_got_mov)
  have h1a := step_got_mov (cfg := runCfg) (atom := stdinReadToEndAtom) (pl := pl) (slice := slice)
    (r := sreRelocPanic) (rex := 0x4c#8) (modrm := 0x3d#8) (rb := rb1a) (dst := .r15)
    hNoExt hReal sre_relocs_sorted sre_relocs_pairwise sre_relocs_noTls sre_relocs_gap3
    sre_relocs_clear sre_rPanic_mem rfl rfl hPanicDef (by decide)
    (decode_gotMov_unrelaxed_eq (Or.inr rfl) (by decide) rfl)
    (decode_gotMov_lea_eq (Or.inr rfl) (by decide) rfl)
    (decode_gotMov_imm32_eq (Or.inr rfl) rfl)
    (by decide) sre_rPanic_orig sre_rPanic_len
  dsimp only [sreRelocPanic] at h1a
  rw [show (0x1d - 3 : Nat) = 0x1a from rfl,
    show pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x1a + 7#64 =
      pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x21 from bv64_add_ofNat _ 0x1a 7] at h1a
  refine step_bind_c (X86.Entails.refl _) h1a (by fast_sep) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ _)) ?_
  -- 0x21: mov rax, [r15]; 0x24: shl rax, 1; 0x27: test rax, rax; 0x2a: jne 0x78 (NT)
  have h21 := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x21)
    (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .r15)
    (rb := rb1a.writeReg64 .r15 (pl.codeTargetBase sreRelocPanic.target)) (q := qPanic) (v := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h21; rw [readReg64_writeReg64_self, BitVec.add_zero] at h21
  refine step_bind_c (sre_code hReal 0x21 3 [0x49#8, 0x8b#8, 0x07#8] rfl) h21 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h24 := step_shl_reg64_one (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x24)
    (bs := [0x48#8, 0xd1#8, 0xe0#8]) (dst := .rax)
    (rb := (rb1a.writeReg64 .r15 (pl.codeTargetBase sreRelocPanic.target)).writeReg64 .rax 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x24 3 [0x48#8, 0xd1#8, 0xe0#8] rfl)
    h24 (by fast_sep) fun rb27 hrb27 => ?_
  rw [bv64_add_ofNat]
  have hRax27 : rb27.readReg64 .rax = 0#64 := by
    rw [← readReg64_of_agree0 hrb27, readReg64_writeReg64_self, readReg64_writeReg64_self]; rfl
  have hR1527 : rb27.readReg64 .r15 = pl.codeTargetBase sreRelocPanic.target := by
    rw [← readReg64_of_agree0 hrb27, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hPres27 : ∀ r : Reg64, r ≠ .rax → r ≠ .r15 → rb27.readReg64 r = rb14.readReg64 r := fun r h1 h2 => by
    rw [← readReg64_of_agree0 hrb27, readReg64_writeReg64_of_ne _ h1.symm,
      readReg64_writeReg64_of_ne _ h1.symm, readReg64_writeReg64_of_ne _ h2.symm, hrb1a, readReg64_setRFlags]
  have hDf27 : rb27.rflags.df = false := by
    rw [← rflags_df_of_agree hrb27, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64,
      hrb1a, rflags_setRFlags, rflags_df_computeSub]; exact hDf14
  have h27 := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x27)
    (bs := [0x48#8, 0x85#8, 0xc0#8]) (r1 := .rax) (r2 := .rax) (rb := rb27)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x27 3 [0x48#8, 0x85#8, 0xc0#8] rfl)
    h27 (by fast_sep) fun rb2a hrb2a => ?_
  rw [bv64_add_ofNat]
  have hcc2a : evalCond .ne rb2a.rflags = false := by
    rw [evalCond, ← rflags_zf_of_agree_af hrb2a, rflags_setRFlags, hRax27, computeLogicFlags_zf]; decide
  have h2a := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x2a)
    (disp := 0x4c#64) (bs := [0x75#8, 0x4c#8]) (cc := .ne) (taken := false)
    (rb := rb2a) (hNoExt _) (by decide) (by decide) (by decide) hcc2a
  simp only [Bool.false_eq_true, ↓reduceIte] at h2a
  refine step_bind_c (sre_code hReal 0x2a 2 [0x75#8, 0x4c#8] rfl) h2a (by fast_sep) ?_
  rw [bv64_add_ofNat]
  -- 0x2c: xor r14d, r14d; 0x2f: movzx eax, BYTE [rbx+4]; 0x33: lea rdi, [rbx+8]; 0x37: call BufReader::read_to_end
  have h2c := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x2c)
    (bs := [0x45#8, 0x31#8, 0xf6#8]) (r := .r14) (rb := rb2a) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x2c 3 [0x45#8, 0x31#8, 0xf6#8] rfl)
    h2c (by fast_sep) fun rb2f hrb2f => ?_
  rw [bv64_add_ofNat]
  have hRbx2f : rb2f.readReg64 .rbx = stdinHandle := by
    rw [← readReg64_of_agree0 hrb2f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb2a, readReg64_setRFlags, hPres27 .rbx (by decide) (by decide), hRbx14]
  have hR142f : rb2f.readReg64 .r14 = 0#64 := by
    rw [← readReg64_of_agree0 hrb2f, readReg64_setRFlags, readReg64_writeReg64_self]
  have hR152f : rb2f.readReg64 .r15 = pl.codeTargetBase sreRelocPanic.target := by
    rw [← readReg64_of_agree0 hrb2f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      ← readReg64_of_agree0 hrb2a, readReg64_setRFlags, hR1527]
  have hPres2f : ∀ r : Reg64, r ≠ .rax → r ≠ .r15 → r ≠ .r14 → rb2f.readReg64 r = rb14.readReg64 r :=
    fun r h1 h2 h3 => by
      rw [← readReg64_of_agree0 hrb2f, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3.symm,
        ← readReg64_of_agree0 hrb2a, readReg64_setRFlags, hPres27 r h1 h2]
  have hDf2f : rb2f.rflags.df = false := by
    rw [← rflags_df_of_agree hrb2f, rflags_setRFlags, computeLogicFlags_df,
      ← rflags_df_of_agree hrb2a, rflags_setRFlags, computeLogicFlags_df]; exact hDf27
  have h2f := step_movzx_reg32_mem8 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x2f)
    (disp := 4#64) (bs := [0x0f#8, 0xb6#8, 0x43#8, 0x04#8]) (dst := .rax) (base := .rbx)
    (rb := rb2f) (q := qPoison) (b := poisonByte) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h2f; rw [hRbx2f] at h2f
  refine step_bind_c (sre_code hReal 0x2f 4 [0x0f#8, 0xb6#8, 0x43#8, 0x04#8] rfl) h2f (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h33 := step_lea_baseDisp (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x33)
    (disp := 8#64) (bs := [0x48#8, 0x8d#8, 0x7b#8, 0x08#8]) (dst := .rdi) (base := .rbx)
    (rb := rb2f.writeReg64 .rax (poisonByte.zeroExtend 64)) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 0x33 4 [0x48#8, 0x8d#8, 0x7b#8, 0x08#8] rfl) h33 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb37 hrb37 => ?_
  have hRsp37 : rb37.readReg64 .rsp = rsp0 - 40#64 := by
    rw [hrb37, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hPres2f .rsp (by decide) (by decide) (by decide), hPres14 .rsp (by decide) (by decide) (by decide), hRsp0a]
  have hRbx37 : rb37.readReg64 .rbx = stdinHandle := by
    rw [hrb37, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hRbx2f]
  have hR1437 : rb37.readReg64 .r14 = 0#64 := by
    rw [hrb37, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR142f]
  have hR1537 : rb37.readReg64 .r15 = pl.codeTargetBase sreRelocPanic.target := by
    rw [hrb37, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hR152f]
  have hPres37 : ∀ r : Reg64, r ≠ .rax → r ≠ .rdi → r ≠ .rbx → r ≠ .rcx → r ≠ .r14 → r ≠ .r15 →
      rb37.readReg64 r = rb0a.readReg64 r := fun r h1 h2 h3 h4 h5 h6 => by
    rw [hrb37, readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm,
      hPres2f r h1 h6 h5, hPres14 r h1 h3 h4]
  have hDf37 : rb37.rflags.df = false := by
    rw [hrb37, rflags_writeReg64, rflags_writeReg64]; exact hDf2f
  have hBufArgs : rb37.readReg64 .rdi = stdinHandle + 8#64 ∧ rb37.readReg64 .rsi = vecPtr := by
    refine ⟨?_, ?_⟩
    · rw [hrb37, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hRbx2f]
    · rw [hPres37 .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRsi0a]
  have hBufCall := step_plt32_call (runCfg := runCfg) (atom := stdinReadToEndAtom) (pl := pl) (slice := slice)
    (off := 0x37) (r := sreRelocBufReader) (ctx := ctx)
    (fnSpec := bufReaderStdinReadToEndOkFnSpec (stdinHandle + 8#64) vecPtr initCap initPtr bsInit readBytes
      Pinner Qinner calleeStack)
    (rb := rb37) (cap := cap - 40)
    hReal (codeAtomRealizesSlice_bounds hReal).1 sre_rBuf_mem rfl rfl rfl (sre_notTls _) rfl
    sre_bound_37 (by rw [codeAtomRealizesSlice_slice_eq_of_bool hReal sre_noReloc_37_1, sre_op_37_1])
    (hNoExt _)
    (by simp [bufReaderStdinReadToEndOkFnSpec, sysv6Ret2Cc, mkX86Cc])
    (by rw [hRsp37]; exact hAlign40) (by rw [hRsp37]; exact hRsp40Ge8)
    hDf37 (by dsimp only [bufReaderStdinReadToEndOkFnSpec]; omega)
    (by rw [sre_buf_targetBase]; exact hBufReader)
  rw [hRsp37] at hBufCall
  dsimp only [bufReaderStdinReadToEndOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hBufCall
  rw [readCallConvArgs_sysv6Ret2] at hBufCall
  simp only [X86.emp_sepConj] at hBufCall
  refine step_call_bind_frame hBufCall
    (by
      have hdupCode := X86.Entails.of_eq (X86.pers_dup (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ ctx ∗ X86.regsOwn rb37 ∗
          X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
          (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗ X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
           X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
           X86.ptsTo initPtr .full bsInit ∗
           X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ Pinner)) ∗
          (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ sreSavedFrame rsp0 retAddr rb0 ∗
           X86.ptsToU64 handlePtr .full stdinHandle ∗
           X86.ptsToU32 stdinHandle .full 1#32 ∗
           X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
           X86.ptsToU64 (pl.codeTargetBase sreRelocPanic.target) qPanic 0#64 ∗
           GotSlotFrozen pl sreRelocPanic.target))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hBufArgs (X86.Entails.refl _)))))))
    fun rb3c => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb3c.readReg64 .rsp = rsp0 - 40#64 ∧ SysvPreserved sysv6Ret2Cc (rb37.writeReg64 .rsp (rsp0 - 40#64 - 8#64)) rb3c⌝ ∗
      (∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜readCallConvRets sysv6Ret2Cc rb3c = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
          bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
        X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
        X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
          (vecCap - (bsInit.length + readBytes.length)) ∗ Qinner vecCap bufPtr) ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPost3c => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun vecCap => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun bufPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜readCallConvRets sysv6Ret2Cc rb3c = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
      bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRet3c, hVecLe, hVecLt⟩ => ?_
  have hRsp3c : rb3c.readReg64 .rsp = rsp0 - 40#64 := hPost3c.1
  have hRbx3c : rb3c.readReg64 .rbx = stdinHandle := by
    have := hPost3c.2.2.2 (.gpr .rbx) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hRbx37] using this
  have hR143c : rb3c.readReg64 .r14 = 0#64 := by
    have := hPost3c.2.2.2 (.gpr .r14) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR1437] using this
  have hR153c : rb3c.readReg64 .r15 = pl.codeTargetBase sreRelocPanic.target := by
    have := hPost3c.2.2.2 (.gpr .r15) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite, hR1537] using this
  have hR123c : rb3c.readReg64 .r12 = rb0.readReg64 .r12 := by
    have := hPost3c.2.2.2 (.gpr .r12) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite,
      hPres37 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres0a .r12 (by decide), hPres04 .r12 (by decide) (by decide)] using this
  have hR133c : rb3c.readReg64 .r13 = rb0.readReg64 .r13 := by
    have := hPost3c.2.2.2 (.gpr .r13) (by simp [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs])
    simpa [x86LocEnv, readReg64_writeReg64_ite,
      hPres37 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hPres0a .r13 (by decide), hPres04 .r13 (by decide) (by decide)] using this
  have hDf3c : rb3c.rflags.df = false := hPost3c.2.2.1.trans hDf37
  have hRetPair : rb3c.readReg64 .rax = 0#64 ∧ rb3c.readReg64 .rdx = BitVec.ofNat 64 readBytes.length := by
    rw [readCallConvRets_sysv6Ret2] at hRet3c
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet3c
    exact hRet3c
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ _)) ?_
  -- 0x3c: test r14b, r14b; 0x3f: jne 0x53 (NT); 0x41: movabs rcx, 0x7fffffffffffffff; 0x4b: mov rsi, [r15]; 0x4e: test rsi, rcx; 0x51: jne 0xb5 (NT)
  have h3c := step_test_reg8_reg8 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x3c)
    (bs := [0x45#8, 0x84#8, 0xf6#8]) (r1 := .r14b) (r2 := .r14b) (rb := rb3c)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x3c 3 [0x45#8, 0x84#8, 0xf6#8] rfl)
    h3c (by fast_sep) fun rb3f hrb3f => ?_
  rw [bv64_add_ofNat]
  have hR14b3c : rb3c.readReg8 .r14b = 0#8 := by
    simp only [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true, ↓reduceIte]
    have h0 : rb3c.regs.get .r14 = 0#64 := hR143c
    rw [h0]; rfl
  have hcc3f : evalCond .ne rb3f.rflags = false := by
    rw [evalCond, ← rflags_zf_of_agree_af hrb3f, rflags_setRFlags, hR14b3c, computeLogicFlags_zf]; decide
  have h3f := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x3f)
    (disp := 0x12#64) (bs := [0x75#8, 0x12#8]) (cc := .ne) (taken := false)
    (rb := rb3f) (hNoExt _) (by decide) (by decide) (by decide) hcc3f
  simp only [Bool.false_eq_true, ↓reduceIte] at h3f
  refine step_bind_c (sre_code hReal 0x3f 2 [0x75#8, 0x12#8] rfl) h3f (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h41 := step_movabs_reg64_imm (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x41)
    (imm := 0x7fffffffffffffff#64)
    (bs := [0x48#8, 0xb9#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
    (dst := .rcx) (rb := rb3f) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 0x41 10
    [0x48#8, 0xb9#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8]
    rfl) h41 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hR153f : rb3f.readReg64 .r15 = pl.codeTargetBase sreRelocPanic.target := by
    rw [← readReg64_of_agree0 hrb3f, readReg64_setRFlags, hR153c]
  have h4b := step_mov_reg64_mem64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x4b)
    (disp := 0#64) (bs := [0x49#8, 0x8b#8, 0x37#8]) (dst := .rsi) (base := .r15)
    (rb := rb3f.writeReg64 .rcx 0x7fffffffffffffff#64) (q := qPanic) (v := 0#64)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h4b; rw [readReg64_writeReg64_of_ne _ (by decide), hR153f, BitVec.add_zero] at h4b
  refine step_bind_c (sre_code hReal 0x4b 3 [0x49#8, 0x8b#8, 0x37#8] rfl) h4b (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb4e hrb4e => ?_
  have h4e := step_test_reg64_reg64 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x4e)
    (bs := [0x48#8, 0x85#8, 0xce#8]) (r1 := .rsi) (r2 := .rcx) (rb := rb4e)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x4e 3 [0x48#8, 0x85#8, 0xce#8] rfl)
    h4e (by fast_sep) fun rb51 hrb51 => ?_
  rw [bv64_add_ofNat]
  have hcc51 : evalCond .ne rb51.rflags = false := by
    rw [evalCond, ← rflags_zf_of_agree_af hrb51, rflags_setRFlags, hrb4e, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, computeLogicFlags_zf]; decide
  have h51 := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x51)
    (disp := 0x62#64) (bs := [0x75#8, 0x62#8]) (cc := .ne) (taken := false)
    (rb := rb51) (hNoExt _) (by decide) (by decide) (by decide) hcc51
  simp only [Bool.false_eq_true, ↓reduceIte] at h51
  refine step_bind_c (sre_code hReal 0x51 2 [0x75#8, 0x62#8] rfl) h51 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  -- 0x53: xor ecx, ecx; 0x55: xchg DWORD [rbx], ecx; 0x57: cmp ecx, 2; 0x5a: je 0x8d (NT)
  have h53 := step_xor_reg32_self (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x53)
    (bs := [0x31#8, 0xc9#8]) (r := .rcx) (rb := rb51) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure_c (sre_code hReal 0x53 2 [0x31#8, 0xc9#8] rfl)
    h53 (by fast_sep) fun rb55 hrb55 => ?_
  rw [bv64_add_ofNat]
  have hPres55 : ∀ r : Reg64, r ≠ .rcx → r ≠ .rsi → rb55.readReg64 r = rb3c.readReg64 r := fun r h1 h2 => by
    rw [← readReg64_of_agree0 hrb55, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm,
      ← readReg64_of_agree0 hrb51, readReg64_setRFlags, hrb4e,
      readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h1.symm,
      ← readReg64_of_agree0 hrb3f, readReg64_setRFlags]
  have hRbx55 : rb55.readReg64 .rbx = stdinHandle := by rw [hPres55 .rbx (by decide) (by decide), hRbx3c]
  have hRcx55 : rb55.readReg64 .rcx = 0#64 := by
    rw [← readReg64_of_agree0 hrb55, readReg64_setRFlags, readReg64_writeReg64_self]
  have hDf55 : rb55.rflags.df = false := by
    rw [← rflags_df_of_agree hrb55, rflags_setRFlags, computeLogicFlags_df,
      ← rflags_df_of_agree hrb51, rflags_setRFlags, computeLogicFlags_df, hrb4e,
      rflags_writeReg64, rflags_writeReg64, ← rflags_df_of_agree hrb3f, rflags_setRFlags,
      computeLogicFlags_df]; exact hDf3c
  have h55 := step_xchg_mem32_reg32 (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x55)
    (disp := 0#64) (bs := [0x87#8, 0x0b#8]) (base := .rbx) (r := .rcx)
    (rb := rb55) (oldVal := 1#32) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h55
  rw [hRbx55, BitVec.add_zero, hRcx55, show BitVec.truncate 32 0#64 = 0#32 from rfl] at h55
  refine step_bind_c (sre_code hReal 0x55 2 [0x87#8, 0x0b#8] rfl) h55 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h57 := step_cmp_reg32_imm (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x57)
    (imm := 2#64) (bs := [0x83#8, 0xf9#8, 0x02#8]) (r := .rcx)
    (rb := rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 0x57 3 [0x83#8, 0xf9#8, 0x02#8] rfl) h57 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have hcc5a : evalCond .e (computeSub .D32
      ((((rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)).readReg64 .rcx).truncate 32).zeroExtend 64)
      (2#64 &&& 0xffffffff#64) false (rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)).rflags.df).2 = false := by
    rw [evalCond, readReg64_writeReg64_self, show ((BitVec.zeroExtend 64 1#32).truncate 32).zeroExtend 64 = 1#64 from rfl]
    exact computeSub_D32_one_two_zf _
  have h5a := step_jcc_rel_cond (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x5a)
    (disp := 0x31#64) (bs := [0x74#8, 0x31#8]) (cc := .e) (taken := false)
    (rb := (rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)).setRFlags
      (computeSub .D32
        ((((rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)).readReg64 .rcx).truncate 32).zeroExtend 64)
        (2#64 &&& 0xffffffff#64) false (rb55.writeReg64 .rcx (BitVec.zeroExtend 64 1#32)).rflags.df).2)
    (hNoExt _) (by decide) (by decide) (by decide) hcc5a
  simp only [Bool.false_eq_true, ↓reduceIte] at h5a
  refine step_bind_c (sre_code hReal 0x5a 2 [0x74#8, 0x31#8] rfl) h5a (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb5c hrb5c => ?_
  -- 0x5c..0x66: add rsp, 8; pop rbx, r14, r15, rbp; ret
  have hPres5c : ∀ r : Reg64, r ≠ .rcx → r ≠ .rsi → rb5c.readReg64 r = rb3c.readReg64 r := fun r h1 h2 => by
    rw [hrb5c, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm, hPres55 r h1 h2]
  have hRsp5c : rb5c.readReg64 .rsp = rsp0 - 40#64 := by rw [hPres5c .rsp (by decide) (by decide), hRsp3c]
  have hDf5c : rb5c.rflags.df = false := by
    rw [hrb5c, rflags_setRFlags, rflags_df_computeSub, rflags_writeReg64]; exact hDf55
  have h5c := step_add_reg64_imm (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x5c)
    (imm := 8#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb5c)
    (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_c (sre_code hReal 0x5c 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] rfl) h5c (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb fun rb60 hrb60 => ?_
  refine X86.Reaches.mono_pre (by unfold sreSavedFrame; sep_perm) ?_
  have hRsp60 : rb60.readReg64 .rsp = rsp0 - 32#64 := by
    rw [hrb60, readReg64_setRFlags, readReg64_writeReg64_self, hRsp5c]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h60 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x60)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb60) (v := rb0.readReg64 .rbx)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h60; rw [hRsp60] at h60
  refine step_bind_c (sre_code hReal 0x60 1 [0x5b#8] rfl) h60 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h61 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x61)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14)
    (rb := (rb60.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx))
    (v := rb0.readReg64 .r14) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h61
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h61
  rw [bv64_sub_add_const rsp0 32#64 8#64 24#64] at h61 ⊢
  refine step_bind_c (sre_code hReal 0x61 2 [0x41#8, 0x5e#8] rfl) h61 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb63 hrb63 => ?_
  have hRsp63 : rb63.readReg64 .rsp = rsp0 - 16#64 := by
    rw [hrb63, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; first | exact bv64_sub_add_const _ _ _ _ | exact bv64_sub_sub_const_eq _ _ _ _
  have h63 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x63)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb63) (v := rb0.readReg64 .r15)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h63; rw [hRsp63] at h63
  refine step_bind_c (sre_code hReal 0x63 2 [0x41#8, 0x5f#8] rfl) h63 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  have h65 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x65)
    (bs := [0x5d#8]) (dst := .rbp)
    (rb := (rb63.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15))
    (v := rb0.readReg64 .rbp) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h65
  rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self] at h65
  rw [bv64_sub_add_const rsp0 16#64 8#64 8#64] at h65 ⊢
  refine step_bind_c (sre_code hReal 0x65 1 [0x5d#8] rfl) h65 (by fast_sep) ?_
  rw [bv64_add_ofNat]
  refine reaches_abstract_rb_pair fun rb66 hrb66 => ?_
  have hRsp66 : rb66.readReg64 .rsp = rsp0 := by
    rw [hrb66, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; exact bv64_sub_add_cancel _ _
  have h66 := X86.step_ret (q := .full) (cfg := runCfg) (pc := pl.atomAddr stdinReadToEndAtom.id + BitVec.ofNat 64 0x66)
    (rb := rb66) (retAddr := retAddr) (hNoExt _)
  dsimp only at h66; rw [hRsp66] at h66
  let rbOut := rb66.writeReg64 .rsp (rsp0 + 8#64)
  have hPresOut : SysvPreserved sysv6Ret2Cc rb0 rbOut := by
    refine ⟨by simp [rbOut, readReg64_writeReg64_self, rsp0],
      by
        have hDfOut : rbOut.rflags.df = false := by
          rw [show rbOut.rflags = rb66.rflags from rfl, hrb66, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb63, rflags_writeReg64, rflags_writeReg64,
            rflags_writeReg64, rflags_writeReg64, hrb60, rflags_setRFlags, rflags_df_computeAdd]; exact hDf5c
        exact hDfOut.trans hDf0.symm,
      fun loc hloc => ?_⟩
    simp only [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63, hrb60,
        readReg64_setRFlags, hPres5c .r12 (by decide) (by decide), hR123c]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63, hrb60,
        readReg64_setRFlags, hPres5c .r13 (by decide) (by decide), hR133c]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63]
    · simp [rbOut, x86LocEnv, readReg64_writeReg64_ite, hrb66, hrb63]
  have hRetOut : readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] := by
    rw [readCallConvRets_sysv6Ret2]
    have hRaxOut : rbOut.readReg64 .rax = 0#64 := by
      simp [rbOut, readReg64_writeReg64_ite, hrb66, hrb63, hrb60,
        readReg64_setRFlags, hPres5c .rax (by decide) (by decide), hRetPair.1]
    have hRdxOut : rbOut.readReg64 .rdx = BitVec.ofNat 64 readBytes.length := by
      simp [rbOut, readReg64_writeReg64_ite, hrb66, hrb63, hrb60,
        readReg64_setRFlags, hPres5c .rdx (by decide) (by decide), hRetPair.2]
    rw [hRaxOut, hRdxOut]
  refine X86.Reaches.conseq (by
    dsimp only [X86.retSlot]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt (pl.atomAddr stdinReadToEndAtom.id) slice ∗ X86.regsOwn rb66 ∗ X86.ptsToU64 rsp0 .full retAddr) ∗ _)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (sre_code hReal 0x66 1 [0xc3#8] rfl)))
    (fun pc' => ?_) (X86.Reaches.frame _ h66)
  refine X86.Entails.trans (by sep_perm : (⌜pc' = retAddr⌝ ∗ _) ∗ _ ⊢ ⌜pc' = retAddr⌝ ∗ _) ?_
  refine X86.pure_sepConj_elim_left fun hpc => ?_
  subst pc'
  have hu40 := ptsToU64_to_uninit (rsp0 - 40#64) (rb0.readReg64 .rax)
  have hu32 := ptsToU64_to_uninit (rsp0 - 32#64) (rb0.readReg64 .rbx)
  have hu24 := ptsToU64_to_uninit (rsp0 - 24#64) (rb0.readReg64 .r14)
  have hu16 := ptsToU64_to_uninit (rsp0 - 16#64) (rb0.readReg64 .r15)
  have hu08 := ptsToU64_to_uninit (rsp0 - 8#64) (rb0.readReg64 .rbp)
  have h5u : X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rax) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢
      |==> X86.ptsToUninit (rsp0 - 40#64) 40 := by
    refine X86.Entails.trans (X86.sepConj_mono hu40 (X86.Entails.trans (X86.sepConj_mono hu32
      (X86.Entails.trans (X86.sepConj_mono hu24 (X86.Entails.trans (X86.sepConj_mono hu16 hu08)
        (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)))
      (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
    have h40eq : X86.ptsToUninit (rsp0 - 40#64) 40 =
        (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
         X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
         X86.ptsToUninit (rsp0 - 8#64) 8) := by
      rw [X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 40#64 8 32#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 32#64 8 24#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 24#64 8 16#64]
      rw [X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le128_pow64)]
      rw [bv64_sub_add_ofNat_const rsp0 16#64 8 8#64]
    rw [h40eq]; exact X86.Entails.refl _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .rax) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ h5u) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  have hMerge : X86.ptsToUninit (rsp0 - 40#64) 40 ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ⊢
      X86.stackBytes rsp0 cap := by
    have hsp := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 40) h40 hCapLe64
    rw [show BitVec.ofNat 64 40 = 40#64 from rfl] at hsp
    exact X86.Entails.trans (by fast_sep) hsp
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rsp0 - 40#64) 40 ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hMerge) ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hPresOut ?_
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ vecCap)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.pure_sepConj_intro_left ⟨hRetOut, hVecLe, hVecLt⟩ ?_
  sep_perm

/-- Canonical single-return `stdinReadToEndOkFnSpec` specialization of `<Stdin as Read>::read_to_end`
    starting from an empty `Vec::new()` `(0, 1, 0)` and returning `rax = 0`. -/
public theorem stdinReadToEnd_ok_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {handlePtr vecPtr stdinHandle : BitVec 64} {poisonByte : BitVec 8}
    {qPanic qPoison : Dfrac} {calleeStack : Nat}
    {stdinBs : List (BitVec 8)}
    {Pinner : X86.SepProp} {Qinner : Nat → BitVec 64 → X86.SepProp}
    (hCtxAtom : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) = false)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
    (hBufReader : FnSpecAt runCfg (pl.atomAddr bufReaderAtom.id) ctx
      (bufReaderStdinReadToEndOkFnSpec (stdinHandle + 8#64) vecPtr 0 1#64 [] stdinBs
        Pinner Qinner calleeStack)) :
    FnSpecAt runCfg (pl.atomAddr stdinReadToEndAtom.id) ctx
      (stdinReadToEndOkFnSpec handlePtr vecPtr stdinHandle stdinBs
        (X86.ptsToU32 stdinHandle .full 0#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Pinner)
        (fun c p =>
         X86.ptsToU32 stdinHandle .full 0#32 ∗
         X86.ptsTo (stdinHandle + 4#64) qPoison [poisonByte] ∗
         X86.ptsToU64 (pl.codeTargetBase (.sym "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)) qPanic 0#64 ∗
         Qinner c p)
        (48 + calleeStack)) := by
  have hRet2 := stdinReadToEnd_fnSpecAt (handlePtr := handlePtr) (vecPtr := vecPtr)
    (stdinHandle := stdinHandle) (initPtr := 1#64) (poisonByte := poisonByte)
    (qPanic := qPanic) (qPoison := qPoison) (initCap := 0) (calleeStack := calleeStack)
    (bsInit := []) (readBytes := stdinBs) (Pinner := Pinner) (Qinner := Qinner)
    hCtxAtom hNoExt hPanicDef hPanicGot hBufReader
  intro rb0 retAddr cap hAlignEntry hDf0 hCap
  have hrun := hRet2 rb0 retAddr cap hAlignEntry hDf0 hCap
  dsimp only [stdinReadToEndOkFnSpec, stdinReadToEndRet2OkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hrun ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  rw [readCallConvArgs_sysv6Ret2] at hrun
  simp only [List.length_nil, Nat.zero_add, Nat.sub_self, List.nil_append,
    X86.ptsTo_nil, X86.ptsToUninit_zero, X86.emp_sepConj] at hrun ⊢
  refine X86.Reaches.conseq (by fast_sep) (fun pc' => ?_) hrun
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
    X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
  refine X86.pure_sepConj_elim_left fun hPres => X86.pure_sepConj_intro_left hPres ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.sepExists_elim fun vecCap => X86.Entails.trans ?_ (X86.sepExists_intro _ vecCap)
  refine X86.sepExists_elim fun bufPtr => X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.pure_sepConj_elim_left fun ⟨hRets, hLe, hLt⟩ => ?_
  have hRet1 : readCallConvRets sysv6Cc rbOut = [.int .w64 0#64] := by
    rw [readCallConvRets_sysv6Ret2] at hRets
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRets
    rw [Helpers.readCallConvRets_sysv6, hRets.1]
  exact X86.pure_sepConj_intro_left ⟨hRet1, hLe, hLt⟩ (X86.Entails.refl _)

end VerifiedLibraries.RustStdX86
