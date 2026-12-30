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
public import VerifiedLibraries.RustStdX86.Proofs.FmtWrite
public import VerifiedLibraries.RustStdX86.Proofs.U64FmtInner

import ProofLib.X86.Lowering.Cert
import VerifiedLibraries.RustStdX86.Proofs.FmtLeaves
import VerifiedLibraries.RustStdX86.Proofs.StdoutFmtChain
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.StepCommon

/-!
# Verified Tight-Stack `<u64 as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStdX86.Proofs.DisplayU64`)

Placement-generic tight-stack proof of `<u64 as core::fmt::Display>::fmt` (`24` instructions,
`81` bytes), composing `u64::_fmt_inner` and `Formatter::pad_integral` directly into
`FmtWrite.fmtArgOkFnSpec` with stack budget `Nat.max 320 (writeStrStackNeed + 64)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Private Step & Arithmetic Helpers
-- ═════════════════════════════════════════════════════════════════════════════

private abbrev dispU64Atom : CodeAtom :=
  rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtom

private theorem r64_write_eq_du (rb : X86Regs) (r1 r2 : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = if r1 = r2 then v else rb.readReg64 r2 := by
  by_cases h : r1 = r2
  · subst h; simp [readReg64_writeReg64_self]
  · simp [h, readReg64_writeReg64_of_ne _ h]

private theorem rflags_df_writeReg64_du (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem rflags_df_setRFlags_du (rb : X86Regs) (fl : RFlags) :
    (rb.setRFlags fl).rflags.df = fl.df := rfl

private theorem computeSub_df_du (sz : OpSize) (a b : BitVec 64) (cf df : Bool) :
    (computeSub sz a b cf df).2.df = df := by
  unfold computeSub; rfl

private theorem computeAdd_df_du (sz : OpSize) (a b : BitVec 64) (cf df : Bool) :
    (computeAdd sz a b cf df).2.df = df := by
  unfold computeAdd; rfl

private theorem computeLogicFlags_df_du (sz : OpSize) (res : BitVec 64) (df : Bool) :
    (computeLogicFlags sz res df).1.df = df := by
  simp [computeLogicFlags]

private theorem reaches_done_du {cfg : RunCfg} {pc : BitVec 64} {P : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} (h : P ⊢ post pc) : X86.Reaches cfg pc P post :=
  X86.Reaches.mono_post (fun _ => X86.pure_sepConj_elim_left fun heq => heq ▸ h)
    (X86.Reaches.refl cfg pc P)

private theorem bv64_sub_sub_du (x a b : BitVec 64) : x - a - b = x - (a + b) :=
  bv64_sub_sub_const_eq x a b (a + b) rfl

private theorem bv64_sub_add_du (x a b : BitVec 64) : x - a + b = x - (a - b) :=
  bv64_sub_add_const x a b (a - b) rfl

private theorem bv64_20_sub_20_sub_du (k : Nat) (hk : k ≤ 20) :
    (20#64 : BitVec 64) - BitVec.ofNat 64 (20 - k) = BitVec.ofNat 64 k := by
  have h20 : (20#64 : BitVec 64) = BitVec.ofNat 64 k + BitVec.ofNat 64 (20 - k) := by
    rw [← BitVec.ofNat_add, show k + (20 - k) = 20 by omega]
  rw [h20, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.add_zero]

private theorem bupd_bind_du {P Q R : X86.SepProp}
    (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) : P ⊢ |==> R :=
  X86.Entails.trans h1 (X86.Entails.trans (X86.bupd_mono h2) (X86.bupd_idemp _))

private theorem bupd_ptsToU64_head_du (addr v : BitVec 64) {R : X86.SepProp} :
    (X86.ptsToU64 addr .full v ∗ R) ⊢ |==> (X86.ptsToUninit addr 8 ∗ R) := by
  have h := X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)
  rw [show (AsmCore.leBytes64 v).length = 8 from rfl] at h
  exact X86.Entails.trans (X86.sepConj_mono_left R h) (X86.bupd_frame_r _ _)

private theorem step_bind_c_du {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C Cstep Rest R Q F : X86.SepProp} {Post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ Cstep)
    (hstep : X86.Reaches cfg pc (Cstep ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Rest ⊢ R ∗ F)
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ Rest) Post := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre ?_ (X86.Reaches.frame (C ∗ F) hstep)) ?_
  · refine X86.Entails.trans (X86.sepConj_mono_left Rest (X86.Entails.of_eq (X86.pers_dup C))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono_left C hcode) hpre) ?_
    sep_perm
  · intro pc'
    refine X86.Reaches.mono_pre (by sep_perm : (⌜pc' = nextPc⌝ ∗ Q) ∗ (C ∗ F) ⊢ ⌜pc' = nextPc⌝ ∗ (C ∗ Q ∗ F)) ?_
    refine X86.reaches_pure_elim fun hpc => ?_; subst hpc; exact hcont

private theorem step_bind_exists_pure_c_du {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C Cstep Rest R F : X86.SepProp} {φ : X86Regs → Prop} {Post : BitVec 64 → X86.SepProp}
    [X86.SepPersistent C]
    (hcode : C ⊢ Cstep)
    (hstep : X86.Reaches cfg pc (Cstep ∗ R)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ X86.regsOwn rb'))
    (hpre : Rest ⊢ R ∗ F)
    (hcont : ∀ rb' : X86Regs, φ rb' → X86.Reaches cfg nextPc (C ∗ X86.regsOwn rb' ∗ F) Post) :
    X86.Reaches cfg pc (C ∗ Rest) Post := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre ?_ (X86.Reaches.frame (C ∗ F) hstep)) ?_
  · refine X86.Entails.trans (X86.sepConj_mono_left Rest (X86.Entails.of_eq (X86.pers_dup C))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono_left C hcode) hpre) ?_
    sep_perm
  · intro pc'
    refine X86.Reaches.mono_pre (by sep_perm :
      (⌜pc' = nextPc⌝ ∗ ∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ X86.regsOwn rb') ∗ (C ∗ F) ⊢
        ⌜pc' = nextPc⌝ ∗ ((∃ₛ rb' : X86Regs, ⌜φ rb'⌝ ∗ X86.regsOwn rb') ∗ (C ∗ F))) ?_
    refine X86.reaches_pure_elim fun hpc => ?_; subst hpc
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rb' => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      (⌜φ rb'⌝ ∗ X86.regsOwn rb') ∗ (C ∗ F) ⊢ ⌜φ rb'⌝ ∗ (C ∗ X86.regsOwn rb' ∗ F)) ?_
    exact X86.reaches_pure_elim (hcont rb')

private theorem step_lea_sib1_du {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAddr, evalEffectiveOffset, CpuState.writeRegSize]
  simp only [Bool.false_eq_true, ↓reduceIte, Scale.shift, BitVec.shiftLeft_zero, BitVec.add_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def u64FmtInnerUninitFnSpec (v bufPtr : BitVec 64)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = v ∧ a1 = bufPtr ∧ a2 = 20#64⌝ ∗ X86.ptsToUninit bufPtr 20
        | _ => ⌜False⌝
      post := fun _ rets =>
        let startIdx := 20 - (u64DecBytes v).length
        ⌜rets = [.int .w64 (BitVec.ofNat 64 startIdx)]⌝ ∗
        ∃ₛ bufBs : List (BitVec 8),
          ⌜bufBs.length = 20 ∧ bufBs.drop startIdx = u64DecBytes v⌝ ∗
          X86.ptsTo bufPtr .full bufBs }

private theorem u64FmtInner_uninit_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (v bufPtr : BitVec 64) (qLut : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hLut : ctx ⊢ X86.ptsTo (pl.atomAddr decDigitsLutAtom.id) qLut decDigitsLutAtom.bytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking18panic_bounds_check" false)) :
    FnSpecAt runCfg (pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId) ctx
      (u64FmtInnerUninitFnSpec v bufPtr 256 tls) := by
  have hBase := u64FmtInner_fnSpecAt (runCfg := runCfg) (tls := tls) v bufPtr qLut hCode hLut hNoExt hPanicGot
  intro rb0 retAddr cap hAlign hDf hCap
  have hCall := hBase rb0 retAddr cap hAlign hDf hCap
  dsimp only [u64FmtInnerUninitFnSpec, u64FmtInnerExistFnSpec] at hCall ⊢
  rw [Helpers.readCallConvArgs_sysv6] at hCall ⊢
  dsimp only at hCall ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit bufPtr 20 ∗ _) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo bufPtr 20 fun initBs hLen => ?_
  refine X86.Reaches.mono_pre ?_ hCall
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hLen X86.Entails.rfl)
      (X86.sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = 20⌝ ∗ X86.ptsTo bufPtr .full bs) initBs))) ?_
  sep_perm

private theorem bupd_reclaim_buf32_du {bufPtr : BitVec 64} {prefixBs digitsBs : List (BitVec 8)}
    {startIdx : Nat}
    (hPrefLen : prefixBs.length = startIdx)
    (hDigLen : digitsBs.length = 20 - startIdx)
    (hLe : startIdx ≤ 20) :
    (X86.ptsToUninit bufPtr 12 ∗
     X86.ptsTo (bufPtr + 12#64) .full prefixBs ∗
     X86.ptsTo (bufPtr + 12#64 + BitVec.ofNat 64 startIdx) .full digitsBs) ⊢
      |==> X86.ptsToUninit bufPtr 32 := by
  have h1 := X86.ptsTo_to_uninit (bufPtr + 12#64) prefixBs
  have h2 := X86.ptsTo_to_uninit (bufPtr + 12#64 + BitVec.ofNat 64 startIdx) digitsBs
  rw [hPrefLen] at h1
  rw [hDigLen] at h2
  refine bupd_bind_du (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (bufPtr + 12#64) .full prefixBs ∗ _))
    (X86.Entails.trans (X86.sepConj_mono_left _ h1) (X86.bupd_frame_r _ _))) ?_
  refine bupd_bind_du (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (bufPtr + 12#64 + BitVec.ofNat 64 startIdx) .full digitsBs ∗ _))
    (X86.Entails.trans (X86.sepConj_mono_left _ h2) (X86.bupd_frame_r _ _))) ?_
  have h20 : X86.ptsToUninit (bufPtr + 12#64) 20 =
      (X86.ptsToUninit (bufPtr + 12#64) startIdx ∗
       X86.ptsToUninit (bufPtr + 12#64 + BitVec.ofNat 64 startIdx) (20 - startIdx)) := by
    have ha := X86.ptsToUninit_add (addr := bufPtr + 12#64) (n := startIdx) (m := 20 - startIdx) (by omega)
    rw [show startIdx + (20 - startIdx) = 20 by omega] at ha
    exact ha
  have h32 : X86.ptsToUninit bufPtr 32 =
      (X86.ptsToUninit bufPtr 12 ∗ X86.ptsToUninit (bufPtr + 12#64) 20) :=
    X86.ptsToUninit_add (addr := bufPtr) (n := 12) (m := 20) (by decide)
  exact X86.Entails.trans (by rw [h32, h20]; sep_perm) (X86.bupd_intro _)

private theorem dispAtom_reloc_21_notTls :
    notTlsPaired dispU64Atom.relocs
      { offset := 0x21, kind := .plt32,
        target := .atom rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId 0, addend := -4 } := by
  intro r' hr'
  revert r' hr'
  decide

private abbrev dispU64Reloc44 : RelocSite :=
  { offset := 0x44, kind := .gotpcrel, target := .sym formatterPadIntegralSym false, addend := -4 }

private theorem dispU64_relocs_sorted_eq :
    sortRelocsByOffset dispU64Atom.relocs = dispU64Atom.relocs := by decide +kernel

private theorem dispU64_relocs_pairwise :
    dispU64Atom.relocs.Pairwise (fun x y => x.offset < y.offset) := by decide +kernel

private theorem dispU64_relocs_noTls :
    ∀ r' ∈ dispU64Atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide +kernel

private theorem dispU64_relocs_gap2 :
    ∀ r' ∈ dispU64Atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide +kernel

private theorem dispU64_relocs_gap3 :
    ∀ r' ∈ dispU64Atom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide +kernel

private theorem dispU64_relocs_clear2 :
    ∀ r1 ∈ dispU64Atom.relocs, ∀ r2 ∈ dispU64Atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide +kernel

private theorem dispU64_relocs_clear3 :
    ∀ r1 ∈ dispU64Atom.relocs, ∀ r2 ∈ dispU64Atom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide +kernel

private theorem dispU64_code3f {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true) :
    X86.codeAt (pl.atomAddr dispU64Atom.id) slice ⊢
      X86.codeAt (pl.atomAddr dispU64Atom.id + 0x3f#64) [0x4d#8, 0x89#8, 0xf1#8] :=
  codeAt_atom_pre_got_eq (atom := dispU64Atom) (off := 0x3f) (len := 3) (r := dispU64Reloc44) (a2 := 0x15#8)
    hReal (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by rw [dispU64_relocs_sorted_eq]; exact dispU64_relocs_pairwise)
    (by rw [dispU64_relocs_sorted_eq]; exact dispU64_relocs_noTls)
    (by rw [dispU64_relocs_sorted_eq]; exact dispU64_relocs_gap3)
    (by rw [dispU64_relocs_sorted_eq]; exact dispU64_relocs_clear3)
    (by rw [dispU64_relocs_sorted_eq]; decide) (by decide)
    (Or.inl rfl) (by decide +kernel) (by decide +kernel)

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Chunked Straight-Line Block Helpers (0x00..0x20, 0x25..0x42, 0x48..0x51)
-- ═════════════════════════════════════════════════════════════════════════════

private theorem dispU64_part1_00_20 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs} {valPtr fmtPtr v : BitVec 64} {qVal : Dfrac}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi0 : rb0.readReg64 .rdi = valPtr)
    (hRsi0 : rb0.readReg64 .rsi = fmtPtr)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr dispU64Atom.id
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ X86.ptsToU64 valPtr qVal v ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8)
      (fun pc' =>
        ⌜pc' = base + 0x20#64⌝ ∗
        ∃ₛ rb1 : X86Regs,
          ⌜rb1.readReg64 .rsp = rsp0 - 56#64 ∧ rb1.readReg64 .rbp = rsp0 - 8#64 ∧
           rb1.readReg64 .rbx = fmtPtr ∧ rb1.readReg64 .rdi = v ∧
           rb1.readReg64 .rsi = rsp0 - 44#64 ∧ rb1.readReg64 .r14 = 20#64 ∧
           rb1.readReg64 .rdx = 20#64 ∧
           rb1.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb1.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb1.readReg64 .r15 = rb0.readReg64 .r15 ∧ rb1.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 valPtr qVal v ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx)) := by
  intro base rsp0
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      sliceHasNoReloc dispU64Atom.relocs off len = true →
      off + len ≤ dispU64Atom.bytes.length →
      (dispU64Atom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hb heq => codeAt_atom_noReloc_eq hReal hnr hb heq
  have s00 := step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8])
    (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c_du (by simpa [BitVec.add_zero] using hSub 0 1 [0x55#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s00 (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  have s01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) rfl
  refine step_bind_c_du (hSub 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s01 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe5#8].length = 4#64 from rfl]
  let rb04 := rb01.writeReg64 .rbp (rsp0 - 8#64)
  rw [show rb01.readReg64 .rsp = rsp0 - 8#64 by simp [rb01, r64_write_eq_du]]
  have s04 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x56#8])
    (src := .r14) (rb := rb04) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb04.readReg64 .rsp = rsp0 - 8#64 by simp [rb04, rb01, r64_write_eq_du],
      bv64_sub_sub_du, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show rb04.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb04, rb01, r64_write_eq_du]] at s04
  refine step_bind_c_du (hSub 4 2 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s04 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x56#8].length = 6#64 from rfl]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have s06 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb06) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb06.readReg64 .rsp = rsp0 - 16#64 by simp [rb06, r64_write_eq_du],
      bv64_sub_sub_du, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
      show rb06.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb06, rb04, rb01, r64_write_eq_du]] at s06
  refine step_bind_c_du (hSub 6 1 [0x53#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s06 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (6#64 : BitVec 64) + BitVec.ofNat 64 [0x53#8].length = 7#64 from rfl]
  let rb07 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have s07 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 7#64) (imm := 0x20#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x20#8]) (r := .rsp) (rb := rb07) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb07.readReg64 .rsp = rsp0 - 24#64 by simp [rb07, r64_write_eq_du],
      show rb07.rflags.df = false by simpa [rb07, rb06, rb04, rb01, rflags_df_writeReg64_du] using hDf0,
      bv64_sub_sub_du, show (24#64 : BitVec 64) + 0x20#64 = 56#64 from rfl] at s07
  refine step_bind_c_du (hSub 7 4 [0x48#8, 0x83#8, 0xec#8, 0x20#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s07 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (7#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x20#8].length = 0xb#64 from rfl]
  let rb0b := (rb07.writeReg64 .rsp (rsp0 - 56#64)).setRFlags
    (computeSub .Q64 (rsp0 - 24#64) 0x20#64 false false).2
  have s0b := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xb#64) (bs := [0x48#8, 0x89#8, 0xf3#8])
    (dst := .rbx) (src := .rsi) (rb := rb0b) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb0b.readReg64 .rsi = fmtPtr by simp [rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du, hRsi0]] at s0b
  refine step_bind_c_du (hSub 0xb 3 [0x48#8, 0x89#8, 0xf3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s0b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xb#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xf3#8].length = 0xe#64 from rfl]
  let rb0e := rb0b.writeReg64 .rbx fmtPtr
  have s0e := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0xe#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x3f#8]) (dst := .rdi) (base := .rdi) (rb := rb0e)
    (q := qVal) (v := v) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb0e.readReg64 .rdi + 0#64 = valPtr by
        rw [BitVec.add_zero]; simp [rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du, hRdi0]] at s0e
  refine step_bind_c_du (hSub 0xe 3 [0x48#8, 0x8b#8, 0x3f#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s0e (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0xe#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x3f#8].length = 0x11#64 from rfl]
  let rb11 := rb0e.writeReg64 .rdi v
  have s11 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x11#64) (disp := 0xffffffffffffffdc#64)
    (bs := [0x48#8, 0x8d#8, 0x75#8, 0xdc#8]) (dst := .rsi) (base := .rbp) (rb := rb11)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb11.readReg64 .rbp + 0xffffffffffffffdc#64 = rsp0 - 44#64 by
        rw [show rb11.readReg64 .rbp = rsp0 - 8#64 by
              simp [rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du]]
        exact bv64_sub_add_neg_const rsp0 8#64 0x24#64 44#64] at s11
  refine step_bind_c_du (hSub 0x11 4 [0x48#8, 0x8d#8, 0x75#8, 0xdc#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s11 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x11#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x75#8, 0xdc#8].length = 0x15#64 from rfl]
  let rb15 := rb11.writeReg64 .rsi (rsp0 - 44#64)
  have s15 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x15#64) (imm := 20#64)
    (bs := [0x41#8, 0xbe#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .r14) (rb := rb15)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (20#64 : BitVec 64)) = 20#64 from rfl] at s15
  refine step_bind_c_du (hSub 0x15 6 [0x41#8, 0xbe#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s15 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x15#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0xbe#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8].length = 0x1b#64 from rfl]
  let rb1b := rb15.writeReg64 .r14 20#64
  have s1b := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x1b#64) (imm := 20#64)
    (bs := [0xba#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb1b)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (20#64 : BitVec 64)) = 20#64 from rfl] at s1b
  refine step_bind_c_du (hSub 0x1b 5 [0xba#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s1b (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x1b#64 : BitVec 64) + BitVec.ofNat 64 [0xba#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8].length = 0x20#64 from rfl]
  let rb20 := rb1b.writeReg64 .rdx 20#64
  refine reaches_done_du ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb20)
  refine X86.pure_sepConj_intro_left
    ⟨by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b, rb07, rb06, rb04, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, r64_write_eq_du],
     by simp [rb20, rb1b, r64_write_eq_du],
     by simp [rb20, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b, rb07, rb06, rb04, rb01, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb20, rb1b, rb15, rb11, rb0e, rb0b,
          rflags_df_writeReg64_du, rflags_df_setRFlags_du, computeSub_df_du]⟩
    (by sep_perm)

private theorem bv64_digits_addr_du (rsp0 : BitVec 64) (startIdx : Nat) :
    BitVec.ofNat 64 startIdx + (rsp0 - 8#64) + 0xffffffffffffffdc#64 =
    rsp0 - 44#64 + BitVec.ofNat 64 startIdx := by
  have h : (rsp0 - 8#64) + 0xffffffffffffffdc#64 = rsp0 - 44#64 :=
    bv64_sub_add_neg_const rsp0 8#64 0x24#64 44#64
  rw [BitVec.add_comm (BitVec.ofNat 64 startIdx), BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 startIdx), ← BitVec.add_assoc, h]

private theorem dispU64_sub_25 :
    sliceHasNoReloc dispU64Atom.relocs 0x25 3 = true ∧
    0x25 + 3 ≤ dispU64Atom.bytes.length ∧
    (dispU64Atom.bytes.drop 0x25).take 3 = [0x49#8, 0x29#8, 0xc6#8] := by decide +kernel

private theorem dispU64_sub_28 :
    sliceHasNoReloc dispU64Atom.relocs 0x28 4 = true ∧
    0x28 + 4 ≤ dispU64Atom.bytes.length ∧
    (dispU64Atom.bytes.drop 0x28).take 4 = [0x4c#8, 0x8d#8, 0x04#8, 0x28#8] := by decide +kernel

private theorem dispU64_sub_2c :
    sliceHasNoReloc dispU64Atom.relocs 0x2c 4 = true ∧
    0x2c + 4 ≤ dispU64Atom.bytes.length ∧
    (dispU64Atom.bytes.drop 0x2c).take 4 = [0x49#8, 0x83#8, 0xc0#8, 0xdc#8] := by decide +kernel

private theorem dispU64_sub_30 :
    sliceHasNoReloc dispU64Atom.relocs 0x30 5 = true ∧
    0x30 + 5 ≤ dispU64Atom.bytes.length ∧
    (dispU64Atom.bytes.drop 0x30).take 5 = [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] := by decide +kernel

private theorem dec_sub_r14_rax_du :
    X86.decode [0x49#8, 0x29#8, 0xc6#8] = some (.alu .sub .Q64 (.reg .r14) (.reg .rax), 3) := by decide

private theorem dec_lea_r8_rax_rbp_du :
    X86.decode [0x4c#8, 0x8d#8, 0x04#8, 0x28#8] =
      some (.lea .Q64 .r8 { base := some .rax, index := some (.rbp, .s1), disp := 0#64 }, 4) := by decide

private theorem dec_add_r8_neg36_du :
    X86.decode [0x49#8, 0x83#8, 0xc0#8, 0xdc#8] =
      some (.alu .add .Q64 (.reg .r8) (.imm 0xffffffffffffffdc#64), 4) := by decide

private theorem dec_mov_edx_1_du :
    X86.decode [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .D32 (.reg .rdx) (.imm 1#64), 5) := by decide

private theorem dispU64_part2a1_25_2c {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs} {rsp0 fmtPtr digitsLen : BitVec 64}
    {startIdx : Nat}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp1 : rb1.readReg64 .rsp = rsp0 - 56#64)
    (hRbp1 : rb1.readReg64 .rbp = rsp0 - 8#64)
    (hRbx1 : rb1.readReg64 .rbx = fmtPtr)
    (hRax1 : rb1.readReg64 .rax = BitVec.ofNat 64 startIdx)
    (hR14_1 : rb1.readReg64 .r14 = 20#64)
    (hDf1 : rb1.rflags.df = false)
    (hDigitsLen : (20#64 : BitVec 64) - BitVec.ofNat 64 startIdx = digitsLen) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x25#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1)
      (fun pc' =>
        ⌜pc' = base + 0x2c#64⌝ ∗
        ∃ₛ rb2c : X86Regs,
          ⌜rb2c.readReg64 .rsp = rsp0 - 56#64 ∧ rb2c.readReg64 .rbx = fmtPtr ∧
           rb2c.readReg64 .r8 = BitVec.ofNat 64 startIdx + (rsp0 - 8#64) ∧
           rb2c.readReg64 .r14 = digitsLen ∧
           rb2c.readReg64 .r12 = rb1.readReg64 .r12 ∧ rb2c.readReg64 .r13 = rb1.readReg64 .r13 ∧
           rb2c.readReg64 .r15 = rb1.readReg64 .r15 ∧ rb2c.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb2c) := by
  intro base
  have s25 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x25#64)
    (bs := [0x49#8, 0x29#8, 0xc6#8]) (dst := .r14) (src := .rax) (rb := rb1)
    (hNoExt _) (by decide) (by decide) dec_sub_r14_rax_du
  rw [hR14_1, hRax1, hDigitsLen, hDf1] at s25
  generalize hrf28 : (computeSub .Q64 20#64 (BitVec.ofNat 64 startIdx) false false).2 = rf28 at s25
  have hrf28_df : rf28.df = false := by rw [← hrf28]; exact computeSub_df_du _ _ _ _ _
  refine step_bind_c_du (codeAt_atom_noReloc_eq hReal dispU64_sub_25.1 dispU64_sub_25.2.1 dispU64_sub_25.2.2) s25 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x25#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x29#8, 0xc6#8].length = 0x28#64 from rfl]
  let rb28 := (rb1.writeReg64 .r14 digitsLen).setRFlags rf28
  have s28 := step_lea_sib1_du (cfg := runCfg) (pc := base + 0x28#64)
    (bs := [0x4c#8, 0x8d#8, 0x04#8, 0x28#8]) (dst := .r8) (base := .rax) (idx := .rbp) (rb := rb28)
    (hNoExt _) (by decide) (by decide) dec_lea_r8_rax_rbp_du
  rw [show rb28.readReg64 .rax = BitVec.ofNat 64 startIdx by simp [rb28, readReg64_setRFlags, r64_write_eq_du, hRax1],
      show rb28.readReg64 .rbp = rsp0 - 8#64 by simp [rb28, readReg64_setRFlags, r64_write_eq_du, hRbp1]] at s28
  refine step_bind_c_du (codeAt_atom_noReloc_eq hReal dispU64_sub_28.1 dispU64_sub_28.2.1 dispU64_sub_28.2.2) s28 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x28#64 : BitVec 64) + BitVec.ofNat 64 [0x4c#8, 0x8d#8, 0x04#8, 0x28#8].length = 0x2c#64 from rfl]
  let rb2c := rb28.writeReg64 .r8 (BitVec.ofNat 64 startIdx + (rsp0 - 8#64))
  refine reaches_done_du ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2c)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du, hRsp1],
     by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du, hRbx1],
     by simp [rb2c, r64_write_eq_du],
     by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb2c, rb28, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb2c, rb28, rflags_df_writeReg64_du, rflags_df_setRFlags_du, hrf28_df]⟩
    (by sep_perm)

private theorem step_add_reg64_imm_df_du {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜∃ rf : RFlags, rf.df = rb.rflags.df ∧
            rb' = (rb.writeReg64 r (rb.readReg64 r + imm)).setRFlags rf⌝ ∗
          X86.regsOwn rb') := by
  refine X86.Reaches.mono_post (fun pc' => ?_) (step_add_reg64_imm hext hpos hle15 hdec)
  refine X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_
  refine X86.Entails.trans ?_
    (X86.sepExists_intro _ ((rb.writeReg64 r (rb.readReg64 r + imm)).setRFlags
      (computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df).2))
  exact X86.pure_sepConj_intro_left ⟨_, computeAdd_df_du _ _ _ _ _, rfl⟩ X86.Entails.rfl

private theorem dispU64_part2a2_2c_35 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb2c : X86Regs} {rsp0 fmtPtr digitsPtr digitsLen : BitVec 64}
    {startIdx : Nat}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb2c.readReg64 .rsp = rsp0 - 56#64)
    (hRbx : rb2c.readReg64 .rbx = fmtPtr)
    (hR8 : rb2c.readReg64 .r8 = BitVec.ofNat 64 startIdx + (rsp0 - 8#64))
    (hR14 : rb2c.readReg64 .r14 = digitsLen)
    (hDf : rb2c.rflags.df = false)
    (hDigitsPtr : digitsPtr = rsp0 - 44#64 + BitVec.ofNat 64 startIdx) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x2c#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb2c)
      (fun pc' =>
        ⌜pc' = base + 0x35#64⌝ ∗
        ∃ₛ rbM : X86Regs,
          ⌜rbM.readReg64 .rsp = rsp0 - 56#64 ∧ rbM.readReg64 .rbx = fmtPtr ∧
           rbM.readReg64 .r8 = digitsPtr ∧ rbM.readReg64 .r14 = digitsLen ∧
           rbM.readReg64 .r12 = rb2c.readReg64 .r12 ∧ rbM.readReg64 .r13 = rb2c.readReg64 .r13 ∧
           rbM.readReg64 .r15 = rb2c.readReg64 .r15 ∧ rbM.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rbM) := by
  intro base
  have s2c := step_add_reg64_imm_df_du (cfg := runCfg) (pc := base + 0x2c#64) (imm := 0xffffffffffffffdc#64)
    (bs := [0x49#8, 0x83#8, 0xc0#8, 0xdc#8]) (r := .r8) (rb := rb2c)
    (hNoExt _) (by decide) (by decide) dec_add_r8_neg36_du
  rw [hR8, hDf, bv64_digits_addr_du, ← hDigitsPtr] at s2c
  refine step_bind_exists_pure_c_du (codeAt_atom_noReloc_eq hReal dispU64_sub_2c.1 dispU64_sub_2c.2.1 dispU64_sub_2c.2.2) s2c (by sep_perm) fun rb30 h30 => ?_
  obtain ⟨rf30, hrf30_df, hrb30⟩ := h30
  rw [BitVec.add_assoc, show (0x2c#64 : BitVec 64) + BitVec.ofNat 64 [0x49#8, 0x83#8, 0xc0#8, 0xdc#8].length = 0x30#64 from rfl]
  have s30 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x30#64) (imm := 1#64)
    (bs := [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdx) (rb := rb30)
    (hNoExt _) (by decide) (by decide) dec_mov_edx_1_du
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) = 1#64 from rfl] at s30
  refine step_bind_c_du (codeAt_atom_noReloc_eq hReal dispU64_sub_30.1 dispU64_sub_30.2.1 dispU64_sub_30.2.2) s30 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x30#64 : BitVec 64) + BitVec.ofNat 64 [0xba#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8].length = 0x35#64 from rfl]
  let rb35 := rb30.writeReg64 .rdx 1#64
  refine reaches_done_du ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb35)
  exact X86.pure_sepConj_intro_left
    ⟨by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du, hRsp],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du, hRbx],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du, hR14],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb35, hrb30, readReg64_setRFlags, r64_write_eq_du],
     by simp [rb35, hrb30, rflags_df_writeReg64_du, rflags_df_setRFlags_du, hrf30_df]⟩
    (by sep_perm)

private theorem dispU64_part2a_25_35 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs} {rsp0 fmtPtr digitsPtr digitsLen : BitVec 64}
    {startIdx : Nat}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp1 : rb1.readReg64 .rsp = rsp0 - 56#64)
    (hRbp1 : rb1.readReg64 .rbp = rsp0 - 8#64)
    (hRbx1 : rb1.readReg64 .rbx = fmtPtr)
    (hRax1 : rb1.readReg64 .rax = BitVec.ofNat 64 startIdx)
    (hR14_1 : rb1.readReg64 .r14 = 20#64)
    (hDf1 : rb1.rflags.df = false)
    (hDigitsPtr : digitsPtr = rsp0 - 44#64 + BitVec.ofNat 64 startIdx)
    (hDigitsLen : (20#64 : BitVec 64) - BitVec.ofNat 64 startIdx = digitsLen) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x25#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1)
      (fun pc' =>
        ⌜pc' = base + 0x35#64⌝ ∗
        ∃ₛ rbM : X86Regs,
          ⌜rbM.readReg64 .rsp = rsp0 - 56#64 ∧ rbM.readReg64 .rbx = fmtPtr ∧
           rbM.readReg64 .r8 = digitsPtr ∧ rbM.readReg64 .r14 = digitsLen ∧
           rbM.readReg64 .r12 = rb1.readReg64 .r12 ∧ rbM.readReg64 .r13 = rb1.readReg64 .r13 ∧
           rbM.readReg64 .r15 = rb1.readReg64 .r15 ∧ rbM.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rbM) := by
  intro base
  have h1 := dispU64_part2a1_25_2c hReal hNoExt hRsp1 hRbp1 hRbx1 hRax1 hR14_1 hDf1 hDigitsLen
  refine step_call_bind_frame_w5 (PFrame := X86.emp) (by sep_perm) h1 fun rb2c => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp, hRbx, hR8, hR14, hR12, hR13, hR15, hDf⟩ => ?_
  have h2 := dispU64_part2a2_2c_35 hReal hNoExt hRsp hRbx hR8 hR14 hDf hDigitsPtr
  refine X86.Reaches.mono_post (fun pc' => ?_) h2
  refine X86.pure_sepConj_elim_left fun hpc => ?_
  refine X86.sepExists_elim fun rbM => ?_
  refine X86.pure_sepConj_elim_left fun h => ?_
  refine X86.pure_sepConj_intro_left hpc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbM)
  exact X86.pure_sepConj_intro_left
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
     h.2.2.2.2.1.trans hR12, h.2.2.2.2.2.1.trans hR13,
     h.2.2.2.2.2.2.1.trans hR15, h.2.2.2.2.2.2.2⟩
    (by sep_perm)

private theorem dispU64_part2b_35_42 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb35 : X86Regs} {rsp0 fmtPtr digitsPtr digitsLen : BitVec 64}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp35 : rb35.readReg64 .rsp = rsp0 - 56#64)
    (hRbx35 : rb35.readReg64 .rbx = fmtPtr)
    (hR8_35 : rb35.readReg64 .r8 = digitsPtr)
    (hR14_35 : rb35.readReg64 .r14 = digitsLen)
    (hDf35 : rb35.rflags.df = false) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x35#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb35)
      (fun pc' =>
        ⌜pc' = base + 0x42#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rsp0 - 56#64 ∧ rb2.readReg64 .rdi = fmtPtr ∧
           (rb2.readReg64 .rsi).truncate 32 = 1#32 ∧ rb2.readReg64 .rcx = 0#64 ∧
           rb2.readReg64 .r8 = digitsPtr ∧ rb2.readReg64 .r9 = digitsLen ∧
           rb2.readReg64 .r12 = rb35.readReg64 .r12 ∧ rb2.readReg64 .r13 = rb35.readReg64 .r13 ∧
           rb2.readReg64 .r15 = rb35.readReg64 .r15 ∧ rb2.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb2) := by
  intro base
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      sliceHasNoReloc dispU64Atom.relocs off len = true →
      off + len ≤ dispU64Atom.bytes.length →
      (dispU64Atom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hb heq => codeAt_atom_noReloc_eq hReal hnr hb heq
  have s35 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x35#64)
    (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (rb := rb35)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hRbx35] at s35
  refine step_bind_c_du (hSub 0x35 3 [0x48#8, 0x89#8, 0xdf#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s35 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x35#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = 0x38#64 from rfl]
  let rb38 := rb35.writeReg64 .rdi fmtPtr
  have s38 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x38#64) (imm := 1#64)
    (bs := [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rsi) (rb := rb38)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) = 1#64 from rfl] at s38
  refine step_bind_c_du (hSub 0x38 5 [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s38 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x38#64 : BitVec 64) + BitVec.ofNat 64 [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8].length = 0x3d#64 from rfl]
  let rb3d := rb38.writeReg64 .rsi 1#64
  have s3d := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x3d#64)
    (bs := [0x31#8, 0xc9#8]) (r := .rcx) (rb := rb3d) (hNoExt _) (by decide) (by decide) rfl
  rw [show rb3d.rflags.df = false by simp [rb3d, rb38, rflags_df_writeReg64_du, hDf35]] at s3d
  refine step_bind_exists_pure_c_du (hSub 0x3d 2 [0x31#8, 0xc9#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s3d (by sep_perm) fun rb3f hAg3f => ?_
  rw [BitVec.add_assoc, show (0x3d#64 : BitVec 64) + BitVec.ofNat 64 [0x31#8, 0xc9#8].length = 0x3f#64 from rfl]
  have hReg3f : ∀ r : Reg64, rb3f.readReg64 r = (rb3d.writeReg64 .rcx 0#64).readReg64 r := fun r => by
    rw [← readReg64_of_agree0 hAg3f, readReg64_setRFlags]
  have hDf3f : rb3f.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg3f, rflags_df_setRFlags_du, computeLogicFlags_df_du]
  have s3f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x3f#64)
    (bs := [0x4d#8, 0x89#8, 0xf1#8]) (dst := .r9) (src := .r14) (rb := rb3f)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hReg3f .r14, show (rb3d.writeReg64 .rcx 0#64).readReg64 .r14 = digitsLen by
        simp [rb3d, rb38, r64_write_eq_du, hR14_35]] at s3f
  refine step_bind_c_du (dispU64_code3f hReal) s3f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x3f#64 : BitVec 64) + BitVec.ofNat 64 [0x4d#8, 0x89#8, 0xf1#8].length = 0x42#64 from rfl]
  let rb42 := rb3f.writeReg64 .r9 digitsLen
  refine reaches_done_du ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb42)
  refine X86.pure_sepConj_intro_left
    ⟨by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .rsp]
        simp [rb3d, rb38, r64_write_eq_du, hRsp35],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .rdi]; simp [rb3d, rb38, r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .rsi]; simp [rb3d, r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .rcx]; simp [r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .r8]
        simp [rb3d, rb38, r64_write_eq_du, hR8_35],
     by simp [rb42, r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .r12]
        simp [rb3d, rb38, r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .r13]
        simp [rb3d, rb38, r64_write_eq_du],
     by rw [readReg64_writeReg64_of_ne _ (by decide), hReg3f .r15]
        simp [rb3d, rb38, r64_write_eq_du],
     by simpa [rb42, rflags_df_writeReg64_du] using hDf3f⟩
    (by sep_perm)

private theorem dispU64_part2_25_42 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb1 : X86Regs} {rsp0 fmtPtr digitsPtr digitsLen : BitVec 64}
    {startIdx : Nat}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp1 : rb1.readReg64 .rsp = rsp0 - 56#64)
    (hRbp1 : rb1.readReg64 .rbp = rsp0 - 8#64)
    (hRbx1 : rb1.readReg64 .rbx = fmtPtr)
    (hRax1 : rb1.readReg64 .rax = BitVec.ofNat 64 startIdx)
    (hR14_1 : rb1.readReg64 .r14 = 20#64)
    (hDf1 : rb1.rflags.df = false)
    (hDigitsPtr : digitsPtr = rsp0 - 44#64 + BitVec.ofNat 64 startIdx)
    (hDigitsLen : (20#64 : BitVec 64) - BitVec.ofNat 64 startIdx = digitsLen) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x25#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb1)
      (fun pc' =>
        ⌜pc' = base + 0x42#64⌝ ∗
        ∃ₛ rb2 : X86Regs,
          ⌜rb2.readReg64 .rsp = rsp0 - 56#64 ∧ rb2.readReg64 .rdi = fmtPtr ∧
           (rb2.readReg64 .rsi).truncate 32 = 1#32 ∧ rb2.readReg64 .rcx = 0#64 ∧
           rb2.readReg64 .r8 = digitsPtr ∧ rb2.readReg64 .r9 = digitsLen ∧
           rb2.readReg64 .r12 = rb1.readReg64 .r12 ∧ rb2.readReg64 .r13 = rb1.readReg64 .r13 ∧
           rb2.readReg64 .r15 = rb1.readReg64 .r15 ∧ rb2.rflags.df = false⌝ ∗
          X86.codeAt base slice ∗ X86.regsOwn rb2) := by
  intro base
  have h2a := dispU64_part2a_25_35 hReal hNoExt hRsp1 hRbp1 hRbx1 hRax1 hR14_1 hDf1
    hDigitsPtr hDigitsLen
  refine step_call_bind_frame_w5 (PFrame := X86.emp) (by sep_perm) h2a fun rbM => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspM, hRbxM, hR8M, hR14M, hR12M, hR13M, hR15M, hDfM⟩ => ?_
  have h2b := dispU64_part2b_35_42 hReal hNoExt hRspM hRbxM hR8M hR14M hDfM
  refine X86.Reaches.mono_post (fun pc' => ?_) h2b
  refine X86.pure_sepConj_elim_left fun hpc => ?_
  refine X86.sepExists_elim fun rb2 => ?_
  refine X86.pure_sepConj_elim_left fun h => ?_
  refine X86.pure_sepConj_intro_left hpc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb2)
  refine X86.pure_sepConj_intro_left
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
     h.2.2.2.2.2.2.1.trans hR12M, h.2.2.2.2.2.2.2.1.trans hR13M,
     h.2.2.2.2.2.2.2.2.1.trans hR15M, h.2.2.2.2.2.2.2.2.2⟩
    (by sep_perm)

private theorem dispU64_part3_48_51 {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb2 : X86Regs} {rsp0 retAddr savedRbp savedR14 savedRbx : BitVec 64}
    (hReal : codeAtomRealizesSlice dispU64Atom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp2 : rb2.readReg64 .rsp = rsp0 - 56#64)
    (hDf2 : rb2.rflags.df = false) :
    let base := pl.atomAddr dispU64Atom.id
    X86.Reaches runCfg (base + 0x48#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToU64 (rsp0 - 8#64) .full savedRbp ∗
       X86.ptsToU64 (rsp0 - 16#64) .full savedR14 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full savedRbx)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜rbOut.readReg64 .rsp = rsp0 + 8#64 ∧ rbOut.readReg64 .rax = rb2.readReg64 .rax ∧
           rbOut.readReg64 .rbx = savedRbx ∧ rbOut.readReg64 .rbp = savedRbp ∧
           rbOut.readReg64 .r14 = savedR14 ∧
           rbOut.readReg64 .r12 = rb2.readReg64 .r12 ∧ rbOut.readReg64 .r13 = rb2.readReg64 .r13 ∧
           rbOut.readReg64 .r15 = rb2.readReg64 .r15 ∧ rbOut.rflags.df = false⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
          X86.ptsToUninit (rsp0 - 24#64) 8) := by
  intro base
  have hSub : ∀ (off len : Nat) (sub : List (BitVec 8)),
      sliceHasNoReloc dispU64Atom.relocs off len = true →
      off + len ≤ dispU64Atom.bytes.length →
      (dispU64Atom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hb heq => codeAt_atom_noReloc_eq hReal hnr hb heq
  have s48 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x48#64) (imm := 0x20#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x20#8]) (r := .rsp) (rb := rb2)
    (hNoExt _) (by decide) (by decide) rfl
  rw [hRsp2, hDf2, bv64_sub_add_du, show (56#64 : BitVec 64) - 0x20#64 = 24#64 from rfl] at s48
  refine step_bind_c_du (hSub 0x48 4 [0x48#8, 0x83#8, 0xc4#8, 0x20#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s48 (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x48#64 : BitVec 64) + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x20#8].length = 0x4c#64 from rfl]
  let rb4c := (rb2.writeReg64 .rsp (rsp0 - 24#64)).setRFlags
    (computeAdd .Q64 (rsp0 - 56#64) 0x20#64 false false).2
  have s4c := step_pop_reg64 (cfg := runCfg) (pc := base + 0x4c#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb4c) (q := .full) (v := savedRbx)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4c.readReg64 .rsp = rsp0 - 24#64 by simp [rb4c, readReg64_setRFlags, r64_write_eq_du]] at s4c
  refine step_bind_c_du (hSub 0x4c 1 [0x5b#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s4c (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4c#64 : BitVec 64) + BitVec.ofNat 64 [0x5b#8].length = 0x4d#64 from rfl]
  let rb4d := (rb4c.writeReg64 .rsp (rsp0 - 16#64)).writeReg64 .rbx savedRbx
  rw [show (rb4c.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .rbx savedRbx = rb4d by rw [bv64_sub_add_du]; rfl]
  have s4d := step_pop_reg64 (cfg := runCfg) (pc := base + 0x4d#64) (bs := [0x41#8, 0x5e#8])
    (dst := .r14) (rb := rb4d) (q := .full) (v := savedR14)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4d.readReg64 .rsp = rsp0 - 16#64 by simp [rb4d, r64_write_eq_du]] at s4d
  refine step_bind_c_du (hSub 0x4d 2 [0x41#8, 0x5e#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s4d (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4d#64 : BitVec 64) + BitVec.ofNat 64 [0x41#8, 0x5e#8].length = 0x4f#64 from rfl]
  let rb4f := (rb4d.writeReg64 .rsp (rsp0 - 8#64)).writeReg64 .r14 savedR14
  rw [show (rb4d.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r14 savedR14 = rb4f by rw [bv64_sub_add_du]; rfl]
  have s4f := step_pop_reg64 (cfg := runCfg) (pc := base + 0x4f#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rb4f) (q := .full) (v := savedRbp)
    (hNoExt _) (by decide) (by decide) rfl
  rw [show rb4f.readReg64 .rsp = rsp0 - 8#64 by simp [rb4f, r64_write_eq_du]] at s4f
  refine step_bind_c_du (hSub 0x4f 1 [0x5d#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s4f (by sep_perm) ?_
  rw [BitVec.add_assoc, show (0x4f#64 : BitVec 64) + BitVec.ofNat 64 [0x5d#8].length = 0x50#64 from rfl]
  let rb50 := (rb4f.writeReg64 .rsp rsp0).writeReg64 .rbp savedRbp
  rw [show (rb4f.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp savedRbp = rb50 by
        rw [bv64_sub_add_du, show (8#64 : BitVec 64) - 8#64 = 0#64 from rfl, BitVec.sub_zero]]
  have s50 := step_ret (cfg := runCfg) (pc := base + 0x50#64) (rb := rb50)
    (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [show rb50.readReg64 .rsp = rsp0 by simp [rb50, r64_write_eq_du]] at s50
  refine step_bind_c_du (hSub 0x50 1 [0xc3#8] (by decide +kernel) (by decide +kernel) (by decide +kernel)) s50
    (by unfold X86.retSlot; sep_perm) ?_
  let rbOut := rb50.writeReg64 .rsp (rsp0 + 8#64)
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full savedRbp ∗ _))
      (bupd_ptsToU64_head_du _ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp0 - 16#64) .full savedR14 ∗ _))
      (bupd_ptsToU64_head_du _ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗ _))
      (bupd_ptsToU64_head_du _ _)) ?_
  refine reaches_done_du ?_
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left
    ⟨by simp [rbOut, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, rb4c, readReg64_setRFlags, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, r64_write_eq_du],
     by simp [rbOut, rb50, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, rb4c, readReg64_setRFlags, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, rb4c, readReg64_setRFlags, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, rb4c, readReg64_setRFlags, r64_write_eq_du],
     by simp [rbOut, rb50, rb4f, rb4d, rb4c, rflags_df_writeReg64_du, rflags_df_setRFlags_du, computeAdd_df_du]⟩
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.regsOwn rbOut ∗ X86.ptsToU64 rsp0 .full retAddr ∗
              X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
              X86.ptsToUninit (rsp0 - 24#64) 8) ∗ X86.codeAt base slice)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      unfold X86.retSlot; sep_perm)

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. Main Theorem: `displayU64_tight_fnSpecAt`
-- ═════════════════════════════════════════════════════════════════════════════

private theorem stack_split_56_du (rsp0 : BitVec 64) (cap : Nat)
    (hCapGe56 : 56 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp0 cap =
      (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 12 ∗
       X86.ptsToUninit (rsp0 - 44#64) 20 ∗ X86.stackBytes (rsp0 - 56#64) (cap - 56)) := by
  rw [X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 56) hCapGe56 hCapLe64]
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 32) (m := 24) (by decide)
  have h2 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 12) (m := 20) (by decide)
  have h3 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
  have h4 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
  rw [bv64_sub_add_const rsp0 56#64 32#64 24#64] at h1
  rw [bv64_sub_add_const rsp0 56#64 12#64 44#64] at h2
  rw [bv64_sub_add_const rsp0 24#64 8#64 16#64] at h3
  rw [bv64_sub_add_const rsp0 16#64 8#64 8#64] at h4
  rw [h1, h2, h3, h4]
  exact X86.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem stack_merge_56_du (rsp0 : BitVec 64) (cap : Nat)
    (hCapGe56 : 56 ≤ cap) (hCapLe64 : cap ≤ 2 ^ 64) :
    (X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
     X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 32 ∗
     X86.stackBytes (rsp0 - 56#64) (cap - 56)) = X86.stackBytes rsp0 cap := by
  rw [X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 56) hCapGe56 hCapLe64]
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 56#64) (n := 32) (m := 24) (by decide)
  have h3 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
  have h4 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
  rw [bv64_sub_add_const rsp0 56#64 32#64 24#64] at h1
  rw [bv64_sub_add_const rsp0 24#64 8#64 16#64] at h3
  rw [bv64_sub_add_const rsp0 16#64 8#64 8#64] at h4
  rw [h1, h3, h4]
  exact X86.Entails.antisymm (by sep_perm) (by sep_perm)

public section

/-- Tight-stack proof of `<u64 as core::fmt::Display>::fmt` (24 instructions, 81 bytes),
    composing `u64::_fmt_inner` and `Formatter::pad_integral` directly into `FmtWrite.fmtArgOkFnSpec`.
    Stack budget: `Nat.max 320 (writeStrStackNeed + 64)`. -/
theorem displayU64_tight_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (valPtr fmtPtr outputData outputVtable writeStrFn : BitVec 64)
    (qVal qVt qLut : Dfrac) (v : BitVec 64)
    (P Q : X86.SepProp) (writeStrStackNeed : Nat)
    (hCodeDisp : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hCodeInner : ctx ⊢ CodeAtomLoaded
      rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hCodePad : ctx ⊢ CodeAtomLoaded
      rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hCodePref : ctx ⊢ CodeAtomLoaded
      rNvNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hLut : ctx ⊢ X86.ptsTo (pl.atomAddr decDigitsLutAtom.id) qLut decDigitsLutAtom.bytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking18panic_bounds_check" false))
    (hPadAddr : pl.symAddr "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hPadDef : pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" false) = false)
    (hPadGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral" false))
    (hWriteStr : ∀ strPtr : BitVec 64,
      FnSpecAt runCfg writeStrFn ctx
        (dynWriteStrOkFnSpec outputData strPtr (BitVec.ofNat 64 (u64DecBytes v).length)
          (X86.ptsTo strPtr .full (u64DecBytes v) ∗ P)
          (X86.ptsTo strPtr .full (u64DecBytes v) ∗ Q)
          writeStrStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId) ctx
      (fmtArgOkFnSpec valPtr fmtPtr outputData outputVtable
        (X86.ptsToU64 valPtr qVal v ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P)
        (X86.ptsToU64 valPtr qVal v ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q)
        (Nat.max 320 (writeStrStackNeed + 64)) tls) := by
  let base := pl.atomAddr dispU64Atom.id
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [fmtArgOkFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ⌜rb0.readReg64 .rdi = valPtr ∧ rb0.readReg64 .rsi = fmtPtr⌝ ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCodeDisp)) ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine reaches_of_codeAtomLoaded fun slice hReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = valPtr ∧ rb0.readReg64 .rsi = fmtPtr⌝ ∗
         X86.stackBytes (rb0.readReg64 .rsp) cap ∗
         X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
         defaultFormatterAt fmtPtr outputData outputVtable ∗
         X86.ptsToU64 valPtr qVal v ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0⟩ => ?_
  refine reaches_stackBytes_bounds fun hRspCap hCapLe64 => ?_
  let rsp0 := rb0.readReg64 .rsp
  have hCapGe56 : 56 ≤ cap := by
    have : 320 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap; omega
  have hRspGe64 : 64 ≤ rsp0.toNat := by
    dsimp only [rsp0]; have : 320 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap; omega
  have hAlign16_56 : X86.rspAligned16 (rsp0 - 56#64) := by
    rw [← bv64_sub_sub_const_eq rsp0 8#64 48#64 56#64]
    have h8 : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    exact rspAligned16_sub_aligned16 h8 (by decide) (by rw [bv64_toNat_sub_of_le (by omega)]; omega)
  have hRspGe8_56 : 8 ≤ (rsp0 - 56#64).toNat := by
    rw [bv64_toNat_sub_of_le (by omega)]; omega
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.of_eq (stack_split_56_du rsp0 cap hCapGe56 hCapLe64))) ?_
  -- Part 1 (0x00..0x20)
  have hp1 := dispU64_part1_00_20 (qVal := qVal) (v := v) hReal hNoExt hRdi0 hRsi0 hDf0
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.retSlot rsp0 retAddr ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗
      X86.ptsToUninit (rsp0 - 56#64) 12 ∗ X86.ptsToUninit (rsp0 - 44#64) 20 ∗
      X86.stackBytes (rsp0 - 56#64) (cap - 56))
    (by sep_perm) hp1 fun rb20 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp20, hRbp20, hRbx20, hRdi20, hRsi20, hR14_20, hRdx20, hR12_20, hR13_20, hR15_20, hDf20⟩ => ?_
  -- Call 1 (0x20..0x25): direct plt32 call to u64::_fmt_inner
  let rCall1 : RelocSite :=
    { offset := 0x21, kind := .plt32,
      target := .atom rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId 0, addend := -4 }
  have hPc32_1 := codeAt_pc32_bytes hReal (r := rCall1) (by decide) (Or.inr rfl) dispAtom_reloc_21_notTls
    (off := 0x20) (len := 5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (Or.inl rfl)
  obtain ⟨hwLen1, hTgt20, hCode20⟩ := hPc32_1
  have hw4_1 : ∃ b0 b1 b2 b3, (slice.drop 0x21).take 4 = [b0, b1, b2, b3] := by
    match h : (slice.drop 0x21).take 4, hwLen1 with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨b0, b1, b2, b3, hwEq1⟩ := hw4_1
  rw [hwEq1] at hTgt20 hCode20
  have hPre20 : (dispU64Atom.bytes.drop 0x20).take (0x21 - 0x20) = [0xe8#8] := by decide +kernel
  have hSuf20 : (dispU64Atom.bytes.drop (0x21 + 4)).take (0x20 + 5 - (0x21 + 4)) = [] := by decide +kernel
  rw [hPre20, hSuf20, List.append_nil, List.cons_append, List.nil_append] at hCode20
  have hLen5_1 : ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5 := rfl
  have hCall1Tgt : base + 0x20#64 + BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId := by
    rw [hLen5_1, BitVec.add_assoc base 0x20#64 5#64, show (0x20#64 : BitVec 64) + 5#64 = 0x25#64 from rfl]
    simpa [base, rCall1, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      X86.ObjLink.LinkPlacement.isUndefWeakTarget] using hTgt20
  have hInnerSpec := u64FmtInner_uninit_fnSpecAt (runCfg := runCfg) (tls := tls)
    v (rsp0 - 44#64) qLut hCodeInner hLut hNoExt hPanicGot
  have hCall20 := FnSpecAt.call_rel
    (pc := base + 0x20#64) (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3])
    (fnSpec := u64FmtInnerUninitFnSpec v (rsp0 - 44#64) 256 tls)
    (rb := rb20) (cap := cap - 56) (hNoExt _) (by simp) (by simp) (decode_call_rel32 b0 b1 b2 b3)
    (by dsimp only [u64FmtInnerUninitFnSpec, sysv6Cc, mkX86Cc]; simp)
    (by rw [hRsp20]; exact hAlign16_56) (by rw [hRsp20]; exact hRspGe8_56) hDf20
    (by change 256 + 8 ≤ cap - 56; have : 320 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap; omega)
    (by rw [hCall1Tgt]; exact hInnerSpec)
  rw [hLen5_1, hRsp20, BitVec.add_assoc, show (0x20#64 : BitVec 64) + BitVec.ofNat 64 5 = 0x25#64 from rfl] at hCall20
  have hDitDup : x86V4Arch.ditInv .erased = (x86V4Arch.ditInv .erased ∗ x86V4Arch.ditInv .erased) := by
    change X86.emp = (X86.emp ∗ X86.emp); simp
  refine step_call_bind_frame_w5 (PFrame := X86.codeAt base slice ∗ ctx ∗
      tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 valPtr qVal v ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToUninit (rsp0 - 56#64) 12 ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx))
    (by
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode20)) ?_
      dsimp only [u64FmtInnerUninitFnSpec]
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ :=
          rb20.readReg64 .rdi = v ∧ rb20.readReg64 .rsi = rsp0 - 44#64 ∧ rb20.readReg64 .rdx = 20#64)
        ⟨hRdi20, hRsi20, hRdx20⟩ X86.Entails.rfl) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (tlsRes tls ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (x86V4Arch.ditInv .erased ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hDitDup)) ?_
      sep_perm)
    hCall20 fun rb1 => ?_
  dsimp only [u64FmtInnerUninitFnSpec]
  let startIdx := 20 - (u64DecBytes v).length
  have hLenLe : (u64DecBytes v).length ≤ 20 := u64DecBytes_len_le v
  have hStartLe : startIdx ≤ 20 := Nat.sub_le _ _
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb1.readReg64 .rsp = rsp0 - 56#64 ∧
          SysvPreserved sysv6Cc (rb20.writeReg64 .rsp (rsp0 - 56#64 - 8#64)) rb1⌝ ∗
         ⌜readCallConvRets sysv6Cc rb1 = [Val.int .w64 (BitVec.ofNat 64 startIdx)]⌝ ∗
         (∃ₛ bufBs : List (BitVec 8),
           ⌜bufBs.length = 20 ∧ bufBs.drop startIdx = u64DecBytes v⌝ ∗
           X86.ptsTo (rsp0 - 44#64) .full bufBs) ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp1, hPres1⟩ => ?_
  refine X86.reaches_pure_elim fun hRet1 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun bufBs => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hBufLen, hBufDrop⟩ => ?_
  rw [Helpers.readCallConvRets_sysv6] at hRet1
  have hRax1 : rb1.readReg64 .rax = BitVec.ofNat 64 startIdx := by
    have := List.cons.inj hRet1; injection this.1
  have hPres1Reg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
      rb1.readReg64 r = rb20.readReg64 r := by
    intro r hr
    have hMem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hLoc := hPres1.2.2 (.gpr r) hMem
    dsimp only [x86LocEnv] at hLoc
    have h := (Val.int.inj hLoc).2; rw [eq_of_heq h]
    have hNe : Reg64.rsp ≠ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact readReg64_writeReg64_of_ne _ hNe _
  have hDf1 : rb1.rflags.df = false := by
    rw [hPres1.2.1]; simpa [rflags_df_writeReg64_du] using hDf20
  let digitsPtr := rsp0 - 44#64 + BitVec.ofNat 64 startIdx
  let digitsLen := BitVec.ofNat 64 (u64DecBytes v).length
  have hDigitsLenSub : (20#64 : BitVec 64) - BitVec.ofNat 64 startIdx = digitsLen :=
    bv64_20_sub_20_sub_du (u64DecBytes v).length hLenLe
  have hBufSplit : X86.ptsTo (rsp0 - 44#64) .full bufBs =
      (X86.ptsTo (rsp0 - 44#64) .full (bufBs.take startIdx) ∗
       X86.ptsTo digitsPtr .full (u64DecBytes v)) := by
    have hApp := X86.ptsTo_append (addr := rsp0 - 44#64) (q := .full)
      (bs1 := bufBs.take startIdx) (bs2 := bufBs.drop startIdx)
      (by simp [List.length_take, List.length_drop, hBufLen]; omega)
    rw [List.take_append_drop, List.length_take, hBufLen, Nat.min_eq_left hStartLe, hBufDrop] at hApp
    exact hApp
  rw [hBufSplit]
  -- Part 2 (0x25..0x42)
  have hp2 := dispU64_part2_25_42 hReal hNoExt hRsp1
    (by rw [hPres1Reg .rbp (by simp), hRbp20])
    (by rw [hPres1Reg .rbx (by simp), hRbx20])
    hRax1 (by rw [hPres1Reg .r14 (by simp), hR14_20]) hDf1 rfl hDigitsLenSub
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.ptsToU64 valPtr qVal v ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗ X86.ptsToUninit (rsp0 - 56#64) 12 ∗
      X86.ptsTo (rsp0 - 44#64) .full (bufBs.take startIdx) ∗ X86.ptsTo digitsPtr .full (u64DecBytes v) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx))
    (by sep_perm) hp2 fun rb42 => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp42, hRdi42, hRsi42, hRcx42, hR8_42, hR9_42, hR12_42, hR13_42, hR15_42, hDf42⟩ => ?_
  -- Call 2 (0x42..0x48): GOT call to core::fmt::Formatter::pad_integral
  have hPadSpec := padIntegral_default_fnSpecAt (runCfg := runCfg) (tls := tls)
    fmtPtr outputData outputVtable writeStrFn digitsPtr digitsLen qVt
    (X86.ptsTo digitsPtr .full (u64DecBytes v) ∗ P)
    (X86.ptsTo digitsPtr .full (u64DecBytes v) ∗ Q)
    writeStrStackNeed hCodePad hCodePref hNoExt (hWriteStr digitsPtr)
  have hCall42 := step_got_call_atom_w5 (runCfg := runCfg) (atom := dispU64Atom) (pl := pl)
    (slice := slice) (ctx := ctx) (r := dispU64Reloc44) (off := 0x42)
    (fnSpec := padIntegralDefaultFnSpec fmtPtr outputData outputVtable writeStrFn digitsPtr digitsLen qVt
      (X86.ptsTo digitsPtr .full (u64DecBytes v) ∗ P)
      (X86.ptsTo digitsPtr .full (u64DecBytes v) ∗ Q)
      writeStrStackNeed tls)
    (rb := rb42) (cap := cap - 56)
    hNoExt hReal dispU64_relocs_sorted_eq dispU64_relocs_pairwise
    dispU64_relocs_noTls dispU64_relocs_gap2 dispU64_relocs_clear2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hPadDef (by decide +kernel) (by decide +kernel)
    hPadGot (by dsimp only [padIntegralDefaultFnSpec, sysv6Cc, mkX86Cc]; simp)
    (by rw [hRsp42]; exact hAlign16_56) (by rw [hRsp42]; exact hRspGe8_56) hDf42
    (by
      change Nat.max 176 writeStrStackNeed + 8 ≤ cap - 56
      have h1 : 320 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap
      have h2 : writeStrStackNeed + 64 ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hCap
      simp only [Nat.max_def]; split <;> omega)
    (by change FnSpecAt runCfg (pl.symAddr formatterPadIntegralSym) ctx _; rw [hPadAddr]; exact hPadSpec)
  dsimp only [padIntegralDefaultFnSpec] at hCall42
  rw [hRsp42, show (BitVec.ofNat 64 (0x42 + 6) : BitVec 64) = 0x48#64 from rfl] at hCall42
  refine step_call_bind_frame_w5 (PFrame := X86.ptsToU64 valPtr qVal v ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToUninit (rsp0 - 56#64) 12 ∗
      X86.ptsTo (rsp0 - 44#64) .full (bufBs.take startIdx) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx))
    (by
      rw [Helpers.readCallConvArgs_sysv6]; dsimp only
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (φ :=
          rb42.readReg64 .rdi = fmtPtr ∧ (rb42.readReg64 .rsi).truncate 32 = 1#32 ∧
          rb42.readReg64 .rcx = 0#64 ∧ rb42.readReg64 .r8 = digitsPtr ∧ rb42.readReg64 .r9 = digitsLen)
        ⟨hRdi42, hRsi42, hRcx42, hR8_42, hR9_42⟩ X86.Entails.rfl) ?_
      sep_perm)
    hCall42 fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2.readReg64 .rsp = rsp0 - 56#64 ∧
          SysvPreserved sysv6Cc (rb42.writeReg64 .rsp (rsp0 - 56#64 - 8#64)) rb2⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2, hPres2⟩ => ?_
  rw [Helpers.readCallConvRets_sysv6]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜(rb2.readReg64 .rax).truncate 8 = 0#8⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRax2 => ?_
  have hDf2 : rb2.rflags.df = false := by
    rw [hPres2.2.1]; simpa [rflags_df_writeReg64_du] using hDf42
  have hPres2Reg : ∀ r ∈ [Reg64.r12, .r13, .r15], rb2.readReg64 r = rb42.readReg64 r := by
    intro r hr
    have hM : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hL := hPres2.2.2 (.gpr r) hM; dsimp only [x86LocEnv] at hL
    have hEq2 := eq_of_heq (Val.int.inj hL).2
    have hNe : Reg64.rsp ≠ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    rw [hEq2, readReg64_writeReg64_of_ne _ hNe]
  -- Part 3 (0x48..0x51): epilogue + ret
  have hp3 := dispU64_part3_48_51 (retAddr := retAddr) (savedRbp := rb0.readReg64 .rbp)
    (savedR14 := rb0.readReg64 .r14) (savedRbx := rb0.readReg64 .rbx)
    hReal hNoExt hRsp2 hDf2
  refine step_call_bind_frame_w5 (PFrame := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.stackBytes (rsp0 - 56#64) (cap - 56) ∗ X86.ptsToUninit (rsp0 - 56#64) 12 ∗
      X86.ptsTo (rsp0 - 44#64) .full (bufBs.take startIdx) ∗ X86.ptsTo digitsPtr .full (u64DecBytes v) ∗
      defaultFormatterAt fmtPtr outputData outputVtable ∗
      X86.ptsToU64 valPtr qVal v ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q)
    (by sep_perm) hp3 fun rbOut => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.reaches_pure_elim fun ⟨hRspOut, hRaxOutEq, hRbxOut, hRbpOut, hR14Out, hR12Out, hR13Out, hR15Out, hDfOut⟩ => ?_
  have hReclaimBuf := bupd_reclaim_buf32_du (bufPtr := rsp0 - 56#64)
    (prefixBs := bufBs.take startIdx) (digitsBs := u64DecBytes v) (startIdx := startIdx)
    (by rw [List.length_take, hBufLen, Nat.min_eq_left hStartLe])
    (by dsimp only [startIdx]; omega) hStartLe
  rw [bv64_sub_add_const rsp0 56#64 12#64 44#64] at hReclaimBuf
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rsp0 - 56#64) 12 ∗
            X86.ptsTo (rsp0 - 44#64) .full (bufBs.take startIdx) ∗
            X86.ptsTo digitsPtr .full (u64DecBytes v)) ∗ _))
      (X86.Entails.trans (X86.sepConj_mono_left _ hReclaimBuf) (X86.bupd_frame_r _ _))) ?_
  have hStackMerge := stack_merge_56_du rsp0 cap hCapGe56 hCapLe64
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    refine ⟨hRspOut, by rw [hDfOut, hDf0], ?_⟩
    intro loc hLoc
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hLoc
    rcases hLoc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [x86LocEnv, hRbxOut]
    · simp [x86LocEnv, hRbpOut]
    · simp [x86LocEnv, hR12Out, hPres2Reg .r12 (by simp), hR12_42, hPres1Reg .r12 (by simp), hR12_20]
    · simp [x86LocEnv, hR13Out, hPres2Reg .r13 (by simp), hR13_42, hPres1Reg .r13 (by simp), hR13_20]
    · simp [x86LocEnv, hR14Out]
    · simp [x86LocEnv, hR15Out, hPres2Reg .r15 (by simp), hR15_42, hPres1Reg .r15 (by simp), hR15_20]
  have hRaxOut : (rbOut.readReg64 .rax).truncate 8 = 0#8 := by rw [hRaxOutEq]; exact hRax2
  refine reaches_done_du (by
    refine X86.pure_sepConj_intro_left rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.pure_sepConj_intro_left hPresOut ?_
    rw [Helpers.readCallConvRets_sysv6]; dsimp only
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rsp0 - 8#64) 8 ∗ X86.ptsToUninit (rsp0 - 16#64) 8 ∗
            X86.ptsToUninit (rsp0 - 24#64) 8 ∗ X86.ptsToUninit (rsp0 - 56#64) 32 ∗
            X86.stackBytes (rsp0 - 56#64) (cap - 56)) ∗
           (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗
            defaultFormatterAt fmtPtr outputData outputVtable ∗
            X86.ptsToU64 valPtr qVal v ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q) ∗
           (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased))) ?_
    rw [hStackMerge]
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hRaxOut X86.Entails.rfl) ?_
    sep_perm)

end

end VerifiedLibraries.RustStdX86
