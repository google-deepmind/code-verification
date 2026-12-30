/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Shared Lightweight Step, Relocation, & BitVec Helpers (`VerifiedLibraries.RustStdX86.Proofs.StepCommon`)

Common placement-generic stepping, register-agreement, separation-logic, and constant-offset
`BitVec 64` lemmas shared across `ArgsOs`, `BuiltinsDiv`, `DisplayU64`, `DropHandler`,
`LangStartCleanupBase`, `OnceCallTail`, `OnceLockInit`, `StdinReadToEnd`, `StdioRefWrappers`,
`StdoutFmtChain`, and `StdoutPrintChain` without pulling heavy proof modules onto their import
critical paths.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

public section

/-! ## Fast Constant-Offset `BitVec 64` Lemmas -/

theorem bv64_add_add_const (x a b c : BitVec 64) (h : a + b = c := by rfl) :
    x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

theorem bv64_add_ofNat_const (x a : BitVec 64) (n : Nat) (c : BitVec 64)
    (h : a + BitVec.ofNat 64 n = c := by rfl) :
    x + a + BitVec.ofNat 64 n = x + c := by
  rw [BitVec.add_assoc, h]

theorem bv64_sub_add_const (x a b c : BitVec 64) (h : a - b = c := by rfl) :
    x - a + b = x - c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.neg_sub, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg]

theorem bv64_sub_add_ofNat_const (x a : BitVec 64) (n : Nat) (c : BitVec 64)
    (h : a - BitVec.ofNat 64 n = c := by rfl) :
    x - a + BitVec.ofNat 64 n = x - c :=
  bv64_sub_add_const x a (BitVec.ofNat 64 n) c h

theorem bv64_sub_add_pos_const (x a b c : BitVec 64) (h : b - a = c := by rfl) :
    x - a + b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b]

theorem bv64_sub_add_cancel (x a : BitVec 64) :
    x - a + a = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) a,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

theorem bv64_sub_sub_const_eq (x a b c : BitVec 64) (h : a + b = c := by rfl) :
    x - a - b = x - c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem bv64_add_neg_eq_sub (x a : BitVec 64) :
    x + (-a) = x - a :=
  (BitVec.sub_eq_add_neg x a).symm

theorem bv64_sub_add_neg_const (x a b c : BitVec 64) (h : a + b = c := by rfl) :
    x - a + (-b) = x - c := by
  rw [← BitVec.sub_eq_add_neg]
  exact bv64_sub_sub_const_eq x a b c h

theorem bv64_add_sub_const (x a b c : BitVec 64) (h : a - b = c := by rfl) :
    x + a - b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem bv64_add_sub_neg_const (x a b c : BitVec 64) (h : b - a = c := by rfl) :
    x + a - b = x - c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.neg_sub, BitVec.add_comm a (-b)]

theorem bv64_add_neg_add_const (x a b c : BitVec 64) (h : a - b = c := by rfl) :
    x + (-a) + b = x - c := by
  rw [bv64_add_neg_eq_sub]
  exact bv64_sub_add_const x a b c h

theorem bv64_zext32_trunc32 (v : BitVec 32) :
    ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v))).getLsbD i =
    (BitVec.setWidth 64 v).getLsbD i
  by_cases h32 : i < 32
  · simp [h32, hi]
  · simp [hi]

theorem bv64_trunc32_zext64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

/-! ## Register Agreement, Separation Logic, & PC32 Relocation Helpers -/

theorem agreeExcept_preserves_reg {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs} {r : Reg64}
    (hp : ug.getLsbD r.toNat = false) (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.readReg64 r = rb2.readReg64 r :=
  h.1 r hp

theorem agreeExcept_preserves_zf {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs}
    (hp : uf.zf = false) (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.rflags.zf = rb2.rflags.zf :=
  h.2.2.1.2.2.2.1 hp

theorem agreeExcept_preserves_df {ug : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs} (h : X86Regs.agreeExcept ug uf rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

theorem fnSpecAt_conseq {cfg : X86.RunCfg} {entry : BitVec 64} {ctx : X86.SepProp}
    {fs1 fs2 : FnSpec}
    (h : FnSpecAt cfg entry ctx fs1)
    (hCc : fs1.cc = fs2.cc) (hStack : fs1.stackNeed ≤ fs2.stackNeed)
    (hLm : fs1.lm = fs2.lm) (hTls : fs1.tls = fs2.tls)
    (hPre : ∀ args, fs2.spec.pre args ⊢ fs1.spec.pre args)
    (hPost : ∀ args rets, fs1.spec.post args rets ⊢ fs2.spec.post args rets) :
    FnSpecAt cfg entry ctx fs2 := by
  intro rb retAddr cap hAlign hDf hCap
  have hRun := h rb retAddr cap hAlign hDf (Nat.le_trans hStack hCap)
  rw [hCc, hLm, hTls] at hRun
  have hPre' :
      (ctx ∗ tlsRes fs2.tls ∗ x86V4Arch.ditInv fs2.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs2.spec.pre (readCallConvArgs fs2.cc rb)) ⊢
      (ctx ∗ tlsRes fs2.tls ∗ x86V4Arch.ditInv fs2.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs1.spec.pre (readCallConvArgs fs2.cc rb)) := by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (fs2.spec.pre (readCallConvArgs fs2.cc rb) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hPre _)) ?_
    sep_perm
  refine X86.Reaches.mono_pre hPre' ?_
  refine X86.Reaches.mono_post (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (hPost _ _))))

theorem fnSpecAt_frame_r_w5 {cfg : X86.RunCfg} {entry : BitVec 64} {ctx : X86.SepProp}
    {fs : FnSpec} (F : X86.SepProp) (h : FnSpecAt cfg entry ctx fs) :
    FnSpecAt cfg entry ctx
      { fs with spec :=
        { fs.spec with
          pre := fun args => fs.spec.pre args ∗ F
          post := fun args rets => fs.spec.post args rets ∗ F } } := by
  intro rb retAddr cap hAlign hDf hCap
  have hRun := X86.Reaches.frame F (h rb retAddr cap hAlign hDf hCap)
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = retAddr⌝ ∗
    ((∃ₛ rbOut : X86Regs, ⌜SysvPreserved fs.cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fs.spec.post (readCallConvArgs fs.cc rb) (readCallConvRets fs.cc rbOut)) ∗ F))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  exact X86.sepExists_mono fun rbOut => by sep_perm

theorem bupd_step {cfg : RunCfg} {pc : BitVec 64} {P P' R : X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (hb : P ⊢ |==> P') (h : X86.Reaches cfg pc (P' ∗ R) Q) :
    X86.Reaches cfg pc (P ∗ R) Q :=
  X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left R hb) (X86.bupd_frame_r _ _)) h

theorem ptsToU64_to_uninit (a v : BitVec 64) :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)

theorem ptsToU32_to_uninit (a : BitVec 64) (v : BitVec 32) :
    X86.ptsToU32 a .full v ⊢ |==> X86.ptsToUninit a 4 :=
  X86.ptsTo_to_uninit a (AsmCore.leBytes32 v)

theorem uninit_join {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢
      X86.ptsToUninit a (n + m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle).symm

theorem uninit_split {a : BitVec 64} {n m : Nat} (hle : n + m ≤ 2 ^ 64) :
    X86.ptsToUninit a (n + m) ⊢
      (X86.ptsToUninit a n ∗ X86.ptsToUninit (a + BitVec.ofNat 64 n) m) :=
  X86.Entails.of_eq (X86.ptsToUninit_add hle)

theorem codeAt_pc32_bytes {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    {r : RelocSite} (hr : r ∈ atom.relocs)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired atom.relocs r)
    {off len : Nat} (hpre : off ≤ r.offset) (hsuf : r.offset + 4 ≤ off + len)
    (hoff : off + len ≤ atom.bytes.length)
    (hnoPre : sliceHasNoReloc atom.relocs off (r.offset - off) = true)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc atom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true) :
    let pre := (atom.bytes.drop off).take (r.offset - off)
    let suf := (atom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4))
    let w := (slice.drop r.offset).take 4
    w.length = 4 ∧
    (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len)) +
        (X86.Obj.word32OfBytesLE w 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) ∧
    (X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ w ++ suf)) := by
  intro pre suf w
  have hlenS : slice.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hreal).1
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hr hkind hnotTls
  have hwLen : w.length = 4 := by
    have := hrel.1; simp [w, List.length_take, List.length_drop, hlenS]; omega
  have hpreEq : (slice.drop off).take (r.offset - off) = pre :=
    codeAtomRealizesSlice_slice_eq_of_bool hreal hnoPre
  have hsufEq : (slice.drop (r.offset + 4)).take (off + len - (r.offset + 4)) = suf := by
    rcases hnoSuf with h0 | hno
    · simp [suf, show off + len - (r.offset + 4) = 0 by omega]
    · exact codeAtomRealizesSlice_slice_eq_of_bool hreal hno
  have hcat : (slice.drop off).take len = pre ++ w ++ suf := by
    have h1 : len = (r.offset - off) + (4 + (off + len - (r.offset + 4))) := by omega
    calc (slice.drop off).take len
        = (slice.drop off).take ((r.offset - off) + (4 + (off + len - (r.offset + 4)))) :=
          congrArg (fun n => (slice.drop off).take n) h1
      _ = pre ++ (w ++ suf) := by
          rw [List.take_add, List.drop_drop, List.take_add, List.drop_drop,
            show off + (r.offset - off) = r.offset by omega, hpreEq, hsufEq]
      _ = pre ++ w ++ suf := (List.append_assoc _ _ _).symm
  have hW0 : X86.Obj.word32OfBytesLE w 0 = X86.Obj.word32OfBytesLE slice r.offset := by
    have hget : ∀ k : Nat, k < 4 → ((slice.drop r.offset).take 4)[k]? = slice[r.offset + k]? := by
      intro k hk; simp [hk, List.getElem?_drop]
    simp only [w, X86.Obj.word32OfBytesLE, List.getD, Nat.zero_add,
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
    rfl
  refine ⟨hwLen, ?_, ?_⟩
  · rw [hW0, hrel.2.2.1]
    exact pcRel_target_eq (k := r.kind) (by rcases hkind with hk | hk <;> simp [hk])
      (base := pl.atomAddr atom.id) (relocOff := r.offset) (nextOff := off + len) hrel.2.1
  · have hsub := codeAt_atom_subslice hreal (off := off) (len := len) hoff
    rwa [hcat] at hsub

theorem list_eq_four {xs : List (BitVec 8)} (h : xs.length = 4) :
    ∃ b0 b1 b2 b3, xs = [b0, b1, b2, b3] := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, rfl⟩

theorem bv32_zext64_and_mask (v : BitVec 32) :
    (v.zeroExtend 64 &&& 0xffffffff#64) = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.zeroExtend]
  by_cases h32 : i < 32
  · have hAll : ∀ j : Fin 32, (0xffffffff#64 : BitVec 64).getLsbD j.val = true := by decide
    simp [h32, hAll ⟨i, h32⟩]
  · have hLt : v.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 32 ≤ i))
    have hFalse : v.getLsbD i = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hLt]
    simp [hFalse]

/-! ## Shared `*_lsd` Memory, Agreement, & Decode Helpers -/

theorem elim_agree0_lsd {rb : X86Regs} {P : X86.SepProp} :
    ((∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ P) ⊢
      (X86.regsOwn rb ∗ P) := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [← X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

theorem rflags_df_of_agree_af_lsd {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) : rb1.rflags.df = rb2.rflags.df :=
  h.2.2.1.2.2.2.2.2.2

theorem rflags_zf_of_agree_af_lsd {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) : rb1.rflags.zf = rb2.rflags.zf :=
  h.2.2.1.2.2.2.1 (by decide)

theorem readReg64_of_agree0_lsd {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg64) :
    rb1.readReg64 r = rb2.readReg64 r :=
  h.1 r (by simp [BitVec.getLsbD_zero])

theorem bv64_and_mask64_lsd (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

theorem mem_write8_eq_writeBytes_lsd (m : AsmCore.Memory) (a : BitVec 64) (b : BitVec 8) :
    m.write8 a b = m.writeBytes a [b] := by
  simp [AsmCore.Mem.writeBytes]

theorem mem_read64_of_leBytes64_lsd {m : AsmCore.Memory} {a v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (a + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 a = v := by
  have hb : ∀ i : Nat, i < 8 → m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes64]; omega)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes64] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read64, BitVec.add_zero,
    show m.read8 a = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem mem_read32_of_leBytes32_lsd {m : AsmCore.Memory} {a : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (a + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 a = v := by
  have hb : ∀ i : Nat, i < 4 → m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes32]; omega)
    rcases i with _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes32] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read32, BitVec.add_zero,
    show m.read8 a = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem mem_write_pure_obligations_lsd {s : X86.State} {nextPc addr : BitVec 64}
    {rb' : X86Regs} {bs : List (BitVec 8)}
    (hrun : s.status = .Running)
    (hreg : X86Regs.ofState s = rb')
    (hlen : bs.length ≤ 2 ^ 64) :
    let res := EvalResult.pure ((s.setMem (s.mem.writeBytes addr bs)).setRip nextPc)
    res.state.status = .Running ∧ res.state.rip = nextPc ∧
    X86Regs.ofState res.state = rb' ∧
    (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
    (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
    (∀ (i : Nat) (hi : i < bs.length),
      res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < bs.length → res.state.mem.cells a = s.mem.cells a) ∧
    res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
    res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none :=
  ⟨hrun, rfl, hreg, fun a => X86.mem_writeBytes_perm s.mem addr bs a,
   fun a => X86.mem_writeBytes_anon s.mem addr bs a,
   X86.mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => X86.mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

theorem bv32_append_eq_word32OfBytesLE_lsd (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [X86.Obj.word32OfBytesLE]

theorem decode_call_rel32_lsd (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xe8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE_lsd]; rfl

theorem bupd_sepConj_lsd {P1 Q1 P2 Q2 : X86.SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj Q1 Q2)

/-! ## Shared RIP-Relative, Memory-Immediate, `test`, & GOT-Call Step Helpers -/

abbrev ripAddrDh (disp : BitVec 64) : MemAddr := { ripRel := true, disp := disp }

abbrev baseDispAddrDh (base : Reg64) (disp : BitVec 64) : MemAddr :=
  { base := some base, disp := disp }

/-- `mov r64, [rip + disp]` reading 64-bit value `v` at `pc + bs.length + disp`. -/
theorem step_mov_reg64_rip_mem64_w5 {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := dq) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec
      fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := hVal
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movzbl r32, [rip + disp]` reading 1 byte `b` at `pc + bs.length + disp`. -/
theorem step_movzx_reg32_rip_mem8_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac} {b : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr dq [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ X86.ptsTo addr dq [b]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := dq) (memBs := [b])
      (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec
      fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd1 : s.mem.canRead addr 1 = true := hRd
  have hVal : s.mem.read8 addr = b := by
    simpa [BitVec.add_zero] using hRdBs 0 (by simp)
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hRd1
    have hVal' : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := hVal
    rw [hRd1', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hZ : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b))).getLsbD i =
        (BitVec.setWidth 64 b).getLsbD i
      by_cases h8 : i < 8
      · simp [h8, hi]
      · simp [hi]
    dsimp only [CpuState.writeReg32]
    rw [hZ]; rfl
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movq [base + disp], imm` into uninitialized 8 bytes. -/
theorem step_mov_mem64_imm_uninit_w5 {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddrDh base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddrDh base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddrDh, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_lsd]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `test r8, imm8` flag-setting step. -/
theorem step_test_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 r) (.imm imm), bs.length)) :
    let v := ((rb.readReg8 r).zeroExtend 64 &&& (imm &&& 0xff#64)) &&& 0xff#64
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    opSizeMask, computeLogicFlags, v, rf]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Execute a 6-byte `call [GOT]` instruction inside any non-TLS `CodeAtom`. -/
theorem step_got_call_atom_w5 {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {r : RelocSite} {off : Nat} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsortedEq : sortRelocsByOffset atom.relocs = atom.relocs)
    (hpairwise : atom.relocs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hoff : r.offset = off + 2) (hadd : r.addend = -4)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hOrig : (atom.bytes.drop off).take 2 = [0xFF#8, 0x15#8])
    (hBound : off + 6 ≤ atom.bytes.length)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec)
    (hLm : fnSpec.lm = .erased := by rfl) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base pc nextRip rbEntry
  have hbytes : codeAtomRealizesBytes pl base 0 atom.bytes slice atom.relocs = true := by
    have h1 := hreal
    unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true] at h1
    rw [hsortedEq] at h1
    exact h1.2
  have hlenEq : slice.length = atom.bytes.length := by
    have h1 := hreal
    unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1
  obtain ⟨s1, s2, s3, s4, s5, s6, hs6, hchk6⟩ :=
    codeAtomRealizesBytes_got6 hbytes hpairwise hnoTls hgap2 hclearAll
      (fun _ _ _ => Nat.zero_le _) hr hgot (Or.inl rfl)
      (by simpa [show r.offset - 2 - 0 = off by omega] using hOrig)
  rw [show r.offset - 2 - 0 = off by omega] at hs6
  have hSub : X86.codeAt base slice ⊢ X86.codeAt pc [s1, s2, s3, s4, s5, s6] := by
    rw [← hs6]
    exact codeAt_atom_subslice hreal (by omega)
  have hCallCore := step_got_call (hNoExt _) (hNoExt _) hgot hoff hadd hdef hGotSlot
    hNoRsp hAlign hRspGe hDf hCap hCallee hchk6
  have hDitPers : X86.SepPersistent (x86V4Arch.ditInv fnSpec.lm) := by
    rw [hLm]; exact X86.sepPersistent_emp
  have hDup : (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ⊢
      ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗
       (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm)) :=
    X86.Entails.of_eq (X86.pers_dup _)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗
           (X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))))
      (X86.Entails.trans (X86.sepConj_mono_left _ hDup)
        (X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
                X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ∗
               (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm)))
          (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSub))))) ?_
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) hCallCore)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  sep_perm

private theorem mem_read32_of_leBytes32_dh {m : AsmCore.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ i (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]) :
    m.read32 addr = v := by
  have hb : ∀ i : Nat, i < 4 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes32]; omega)
    rcases i with _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes32] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read32, BitVec.add_zero,
    show m.read8 addr = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

private theorem bv32_trunc_zext64_dh (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

/-- `lock cmpxchg [rip + disp], src32` (equal case: `eax = oldVal`). -/
theorem step_lock_cmpxchg_rip32_eq_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 (ripAddrDh disp) (.reg src), bs.length))
    (hEq : (rb.readReg64 .rax).truncate 32 = oldVal) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := (rb.readReg64 src).truncate 32
    let rf := (computeSub .D32 (oldVal.zeroExtend 64) (oldVal.zeroExtend 64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal rf
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_dh hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .D32 (ripAddrDh disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAcc : s.readReg32 .rax = oldVal := hEq
    have hRd4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd4', hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr4', bv32_trunc_zext64_dh, X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `lock cmpxchg [rip + disp], src64` (equal case: `rax = oldVal`). -/
theorem step_lock_cmpxchg_rip64_eq_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 (ripAddrDh disp) (.reg src), bs.length))
    (hEq : rb.readReg64 .rax = oldVal) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := rb.readReg64 src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rb.rflags.df⌝ ∗
          X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr .full newVal) := by
  intro addr newVal
  let rf := (computeSub .Q64 oldVal oldVal false rb.rflags.df).2
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  have hdf : rf.df = rb.rflags.df := by simp [rf, computeSub]
  refine X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans elim_agree0_lsd
      (X86.Entails.trans
        (X86.pure_sepConj_intro_left ⟨hzf, hdf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rf' : RFlags =>
          ⌜rf'.zf = true ∧ rf'.df = rb.rflags.df⌝ ∗
            X86.regsOwn (rb.setRFlags rf') ∗ X86.ptsToU64 addr .full newVal) rf))))
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = oldVal := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .Q64 (ripAddrDh disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAcc : s.readReg64 .rax = oldVal := hEq
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd8', hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr8', X86.mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `xchg [rip + disp], r32`. -/
theorem step_xchg_rip32_reg32_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchgMem .D32 (ripAddrDh disp) (.reg r), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := (rb.readReg64 r).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 r (oldVal.zeroExtend 64)) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 r (oldVal.zeroExtend 64))
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_dh hRdBs
  have hres : X86.execInstPure (.xchgMem .D32 (ripAddrDh disp) (.reg r)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).writeReg64 r
        (oldVal.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd4', hVal', hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_trunc_zext64_dh,
      X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `movq [rip + disp], imm` overwriting existing `ptsToU64`. -/
theorem step_mov_rip_mem64_imm_w5 {cfg : RunCfg} {pc disp imm oldVal : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (ripAddrDh disp)) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_lsd)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (ripAddrDh disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_lsd]
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

end

end VerifiedLibraries.RustStdX86
