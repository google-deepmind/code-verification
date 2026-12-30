/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Top
import CaseStudies.Base64SimdX86.Proofs.ElfCarve
import CaseStudies.Base64SimdX86.Proofs.TopApi
import CaseStudies.Base64SimdX86.Proofs.StreamContract
import CaseStudies.Base64SimdX86.Proofs.Base64Props
import CaseStudies.Base64SimdX86.Proofs.PlainEncode
import CaseStudies.Base64SimdX86.Proofs.PlainDecode
import CaseStudies.Base64SimdX86.Proofs.Ssse3Encode
import CaseStudies.Base64SimdX86.Proofs.Ssse3Decode
import CaseStudies.Base64SimdX86.Proofs.Avx2Encode
import CaseStudies.Base64SimdX86.Proofs.Avx2Decode
import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
import CaseStudies.Base64SimdX86.Generated.Base64BinX86Placement
import ProofLib.X86.Effects.SubroutineOk
import ProofLib.X86.Logic.SepProp
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.ABI.Contract

/-!
# End-to-End ELF Linking & Adequacy (`CaseStudies.Base64SimdX86.Proofs.Link`)

- **Role:** Untrusted linking & adequacy proof (`Role::Proof`, `0` TCB).
- **What it proves:** Combines the carved read-only code/data context (`Proofs/ElfCarve.lean`),
  top-level `base64_encode` / `base64_decode` wrappers + `CPUID`/`XGETBV` dispatch
  (`Proofs/TopApi.lean`), and all six concrete stream codecs (`PlainEncode`, `PlainDecode`,
  `Ssse3Encode`, `Ssse3Decode`, `Avx2Encode`, `Avx2Decode`) into the closed end-to-end statement
  `Base64SimdX86Stmt` for `Implementation/libbase64_x86_64.elf`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Link

open CaseStudies.Base64SimdX86
open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.ElfCarve
open CaseStudies.Base64SimdX86.Proofs.TopApi
open CaseStudies.Base64SimdX86.Proofs.Base64Props
open _root_.X86 (X86Regs)
open _root_.X86.Effects
open ProofLib.X86.ABI
open ProofLib.X86.V4
open scoped _root_.X86.SepNotation

private def pureRunCfg : _root_.X86.RunCfg :=
  { prog := _root_.X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }

private theorem pureRunCfg_noExt : ∀ pc, pureRunCfg.prog.externAt? pc = none :=
  fun _ => rfl

private theorem liftCtx {c : _root_.X86.CpuProfile} {Q : _root_.X86.SepProp}
    (h : base64X86LoadedCtx ⊢ Q) :
    (base64X86LoadedCtx ∗ _root_.X86.cpuOwn c) ⊢ Q :=
  _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) h

private theorem ctxCpu (c : _root_.X86.CpuProfile) :
    (base64X86LoadedCtx ∗ _root_.X86.cpuOwn c) ⊢ _root_.X86.cpuOwn c :=
  _root_.X86.sepConj_elim_right _ _

/-- Frame a pure invariant `φ` through both precondition and postcondition of a `FnSpecAt`. -/
private def fnSpecWithPure (φ : Prop) (s : FnSpec) : FnSpec :=
  s.withPrePost (fun args => ⌜φ⌝ ∗ s.spec.pre args) (fun args rets => ⌜φ⌝ ∗ s.spec.post args rets)

private theorem fnSpecAt_withPure {runCfg : _root_.X86.RunCfg} {addr : BitVec 64}
    {ctx : _root_.X86.SepProp} {s : FnSpec} (φ : Prop)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx (fnSpecWithPure φ s) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [fnSpecWithPure, FnSpec.withPrePost]
  refine _root_.X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜φ⌝ ∗ (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
      _root_.X86.regsOwn rb ∗
      _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
      s.spec.pre (readCallConvArgs s.cc rb)))) ?_
  refine _root_.X86.Reaches.pure_left fun hφ => ?_
  refine _root_.X86.Reaches.mono_post (fun pc' => ?_)
    (_root_.X86.Reaches.mono_pre (by sep_perm) (h rb retAddr cap hsp hdf hcap))
  refine _root_.X86.sepConj_mono_right _ (_root_.X86.sepExists_mono fun rb' => ?_)
  refine _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
    (_root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
      (_root_.X86.pure_sepConj_intro_left hφ _root_.X86.Entails.rfl))))

/-! ## 1. CPU-Profile Dispatch to the Six Verified Stream Codecs -/

private theorem selectedEnc_fnSpecAt
    (c : _root_.X86.CpuProfile) (a : EncodeArgs)
    (statePtr outlenPtr : BitVec 64) (statePad : List (BitVec 8)) (outlenInit : BitVec 64) :
    FnSpecAt pureRunCfg (selectedEncAddr base64BinX86Pl c)
      (base64X86LoadedCtx ∗ _root_.X86.cpuOwn c)
      (streamEncodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit) := by
  unfold selectedEncAddr
  cases havx : c.avx2Enabled with
  | true =>
    simp only [↓reduceIte]
    rw [base64X86_symAddr_encode_avx2]
    exact Avx2Encode.base64_stream_encode_avx2_fnSpecAt c
      statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
      pureRunCfg_noExt havx
      (liftCtx base64X86LoadedCtx_encode_avx2)
      (liftCtx base64X86LoadedCtx_cst32_off40)
      (liftCtx base64X86LoadedCtx_cst32_off120)
      (liftCtx base64X86LoadedCtx_cst32_off140)
      (liftCtx base64X86LoadedCtx_cst32_off160)
      (liftCtx base64X86LoadedCtx_cst32_off180)
      (liftCtx base64X86LoadedCtx_cst32_off1c0)
      (liftCtx base64X86LoadedCtx_cst32_off200)
      (liftCtx base64X86LoadedCtx_cst32_off220)
      (liftCtx base64X86LoadedCtx_cst4_off0)
      (liftCtx base64X86LoadedCtx_cst4_off4)
      (liftCtx base64X86LoadedCtx_cst4_off8)
      (liftCtx base64X86LoadedCtx_avx2_rodata_s3)
      (liftCtx base64X86LoadedCtx_table_enc_12bit)
      (liftCtx base64X86LoadedCtx_table_enc_6bit)
      base64X86_symAddr_table_enc_12bit
      base64X86_symAddr_table_enc_6bit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hssse3 : c.ssse3 with
    | true =>
      simp only [↓reduceIte]
      rw [base64X86_symAddr_encode_ssse3]
      exact Ssse3Encode.base64_stream_encode_ssse3_fnSpecAt c
        statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
        hssse3
        (liftCtx base64X86LoadedCtx_encode_ssse3)
        (liftCtx base64X86LoadedCtx_table_enc_6bit)
        (liftCtx base64X86LoadedCtx_table_enc_12bit)
        (liftCtx base64X86LoadedCtx_cst16_off30)
        (liftCtx base64X86LoadedCtx_cst16_offc0)
        (liftCtx base64X86LoadedCtx_cst16_offb0)
        (liftCtx base64X86LoadedCtx_cst16_off20)
        (liftCtx base64X86LoadedCtx_cst16_off100)
        (liftCtx base64X86LoadedCtx_cst16_off70)
        (liftCtx base64X86LoadedCtx_cst16_off50)
        (liftCtx base64X86LoadedCtx_cst16_offa0)
        base64X86_symAddr_table_enc_6bit
        base64X86_symAddr_table_enc_12bit
        pureRunCfg_noExt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [base64X86_symAddr_encode_plain]
      exact PlainEncode.base64_stream_encode_plain_fnSpecAt c
        statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
        (liftCtx base64X86LoadedCtx_encode_plain)
        (liftCtx base64X86LoadedCtx_table_enc_6bit)
        (liftCtx base64X86LoadedCtx_table_enc_12bit)
        base64X86_symAddr_table_enc_6bit
        base64X86_symAddr_table_enc_12bit
        pureRunCfg_noExt

private theorem selectedDec_fnSpecAt
    (c : _root_.X86.CpuProfile) (a : DecodeArgs)
    (statePtr outlenPtr : BitVec 64) (statePad : List (BitVec 8)) (outlenInit : BitVec 64) :
    FnSpecAt pureRunCfg (selectedDecAddr base64BinX86Pl c)
      (base64X86LoadedCtx ∗ _root_.X86.cpuOwn c)
      (streamDecodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit) := by
  unfold selectedDecAddr
  cases havx : c.avx2Enabled with
  | true =>
    simp only [↓reduceIte]
    rw [base64X86_symAddr_decode_avx2]
    exact base64_stream_decode_avx2_fnSpecAt
      statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
      pureRunCfg_noExt havx
      (liftCtx base64X86LoadedCtx_decode_avx2)
      (liftCtx base64X86LoadedCtx_avx2_decode_rodata)
      (liftCtx base64X86LoadedCtx_avx2_rodata_s3)
      (liftCtx base64X86LoadedCtx_cst4_offc)
      (liftCtx base64X86LoadedCtx_cst4_off10)
      (liftCtx base64X86LoadedCtx_cst32_off0)
      (liftCtx base64X86LoadedCtx_cst32_off20)
      (liftCtx base64X86LoadedCtx_cst32_off60)
      (liftCtx base64X86LoadedCtx_cst32_off80)
      (liftCtx base64X86LoadedCtx_cst32_offa0)
      (liftCtx base64X86LoadedCtx_cst32_offc0)
      (liftCtx base64X86LoadedCtx_cst32_offe0)
      (liftCtx base64X86LoadedCtx_cst32_off100)
      (liftCtx base64X86LoadedCtx_cst32_off1a0)
      (liftCtx base64X86LoadedCtx_cst32_off1e0)
      (liftCtx base64X86LoadedCtx_table_dec_8bit)
      (liftCtx base64X86LoadedCtx_table_dec_32bit_d0)
      (liftCtx base64X86LoadedCtx_table_dec_32bit_d1)
      (liftCtx base64X86LoadedCtx_table_dec_32bit_d2)
      (liftCtx base64X86LoadedCtx_table_dec_32bit_d3)
      base64X86_symAddr_table_dec_8bit
      base64X86_symAddr_table_dec_32bit_d0
      base64X86_symAddr_table_dec_32bit_d1
      base64X86_symAddr_table_dec_32bit_d2
      base64X86_symAddr_table_dec_32bit_d3
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hssse3 : c.ssse3 with
    | true =>
      simp only [↓reduceIte]
      rw [base64X86_symAddr_decode_ssse3]
      exact Ssse3Decode.base64_stream_decode_ssse3_fnSpecAt
        statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
        pureRunCfg_noExt hssse3
        (liftCtx base64X86LoadedCtx_decode_ssse3)
        (liftCtx base64X86LoadedCtx_ssse3_decode_rodata)
        (liftCtx base64X86LoadedCtx_cst16_offe0)
        (liftCtx base64X86LoadedCtx_cst16_off0)
        (liftCtx base64X86LoadedCtx_cst16_off10)
        (liftCtx base64X86LoadedCtx_cst16_off90)
        (liftCtx base64X86LoadedCtx_cst16_off40)
        (liftCtx base64X86LoadedCtx_cst16_off60)
        (liftCtx base64X86LoadedCtx_cst16_offf0)
        (liftCtx base64X86LoadedCtx_cst16_off80)
        (liftCtx base64X86LoadedCtx_cst16_offd0)
        (liftCtx base64X86LoadedCtx_table_dec_8bit)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d0)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d1)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d2)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d3)
        base64X86_symAddr_table_dec_8bit
        base64X86_symAddr_table_dec_32bit_d0
        base64X86_symAddr_table_dec_32bit_d1
        base64X86_symAddr_table_dec_32bit_d2
        base64X86_symAddr_table_dec_32bit_d3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [base64X86_symAddr_decode_plain]
      exact base64_stream_decode_plain_fnSpecAt c
        statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit
        (liftCtx base64X86LoadedCtx_decode_plain)
        (liftCtx base64X86LoadedCtx_table_dec_8bit)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d0)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d1)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d2)
        (liftCtx base64X86LoadedCtx_table_dec_32bit_d3)
        (liftCtx base64X86LoadedCtx_generic_decode_plain_rodata)
        base64X86_symAddr_table_dec_8bit
        base64X86_symAddr_table_dec_32bit_d0
        base64X86_symAddr_table_dec_32bit_d1
        base64X86_symAddr_table_dec_32bit_d2
        base64X86_symAddr_table_dec_32bit_d3
        pureRunCfg_noExt

/-! ## 2. Ground Heap Glue Helpers (`SpecsX86.SepProp` ↔ `X86.SepProp`) -/

private theorem specs_pure_sepConj_holds {φ : Prop} {P : SpecsX86.SepProp} {h : SpecsX86.Heap}
    (hφ : φ) (hP : P.holds h) : (SpecsX86.SepProp.sepConj (SpecsX86.SepProp.pure φ) P).holds h := by
  refine ⟨SpecsX86.Heap.empty, h, ?_, ?_, ⟨rfl, hφ⟩, hP⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ hc => by rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0⟩
  · rcases h with ⟨p, au, fr⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]

private theorem specs_sepConj_elim_pure {φ : Prop} {P : SpecsX86.SepProp} {h : SpecsX86.Heap}
    (hh : (SpecsX86.SepProp.sepConj (SpecsX86.SepProp.pure φ) P).holds h) :
    φ ∧ P.holds h := by
  rcases hh with ⟨h1, h2, _, rfl, ⟨rfl, hφ⟩, hP⟩
  have heq : SpecsX86.Heap.union SpecsX86.Heap.empty h2 = h2 := by
    rcases h2 with ⟨p, au, fr⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
  rw [heq]
  exact ⟨hφ, hP⟩

private theorem groundHoldsAt_pack5
    {sf : _root_.X86.State} {h : AtomSep.GroundHeap}
    {A1 A2 A3 A4 A5 : _root_.X86.SepProp}
    {B1 B2 B3 B4 B5 : SpecsX86.SepProp}
    (hP1 : ∀ h' R, _root_.X86.GroundHoldsAt sf h' (A1 ∗ R) →
      ∃ h1 h2 : AtomSep.GroundHeap, h1.Disjoint h2 ∧ (h1.union h2).Sub h' ∧
        B1.holds (ofGroundHeap h1) ∧ _root_.X86.GroundHoldsAt sf h2 R)
    (hP2 : ∀ h' R, _root_.X86.GroundHoldsAt sf h' (A2 ∗ R) →
      ∃ h1 h2 : AtomSep.GroundHeap, h1.Disjoint h2 ∧ (h1.union h2).Sub h' ∧
        B2.holds (ofGroundHeap h1) ∧ _root_.X86.GroundHoldsAt sf h2 R)
    (hP3 : ∀ h' R, _root_.X86.GroundHoldsAt sf h' (A3 ∗ R) →
      ∃ h1 h2 : AtomSep.GroundHeap, h1.Disjoint h2 ∧ (h1.union h2).Sub h' ∧
        B3.holds (ofGroundHeap h1) ∧ _root_.X86.GroundHoldsAt sf h2 R)
    (hP4 : ∀ h' R, _root_.X86.GroundHoldsAt sf h' (A4 ∗ R) →
      ∃ h1 h2 : AtomSep.GroundHeap, h1.Disjoint h2 ∧ (h1.union h2).Sub h' ∧
        B4.holds (ofGroundHeap h1) ∧ _root_.X86.GroundHoldsAt sf h2 R)
    (hP5 : ∀ h', _root_.X86.GroundHoldsAt sf h' A5 →
      ∃ h1 : AtomSep.GroundHeap, h1.Sub h' ∧ B5.holds (ofGroundHeap h1))
    (hp : _root_.X86.GroundHoldsAt sf h (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5)) :
    ∃ h_spec : AtomSep.GroundHeap,
      h_spec.Sub h ∧
      (SpecsX86.SepProp.sepConj B1
        (SpecsX86.SepProp.sepConj B2
          (SpecsX86.SepProp.sepConj B3
            (SpecsX86.SepProp.sepConj B4 B5)))).holds (ofGroundHeap h_spec) := by
  obtain ⟨h1, r1, hd1, hsub1, hb1, hr1⟩ := hP1 h _ hp
  obtain ⟨h2, r2, hd2, hsub2, hb2, hr2⟩ := hP2 r1 _ hr1
  obtain ⟨h3, r3, hd3, hsub3, hb3, hr3⟩ := hP3 r2 _ hr2
  obtain ⟨h4, r4, hd4, hsub4, hb4, hr4⟩ := hP4 r3 _ hr3
  obtain ⟨h5, hsub5, hb5⟩ := hP5 r4 hr4
  have h45_disj : h4.Disjoint h5 := groundHeap_disjoint_of_sub_right hd4 hsub5
  have h45_sub : (h4.union h5).Sub r3 := groundHeap_union_sub_of_sub hsub4 hsub5
  have h45_holds := groundHoldsAt_to_specs_sepConj h45_disj hb4 hb5
  have h345_disj : h3.Disjoint (h4.union h5) := groundHeap_disjoint_of_sub_right hd3 h45_sub
  have h345_sub : (h3.union (h4.union h5)).Sub r2 := groundHeap_union_sub_of_sub hsub3 h45_sub
  have h345_holds := groundHoldsAt_to_specs_sepConj h345_disj hb3 h45_holds
  have h2345_disj : h2.Disjoint (h3.union (h4.union h5)) :=
    groundHeap_disjoint_of_sub_right hd2 h345_sub
  have h2345_sub : (h2.union (h3.union (h4.union h5))).Sub r1 :=
    groundHeap_union_sub_of_sub hsub2 h345_sub
  have h2345_holds := groundHoldsAt_to_specs_sepConj h2345_disj hb2 h345_holds
  have h12345_disj : h1.Disjoint (h2.union (h3.union (h4.union h5))) :=
    groundHeap_disjoint_of_sub_right hd1 h2345_sub
  have h12345_sub : (h1.union (h2.union (h3.union (h4.union h5)))).Sub h :=
    groundHeap_union_sub_of_sub hsub1 h2345_sub
  exact ⟨_, h12345_sub, groundHoldsAt_to_specs_sepConj h12345_disj hb1 h2345_holds⟩

/-! ## 3. Top-Level `subroutineOkCpu` Theorems for `base64_encode` and `base64_decode` -/

private theorem readCallConvArgs_sysv6_ofState (s0 : _root_.X86.State) :
    readCallConvArgs base64Sysv6CC (X86Regs.ofState s0) =
      [.int .w64 (s0.readReg64 .rdi), .int .w64 (s0.readReg64 .rsi),
       .int .w64 (s0.readReg64 .rdx), .int .w64 (s0.readReg64 .rcx),
       .int .w64 (s0.readReg64 .r8), .int .w64 (s0.readReg64 .r9)] :=
  rfl

private theorem readCallConvRets_sysv6_ofState (sf : _root_.X86.State) :
    readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 (sf.readReg64 .rax)] :=
  rfl

private theorem base64_encode_subroutineOk :
    subroutineOkCpu libbase64X86 "base64_encode" (base64EncodeSpec codecStateSpecs) := by
  refine base64_encode_subroutineOkCpu_of_fnSpecAt_dep (ccId := ccSysv6)
    (fnSpec := fun a c =>
      fnSpecWithPure (a.srcBytes.length < 2 ^ 61 ∧ a.outInit.length = Base64.encodedLen a.srcBytes.length)
        (base64EncodeFnSpec base64BinX86Pl c a))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_
  · intro a c hc
    exact fnSpecAt_withPure _
      (base64_encode_fnSpecAt
        (liftCtx base64X86LoadedCtx_base64_encode)
        (liftCtx base64X86LoadedCtx_codec_choose)
        (liftCtx base64X86LoadedCtx_table_enc_6bit)
        (ctxCpu c)
        pureRunCfg_noExt hc
        base64X86_symAddr_codec_choose
        base64X86_symAddr_table_enc_6bit
        (selectedEncAddr_ne_zero c)
        (selectedEnc_fnSpecAt c a))
  · intro a s0 _hsysv _hwf _hvalid _hcode
    refine ⟨encodeStackBytes, Nat.le_refl _, ?_, ?_, ?_⟩
    · intro h hpre
      dsimp only [base64EncodeSpec] at hpre
      obtain ⟨⟨hrdi, hrsi, hrdx, hrcx, hr8, hSrcLt, hOutLen, _, _, _, _⟩, hmem⟩ :=
        specs_sepConj_elim_pure hpre
      have hSrcLe : a.srcBytes.length ≤ 2 ^ 64 := by omega
      have hOutLe : a.outInit.length ≤ 2 ^ 64 := by
        rw [hOutLen]; unfold Base64.encodedLen; omega
      have hExact :=
        groundHoldsExact_sepConj
          (fun _ hcs => groundHoldsExact_codecState hcs)
          (fun _ h2 => groundHoldsExact_sepConj
            (fun _ hsrc => groundHoldsExact_pointsToBytesRO hSrcLe hsrc)
            (fun _ h3 => groundHoldsExact_sepConj
              (fun _ hout => groundHoldsExact_pointsToBytes hOutLe hout)
              (fun _ h4 => groundHoldsExact_sepConj
                (fun _ houtl => groundHoldsExact_pointsTo64 houtl)
                (fun _ hstk => groundHoldsExact_stackFrame_bupd (by decide) hstk)
                h4)
              h3)
            h2)
          hmem
      refine hExact.entails ?_
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64EncodeFnSpec]
      have hArgsPure :
          ∃ (r8_64 r9_64 : BitVec 64),
            readCallConvArgs base64Sysv6CC (X86Regs.ofState s0) =
              [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
               .int .w64 a.out, .int .w64 a.outlenPtr,
               .int .w64 r8_64, .int .w64 r9_64] ∧
            r8_64.truncate 32 = 0#32 ∧
            a.srcBytes.length < 2 ^ 61 ∧
            a.outInit.length = Base64.encodedLen a.srcBytes.length := by
        refine ⟨s0.readReg64 .r8, s0.readReg64 .r9, ?_, hr8, hSrcLt, hOutLen⟩
        rw [readCallConvArgs_sysv6_ofState, hrdi, hrsi, hrdx, hrcx]
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ ((_root_.X86.bupd (_root_.X86.stackBytes (s0.readReg64 .rsp) encodeStackBytes)) ∗
             (codecStateX86 base64BinX86Pl s0.cpu ∗
              _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
              _root_.X86.ptsTo a.out .full a.outInit ∗
              _root_.X86.ptsToU64 a.outlenPtr .full a.outlenInit))) ?_
      refine _root_.X86.Entails.trans (_root_.X86.bupd_frame_r _ _) ?_
      refine _root_.X86.bupd_mono ?_
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left (And.intro hSrcLt hOutLen)
          (_root_.X86.pure_sepConj_intro_left hArgsPure _root_.X86.Entails.rfl)) ?_
      sep_perm
    · intro rb'
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64EncodeFnSpec]
      infer_instance
    · intro retAddr sf h_post _hrun _hrip _hpres hAt
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64EncodeFnSpec] at hAt
      have hAt1 : _root_.X86.GroundHoldsAt sf h_post
          (⌜a.srcBytes.length < 2 ^ 61 ∧ a.outInit.length = Base64.encodedLen a.srcBytes.length⌝ ∗
           (_root_.X86.cpuOwn s0.cpu ∗
            (codecStateX86 base64BinX86Pl s0.cpu ∗
             _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
             _root_.X86.ptsTo a.out .full (Base64.encode a.srcBytes) ∗
             _root_.X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)) ∗
             _root_.X86.stackBytes (s0.readReg64 .rsp) encodeStackBytes))) :=
        hAt.entails (by sep_perm)
      obtain ⟨⟨hSrcLt, _⟩, hAt2⟩ := groundHoldsAt_peel_pure hAt1
      obtain ⟨hCpuEq, hAt3⟩ := hAt2.peel_cpuOwn
      have hSrcLe : a.srcBytes.length ≤ 2 ^ 64 := by omega
      have hEncLe : (Base64.encode a.srcBytes).length ≤ 2 ^ 64 := by
        rw [encode_length]; unfold Base64.encodedLen; omega
      obtain ⟨h_spec, hsub, hholds⟩ :=
        groundHoldsAt_pack5
          (fun _ _ hp => groundHoldsAt_peel_codecState hp)
          (fun _ _ hp => groundHoldsAt_peel_ptsToBytesRO hSrcLe hp)
          (fun _ _ hp => groundHoldsAt_peel_ptsToBytes hEncLe hp)
          (fun _ _ hp => groundHoldsAt_peel_ptsToU64 hp)
          (fun _ hp => groundHoldsAt_to_stackFrame (by decide) hp)
          hAt3
      refine ⟨h_spec, hsub, ?_⟩
      dsimp only [base64EncodeSpec]
      rw [hCpuEq]
      exact specs_pure_sepConj_holds rfl hholds

private theorem base64_decode_subroutineOk :
    subroutineOkCpu libbase64X86 "base64_decode" (base64DecodeSpec codecStateSpecs) := by
  refine base64_decode_subroutineOkCpu_of_fnSpecAt_dep (ccId := ccSysv6)
    (fnSpec := fun a c =>
      fnSpecWithPure (a.srcBytes.length < 2 ^ 61 ∧ a.outInit.length = Base64.decodedBufCap a.srcBytes.length)
        (base64DecodeFnSpec base64BinX86Pl c a))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_
  · intro a c hc
    exact fnSpecAt_withPure _
      (base64_decode_fnSpecAt
        (liftCtx base64X86LoadedCtx_base64_decode)
        (liftCtx base64X86LoadedCtx_codec_choose)
        (ctxCpu c)
        pureRunCfg_noExt hc
        base64X86_symAddr_codec_choose
        (selectedDecAddr_ne_zero c)
        (selectedDec_fnSpecAt c a))
  · intro a s0 _hsysv _hwf _hvalid _hcode
    refine ⟨decodeStackBytes, Nat.le_refl _, ?_, ?_, ?_⟩
    · intro h hpre
      dsimp only [base64DecodeSpec] at hpre
      obtain ⟨⟨hrdi, hrsi, hrdx, hrcx, hr8, hSrcLt, hOutLen, _, _, _, _⟩, hmem⟩ :=
        specs_sepConj_elim_pure hpre
      have hSrcLe : a.srcBytes.length ≤ 2 ^ 64 := by omega
      have hOutLe : a.outInit.length ≤ 2 ^ 64 := by
        rw [hOutLen]; unfold Base64.decodedBufCap; omega
      have hExact :=
        groundHoldsExact_sepConj
          (fun _ hcs => groundHoldsExact_codecState hcs)
          (fun _ h2 => groundHoldsExact_sepConj
            (fun _ hsrc => groundHoldsExact_pointsToBytesRO hSrcLe hsrc)
            (fun _ h3 => groundHoldsExact_sepConj
              (fun _ hout => groundHoldsExact_pointsToBytes hOutLe hout)
              (fun _ h4 => groundHoldsExact_sepConj
                (fun _ houtl => groundHoldsExact_pointsTo64 houtl)
                (fun _ hstk => groundHoldsExact_stackFrame_bupd (by decide) hstk)
                h4)
              h3)
            h2)
          hmem
      refine hExact.entails ?_
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64DecodeFnSpec]
      have hArgsPure :
          ∃ (r8_64 r9_64 : BitVec 64),
            readCallConvArgs base64Sysv6CC (X86Regs.ofState s0) =
              [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
               .int .w64 a.out, .int .w64 a.outlenPtr,
               .int .w64 r8_64, .int .w64 r9_64] ∧
            r8_64.truncate 32 = 0#32 ∧
            a.srcBytes.length < 2 ^ 61 ∧
            a.outInit.length = Base64.decodedBufCap a.srcBytes.length := by
        refine ⟨s0.readReg64 .r8, s0.readReg64 .r9, ?_, hr8, hSrcLt, hOutLen⟩
        rw [readCallConvArgs_sysv6_ofState, hrdi, hrsi, hrdx, hrcx]
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ ((_root_.X86.bupd (_root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes)) ∗
             (codecStateX86 base64BinX86Pl s0.cpu ∗
              _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
              _root_.X86.ptsTo a.out .full a.outInit ∗
              _root_.X86.ptsToU64 a.outlenPtr .full a.outlenInit))) ?_
      refine _root_.X86.Entails.trans (_root_.X86.bupd_frame_r _ _) ?_
      refine _root_.X86.bupd_mono ?_
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left (And.intro hSrcLt hOutLen)
          (_root_.X86.pure_sepConj_intro_left hArgsPure _root_.X86.Entails.rfl)) ?_
      sep_perm
    · intro rb'
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64DecodeFnSpec]
      cases Base64.decode a.srcBytes <;> dsimp only <;> infer_instance
    · intro retAddr sf h_post _hrun _hrip _hpres hAt
      dsimp only [fnSpecWithPure, FnSpec.withPrePost, base64DecodeFnSpec] at hAt
      have hAtPure : _root_.X86.GroundHoldsAt sf h_post
          (⌜a.srcBytes.length < 2 ^ 61 ∧ a.outInit.length = Base64.decodedBufCap a.srcBytes.length⌝ ∗
           (_root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes ∗
            Option.casesOn (Base64.decode a.srcBytes)
              (∃ₛ outAfter : List (BitVec 8), ∃ₛ outlenAfter : BitVec 64,
                ⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 0#64] ∧
                 outAfter.length = a.outInit.length⌝ ∗
                _root_.X86.cpuOwn s0.cpu ∗
                codecStateX86 base64BinX86Pl s0.cpu ∗
                _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
                _root_.X86.ptsTo a.out .full outAfter ∗
                _root_.X86.ptsToU64 a.outlenPtr .full outlenAfter)
              (fun decoded =>
                ∃ₛ tail : List (BitVec 8),
                  ⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 1#64] ∧
                   tail.length = a.outInit.length - decoded.length⌝ ∗
                  _root_.X86.cpuOwn s0.cpu ∗
                  codecStateX86 base64BinX86Pl s0.cpu ∗
                  _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
                  _root_.X86.ptsTo a.out .full (decoded ++ tail) ∗
                  _root_.X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 decoded.length)))) :=
        hAt.entails (by sep_perm)
      obtain ⟨⟨hSrcLt, hOutLen⟩, hAtBody⟩ := groundHoldsAt_peel_pure hAtPure
      have hSrcLe : a.srcBytes.length ≤ 2 ^ 64 := by omega
      have hOutLe : a.outInit.length ≤ 2 ^ 64 := by
        rw [hOutLen]; unfold Base64.decodedBufCap; omega
      dsimp only [base64DecodeSpec]
      cases hDec : Base64.decode a.srcBytes with
      | none =>
        rw [hDec] at hAtBody
        dsimp only at hAtBody
        have hAtEx : _root_.X86.GroundHoldsAt sf h_post
            ((∃ₛ outAfter : List (BitVec 8), ∃ₛ outlenAfter : BitVec 64,
                ⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 0#64] ∧
                 outAfter.length = a.outInit.length⌝ ∗
                _root_.X86.cpuOwn s0.cpu ∗
                codecStateX86 base64BinX86Pl s0.cpu ∗
                _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
                _root_.X86.ptsTo a.out .full outAfter ∗
                _root_.X86.ptsToU64 a.outlenPtr .full outlenAfter) ∗
             _root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes) :=
          hAtBody.entails (by sep_perm)
        obtain ⟨outAfter, hAtEx1⟩ := groundHoldsAt_peel_sepExists hAtEx
        obtain ⟨outlenAfter, hAtEx2⟩ := groundHoldsAt_peel_sepExists hAtEx1
        have hAt1 : _root_.X86.GroundHoldsAt sf h_post
            (⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 0#64] ∧
              outAfter.length = a.outInit.length⌝ ∗
             (_root_.X86.cpuOwn s0.cpu ∗
              (codecStateX86 base64BinX86Pl s0.cpu ∗
               _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
               _root_.X86.ptsTo a.out .full outAfter ∗
               _root_.X86.ptsToU64 a.outlenPtr .full outlenAfter ∗
               _root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes))) :=
          hAtEx2.entails (by sep_perm)
        obtain ⟨⟨hRet, hOutAfterLen⟩, hAt2⟩ := groundHoldsAt_peel_pure hAt1
        obtain ⟨hCpuEq, hAt3⟩ := hAt2.peel_cpuOwn
        rw [readCallConvRets_sysv6_ofState] at hRet
        injection hRet with hValEq
        have hRax64 : sf.readReg64 .rax = 0#64 := by injection hValEq
        have hRax32 : sf.readReg32 .rax = 0#32 := by
          change (sf.readReg64 .rax).truncate 32 = 0#32
          rw [hRax64]; rfl
        have hAfterLe : outAfter.length ≤ 2 ^ 64 := by omega
        obtain ⟨h_spec, hsub, hholds⟩ :=
          groundHoldsAt_pack5
            (fun _ _ hp => groundHoldsAt_peel_codecState hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToBytesRO hSrcLe hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToBytes hAfterLe hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToU64 hp)
            (fun _ hp => groundHoldsAt_to_stackFrame (by decide) hp)
            hAt3
        refine ⟨h_spec, hsub, ?_⟩
        rw [hCpuEq]
        refine specs_pure_sepConj_holds ⟨rfl, hRax32⟩ ?_
        exact ⟨outAfter, outlenAfter, specs_pure_sepConj_holds hOutAfterLen hholds⟩
      | some decoded =>
        rw [hDec] at hAtBody
        dsimp only at hAtBody
        have hAtEx : _root_.X86.GroundHoldsAt sf h_post
            ((∃ₛ tail : List (BitVec 8),
                ⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 1#64] ∧
                 tail.length = a.outInit.length - decoded.length⌝ ∗
                _root_.X86.cpuOwn s0.cpu ∗
                codecStateX86 base64BinX86Pl s0.cpu ∗
                _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
                _root_.X86.ptsTo a.out .full (decoded ++ tail) ∗
                _root_.X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 decoded.length)) ∗
             _root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes) :=
          hAtBody.entails (by sep_perm)
        obtain ⟨tail, hAtEx1⟩ := groundHoldsAt_peel_sepExists hAtEx
        have hAt1 : _root_.X86.GroundHoldsAt sf h_post
            (⌜readCallConvRets base64Sysv6CC (X86Regs.ofState sf) = [.int .w64 1#64] ∧
              tail.length = a.outInit.length - decoded.length⌝ ∗
             (_root_.X86.cpuOwn s0.cpu ∗
              (codecStateX86 base64BinX86Pl s0.cpu ∗
               _root_.X86.ptsTo a.src .discarded a.srcBytes ∗
               _root_.X86.ptsTo a.out .full (decoded ++ tail) ∗
               _root_.X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 decoded.length) ∗
               _root_.X86.stackBytes (s0.readReg64 .rsp) decodeStackBytes))) :=
          hAtEx1.entails (by sep_perm)
        obtain ⟨⟨hRet, hTailLen⟩, hAt2⟩ := groundHoldsAt_peel_pure hAt1
        obtain ⟨hCpuEq, hAt3⟩ := hAt2.peel_cpuOwn
        rw [readCallConvRets_sysv6_ofState] at hRet
        injection hRet with hValEq
        have hRax64 : sf.readReg64 .rax = 1#64 := by injection hValEq
        have hRax32 : sf.readReg32 .rax = 1#32 := by
          change (sf.readReg64 .rax).truncate 32 = 1#32
          rw [hRax64]; rfl
        have hDecLeCap : decoded.length ≤ a.outInit.length := by
          rw [hOutLen]; exact decode_length_le_bufCap a.srcBytes decoded hDec
        have hAppLe : (decoded ++ tail).length ≤ 2 ^ 64 := by
          rw [List.length_append]; omega
        obtain ⟨h_spec, hsub, hholds⟩ :=
          groundHoldsAt_pack5
            (fun _ _ hp => groundHoldsAt_peel_codecState hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToBytesRO hSrcLe hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToBytes hAppLe hp)
            (fun _ _ hp => groundHoldsAt_peel_ptsToU64 hp)
            (fun _ hp => groundHoldsAt_to_stackFrame (by decide) hp)
            hAt3
        refine ⟨h_spec, hsub, ?_⟩
        rw [hCpuEq]
        refine specs_pure_sepConj_holds ⟨rfl, hRax32⟩ ?_
        exact ⟨tail, specs_pure_sepConj_holds hTailLen hholds⟩

/-- Closed end-to-end verification theorem for `CaseStudies.Base64SimdX86`. -/
public theorem base64_simd_x86_verified_proof : Base64SimdX86Stmt :=
  ⟨codecStateSpecs, base64_encode_subroutineOk, base64_decode_subroutineOk,
    ⟨base64X86Img, base64X86Img_parse_bytes_ok, base64X86_elfRwInitSep_entails_codecState_valid⟩⟩

end CaseStudies.Base64SimdX86.Proofs.Link
