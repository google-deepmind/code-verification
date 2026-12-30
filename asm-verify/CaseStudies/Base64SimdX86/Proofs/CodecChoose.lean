/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Logic.StackFrame

import ProofLib.X86.Logic.Hoare
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.Lowering.Placement

/-!
# Runtime CPUID/XGETBV Dispatch Proof for `codec_choose` (`CaseStudies.Base64SimdX86.Proofs.CodecChoose`)

Placement-generic verification of `codec_choose(struct codec *codec, int flags)` for `flags = 0`
(`(rsi.truncate 32 &&& 0x1ff#32) = 0#32`) over arbitrary `pl : X86.ObjLink.LinkPlacement` and
arbitrary `c : X86.CpuProfile` satisfying `c.Valid`.

Proves that `codec_choose` writes `(selectedEncAddr pl c, selectedDecAddr pl c)` to `[rdi, rdi+16)`
using only 8 bytes of stack (`push rbp` / `pop rbp`), preserving `rsp + 8`, `df`, `mxcsr`, all
callee-saved GPRs (`rbx, rbp, r12..r15`), and all vector registers (`xmm`, `vecHi`).
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.CodecChoose

open _root_.X86 _root_.X86.ObjLink ProofLib.X86.Lowering CaseStudies.Base64SimdX86.X86
open scoped _root_.X86.SepNotation

/-! ## 1. Public Definitions: Selected Codec Pair & Preservation Predicate -/

/-- Selected encoder function address chosen by `codec_choose` for `flags = 0` under `c`. -/
@[expose] public def selectedEncAddr (pl : LinkPlacement) (c : CpuProfile) : BitVec 64 :=
  if c.avx2Enabled then pl.symAddr "base64_stream_encode_avx2"
  else if c.ssse3 then pl.symAddr "base64_stream_encode_ssse3"
  else pl.symAddr "base64_stream_encode_plain"

/-- Selected decoder function address chosen by `codec_choose` for `flags = 0` under `c`. -/
@[expose] public def selectedDecAddr (pl : LinkPlacement) (c : CpuProfile) : BitVec 64 :=
  if c.avx2Enabled then pl.symAddr "base64_stream_decode_avx2"
  else if c.ssse3 then pl.symAddr "base64_stream_decode_ssse3"
  else pl.symAddr "base64_stream_decode_plain"

/-- Register preservation guarantee for `codec_choose`: pops the 8-byte return slot
    (`rsp' = rsp + 8`), preserves `DF`, `MXCSR`, all callee-saved GPRs (`rbx, rbp, r12..r15`),
    and all vector registers (`xmms`, `vecHi`). -/
@[expose] public def CodecChoosePreserved (rb rb' : X86Regs) : Prop :=
  rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64 ∧
  rb'.rflags.df = rb.rflags.df ∧
  rb'.readReg64 .rbx = rb.readReg64 .rbx ∧
  rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
  rb'.readReg64 .r12 = rb.readReg64 .r12 ∧
  rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
  rb'.readReg64 .r14 = rb.readReg64 .r14 ∧
  rb'.readReg64 .r15 = rb.readReg64 .r15 ∧
  rb'.mxcsr = rb.mxcsr ∧
  rb'.xmms = rb.xmms ∧
  rb'.vecHi = rb.vecHi

/-! ## 2. Relocation & Linked-Byte Extraction Helpers -/

private theorem matchVerbatimGap_sound :
    ∀ (n : Nat) (a s a' s' : List (BitVec 8)), matchVerbatimGap n a s = some (a', s') →
      n ≤ a.length ∧ n ≤ s.length ∧ a' = a.drop n ∧ s' = s.drop n ∧ a.take n = s.take n
  | 0, _, _, _, _, h => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨Nat.zero_le _, Nat.zero_le _, h.1.symm, h.2.symm, rfl⟩
  | n + 1, a0 :: as, s0 :: ss, a', s', h => by
    unfold matchVerbatimGap at h; split at h
    · rename_i heq
      obtain ⟨ha, hs, ha', hs', htk⟩ := matchVerbatimGap_sound n as ss a' s' h
      exact ⟨by simp; omega, by simp; omega, by simpa using ha', by simpa using hs',
        by simp [beq_iff_eq.mp heq, htk]⟩
    · cases h
  | _ + 1, [], _, _, _, h => by cases h
  | _ + 1, _ :: _, [], _, _, h => by cases h

private theorem codeAtomRealizesBytes_abs32 (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (rs : List RelocSite) (pos : Nat) (atomRest sliceRest : List (BitVec 8)) (r : RelocSite),
      r ∈ rs → (∀ r' ∈ rs, r'.kind = .abs32 ∧ r'.addend = 0) →
      codeAtomRealizesBytes pl base pos atomRest sliceRest rs = true →
      pos ≤ r.offset ∧ (r.offset - pos) + 4 ≤ sliceRest.length ∧
      X86.Obj.relocInRange .abs32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) 0 = true ∧
      (sliceRest.drop (r.offset - pos)).take 4 = X86.Obj.leBytes32 ((pl.codeTargetBase r.target).truncate 32)
  | [], _, _, _, _, hmem, _, _ => by cases hmem
  | r0 :: rs, pos, atomRest, sliceRest, r, hmem, hall, hok => by
    obtain ⟨hk0, ha0⟩ := hall r0 (List.mem_cons_self ..)
    have halls := fun r' hr' => hall r' (List.mem_cons_of_mem r0 hr')
    unfold codeAtomRealizesBytes at hok
    simp only [hk0, ha0, show (X86.Obj.RelocKind.abs32).isGotPcRel = false from rfl,
      show (X86.Obj.RelocKind.abs32 == .tlsgd) = false from rfl,
      show (X86.Obj.RelocKind.abs32 == .tlsld) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hpos0 : pos ≤ r0.offset
    · simp only [decide_eq_true hpos0, ↓reduceIte] at hok
      cases hgap : matchVerbatimGap (r0.offset - pos) atomRest sliceRest with
      | none => rw [hgap] at hok; cases hok
      | some p =>
        rw [hgap] at hok; rcases p with ⟨aAt, sAt⟩
        obtain ⟨_, _, _, hsAt, _⟩ := matchVerbatimGap_sound _ _ _ _ _ hgap
        dsimp only at hok
        by_cases hw : relocWidth .abs32 ≤ aAt.length ∧ relocWidth .abs32 ≤ sAt.length
        · simp only [decide_eq_true hw, ↓reduceIte] at hok
          have h12 := Bool.and_eq_true_iff.mp hok; have h1 := Bool.and_eq_true_iff.mp h12.1
          change 4 ≤ aAt.length ∧ 4 ≤ sAt.length at hw
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · refine ⟨hpos0, by rw [hsAt, List.length_drop] at hw; omega, h1.1, ?_⟩
            rw [← hsAt]
            have hpatch : patchCodeRelocBytes .abs32 (base + BitVec.ofNat 64 r.offset)
                (pl.codeTargetBase r.target) 0 = X86.Obj.leBytes32 ((pl.codeTargetBase r.target).truncate 32) := by
              simp [patchCodeRelocBytes, X86.Obj.relocPatchBytes, X86.Obj.relocWord32]
            rw [← hpatch]; exact beq_iff_eq.mp h1.2
          · have hsNext : sAt.drop 4 = sliceRest.drop ((r0.offset + 4) - pos) := by
              rw [hsAt, List.drop_drop, show r0.offset - pos + 4 = r0.offset + 4 - pos by omega]
            obtain ⟨hpos', hlen', hinr, htk⟩ :=
              codeAtomRealizesBytes_abs32 pl base rs (r0.offset + 4) (aAt.drop 4) (sAt.drop 4) r hmem' halls h12.2
            rw [hsNext, List.length_drop] at hlen'; rw [hsNext, List.drop_drop] at htk
            rw [show (r0.offset + 4) - pos + (r.offset - (r0.offset + 4)) = r.offset - pos by omega] at htk
            rw [hsAt, List.length_drop] at hw
            exact ⟨by omega, by omega, hinr, htk⟩
        · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte] at hok
    · simp only [decide_eq_false hpos0, Bool.false_eq_true, ↓reduceIte] at hok

private abbrev PcAt (pl : LinkPlacement) (off : Nat) : BitVec 64 :=
  pl.atomAddr codec_chooseAtom.id + BitVec.ofNat 64 off

private abbrev AtomCtx (pl : LinkPlacement) (slice : List (BitVec 8)) : SepProp :=
  X86.codeAt (pl.atomAddr codec_chooseAtom.id) slice

private theorem codec_choose_relocs_all_abs32 :
    ∀ r ∈ codec_chooseAtom.relocs, r.kind = .abs32 ∧ r.addend = 0 := by
  have h : codec_chooseAtom.relocs.all (fun r => r.kind == .abs32 && r.addend == 0) = true := by decide
  intro r hr; simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp h r hr

private theorem codec_choose_bytes_len : codec_chooseAtom.bytes.length = 309 := by decide +kernel

private theorem codeAt_off {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (off len : Nat) (bs : List (BitVec 8))
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off len = true := by decide)
    (hoff : off + len ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take len = bs := by decide) :
    AtomCtx pl slice ⊢ X86.codeAt (PcAt pl off) bs := by
  rw [← hbs]; exact codeAt_atom_slice_of_noReloc hReal hno (by rw [codec_choose_bytes_len]; exact hoff)

private theorem codeAt_movImm32_reloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (off : Nat) (op : BitVec 8) (sym : String)
    (hmem : { offset := off + 1, kind := .abs32, target := .sym sym false, addend := 0 : RelocSite } ∈ codec_chooseAtom.relocs := by decide)
    (hnoOp : sliceHasNoReloc codec_chooseAtom.relocs off 1 = true := by decide)
    (hbyteOp : (codec_chooseAtom.bytes.drop off).take 1 = [op] := by decide) :
    ((pl.symAddr sym).truncate 32).zeroExtend 64 = pl.symAddr sym ∧
    (AtomCtx pl slice ⊢ X86.codeAt (PcAt pl off) (op :: X86.Obj.leBytes32 ((pl.symAddr sym).truncate 32))) := by
  have hb := codeAtomRealizesSlice_bounds hReal
  have hRealBytes := (Bool.and_eq_true_iff.mp (by unfold codeAtomRealizesSlice at hReal; exact hReal)).2
  have hmemS := (ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff _ _).mpr hmem
  have hallS := fun r' hr' => codec_choose_relocs_all_abs32 r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff _ _).mp hr')
  obtain ⟨_, hlen4, hrng, htk4⟩ := codeAtomRealizesBytes_abs32 pl _ _ 0 _ slice _ hmemS hallS hRealBytes
  simp only [Nat.sub_zero] at hlen4 htk4
  change X86.Obj.relocInRange .abs32 _ (pl.symAddr sym) 0 = true at hrng
  change (slice.drop (off + 1)).take 4 = X86.Obj.leBytes32 ((pl.symAddr sym).truncate 32) at htk4
  have hze : ((pl.symAddr sym).truncate 32).zeroExtend 64 = pl.symAddr sym := by
    unfold X86.Obj.relocInRange X86.Obj.inUnsigned32Range at hrng
    simp only [Int.add_zero, Bool.and_eq_true, decide_eq_true_eq] at hrng
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (pl.symAddr sym).toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (pl.symAddr sym).isLt]
  refine ⟨hze, ?_⟩
  have hop : (slice.drop off).take 1 = [op] := by
    rw [codeAtomRealizesSlice_slice_eq_of_bool hReal hnoOp, hbyteOp]
  have htk5 : (slice.drop off).take 5 = op :: X86.Obj.leBytes32 ((pl.symAddr sym).truncate 32) := by
    rw [show (5 : Nat) = 1 + 4 from rfl, List.take_add, hop, List.drop_drop, htk4]; rfl
  rw [← htk5]; have hlen309 : slice.length = 309 := by rw [hb.1, codec_choose_bytes_len]
  exact ProofLib.X86.Lowering.codeAt_subslice (by omega) (by omega)

/-! ## 3. CPUID / XCR0 Feature-Bit Lemmas -/

private theorem cpuid_leaf0_ge7 {c : CpuProfile} {sub eax ebx ecx edx : BitVec 32}
    (h : c.cpuidAgrees 0#32 sub eax ebx ecx edx) : eax.toNat ≥ 7 := by
  unfold CpuProfile.cpuidAgrees at h; simp only [BitVec.toNat_ofNat] at h; exact h.1

private theorem bv32_or_and (a b c : BitVec 32) : ((a ||| b) &&& c) = ((a &&& c) ||| (b &&& c)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bit32_and_self (b : Bool) (n : Nat) (m : BitVec 32)
    (h : ((1#32 <<< n) &&& m) = (1#32 <<< n) := by decide) : (CpuProfile.bit32 b n &&& m) = CpuProfile.bit32 b n := by
  cases b <;> simp [CpuProfile.bit32, h]

private theorem bit32_and_zero (b : Bool) (n : Nat) (m : BitVec 32)
    (h : ((1#32 <<< n) &&& m) = 0#32 := by decide) : (CpuProfile.bit32 b n &&& m) = 0#32 := by
  cases b <;> simp [CpuProfile.bit32, h]

private theorem cpuid_leaf1_osxsave {c : CpuProfile} {sub eax ebx ecx edx : BitVec 32}
    (h : c.cpuidAgrees 1#32 sub eax ebx ecx edx) : (ecx &&& 0x08000000#32) = CpuProfile.bit32 c.osxsave 27 := by
  unfold CpuProfile.cpuidAgrees CpuProfile.cpuidLeaf at h; simp only [BitVec.toNat_ofNat] at h
  rw [← show (ecx &&& CpuProfile.cpuidLeaf1EcxMask) &&& 0x08000000#32 = ecx &&& 0x08000000#32 by
    rw [BitVec.and_assoc, show (CpuProfile.cpuidLeaf1EcxMask &&& 0x08000000#32) = 0x08000000#32 by decide], h.1]
  simp only [bv32_or_and, bit32_and_self _ 27 0x08000000#32, bit32_and_zero _ 0 0x08000000#32,
    bit32_and_zero _ 1 0x08000000#32, bit32_and_zero _ 9 0x08000000#32, bit32_and_zero _ 12 0x08000000#32,
    bit32_and_zero _ 13 0x08000000#32, bit32_and_zero _ 19 0x08000000#32, bit32_and_zero _ 20 0x08000000#32,
    bit32_and_zero _ 22 0x08000000#32, bit32_and_zero _ 23 0x08000000#32, bit32_and_zero _ 25 0x08000000#32,
    bit32_and_zero _ 26 0x08000000#32, bit32_and_zero _ 28 0x08000000#32, bit32_and_zero _ 29 0x08000000#32,
    bit32_and_zero _ 30 0x08000000#32, BitVec.zero_or, BitVec.or_zero]

private theorem cpuid_leaf1_ssse3 {c : CpuProfile} {sub eax ebx ecx edx : BitVec 32}
    (h : c.cpuidAgrees 1#32 sub eax ebx ecx edx) : (ecx &&& 0x00000200#32) = CpuProfile.bit32 c.ssse3 9 := by
  unfold CpuProfile.cpuidAgrees CpuProfile.cpuidLeaf at h; simp only [BitVec.toNat_ofNat] at h
  rw [← show (ecx &&& CpuProfile.cpuidLeaf1EcxMask) &&& 0x00000200#32 = ecx &&& 0x00000200#32 by
    rw [BitVec.and_assoc, show (CpuProfile.cpuidLeaf1EcxMask &&& 0x00000200#32) = 0x00000200#32 by decide], h.1]
  simp only [bv32_or_and, bit32_and_self _ 9 0x00000200#32, bit32_and_zero _ 0 0x00000200#32,
    bit32_and_zero _ 1 0x00000200#32, bit32_and_zero _ 12 0x00000200#32, bit32_and_zero _ 13 0x00000200#32,
    bit32_and_zero _ 19 0x00000200#32, bit32_and_zero _ 20 0x00000200#32, bit32_and_zero _ 22 0x00000200#32,
    bit32_and_zero _ 23 0x00000200#32, bit32_and_zero _ 25 0x00000200#32, bit32_and_zero _ 26 0x00000200#32,
    bit32_and_zero _ 27 0x00000200#32, bit32_and_zero _ 28 0x00000200#32, bit32_and_zero _ 29 0x00000200#32,
    bit32_and_zero _ 30 0x00000200#32, BitVec.zero_or, BitVec.or_zero]

private theorem cpuid_leaf7_avx2 {c : CpuProfile} {eax ebx ecx edx : BitVec 32}
    (h : c.cpuidAgrees 7#32 0#32 eax ebx ecx edx) : (ebx &&& 0x00000020#32) = CpuProfile.bit32 c.avx2 5 := by
  unfold CpuProfile.cpuidAgrees CpuProfile.cpuidLeaf at h
  simp only [BitVec.toNat_ofNat, beq_self_eq_true, ↓reduceIte] at h
  rw [← show (ebx &&& CpuProfile.cpuidLeaf7EbxMask) &&& 0x00000020#32 = ebx &&& 0x00000020#32 by
    rw [BitVec.and_assoc, show (CpuProfile.cpuidLeaf7EbxMask &&& 0x00000020#32) = 0x00000020#32 by decide], h.1]
  simp only [bv32_or_and, bit32_and_self _ 5 0x00000020#32, bit32_and_zero _ 0 0x00000020#32,
    bit32_and_zero _ 3 0x00000020#32, bit32_and_zero _ 8 0x00000020#32, bit32_and_zero _ 9 0x00000020#32,
    bit32_and_zero _ 16 0x00000020#32, bit32_and_zero _ 17 0x00000020#32, bit32_and_zero _ 18 0x00000020#32,
    bit32_and_zero _ 19 0x00000020#32, bit32_and_zero _ 21 0x00000020#32, bit32_and_zero _ 23 0x00000020#32,
    bit32_and_zero _ 24 0x00000020#32, bit32_and_zero _ 28 0x00000020#32, bit32_and_zero _ 29 0x00000020#32,
    bit32_and_zero _ 30 0x00000020#32, bit32_and_zero _ 31 0x00000020#32, BitVec.zero_or, BitVec.or_zero]

private theorem xcr0_and_6 {c : CpuProfile} {xcr0 : BitVec 64} (h : c.xcr0Agrees xcr0) :
    (xcr0.extractLsb' 0 32 &&& 6#32) = if c.osAvx then 6#32 else 2#32 := by
  unfold CpuProfile.xcr0Agrees at h
  have h6 : xcr0 &&& 6#64 = if c.osAvx then 6#64 else 2#64 := by
    have hm : (0x00000000000000E7#64 &&& 6#64 : BitVec 64) = 6#64 := by decide
    have hv : c.xcr0Value &&& 6#64 = if c.osAvx then 6#64 else 2#64 := by
      unfold CpuProfile.xcr0Value; cases c.osAvx <;> cases c.osAvx512 <;> decide
    calc xcr0 &&& 6#64 = (xcr0 &&& 0x00000000000000E7#64) &&& 6#64 := by rw [BitVec.and_assoc, hm]
      _ = _ := by rw [h, hv]
  have hext : (xcr0.extractLsb' 0 32 &&& 6#32) = (xcr0 &&& 6#64).extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_ofNat, show i < 64 by omega]
  rw [hext, h6]; cases c.osAvx <;> decide

private theorem avx2Enabled_of_valid {c : CpuProfile} (hValid : c.Valid)
    (hOsAvx : c.osAvx = true) (hAvx2 : c.avx2 = true) : c.avx2Enabled = true := by
  have ⟨hOsx, hAvx⟩ := hValid.2.1 hOsAvx; have hXsave := hValid.1 hOsx
  simp [CpuProfile.avx2Enabled, CpuProfile.avxEnabled, hOsAvx, hAvx2, hOsx, hAvx, hXsave]

/-! ## 4. Compact Single-Instruction Stepping Helpers -/

private def withAf (f : RFlags) (af : Bool) : RFlags := { f with af := af }
private theorem setRFlags_rflags (rb : X86Regs) (f : RFlags) : (rb.setRFlags f).rflags = f := rfl
private theorem setRFlags_readReg32 (rb : X86Regs) (f : RFlags) (r : Reg64) : (rb.setRFlags f).readReg32 r = rb.readReg32 r := rfl
private theorem writeReg32_readReg32_same (rb : X86Regs) (r : Reg64) (v : BitVec 32) : (rb.writeReg32 r v).readReg32 r = v := by
  cases r <;> simp only [X86Regs.readReg32, X86Regs.writeReg32, RegFile.get, RegFile.set] <;>
    exact BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
private theorem writeReg32_readReg32_ne (rb : X86Regs) {r1 r2 : Reg64} (h : r1 ≠ r2) (v : BitVec 32) :
    (rb.writeReg32 r1 v).readReg32 r2 = rb.readReg32 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

private theorem agreeExcept_af_eq {rb1 rb2 : X86Regs} (h : X86Regs.agreeExcept 0#16 { af := true } rb1 rb2) :
    ∃ af : Bool, rb2 = rb1.setRFlags (withAf rb1.rflags af) := by
  rcases h with ⟨hr, hxm, ⟨hcf, hpf, _, hzf, hsf, hof, hdf⟩, hmx, hvh⟩
  refine ⟨rb2.rflags.af, X86Regs.ext ?_ hxm
    (RFlags.ext (hcf rfl).symm (hpf rfl).symm rfl (hzf rfl).symm (hsf rfl).symm (hof rfl).symm hdf.symm) hmx hvh⟩
  apply RegFile.ext
  all_goals first
    | exact (hr .rax rfl).symm | exact (hr .rcx rfl).symm | exact (hr .rdx rfl).symm | exact (hr .rbx rfl).symm
    | exact (hr .rsp rfl).symm | exact (hr .rbp rfl).symm | exact (hr .rsi rfl).symm | exact (hr .rdi rfl).symm
    | exact (hr .r8  rfl).symm | exact (hr .r9  rfl).symm | exact (hr .r10 rfl).symm | exact (hr .r11 rfl).symm
    | exact (hr .r12 rfl).symm | exact (hr .r13 rfl).symm | exact (hr .r14 rfl).symm | exact (hr .r15 rfl).symm

private theorem addr_add_step (base : BitVec 64) {off len nextOff : Nat} (h : off + len = nextOff := by decide) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 nextOff := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem computeLogicFlags_snd (sz : OpSize) (r : BitVec 64) (df : Bool) :
    (computeLogicFlags sz r df).2 = { af := true } := rfl

private theorem bv64_zext32_and_mask32_self (a : BitVec 32) : a.zeroExtend 64 &&& opSizeMask .D32 = a.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
  change a.toNat &&& (2 ^ 32 - 1) = a.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a.isLt]

private theorem bv64_zext32_and_mask32 (a : BitVec 32) (b : BitVec 64) :
    (a.zeroExtend 64 &&& (b &&& opSizeMask .D32)) &&& opSizeMask .D32 = (a &&& b.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (opSizeMask .D32).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = decide (i < 32)
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, hm]; by_cases h32 : i < 32 <;> simp [h32]

private theorem bv64_zext8_and_mask8 (a : BitVec 8) (b : BitVec 64) :
    (a.zeroExtend 64 &&& (b &&& opSizeMask .B8)) &&& opSizeMask .B8 = (a &&& b.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (opSizeMask .B8).getLsbD i = decide (i < 8) := by
    change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i = decide (i < 8)
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, hm]; by_cases h8 : i < 8 <;> simp [h8]

private theorem decode_mov_reg32_imm (op : BitVec 8) (dst : Reg64) (v : BitVec 32)
    (hop : (op = 0xb8#8 ∧ dst = .rax) ∨ (op = 0xb9#8 ∧ dst = .rcx)) :
    X86.decode (op :: X86.Obj.leBytes32 v) = some (.mov .D32 (.reg dst) (.imm (v.zeroExtend 64)), 5) := by
  have hW : ((v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8) : BitVec 32) = v := by
    simpa [X86.Obj.word32OfBytesLE, X86.Obj.leBytes32] using ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 v
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold X86.decode X86.Obj.leBytes32
    change (do let (op, c2) ← X86.Cursor.readU8 ⟨[_, _, _, _, _], 0⟩; X86.decode1Byte {} op c2) = _
    simp [X86.Cursor.readU8, X86.decode1Byte, X86.Cursor.readU32, X86.maxInstrLen,
      X86.Prefixes.rexW, X86.Prefixes.rexB, Reg64.ofRexBit, Reg64.ofNatMod, hW]

private theorem step_mov_reg_reg {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {sz : OpSize} {dst src : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn (rb.writeRegSize sz dst (rb.readRegSize sz src)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.mov sz (.reg dst) (.reg src), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) (hsz : sz = .Q64 ∨ sz = .D32 := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx (nextPc := PcAt pl nextOff) (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs)
    hpos hle15 hdec (fun s hrun hrip hrb => ?_) hcont
  subst hrb; rcases hsz with rfl | rfl <;>
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, EvalResult.pure, X86Regs.readRegSize,
      X86Regs.writeRegSize, CpuState.readRegSize, CpuState.writeRegSize, CpuState.setRip, X86Regs.ofState,
      X86Regs.readReg64, X86Regs.writeReg64, X86Regs.readReg32, X86Regs.writeReg32, CpuState.readReg64,
      CpuState.writeReg64, CpuState.readReg32, CpuState.writeReg32, hrun, hrip, addr_add_step _ hnext]

private theorem step_mov_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none) (hcode : ctx ⊢ codeAt pc bs) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length))
    (hcont : Reaches cfg (pc + BitVec.ofNat 64 bs.length) (ctx ∗ regsOwn (rb.writeReg32 dst (imm.truncate 32)) ∗ R) post) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx hext hcode hpos hle15 hdec (fun s hrun hrip hrb => ?_) hcont
  subst hrb
  have hm32 : BitVec.setWidth 64 (BitVec.setWidth 32 imm) &&& BitVec.setWidth 64 (BitVec.setWidth 32 (opSizeMask .D32)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 imm) := by
    rw [show BitVec.setWidth 64 (BitVec.setWidth 32 (opSizeMask .D32)) = opSizeMask .D32 by decide]
    exact bv64_zext32_and_mask32_self (imm.truncate 32)
  simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, EvalResult.pure, CpuState.writeRegSize,
    CpuState.setRip, X86Regs.ofState, X86Regs.writeReg32, CpuState.writeReg32, hm32, hrun, hrip]

private theorem at_mov32_imm {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn (rb.writeReg32 dst (imm.truncate 32)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post :=
  step_mov_reg32_imm (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (by rw [addr_add_step _ hnext]; exact hcont)

private theorem at_xchg_reg64 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r1 r2 : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : Reaches cfg (PcAt pl nextOff)
      (AtomCtx pl slice ∗ regsOwn ((rb.writeReg64 r1 (rb.readReg64 r2)).writeReg64 r2 (rb.readReg64 r1)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.xchg .Q64 (.reg r1) (.reg r2), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx (nextPc := PcAt pl nextOff) (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs)
    hpos hle15 hdec (fun s hrun hrip hrb => ?_) hcont
  subst hrb; simp [execInstPure, execInstWithSvc, readRmOperand, writeRmOperand, EvalResult.pure,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64,
    X86Regs.writeReg64, CpuState.readReg64, CpuState.writeReg64, hrun, hrip, addr_add_step _ hnext]

private theorem at_xor32_self {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ af : Bool, let f := (computeLogicFlags .D32 0#64 rb.rflags.df).1
      Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn ((rb.writeReg32 r 0#32).setRFlags (withAf f af)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  let f := (computeLogicFlags .D32 0#64 rb.rflags.df).1
  refine Reaches.step_pure_in_ctx (nextPc := PcAt pl nextOff) (rb' := (rb.writeReg32 r 0#32).setRFlags f)
    (ug := 0#16) (uf := { af := true }) (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) (fun _ hag => by obtain ⟨af, rfl⟩ := agreeExcept_af_eq hag; exact hcont af)
  subst hrb
  simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand, CpuState.readRegSize,
    CpuState.writeRegSize, hrun, hrip, addr_add_step _ hnext, X86Regs.ofState, X86Regs.writeReg32,
    X86Regs.setRFlags, CpuState.writeReg32, CpuState.setRFlags, CpuState.setRip, computeLogicFlags_snd, f]

private theorem at_and32_imm {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r : Reg64} {imm : BitVec 64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ af : Bool, let v32 := rb.readReg32 r &&& imm.truncate 32
      let f := (computeLogicFlags .D32 (v32.zeroExtend 64) rb.rflags.df).1
      Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn ((rb.writeReg32 r v32).setRFlags (withAf f af)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg r) (.imm imm), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  let v32 := rb.readReg32 r &&& imm.truncate 32; let f := (computeLogicFlags .D32 (v32.zeroExtend 64) rb.rflags.df).1
  refine Reaches.step_pure_in_ctx (nextPc := PcAt pl nextOff) (rb' := (rb.writeReg32 r v32).setRFlags f)
    (ug := 0#16) (uf := { af := true }) (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) (fun _ hag => by obtain ⟨af, rfl⟩ := agreeExcept_af_eq hag; exact hcont af)
  subst hrb
  simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand, CpuState.readRegSize,
    CpuState.writeRegSize, bv64_zext32_and_mask32, hrun, hrip, addr_add_step _ hnext, X86Regs.ofState,
    X86Regs.writeReg32, X86Regs.setRFlags, X86Regs.readReg32, CpuState.writeReg32, CpuState.readReg32,
    CpuState.setRFlags, CpuState.setRip, computeLogicFlags_snd, v32, f]

private theorem at_test32_imm {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r : Reg64} {imm : BitVec 64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ af : Bool, let f := (computeLogicFlags .D32 ((rb.readReg32 r &&& imm.truncate 32).zeroExtend 64) rb.rflags.df).1
      Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn (rb.setRFlags (withAf f af)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.imm imm), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  let f := (computeLogicFlags .D32 ((rb.readReg32 r &&& imm.truncate 32).zeroExtend 64) rb.rflags.df).1
  refine Reaches.step_pure_in_ctx (nextPc := PcAt pl nextOff) (rb' := rb.setRFlags f) (ug := 0#16) (uf := { af := true })
    (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) (fun _ hag => by obtain ⟨af, rfl⟩ := agreeExcept_af_eq hag; exact hcont af)
  subst hrb
  simp [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize,
    bv64_zext32_and_mask32, hrun, hrip, addr_add_step _ hnext, X86Regs.ofState, X86Regs.setRFlags,
    X86Regs.readReg32, CpuState.readReg32, CpuState.setRFlags, CpuState.setRip, computeLogicFlags_snd, f]

private theorem at_test32_self {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ af : Bool, let f := (computeLogicFlags .D32 ((rb.readReg32 r).zeroExtend 64) rb.rflags.df).1
      Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn (rb.setRFlags (withAf f af)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.reg r), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  let f := (computeLogicFlags .D32 ((rb.readReg32 r).zeroExtend 64) rb.rflags.df).1
  refine Reaches.step_pure_in_ctx (nextPc := PcAt pl nextOff) (rb' := rb.setRFlags f) (ug := 0#16) (uf := { af := true })
    (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) (fun _ hag => by obtain ⟨af, rfl⟩ := agreeExcept_af_eq hag; exact hcont af)
  subst hrb
  have hand : BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get r)) &&& opSizeMask .D32 =
      BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get r)) := bv64_zext32_and_mask32_self (s.regs.get r |>.truncate 32)
  simp [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize, hand, hrun, hrip,
    addr_add_step _ hnext, X86Regs.ofState, X86Regs.setRFlags, X86Regs.readReg32, CpuState.readReg32, CpuState.setRFlags,
    CpuState.setRip, computeLogicFlags_snd, f]

private theorem at_test8_imm {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r8 : Reg8} {imm : BitVec 64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ af : Bool, let f := (computeLogicFlags .B8 ((rb.readReg8 r8 &&& imm.truncate 8).zeroExtend 64) rb.rflags.df).1
      Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn (rb.setRFlags (withAf f af)) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 r8) (.imm imm), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  let f := (computeLogicFlags .B8 ((rb.readReg8 r8 &&& imm.truncate 8).zeroExtend 64) rb.rflags.df).1
  refine Reaches.step_pure_in_ctx (nextPc := PcAt pl nextOff) (rb' := rb.setRFlags f) (ug := 0#16) (uf := { af := true })
    (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) (fun _ hag => by obtain ⟨af, rfl⟩ := agreeExcept_af_eq hag; exact hcont af)
  subst hrb
  simp [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, bv64_zext8_and_mask8, hrun, hrip,
    addr_add_step _ hnext, X86Regs.ofState, X86Regs.setRFlags, X86Regs.readReg8, CpuState.readReg8, CpuState.setRFlags,
    CpuState.setRip, computeLogicFlags_snd, f]

private theorem at_cmp32_imm {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {bs : List (BitVec 8)} {r : Reg64} {imm : BitVec 64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : Reaches cfg (PcAt pl nextOff)
      (AtomCtx pl slice ∗ regsOwn (rb.setRFlags (computeSub .D32 ((rb.readReg32 r).zeroExtend 64) imm false rb.rflags.df).2) ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg r) (.imm imm), bs.length) := by decide)
    (hnext : off + bs.length = nextOff := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx (nextPc := PcAt pl nextOff) (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs)
    hpos hle15 hdec (fun s hrun hrip hrb => ?_) hcont
  subst hrb
  have hmask : (imm &&& opSizeMask .D32) &&& opSizeMask .D32 = imm &&& opSizeMask .D32 := by rw [BitVec.and_assoc, BitVec.and_self]
  simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize, hrun, hrip,
    addr_add_step _ hnext, X86Regs.ofState, X86Regs.setRFlags, X86Regs.readReg32, CpuState.readReg32,
    CpuState.setRFlags, CpuState.setRip, computeSub, hmask]

private theorem at_jcc {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hnext : (if evalCond cc rb.rflags then PcAt pl off + BitVec.ofNat 64 bs.length + disp
      else PcAt pl off + BitVec.ofNat 64 bs.length) = PcAt pl nextOff)
    (hcont : Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length) := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) hcont
  subst hrb; simp only [X86Regs.ofState] at hnext
  simp only [execInstPure, execInstWithSvc, EvalResult.pure, CpuState.setRip, X86Regs.ofState, hrun, hrip]
  exact ⟨trivial, hnext, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem at_jmp {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off nextOff : Nat} {disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hnext : PcAt pl off + BitVec.ofNat 64 bs.length + disp = PcAt pl nextOff)
    (hcont : Reaches cfg (PcAt pl nextOff) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post)
    (hno : sliceHasNoReloc codec_chooseAtom.relocs off bs.length = true := by decide) (hoff : off + bs.length ≤ 309 := by decide)
    (hbs : (codec_chooseAtom.bytes.drop off).take bs.length = bs := by decide)
    (hpos : 1 ≤ bs.length := by decide) (hle15 : bs.length ≤ 15 := by decide)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length) := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  refine Reaches.step_pure_det_in_ctx (hext _) (codeAt_off hReal off bs.length bs hno hoff hbs) hpos hle15 hdec
    (fun s hrun hrip hrb => ?_) hcont
  subst hrb; simp [execInstPure, execInstWithSvc, EvalResult.pure, CpuState.setRip, X86Regs.ofState, hrun, hrip, hnext]

private theorem step_mov_mem64_reg64 {cfg : RunCfg} {pc disp : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {bs bsOld : List (BitVec 8)} {base src : Reg64} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none) (hcode : ctx ⊢ codeAt pc bs) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) (hlen : bsOld.length = 8)
    (hcont : Reaches cfg (pc + BitVec.ofNat 64 bs.length)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb.readReg64 base + disp) .full (AsmCore.leBytes64 (rb.readReg64 src)) ∗ R) post) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsTo (rb.readReg64 base + disp) .full bsOld ∗ R) post := by
  refine Reaches.step_mem_write_ptsTo_in_ctx (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb) (bsNew := AsmCore.leBytes64 (rb.readReg64 src)) (ug := 0#16) (uf := RFlagsMask.none)
    hext hcode hpos hle15 hdec (by rw [AtomSep.Pure.leBytes64_length, hlen]) (fun s hrun hrip hrb hcw _ _ => ?_)
    (fun _ hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hcont)
  subst hrb
  have hcw8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := by
    simpa [AtomSep.Pure.leBytes64_length, X86Regs.readReg64, CpuState.readReg64, X86Regs.ofState] using hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp)
        (AsmCore.leBytes64 (s.readReg64 src)))).setRip (pc + BitVec.ofNat 64 bs.length)) := by
    simp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, BitVec.add_zero, Bool.false_eq_true,
      ↓reduceIte, hcw8, Bool.not_true, hrip, mem_write64_eq_writeBytes]
  have hlen8 : (AsmCore.leBytes64 (s.readReg64 src)).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; decide
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a, fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8, fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cpuid_in_ctx {cfg : RunCfg} {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {rb : X86Regs} {c : CpuProfile} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none) (hcode : ctx ⊢ codeAt pc bs) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cpuid, bs.length))
    (hcont : ∀ eax ebx ecx edx : BitVec 32, c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx →
      Reaches cfg (pc + BitVec.ofNat 64 bs.length)
        (ctx ∗ regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx) ∗ cpuOwn c ∗ R) post) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ cpuOwn c ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ (regsOwn rb ∗ cpuOwn c) ∗ R)) ?_
  refine Reaches.step_code_in_ctx hcode (step_cpuid hext hpos hle15 hdec) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ (∃ₛ eax : BitVec 32, ∃ₛ ebx : BitVec 32, ∃ₛ ecx : BitVec 32, ∃ₛ edx : BitVec 32,
    ⌜c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx⌝ ∗
    regsOwn ((((rb.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx)) ∗ (cpuOwn c ∗ R))) ?_
  refine Reaches.exists_in_ctx fun eax => Reaches.exists_in_ctx fun ebx =>
    Reaches.exists_in_ctx fun ecx => Reaches.exists_in_ctx fun edx => Reaches.pure_in_ctx fun hag =>
    Reaches.mono_pre (by sep_perm) (hcont eax ebx ecx edx hag)

private theorem step_xgetbv_in_ctx {cfg : RunCfg} {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {rb : X86Regs} {c : CpuProfile} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none) (hcode : ctx ⊢ codeAt pc bs) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xgetbv, bs.length)) (hValid : c.Valid) (hOsxsave : c.osxsave = true) (hRcx : rb.readReg32 .rcx = 0#32)
    (hcont : ∀ xcr0 : BitVec 64, c.xcr0Agrees xcr0 → Reaches cfg (pc + BitVec.ofNat 64 bs.length)
      (ctx ∗ regsOwn ((rb.writeReg32 .rax (xcr0.extractLsb' 0 32)).writeReg32 .rdx (xcr0.extractLsb' 32 32)) ∗ cpuOwn c ∗ R) post) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ cpuOwn c ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ (regsOwn rb ∗ cpuOwn c) ∗ R)) ?_
  refine Reaches.step_code_in_ctx hcode (step_xgetbv hext hpos hle15 hdec hValid hOsxsave hRcx) ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ (∃ₛ xcr0 : BitVec 64, ⌜c.xcr0Agrees xcr0⌝ ∗
    regsOwn ((rb.writeReg32 .rax (xcr0.extractLsb' 0 32)).writeReg32 .rdx (xcr0.extractLsb' 32 32))) ∗ (cpuOwn c ∗ R))) ?_
  exact Reaches.exists_in_ctx fun xcr0 => Reaches.pure_in_ctx fun hag => Reaches.mono_pre (by sep_perm) (hcont xcr0 hag)

private theorem cpuid_xchg_regs_eq (rb : X86Regs) (saveReg : Reg64) (hs : saveReg = .rsi ∨ saveReg = .r8)
    (eax ebx ecx edx : BitVec 32) :
    let rb1 := (rb.writeReg64 .rbx (rb.readReg64 saveReg)).writeReg64 saveReg (rb.readReg64 .rbx)
    let rb2 := (((rb1.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx
    (rb2.writeReg64 .rbx (rb2.readReg64 saveReg)).writeReg64 saveReg (rb2.readReg64 .rbx) =
      (((rb.writeReg32 .rax eax).writeReg32 saveReg ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx := by
  rcases hs with rfl | rfl <;>
  · apply X86Regs.ext
    · apply RegFile.ext <;> simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, RegFile.get, RegFile.set]
    all_goals rfl

private theorem at_cpuid_xchg {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off : Nat} {xchgBs : List (BitVec 8)} {saveReg : Reg64} {rb : X86Regs} {c : CpuProfile} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : ∀ eax ebx ecx edx : BitVec 32, c.cpuidAgrees (rb.readReg32 .rax) (rb.readReg32 .rcx) eax ebx ecx edx →
      Reaches cfg (PcAt pl (off + 8)) (AtomCtx pl slice ∗
        regsOwn ((((rb.writeReg32 .rax eax).writeReg32 saveReg ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx) ∗ cpuOwn c ∗ R) post)
    (hsave : saveReg = .rsi ∨ saveReg = .r8 := by decide)
    (hno1 : sliceHasNoReloc codec_chooseAtom.relocs off 3 = true := by decide) (hoff1 : off + 3 ≤ 309 := by decide)
    (hbs1 : (codec_chooseAtom.bytes.drop off).take 3 = xchgBs := by decide)
    (hno2 : sliceHasNoReloc codec_chooseAtom.relocs (off + 3) 2 = true := by decide) (hoff2 : off + 3 + 2 ≤ 309 := by decide)
    (hbs2 : (codec_chooseAtom.bytes.drop (off + 3)).take 2 = [0x0f#8, 0xa2#8] := by decide)
    (hno3 : sliceHasNoReloc codec_chooseAtom.relocs (off + 5) 3 = true := by decide) (hoff3 : off + 5 + 3 ≤ 309 := by decide)
    (hbs3 : (codec_chooseAtom.bytes.drop (off + 5)).take 3 = xchgBs := by decide)
    (hxlen : xchgBs.length = 3 := by decide)
    (hdecX : X86.decode xchgBs = some (.xchg .Q64 (.reg .rbx) (.reg saveReg), 3) := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ cpuOwn c ∗ R) post := by
  refine at_xchg_reg64 (bs := xchgBs) (r1 := .rbx) (r2 := saveReg) (nextOff := off + 3) hReal hext ?_
    (by rw [hxlen]; exact hno1) (by rw [hxlen]; exact hoff1) (by rw [hxlen]; exact hbs1)
    (by omega) (by omega) (by rw [hxlen]; exact hdecX) (by omega)
  refine step_cpuid_in_ctx (hext _) (codeAt_off hReal (off + 3) 2 [0x0f#8, 0xa2#8] hno2 hoff2 hbs2)
    (by decide) (by decide) (by decide) fun eax ebx ecx edx hag => ?_
  rw [addr_add_step _ (show (off + 3) + [0x0f#8, 0xa2#8].length = off + 5 by dsimp)]
  refine at_xchg_reg64 (bs := xchgBs) (r1 := .rbx) (r2 := saveReg) (nextOff := off + 8) hReal hext ?_
    (by rw [hxlen]; exact hno3) (by rw [hxlen]; exact hoff3) (by rw [hxlen]; exact hbs3)
    (by omega) (by omega) (by rw [hxlen]; exact hdecX) (by omega)
  rw [cpuid_xchg_regs_eq rb saveReg hsave eax ebx ecx edx]
  exact hcont eax ebx ecx edx (by rcases hsave with rfl | rfl <;>
    simpa [X86Regs.readReg32, X86Regs.writeReg64, RegFile.get, RegFile.set] using hag)

private theorem at_load_codec_pair {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)} {R : SepProp}
    {off : Nat} {decSym encSym : String} {rb : X86Regs} {post : BitVec 64 → SepProp}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hcont : Reaches cfg (PcAt pl (off + 10))
      (AtomCtx pl slice ∗ regsOwn ((rb.writeReg64 .rax (pl.symAddr decSym)).writeReg64 .rcx (pl.symAddr encSym)) ∗ R) post)
    (hmemDec : { offset := off + 1, kind := .abs32, target := .sym decSym false, addend := 0 : RelocSite } ∈ codec_chooseAtom.relocs := by decide)
    (hnoDec : sliceHasNoReloc codec_chooseAtom.relocs off 1 = true := by decide)
    (hbyteDec : (codec_chooseAtom.bytes.drop off).take 1 = [0xb8#8] := by decide)
    (hmemEnc : { offset := off + 5 + 1, kind := .abs32, target := .sym encSym false, addend := 0 : RelocSite } ∈ codec_chooseAtom.relocs := by decide)
    (hnoEnc : sliceHasNoReloc codec_chooseAtom.relocs (off + 5) 1 = true := by decide)
    (hbyteEnc : (codec_chooseAtom.bytes.drop (off + 5)).take 1 = [0xb9#8] := by decide) :
    Reaches cfg (PcAt pl off) (AtomCtx pl slice ∗ regsOwn rb ∗ R) post := by
  obtain ⟨hZeDec, hCodeDec⟩ := codeAt_movImm32_reloc hReal off 0xb8#8 decSym hmemDec hnoDec hbyteDec
  obtain ⟨hZeEnc, hCodeEnc⟩ := codeAt_movImm32_reloc hReal (off + 5) 0xb9#8 encSym hmemEnc hnoEnc hbyteEnc
  refine step_mov_reg32_imm (dst := .rax) (imm := ((pl.symAddr decSym).truncate 32).zeroExtend 64) (hext _) hCodeDec
    (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32]) (decode_mov_reg32_imm 0xb8#8 .rax _ (Or.inl ⟨rfl, rfl⟩)) ?_
  rw [addr_add_step _ (show off + (0xb8#8 :: X86.Obj.leBytes32 _).length = off + 5 by simp [X86.Obj.leBytes32])]
  refine step_mov_reg32_imm (dst := .rcx) (imm := ((pl.symAddr encSym).truncate 32).zeroExtend 64) (hext _) hCodeEnc
    (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32]) (decode_mov_reg32_imm 0xb9#8 .rcx _ (Or.inr ⟨rfl, rfl⟩)) ?_
  rw [addr_add_step _ (show off + 5 + (0xb9#8 :: X86.Obj.leBytes32 _).length = off + 10 by simp [X86.Obj.leBytes32])]
  have hEq : ((rb.writeReg32 .rax ((((pl.symAddr decSym).truncate 32).zeroExtend 64).truncate 32)).writeReg32
      .rcx ((((pl.symAddr encSym).truncate 32).zeroExtend 64).truncate 32)) =
      ((rb.writeReg64 .rax (pl.symAddr decSym)).writeReg64 .rcx (pl.symAddr encSym)) := by
    simp [X86Regs.writeReg32, X86Regs.writeReg64, hZeDec, hZeEnc]
  rw [hEq]; exact hcont

/-! ## 5. Main Machine Proof (`codec_choose_reaches`) -/

/-- Internal register invariant carried across `codec_choose` basic blocks after `push rbp`. -/
private def MidInv (rb0 rb : X86Regs) (codecPtr rsp0 : BitVec 64) : Prop :=
  rb.readReg64 .rdi = codecPtr ∧ rb.readReg64 .rsp = rsp0 - 8#64 ∧ rb.rflags.df = rb0.rflags.df ∧
  rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .r12 = rb0.readReg64 .r12 ∧
  rb.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
  rb.readReg64 .r15 = rb0.readReg64 .r15 ∧ rb.mxcsr = rb0.mxcsr ∧ rb.xmms = rb0.xmms ∧ rb.vecHi = rb0.vecHi

private def MidFrame (c : CpuProfile) (rb0 : X86Regs) (codecPtr retAddr : BitVec 64)
    (oldBytes : List (BitVec 8)) (cap : Nat) : SepProp :=
  cpuOwn c ∗ ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
    retSlot (rb0.readReg64 .rsp) retAddr ∗ stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ ptsTo codecPtr .full oldBytes

private def CodecPost (pl : LinkPlacement) (c : CpuProfile) (rb0 : X86Regs)
    (codecPtr retAddr : BitVec 64) (cap : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜CodecChoosePreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ retSlot (rb0.readReg64 .rsp) retAddr ∗ stackBytes (rb0.readReg64 .rsp) cap ∗
    cpuOwn c ∗ ptsTo codecPtr .full (AsmCore.leBytes64 (selectedEncAddr pl c) ++ AsmCore.leBytes64 (selectedDecAddr pl c))

/-- Shared epilogue at `0xf0`: stores `[rdi] := rcx`, `[rdi+8] := rax`, `pop rbp`, `ret`. -/
private theorem codec_choose_epilogue {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {c : CpuProfile} {codecPtr retAddr : BitVec 64} {oldBytes : List (BitVec 8)} {rb0 rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hLen : oldBytes.length = 16) (hCap : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hMid : MidInv rb0 rb codecPtr (rb0.readReg64 .rsp))
    (hRcx' : rb.readReg64 .rcx = selectedEncAddr pl c) (hRax' : rb.readReg64 .rax = selectedDecAddr pl c) :
    Reaches runCfg (PcAt pl 0xf0) (AtomCtx pl slice ∗ regsOwn rb ∗ MidFrame c rb0 codecPtr retAddr oldBytes cap)
      (CodecPost pl c rb0 codecPtr retAddr cap) := by
  let base := pl.atomAddr codec_chooseAtom.id; let rsp0 := rb0.readReg64 .rsp; let codeCtx := AtomCtx pl slice
  rcases hMid with ⟨hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh'⟩
  dsimp only [MidFrame, CodecPost]
  have hOldSplit : ptsTo codecPtr .full oldBytes =
      (ptsTo codecPtr .full (oldBytes.take 8) ∗ ptsTo (codecPtr + 8#64) .full (oldBytes.drop 8)) :=
    ptsTo_split (k := 8) (by omega) (by rw [hLen]; decide)
  rw [hOldSplit]
  refine Reaches.mono_pre (P' := codeCtx ∗ regsOwn rb ∗ ptsTo (rb.readReg64 .rdi + 0#64) .full (oldBytes.take 8) ∗
      (ptsTo (rb.readReg64 .rdi + 8#64) .full (oldBytes.drop 8) ∗ cpuOwn c ∗
        ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ retSlot rsp0 retAddr ∗ stackBytes (rsp0 - 8#64) (cap - 8)))
    (by rw [hRdi', BitVec.add_zero]; sep_perm) ?_
  refine step_mov_mem64_reg64 (base := .rdi) (disp := 0#64) (src := .rcx) (bsOld := oldBytes.take 8) (hNoExt _)
    (codeAt_off hReal 0xf0 3 [0x48#8, 0x89#8, 0x0f#8]) (by decide) (by decide) (by decide) (by rw [List.length_take, hLen]; decide) ?_
  rw [addr_add_step base (show 0xf0 + [0x48#8, 0x89#8, 0x0f#8].length = 0xf3 by decide)]
  refine Reaches.mono_pre (P' := codeCtx ∗ regsOwn rb ∗ ptsTo (rb.readReg64 .rdi + 8#64) .full (oldBytes.drop 8) ∗
      (ptsTo (rb.readReg64 .rdi + 0#64) .full (AsmCore.leBytes64 (rb.readReg64 .rcx)) ∗ cpuOwn c ∗
        ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ retSlot rsp0 retAddr ∗ stackBytes (rsp0 - 8#64) (cap - 8)))
    (by sep_perm) ?_
  refine step_mov_mem64_reg64 (base := .rdi) (disp := 8#64) (src := .rax) (bsOld := oldBytes.drop 8) (hNoExt _)
    (codeAt_off hReal 0xf3 4 [0x48#8, 0x89#8, 0x47#8, 0x08#8]) (by decide) (by decide) (by decide) (by rw [List.length_drop, hLen]) ?_
  rw [addr_add_step base (show 0xf3 + [0x48#8, 0x89#8, 0x47#8, 0x08#8].length = 0xf7 by decide)]
  refine Reaches.mono_pre (P' := codeCtx ∗ (regsOwn rb ∗ ptsToU64 (rb.readReg64 .rsp) .full (rb0.readReg64 .rbp)) ∗
      (ptsTo (rb.readReg64 .rdi + 0#64) .full (AsmCore.leBytes64 (rb.readReg64 .rcx)) ∗
        ptsTo (rb.readReg64 .rdi + 8#64) .full (AsmCore.leBytes64 (rb.readReg64 .rax)) ∗
        cpuOwn c ∗ retSlot rsp0 retAddr ∗ stackBytes (rsp0 - 8#64) (cap - 8))) (by rw [hRsp']; sep_perm) ?_
  refine Reaches.step_code_in_ctx (codeAt_off hReal 0xf7 1 [0x5d#8])
    (step_pop_reg64 (dst := .rbp) (hNoExt _) (by decide) (by decide) (by decide)) ?_
  rw [addr_add_step base (show 0xf7 + [0x5d#8].length = 0xf8 by decide)]
  have hReclaim : (stackBytes (rsp0 - 8#64) (cap - 8) ∗ ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢ |==> stackBytes rsp0 cap := by
    have hToU : ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ⊢ |==> ptsToUninit (rsp0 - 8#64) 8 := by
      unfold ptsToU64
      rw [show (8 : Nat) = (AsmCore.leBytes64 (rb0.readReg64 .rbp)).length from (AtomSep.Pure.leBytes64_length _).symm]
      exact ptsTo_to_uninit _ _
    exact Entails.trans (sepConj_mono_right _ hToU) (Entails.trans (bupd_frame_l _ _) (by rw [stackBytes_join hCap h264]; exact Entails.rfl))
  rw [show rb.readReg64 .rsp + 8#64 = rsp0 by rw [hRsp', BitVec.sub_add_cancel], hRsp']
  let rbPop := (rb.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
  refine X86.reaches_bupd (Q := codeCtx ∗ (regsOwn rbPop ∗ retSlot rsp0 retAddr) ∗ (stackBytes rsp0 cap ∗ cpuOwn c ∗
      ptsTo codecPtr .full (AsmCore.leBytes64 (selectedEncAddr pl c) ++ AsmCore.leBytes64 (selectedDecAddr pl c)))) ?_ ?_
  · have hJoin : (ptsTo (rb.readReg64 .rdi + 0#64) .full (AsmCore.leBytes64 (rb.readReg64 .rcx)) ∗
        ptsTo (rb.readReg64 .rdi + 8#64) .full (AsmCore.leBytes64 (rb.readReg64 .rax))) =
        ptsTo codecPtr .full (AsmCore.leBytes64 (selectedEncAddr pl c) ++ AsmCore.leBytes64 (selectedDecAddr pl c)) := by
      rw [hRdi', BitVec.add_zero, hRcx', hRax',
        ptsTo_append (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), AtomSep.Pure.leBytes64_length]
    refine Entails.trans (by sep_perm : _ ⊢ ((stackBytes (rsp0 - 8#64) (cap - 8) ∗ ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗
        (codeCtx ∗ (regsOwn rbPop ∗ retSlot rsp0 retAddr) ∗ cpuOwn c ∗
          (ptsTo (rb.readReg64 .rdi + 0#64) .full (AsmCore.leBytes64 (rb.readReg64 .rcx)) ∗
            ptsTo (rb.readReg64 .rdi + 8#64) .full (AsmCore.leBytes64 (rb.readReg64 .rax)))))) ?_
    rw [hJoin]; exact Entails.trans (sepConj_mono_left _ hReclaim) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  have hPopRsp : rbPop.readReg64 .rsp = rsp0 := rfl
  rw [← hPopRsp]
  refine Reaches.step_code_in_ctx (codeAt_off hReal 0xf8 1 [0xc3#8]) (step_ret (retAddr := retAddr) (hNoExt _)) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
  let rbRet := rbPop.writeReg64 .rsp (rsp0 + 8#64)
  simp only [X86Regs.readReg64, RegFile.get] at hRbx' hR12' hR13' hR14' hR15'
  have hPres : CodecChoosePreserved rb0 rbRet := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [rbRet, rbPop, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set,
        rsp0, hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']
  rw [hPopRsp]
  refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (pure_sepConj_intro_left hPres (by unfold retSlot; sep_perm))
    (sepExists_intro (Φ := fun rb' => ⌜CodecChoosePreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ retSlot rsp0 retAddr ∗
      stackBytes rsp0 cap ∗ cpuOwn c ∗ ptsTo codecPtr .full
        (AsmCore.leBytes64 (selectedEncAddr pl c) ++ AsmCore.leBytes64 (selectedDecAddr pl c))) rbRet))

/-- Shared SSSE3/plain fallback suffix at `0x86` (entered whenever `c.avx2Enabled = false`). -/
private theorem codec_choose_ssse3_suffix {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {c : CpuProfile} {codecPtr retAddr : BitVec 64} {oldBytes : List (BitVec 8)} {rb0 rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hLen : oldBytes.length = 16) (hCap : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hNoAvx2 : c.avx2Enabled = false) (hMid : MidInv rb0 rb codecPtr (rb0.readReg64 .rsp)) :
    Reaches runCfg (PcAt pl 0x86) (AtomCtx pl slice ∗ regsOwn rb ∗ MidFrame c rb0 codecPtr retAddr oldBytes cap)
      (CodecPost pl c rb0 codecPtr retAddr cap) := by
  rcases hMid with ⟨hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh'⟩
  simp only [X86Regs.readReg64, RegFile.get] at hRdi' hRsp' hRbx' hR12' hR13' hR14' hR15'
  dsimp only [MidFrame]
  refine at_mov32_imm (off := 0x86) (nextOff := 0x8b) (bs := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 1#64) hReal hNoExt ?_
  refine at_cpuid_xchg (off := 0x8b) (xchgBs := [0x48#8, 0x87#8, 0xf3#8]) (saveReg := .rsi) hReal hNoExt fun eax ebx ecx edx hag => ?_
  refine at_test32_imm (off := 0x93) (nextOff := 0x99) (bs := [0xf7#8, 0xc1#8, 0x00#8, 0x02#8, 0x00#8, 0x00#8]) (r := .rcx) (imm := 0x200#64) hReal hNoExt fun _ => ?_
  have hBit9 := cpuid_leaf1_ssse3 (show c.cpuidAgrees 1#32 (rb.readReg32 .rcx) eax ebx ecx edx by
    simpa [writeReg32_readReg32_same, writeReg32_readReg32_ne] using hag)
  cases hSsse3 : c.ssse3 with
  | true =>
    refine at_jcc (off := 0x99) (nextOff := 0xb3) (bs := [0x75#8, 0x18#8]) (cc := .ne) (disp := 0x18#64) hReal hNoExt ?_ ?_
    · have hEcx : (ecx &&& 0x200#32) = 0x200#32 := by rw [hBit9, hSsse3]; decide
      rw [setRFlags_rflags]; simp [evalCond, computeLogicFlags, withAf, writeReg32_readReg32_same, writeReg32_readReg32_ne, hEcx, opSizeMask]; bv_omega
    refine at_load_codec_pair (off := 0xb3) (decSym := "base64_stream_decode_ssse3") (encSym := "base64_stream_encode_ssse3") hReal hNoExt ?_
    refine at_jmp (off := 0xbd) (nextOff := 0xf0) (bs := [0xeb#8, 0x31#8]) (disp := 0x31#64) hReal hNoExt (by dsimp [List.length]; bv_omega) ?_
    refine codec_choose_epilogue hReal hNoExt hLen hCap h264 ?_
      (by simp [selectedEncAddr, hNoAvx2, hSsse3, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
      (by simp [selectedDecAddr, hNoAvx2, hSsse3, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf, RegFile.get, RegFile.set,
        computeLogicFlags, hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']
  | false =>
    refine at_jcc (off := 0x99) (nextOff := 0x9b) (bs := [0x75#8, 0x18#8]) (cc := .ne) (disp := 0x18#64) hReal hNoExt ?_ ?_
    · have hEcx : (ecx &&& 0x200#32) = 0#32 := by rw [hBit9, hSsse3]; decide
      rw [setRFlags_rflags]; simp [evalCond, computeLogicFlags, withAf, writeReg32_readReg32_same, writeReg32_readReg32_ne, hEcx, opSizeMask]; bv_omega
    refine at_load_codec_pair (off := 0x9b) (decSym := "base64_stream_decode_plain") (encSym := "base64_stream_encode_plain") hReal hNoExt ?_
    refine at_jmp (off := 0xa5) (nextOff := 0xf0) (bs := [0xeb#8, 0x49#8]) (disp := 0x49#64) hReal hNoExt (by dsimp [List.length]; bv_omega) ?_
    refine codec_choose_epilogue hReal hNoExt hLen hCap h264 ?_
      (by simp [selectedEncAddr, hNoAvx2, hSsse3, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
      (by simp [selectedDecAddr, hNoAvx2, hSsse3, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf, RegFile.get, RegFile.set,
        computeLogicFlags, hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']

/-- AVX2 detection branch starting at `0xbf` (entered when `c.osxsave = true` and `esi ≥ 7`). -/
private theorem codec_choose_avx2_check {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {c : CpuProfile} {codecPtr retAddr : BitVec 64} {oldBytes : List (BitVec 8)} {rb0 rb : X86Regs} {cap : Nat}
    (hReal : codeAtomRealizesSlice codec_chooseAtom pl slice = true) (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid) (hOsx : c.osxsave = true)
    (hLen : oldBytes.length = 16) (hCap : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hMid : MidInv rb0 rb codecPtr (rb0.readReg64 .rsp)) (hMaxLeaf : (rb.readReg32 .rsi).toNat ≥ 7) :
    Reaches runCfg (PcAt pl 0xbf) (AtomCtx pl slice ∗ regsOwn rb ∗ MidFrame c rb0 codecPtr retAddr oldBytes cap)
      (CodecPost pl c rb0 codecPtr retAddr cap) := by
  let base := pl.atomAddr codec_chooseAtom.id
  rcases hMid with ⟨hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh'⟩
  simp only [X86Regs.readReg64, RegFile.get] at hRdi' hRsp' hRbx' hR12' hR13' hR14' hR15'
  dsimp only [MidFrame]
  refine at_xor32_self (off := 0xbf) (nextOff := 0xc1) (bs := [0x31#8, 0xc9#8]) (r := .rcx) hReal hNoExt fun _ => ?_
  refine step_xgetbv_in_ctx (hNoExt _) (codeAt_off hReal 0xc1 3 [0x0f#8, 0x01#8, 0xd0#8]) (by decide) (by decide) (by decide)
    hValid hOsx (by rw [setRFlags_readReg32, writeReg32_readReg32_same]) fun xcr0 hxcr0 => ?_
  rw [addr_add_step base (show 0xc1 + [0x0f#8, 0x01#8, 0xd0#8].length = 0xc4 by decide)]
  refine at_cmp32_imm (off := 0xc4) (nextOff := 0xc7) (bs := [0x83#8, 0xfe#8, 0x07#8]) (r := .rsi) (imm := 7#64) hReal hNoExt ?_
  refine at_jcc (off := 0xc7) (nextOff := 0xc9) (bs := [0x72#8, 0xbd#8]) (cc := .b) (disp := -0x43#64) hReal hNoExt ?_ ?_
  · have hNotLt : ¬((BitVec.setWidth 64 (rb.readReg32 .rsi)).toNat &&& (opSizeMask .D32).toNat < 7 &&& (opSizeMask .D32).toNat) := by
      have hm : (opSizeMask .D32).toNat = 2 ^ 32 - 1 := by decide
      have h1 : (BitVec.setWidth 64 (rb.readReg32 .rsi)).toNat = (rb.readReg32 .rsi).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (rb.readReg32 .rsi).toNat < 2 ^ 64 by omega)]
      have h7 : 7 &&& (opSizeMask .D32).toNat = 7 := by decide
      rw [h7, h1, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (rb.readReg32 .rsi).isLt]; omega
    rw [setRFlags_rflags]
    simp only [evalCond, computeSub, setRFlags_readReg32, BitVec.toNat_and,
      writeReg32_readReg32_ne _ (by decide : Reg64.rdx ≠ .rsi), writeReg32_readReg32_ne _ (by decide : Reg64.rax ≠ .rsi),
      writeReg32_readReg32_ne _ (by decide : Reg64.rcx ≠ .rsi), BitVec.zeroExtend, BitVec.toNat_ofNat]
    simp only [Nat.add_zero, decide_eq_false hNotLt, Bool.false_eq_true, ↓reduceIte]; dsimp [List.length]; bv_omega
  refine at_and32_imm (off := 0xc9) (nextOff := 0xcc) (bs := [0x83#8, 0xe0#8, 0x06#8]) (r := .rax) (imm := 6#64) hReal hNoExt fun _ => ?_
  refine at_cmp32_imm (off := 0xcc) (nextOff := 0xcf) (bs := [0x83#8, 0xf8#8, 0x06#8]) (r := .rax) (imm := 6#64) hReal hNoExt ?_
  have hXcr06 := xcr0_and_6 hxcr0
  cases hOsAvx : c.osAvx with
  | false =>
    refine at_jcc (off := 0xcf) (nextOff := 0x86) (bs := [0x75#8, 0xb5#8]) (cc := .ne) (disp := -0x4b#64) hReal hNoExt ?_ ?_
    · rw [hOsAvx] at hXcr06; rw [setRFlags_rflags]
      simp only [evalCond, computeSub, setRFlags_readReg32, writeReg32_readReg32_same,
        writeReg32_readReg32_ne _ (by decide : Reg64.rdx ≠ .rax), show BitVec.truncate 32 6#64 = 6#32 from rfl,
        hXcr06, Bool.false_eq_true, ↓reduceIte]
      simp [opSizeMask]; bv_omega
    refine codec_choose_ssse3_suffix hReal hNoExt hLen hCap h264 (by simp [CpuProfile.avx2Enabled, CpuProfile.avxEnabled, hOsAvx]) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [X86Regs.readReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf, RegFile.get, RegFile.set,
        computeLogicFlags, computeSub, hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']
  | true =>
    refine at_jcc (off := 0xcf) (nextOff := 0xd1) (bs := [0x75#8, 0xb5#8]) (cc := .ne) (disp := -0x4b#64) hReal hNoExt ?_ ?_
    · rw [hOsAvx] at hXcr06; rw [setRFlags_rflags]
      simp only [evalCond, computeSub, setRFlags_readReg32, writeReg32_readReg32_same,
        writeReg32_readReg32_ne _ (by decide : Reg64.rdx ≠ .rax), show BitVec.truncate 32 6#64 = 6#32 from rfl, hXcr06, ↓reduceIte]
      simp [opSizeMask]; bv_omega
    refine at_mov32_imm (off := 0xd1) (nextOff := 0xd6) (bs := [0xb8#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 7#64) hReal hNoExt ?_
    refine at_xor32_self (off := 0xd6) (nextOff := 0xd8) (bs := [0x31#8, 0xc9#8]) (r := .rcx) hReal hNoExt fun _ => ?_
    refine at_cpuid_xchg (off := 0xd8) (xchgBs := [0x48#8, 0x87#8, 0xf3#8]) (saveReg := .rsi) hReal hNoExt fun eax7 ebx7 ecx7 edx7 hag7 => ?_
    refine at_test8_imm (off := 0xe0) (nextOff := 0xe4) (bs := [0x40#8, 0xf6#8, 0xc6#8, 0x20#8]) (r8 := .sil) (imm := 0x20#64) hReal hNoExt fun _ => ?_
    have hLeaf7 : c.cpuidAgrees 7#32 0#32 eax7 ebx7 ecx7 edx7 := by
      simpa [setRFlags_readReg32, writeReg32_readReg32_same, writeReg32_readReg32_ne] using hag7
    have hSil : ((ebx7.zeroExtend 64).extractLsb' 0 8 &&& 0x20#8) = (CpuProfile.bit32 c.avx2 5).extractLsb' 0 8 := by
      have : ((ebx7.zeroExtend 64).extractLsb' 0 8 &&& 0x20#8) = (ebx7 &&& 0x20#32).extractLsb' 0 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true,
          Bool.true_and, Nat.zero_add, BitVec.getLsbD_ofNat, show i < 32 by omega, show i < 64 by omega]
      rw [this, cpuid_leaf7_avx2 hLeaf7]
    have hRegSil : ∀ (r0 : X86Regs), (((r0.writeReg32 .rsi ebx7).writeReg32 .rcx ecx7).writeReg32 .rdx edx7).readReg8 .sil =
        (ebx7.zeroExtend 64).extractLsb' 0 8 := fun r0 => by
      simp [X86Regs.readReg8, X86Regs.writeReg32, RegFile.get, RegFile.set, Reg8.toReg64, Reg8.isHigh]
    cases hAvx2 : c.avx2 with
    | false =>
      refine at_jcc (off := 0xe4) (nextOff := 0x86) (bs := [0x74#8, 0xa0#8]) (cc := .e) (disp := -0x60#64) hReal hNoExt ?_ ?_
      · rw [hAvx2] at hSil; rw [setRFlags_rflags]
        simp [evalCond, computeLogicFlags, withAf, hRegSil, hSil, CpuProfile.bit32, opSizeMask]; bv_omega
      refine codec_choose_ssse3_suffix hReal hNoExt hLen hCap h264 (by simp [CpuProfile.avx2Enabled, hAvx2]) ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [X86Regs.readReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf, RegFile.get, RegFile.set,
          computeLogicFlags, computeSub, hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']
    | true =>
      refine at_jcc (off := 0xe4) (nextOff := 0xe6) (bs := [0x74#8, 0xa0#8]) (cc := .e) (disp := -0x60#64) hReal hNoExt ?_ ?_
      · rw [hAvx2] at hSil; rw [setRFlags_rflags]
        simp [evalCond, computeLogicFlags, withAf, hRegSil, hSil, CpuProfile.bit32, opSizeMask]; bv_omega
      have hAvx2En : c.avx2Enabled = true := avx2Enabled_of_valid hValid hOsAvx hAvx2
      refine at_load_codec_pair (off := 0xe6) (decSym := "base64_stream_decode_avx2") (encSym := "base64_stream_encode_avx2") hReal hNoExt ?_
      refine codec_choose_epilogue hReal hNoExt hLen hCap h264 ?_
        (by simp [selectedEncAddr, hAvx2En, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
        (by simp [selectedDecAddr, hAvx2En, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf, RegFile.get, RegFile.set,
          computeLogicFlags, computeSub, hRdi', hRsp', hDf', hRbx', hR12', hR13', hR14', hR15', hMx', hXmm', hVh']

/-- Placement-generic `X86.Reaches` correctness proof for `codec_choose` with `flags = 0`
    (`(rsi.truncate 32 &&& 0x1ff#32) = 0#32`) over arbitrary `pl : LinkPlacement` and
    arbitrary `c : CpuProfile` satisfying `c.Valid`. -/
public theorem codec_choose_reaches
    {runCfg : RunCfg} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {c : CpuProfile} {codecPtr retAddr : BitVec 64} {oldBytes : List (BitVec 8)} {rb0 : X86Regs} {cap : Nat}
    (hLoaded : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hValid : c.Valid)
    (hRdi : rb0.readReg64 .rdi = codecPtr) (hFlags : (rb0.readReg32 .rsi &&& 0x1ff#32) = 0#32)
    (hLen : oldBytes.length = 16) (hCap : 8 ≤ cap) :
    Reaches runCfg (pl.atomAddr codec_chooseAtom.id)
      (ctx ∗ cpuOwn c ∗ regsOwn rb0 ∗ retSlot (rb0.readReg64 .rsp) retAddr ∗
        stackBytes (rb0.readReg64 .rsp) cap ∗ ptsTo codecPtr .full oldBytes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜CodecChoosePreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ retSlot (rb0.readReg64 .rsp) retAddr ∗ stackBytes (rb0.readReg64 .rsp) cap ∗ cpuOwn c ∗
        ptsTo codecPtr .full (AsmCore.leBytes64 (selectedEncAddr pl c) ++ AsmCore.leBytes64 (selectedDecAddr pl c))) := by
  let base := pl.atomAddr codec_chooseAtom.id; let rsp0 := rb0.readReg64 .rsp
  refine Reaches.mono_pre (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (ctx ∗ cpuOwn c ∗ regsOwn rb0 ∗
      retSlot rsp0 retAddr ∗ stackBytes rsp0 cap ∗ ptsTo codecPtr .full oldBytes))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (extract_pers (stackBytes_length_le rsp0 cap))))))) (by sep_perm)) ?_
  refine Reaches.pure_left fun h264 => ?_
  refine Reaches.mono_pre (P' := (∃ₛ slice, ⌜codeAtomRealizesSlice codec_chooseAtom pl slice = true⌝ ∗ X86.codeAt base slice) ∗
      (cpuOwn c ∗ regsOwn rb0 ∗ retSlot rsp0 retAddr ∗ stackBytes rsp0 cap ∗ ptsTo codecPtr .full oldBytes))
    (sepConj_mono_left _ hLoaded) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun slice => Reaches.mono_pre (P' := ⌜codeAtomRealizesSlice codec_chooseAtom pl slice = true⌝ ∗
      (X86.codeAt base slice ∗ regsOwn rb0 ∗ ptsToUninit (rsp0 - 8#64) 8 ∗
        (cpuOwn c ∗ retSlot rsp0 retAddr ∗ stackBytes (rsp0 - 8#64) (cap - 8) ∗ ptsTo codecPtr .full oldBytes)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (stackBytes_split (rsp := rsp0) hCap)))))) (by sep_perm)) ?_
  refine Reaches.pure_left fun hReal => ?_
  let codeCtx := X86.codeAt base slice
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (codeCtx ∗ (regsOwn rb0 ∗ ptsToUninit (rsp0 - 8#64) 8) ∗
      (cpuOwn c ∗ retSlot rsp0 retAddr ∗ stackBytes (rsp0 - 8#64) (cap - 8) ∗ ptsTo codecPtr .full oldBytes))) ?_
  rw [show pl.atomAddr codec_chooseAtom.id = PcAt pl 0 from (BitVec.add_zero _).symm]
  refine Reaches.step_code_in_ctx (codeAt_off hReal 0 1 [0x55#8]) (step_push_reg64 (src := .rbp) (hNoExt _) (by decide) (by decide) (by decide)) ?_
  rw [addr_add_step base (show 0 + [0x55#8].length = 1 by decide)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (codeCtx ∗ regsOwn (rb0.writeReg64 .rsp (rsp0 - 8#64)) ∗
      cpuOwn c ∗ ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗ retSlot rsp0 retAddr ∗
      stackBytes (rsp0 - 8#64) (cap - 8) ∗ ptsTo codecPtr .full oldBytes)) ?_
  refine step_mov_reg_reg (off := 1) (nextOff := 4) (bs := [0x48#8, 0x89#8, 0xe5#8]) (sz := .Q64) (dst := .rbp) (src := .rsp) hReal hNoExt ?_
  refine at_test32_imm (off := 4) (nextOff := 0xa) (bs := [0xf7#8, 0xc6#8, 0xff#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsi) (imm := 0x1ff#64) hReal hNoExt fun _ => ?_
  refine at_jcc (off := 0xa) (nextOff := 0x5f) (bs := [0x74#8, 0x53#8]) (cc := .e) (disp := 0x53#64) hReal hNoExt ?_ ?_
  · have hRsi : (((rb0.writeReg64 .rsp (rsp0 - 8#64)).writeRegSize .Q64 .rbp
        ((rb0.writeReg64 .rsp (rsp0 - 8#64)).readRegSize .Q64 .rsp)).readReg32 .rsi) = rb0.readReg32 .rsi := by
      simp [X86Regs.readReg32, X86Regs.writeRegSize, X86Regs.writeReg64, RegFile.get, RegFile.set]
    simp [evalCond, computeLogicFlags, withAf, X86Regs.setRFlags, hRsi, hFlags, opSizeMask]; bv_omega
  refine at_xor32_self (off := 0x5f) (nextOff := 0x61) (bs := [0x31#8, 0xc0#8]) (r := .rax) hReal hNoExt fun _ => ?_
  refine at_cpuid_xchg (off := 0x61) (xchgBs := [0x48#8, 0x87#8, 0xf3#8]) (saveReg := .rsi) hReal hNoExt fun eax0 _ _ _ hag0 => ?_
  have hMaxLeaf : eax0.toNat ≥ 7 := cpuid_leaf0_ge7 (by
    simpa [X86Regs.readReg32, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, X86Regs.writeRegSize, RegFile.get, RegFile.set] using hag0)
  refine at_test32_self (off := 0x69) (nextOff := 0x6b) (bs := [0x85#8, 0xc0#8]) (r := .rax) hReal hNoExt fun _ => ?_
  refine at_jcc (off := 0x6b) (nextOff := 0x6d) (bs := [0x74#8, 0x2e#8]) (cc := .e) (disp := 0x2e#64) hReal hNoExt ?_ ?_
  · have hBeq : (eax0.zeroExtend 64 &&& opSizeMask .D32 == 0#64) = false := by
      apply beq_false_of_ne; intro h0
      have h1 : (eax0.zeroExtend 64 &&& opSizeMask .D32).toNat = eax0.toNat := by
        rw [bv64_zext32_and_mask32_self, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show eax0.toNat < 2 ^ 64 by omega)]
      have h2 := congrArg BitVec.toNat h0; rw [h1] at h2; simp at h2; omega
    simp [evalCond, computeLogicFlags, withAf, X86Regs.setRFlags, X86Regs.readReg32, X86Regs.writeReg32, RegFile.get, RegFile.set, hBeq]; bv_omega
  refine step_mov_reg_reg (off := 0x6d) (nextOff := 0x6f) (bs := [0x89#8, 0xc6#8]) (sz := .D32) (dst := .rsi) (src := .rax) hReal hNoExt ?_
  refine at_xor32_self (off := 0x6f) (nextOff := 0x71) (bs := [0x31#8, 0xc9#8]) (r := .rcx) hReal hNoExt fun _ => ?_
  refine at_mov32_imm (off := 0x71) (nextOff := 0x76) (bs := [0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 1#64) hReal hNoExt ?_
  refine at_cpuid_xchg (off := 0x76) (xchgBs := [0x4c#8, 0x87#8, 0xc3#8]) (saveReg := .r8) hReal hNoExt fun eax1 ebx1 ecx1 edx1 hag1 => ?_
  refine at_test32_imm (off := 0x7e) (nextOff := 0x84) (bs := [0xf7#8, 0xc1#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8]) (r := .rcx) (imm := 0x8000000#64) hReal hNoExt fun _ => ?_
  have hBit27 := cpuid_leaf1_osxsave (show c.cpuidAgrees 1#32 0#32 eax1 ebx1 ecx1 edx1 by
    simpa [X86Regs.readReg32, X86Regs.writeReg32, X86Regs.setRFlags, RegFile.get, RegFile.set] using hag1)
  have hRdiReg : rb0.regs.rdi = codecPtr := hRdi; have hRspReg : rb0.regs.rsp = rsp0 := rfl
  have hRegEcx : ∀ (rbx0 : X86Regs), (((rbx0.writeReg32 .rcx ecx1).writeReg32 .rdx edx1).readReg32 .rcx) = ecx1 :=
    fun rbx0 => by simp [X86Regs.readReg32, X86Regs.writeReg32, RegFile.get, RegFile.set]
  cases hOsx : c.osxsave with
  | false =>
    refine at_jcc (off := 0x84) (nextOff := 0x86) (bs := [0x75#8, 0x39#8]) (cc := .ne) (disp := 0x39#64) hReal hNoExt ?_ ?_
    · have hEcx : (ecx1 &&& 0x8000000#32) = 0#32 := by rw [hBit27, hOsx]; decide
      simp [evalCond, computeLogicFlags, withAf, X86Regs.setRFlags, hRegEcx, hEcx, opSizeMask]; bv_omega
    refine codec_choose_ssse3_suffix hReal hNoExt hLen hCap h264 (by simp [CpuProfile.avx2Enabled, CpuProfile.avxEnabled, hOsx]) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf,
        X86Regs.writeRegSize, RegFile.get, RegFile.set, computeLogicFlags, hRdiReg, hRspReg]
  | true =>
    refine at_jcc (off := 0x84) (nextOff := 0xbf) (bs := [0x75#8, 0x39#8]) (cc := .ne) (disp := 0x39#64) hReal hNoExt ?_ ?_
    · have hEcx : (ecx1 &&& 0x8000000#32) = 0x8000000#32 := by rw [hBit27, hOsx]; decide
      simp [evalCond, computeLogicFlags, withAf, X86Regs.setRFlags, hRegEcx, hEcx, opSizeMask]; bv_omega
    refine codec_choose_avx2_check hReal hNoExt hValid hOsx hLen hCap h264 ?_
      (by simpa [X86Regs.readReg32, X86Regs.writeReg32, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.readRegSize, RegFile.get, RegFile.set] using hMaxLeaf)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [X86Regs.readReg64, X86Regs.writeReg64, X86Regs.writeReg32, X86Regs.setRFlags, withAf,
        X86Regs.writeRegSize, RegFile.get, RegFile.set, computeLogicFlags, hRdiReg, hRspReg]

end CaseStudies.Base64SimdX86.Proofs.CodecChoose
