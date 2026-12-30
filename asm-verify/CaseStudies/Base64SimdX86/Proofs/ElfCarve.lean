/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Top
public import CaseStudies.Base64SimdX86.Generated.Base64BinX86Placement
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Effects.SubroutineOk

import ProofLib.X86.Process.StaticCarve
import ProofLib.X86.Logic.SepProp
import ProofLib.X86.Sep.Tactics

/-!
# Static ELF Carving & `SpecsX86` Bridge (`CaseStudies.Base64SimdX86.Proofs.ElfCarve`)

Concrete static-ELF linking foundation for `CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf`:
1. Runs `elab_x86_static_carve` over `libbase64X86Bytes` and `base64BinX86StaticConfig`.
2. Constructs the parsed `ElfImage` (`base64X86Img`), proves `parseElf libbase64X86.bytes = .ok base64X86Img`,
   symbol resolution (`findSymbolAddr?` for `base64_encode` and `base64_decode`), `symAddr = atomAddr`
   identities, and `< 2 ^ 32` address bounds across all functions and data tables.
3. Defines the 16-byte global `.bss` dispatch-cache predicates (`selectedEncAddr`, `selectedDecAddr`,
   `codecStateBytes`, `codecStateSpecs`, `codecStateX86`) together with `SpecsX86` ↔ `X86.SepProp`
   bridges (`groundHoldsExact_codecState`, `groundHoldsAt_peel_codecState`, `groundHoldsAt_to_codecState`,
   `sepNoStop_codecStateX86`).
4. Proves the `.bss` initialization entailment (`elfRwInitSep base64X86Img ⊢ codecStateSpecs cpu ∗ anyHeap`).
5. Bridges `SpecsX86.ElfCodeLoaded base64X86Img m` directly to
   `X86.memPool m (elfFrozenDom base64X86Img) ⊢ |==> base64X86LoadedCtx` and exports per-atom
   context extractions and `subroutineOkCpu` lifting wrappers.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.ElfCarve

open AsmCore AsmCore.Process _root_.X86 _root_.X86.Process _root_.X86.ObjLink _root_.X86.Effects
open CaseStudies.Base64SimdX86 CaseStudies.Base64SimdX86.X86
open ProofLib.X86.ABI
open scoped _root_.X86.SepNotation

/-! ## 1. Static ELF Carving (`elab_x86_static_carve`) -/

elab_x86_static_carve base64X86Raw from libbase64X86Bytes using base64BinX86StaticConfig

/-! ## 2. Fast ELF Descriptor, Parsed Image, & Symbol Resolution -/

private def base64X86RoSeg : FastSegDesc :=
  { start := 0x200000#64, perm := Perm.ro, regionSize := 0x4000,
    fileStart := 0, fileLen := 0x4000, padLen := 0, nonAnonLen := 0x4000 }

private def base64X86RxSeg : FastSegDesc :=
  { start := 0x204000#64, perm := Perm.rx, regionSize := 0x5000,
    fileStart := 0x4000, fileLen := 0x5000, padLen := 0, nonAnonLen := 0x5000 }

private def base64X86RwSeg : FastSegDesc :=
  { start := 0x209000#64, perm := Perm.rw, regionSize := 0x1000,
    fileStart := 0, fileLen := 0, padLen := 0x1000, nonAnonLen := 0 }

private def base64X86Desc : FastElfDesc :=
  { entry := 0x2040f0#64
    phdrVaddr := 0x200040#64
    phent := 56
    phnum := 5
    segments := [base64X86RoSeg, base64X86RxSeg, base64X86RwSeg]
    brkStart := 0x20a000#64 }

set_option maxRecDepth 200000 in
private theorem base64X86_fastCheck_ok :
    FastElfCore.fastCheckElfDescFor x86ElfCfg libbase64X86Bytes base64X86Desc = true :=
  Eq.refl true

private theorem base64X86_parse_exists :
    ∃ syms, _root_.X86.Process.parseElf libbase64X86Bytes =
      .ok { base64X86Desc.toElfImage libbase64X86Bytes with symbols := syms } :=
  exists_parse_of_fastCheckDesc base64X86_fastCheck_ok

private def strToBytes (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

set_option maxRecDepth 200000 in
private theorem base64X86_sym_encode_fast :
    AtomSep.DslBridge.fastCheckSymbol libbase64X86Bytes (strToBytes "base64_encode")
      0x2040f0#64 = true :=
  Eq.refl true

set_option maxRecDepth 200000 in
private theorem base64X86_sym_decode_fast :
    AtomSep.DslBridge.fastCheckSymbol libbase64X86Bytes (strToBytes "base64_decode")
      0x2041d0#64 = true :=
  Eq.refl true

public section

/-- Parsed `ElfImage` of `CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf`. -/
noncomputable def base64X86Img : ElfImage :=
  { base64X86Desc.toElfImage libbase64X86Bytes with
    symbols := Classical.choose base64X86_parse_exists }

theorem base64X86_parse_ok :
    ∃ img,
      _root_.X86.Process.parseElf libbase64X86Bytes = .ok img ∧
      _root_.X86.Process.imageWellFormed img = true ∧
      img.entry = 0x2040f0#64 ∧
      img.phdrVaddr = 0x200040#64 ∧
      img.phent = 56 ∧
      img.phnum = 5 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  base64X86Raw_parse_ok

theorem base64X86Img_parse_ok :
    _root_.X86.Process.parseElf libbase64X86.bytes = .ok base64X86Img :=
  Classical.choose_spec base64X86_parse_exists

theorem base64X86Img_parse_bytes_ok :
    _root_.X86.Process.parseElf libbase64X86Bytes = .ok base64X86Img :=
  base64X86Img_parse_ok

theorem base64X86Img_findSymbol_encode :
    SpecsX86.findSymbolAddr? base64X86Img "base64_encode" =
      some (base64BinX86Pl.atomAddr base64_encodeAtomId) := by
  have h := AtomSep.DslBridge.findSymbolAddrFor_of_fastCheckSymbol
    base64X86Img_parse_bytes_ok base64X86_sym_encode_fast
  have hstr : String.ofList ((strToBytes "base64_encode").map (fun b => Char.ofNat b.toNat)) =
      "base64_encode" := by decide
  rw [hstr] at h
  have haddr : (0x2040f0#64 : BitVec 64) = base64BinX86Pl.atomAddr base64_encodeAtomId := by decide
  rw [← haddr]
  exact h

theorem base64X86Img_findSymbol_decode :
    SpecsX86.findSymbolAddr? base64X86Img "base64_decode" =
      some (base64BinX86Pl.atomAddr base64_decodeAtomId) := by
  have h := AtomSep.DslBridge.findSymbolAddrFor_of_fastCheckSymbol
    base64X86Img_parse_bytes_ok base64X86_sym_decode_fast
  have hstr : String.ofList ((strToBytes "base64_decode").map (fun b => Char.ofNat b.toNat)) =
      "base64_decode" := by decide
  rw [hstr] at h
  have haddr : (0x2041d0#64 : BitVec 64) = base64BinX86Pl.atomAddr base64_decodeAtomId := by decide
  rw [← haddr]
  exact h

/-! ## 3. Concrete Symbol Placement Identities & Upper-32-Bit Zero Bounds -/

theorem base64X86_symAddr_base64_encode : base64BinX86Pl.symAddr "base64_encode" = base64BinX86Pl.atomAddr base64_encodeAtomId := by decide
theorem base64X86_symAddr_base64_decode : base64BinX86Pl.symAddr "base64_decode" = base64BinX86Pl.atomAddr base64_decodeAtomId := by decide
theorem base64X86_symAddr_codec_choose : base64BinX86Pl.symAddr "codec_choose" = base64BinX86Pl.atomAddr codec_chooseAtomId := by decide
theorem base64X86_symAddr_encode_plain : base64BinX86Pl.symAddr "base64_stream_encode_plain" = base64BinX86Pl.atomAddr base64_stream_encode_plainAtomId := by decide
theorem base64X86_symAddr_decode_plain : base64BinX86Pl.symAddr "base64_stream_decode_plain" = base64BinX86Pl.atomAddr base64_stream_decode_plainAtomId := by decide
theorem base64X86_symAddr_encode_ssse3 : base64BinX86Pl.symAddr "base64_stream_encode_ssse3" = base64BinX86Pl.atomAddr base64_stream_encode_ssse3AtomId := by decide
theorem base64X86_symAddr_decode_ssse3 : base64BinX86Pl.symAddr "base64_stream_decode_ssse3" = base64BinX86Pl.atomAddr base64_stream_decode_ssse3AtomId := by decide
theorem base64X86_symAddr_encode_avx2 : base64BinX86Pl.symAddr "base64_stream_encode_avx2" = base64BinX86Pl.atomAddr base64_stream_encode_avx2AtomId := by decide
theorem base64X86_symAddr_decode_avx2 : base64BinX86Pl.symAddr "base64_stream_decode_avx2" = base64BinX86Pl.atomAddr base64_stream_decode_avx2AtomId := by decide
theorem base64X86_symAddr_stream_encode_init : base64BinX86Pl.symAddr "base64_stream_encode_init" = base64BinX86Pl.atomAddr base64_stream_encode_initAtomId := by decide
theorem base64X86_symAddr_stream_encode : base64BinX86Pl.symAddr "base64_stream_encode" = base64BinX86Pl.atomAddr base64_stream_encodeAtomId := by decide
theorem base64X86_symAddr_stream_encode_final : base64BinX86Pl.symAddr "base64_stream_encode_final" = base64BinX86Pl.atomAddr base64_stream_encode_finalAtomId := by decide
theorem base64X86_symAddr_stream_decode_init : base64BinX86Pl.symAddr "base64_stream_decode_init" = base64BinX86Pl.atomAddr base64_stream_decode_initAtomId := by decide
theorem base64X86_symAddr_stream_decode : base64BinX86Pl.symAddr "base64_stream_decode" = base64BinX86Pl.atomAddr base64_stream_decodeAtomId := by decide
theorem base64X86_symAddr_codec : base64BinX86Pl.symAddr "codec" = base64BinX86Pl.atomAddr codecAtomId := by decide
theorem base64X86_symAddr_table_enc_6bit : base64BinX86Pl.symAddr "base64_table_enc_6bit" = base64BinX86Pl.atomAddr base64_table_enc_6bitAtomId := by decide
theorem base64X86_symAddr_table_dec_8bit : base64BinX86Pl.symAddr "base64_table_dec_8bit" = base64BinX86Pl.atomAddr base64_table_dec_8bitAtomId := by decide
theorem base64X86_symAddr_table_dec_32bit_d0 : base64BinX86Pl.symAddr "base64_table_dec_32bit_d0" = base64BinX86Pl.atomAddr base64_table_dec_32bit_d0AtomId := by decide
theorem base64X86_symAddr_table_dec_32bit_d1 : base64BinX86Pl.symAddr "base64_table_dec_32bit_d1" = base64BinX86Pl.atomAddr base64_table_dec_32bit_d1AtomId := by decide
theorem base64X86_symAddr_table_dec_32bit_d2 : base64BinX86Pl.symAddr "base64_table_dec_32bit_d2" = base64BinX86Pl.atomAddr base64_table_dec_32bit_d2AtomId := by decide
theorem base64X86_symAddr_table_dec_32bit_d3 : base64BinX86Pl.symAddr "base64_table_dec_32bit_d3" = base64BinX86Pl.atomAddr base64_table_dec_32bit_d3AtomId := by decide
theorem base64X86_symAddr_table_enc_12bit : base64BinX86Pl.symAddr "base64_table_enc_12bit" = base64BinX86Pl.atomAddr base64_table_enc_12bitAtomId := by decide

theorem base64X86_symAddr_lt_2p32_base64_encode : (base64BinX86Pl.symAddr "base64_encode").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_base64_decode : (base64BinX86Pl.symAddr "base64_decode").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_codec_choose : (base64BinX86Pl.symAddr "codec_choose").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_encode_plain : (base64BinX86Pl.symAddr "base64_stream_encode_plain").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_decode_plain : (base64BinX86Pl.symAddr "base64_stream_decode_plain").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_encode_ssse3 : (base64BinX86Pl.symAddr "base64_stream_encode_ssse3").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_decode_ssse3 : (base64BinX86Pl.symAddr "base64_stream_decode_ssse3").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_encode_avx2 : (base64BinX86Pl.symAddr "base64_stream_encode_avx2").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_decode_avx2 : (base64BinX86Pl.symAddr "base64_stream_decode_avx2").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_stream_encode_init : (base64BinX86Pl.symAddr "base64_stream_encode_init").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_stream_encode : (base64BinX86Pl.symAddr "base64_stream_encode").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_stream_encode_final : (base64BinX86Pl.symAddr "base64_stream_encode_final").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_stream_decode_init : (base64BinX86Pl.symAddr "base64_stream_decode_init").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_stream_decode : (base64BinX86Pl.symAddr "base64_stream_decode").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_codec : (base64BinX86Pl.symAddr "codec").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_enc_6bit : (base64BinX86Pl.symAddr "base64_table_enc_6bit").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_dec_8bit : (base64BinX86Pl.symAddr "base64_table_dec_8bit").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_dec_32bit_d0 : (base64BinX86Pl.symAddr "base64_table_dec_32bit_d0").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_dec_32bit_d1 : (base64BinX86Pl.symAddr "base64_table_dec_32bit_d1").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_dec_32bit_d2 : (base64BinX86Pl.symAddr "base64_table_dec_32bit_d2").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_dec_32bit_d3 : (base64BinX86Pl.symAddr "base64_table_dec_32bit_d3").toNat < 2 ^ 32 := by decide
theorem base64X86_symAddr_lt_2p32_table_enc_12bit : (base64BinX86Pl.symAddr "base64_table_enc_12bit").toNat < 2 ^ 32 := by decide

theorem base64X86_codec_addr_eq : base64BinX86Pl.atomAddr codecAtomId = 0x209000#64 := by decide

/-! ## 4. Global 16-Byte `.bss` Codec State Predicates (`codecStateSpecs` / `codecStateX86`) -/

/-- Selected encoder function address chosen by `codec_choose` for `flags = 0` under `cpu`
    (definitionally equal to `CodecChoose.selectedEncAddr`). -/
@[expose] def selectedEncAddr (pl : LinkPlacement) (cpu : _root_.X86.CpuProfile) : BitVec 64 :=
  if cpu.avx2Enabled then pl.symAddr "base64_stream_encode_avx2"
  else if cpu.ssse3 then pl.symAddr "base64_stream_encode_ssse3"
  else pl.symAddr "base64_stream_encode_plain"

/-- Selected decoder function address chosen by `codec_choose` for `flags = 0` under `cpu`
    (definitionally equal to `CodecChoose.selectedDecAddr`). -/
@[expose] def selectedDecAddr (pl : LinkPlacement) (cpu : _root_.X86.CpuProfile) : BitVec 64 :=
  if cpu.avx2Enabled then pl.symAddr "base64_stream_decode_avx2"
  else if cpu.ssse3 then pl.symAddr "base64_stream_decode_ssse3"
  else pl.symAddr "base64_stream_decode_plain"

/-- Valid byte states of the 16-byte global `.bss` `codec` dispatch cache: either still
    zero-initialized (`List.replicate 16 0#8`) or populated with the little-endian `(enc, dec)`
    function pointers selected for `cpu`. -/
@[expose] def codecStateBytes (pl : LinkPlacement) (cpu : _root_.X86.CpuProfile)
    (bs : List (BitVec 8)) : Prop :=
  bs = List.replicate 16 0#8 ∨
  bs = AsmCore.leBytes64 (selectedEncAddr pl cpu) ++ AsmCore.leBytes64 (selectedDecAddr pl cpu)

theorem codecStateBytes_length {pl : LinkPlacement} {cpu : _root_.X86.CpuProfile}
    {bs : List (BitVec 8)} (h : codecStateBytes pl cpu bs) : bs.length = 16 := by
  rcases h with rfl | rfl
  · decide
  · simp [AsmCore.leBytes64]

theorem selectedEncAddr_ne_zero (cpu : _root_.X86.CpuProfile) :
    selectedEncAddr base64BinX86Pl cpu ≠ 0#64 := by
  unfold selectedEncAddr
  split
  · decide
  · split <;> decide

theorem selectedDecAddr_ne_zero (cpu : _root_.X86.CpuProfile) :
    selectedDecAddr base64BinX86Pl cpu ≠ 0#64 := by
  unfold selectedDecAddr
  split
  · decide
  · split <;> decide

/-- Trusted `SpecsX86.SepProp` invariant for the global 16-byte `.bss` `codec` dispatch cache
    instantiated at `base64BinX86Pl`. -/
@[expose] def codecStateSpecs (cpu : _root_.X86.CpuProfile) : SpecsX86.SepProp :=
  SpecsX86.SepProp.sepExists fun bs =>
    SpecsX86.SepProp.sepConj (SpecsX86.SepProp.pure (codecStateBytes base64BinX86Pl cpu bs))
      (SpecsX86.pointsToBytes (base64BinX86Pl.atomAddr codecAtomId) bs)

/-- Untrusted `X86.SepProp` counterpart of `codecStateSpecs`, parameterized over abstract
    `pl : LinkPlacement`. -/
@[expose] def codecStateX86 (pl : LinkPlacement) (cpu : _root_.X86.CpuProfile) : _root_.X86.SepProp :=
  _root_.X86.sepExists fun bs =>
    _root_.X86.sepConj (_root_.X86.pure (codecStateBytes pl cpu bs))
      (_root_.X86.ptsTo (pl.atomAddr codecAtomId) .full bs)

instance sepNoStop_codecStateX86 (pl : LinkPlacement) (cpu : _root_.X86.CpuProfile) :
    _root_.X86.SepNoStop (codecStateX86 pl cpu) := by
  unfold codecStateX86
  infer_instance

theorem groundHoldsExact_codecState {cpu : _root_.X86.CpuProfile} {h : SpecsX86.Heap}
    (hh : (codecStateSpecs cpu).holds h) :
    _root_.X86.GroundHoldsExact (toGroundHeap h) (codecStateX86 base64BinX86Pl cpu) := by
  refine groundHoldsExact_sepExists (fun bs hx hbx => ?_) hh
  rcases hbx with ⟨h1, h2, _, rfl, ⟨rfl, hpure⟩, hpts⟩
  have h12 : SpecsX86.Heap.union SpecsX86.Heap.empty h2 = h2 := by
    rcases h2 with ⟨p, au, fr⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
  rw [h12]
  have hlen : bs.length ≤ 2 ^ 64 := by rw [codecStateBytes_length hpure]; decide
  have hex := groundHoldsExact_pointsToBytes hlen hpts
  exact hex.entails (_root_.X86.pure_sepConj_intro_left hpure _root_.X86.Entails.rfl)

theorem groundHoldsAt_peel_codecState {sf : _root_.X86.State} {h : AtomSep.GroundHeap}
    {cpu : _root_.X86.CpuProfile} {P2 : _root_.X86.SepProp}
    (hp : _root_.X86.GroundHoldsAt sf h (codecStateX86 base64BinX86Pl cpu ∗ P2)) :
    ∃ h1 h2 : AtomSep.GroundHeap,
      h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧
      (codecStateSpecs cpu).holds (ofGroundHeap h1) ∧
      _root_.X86.GroundHoldsAt sf h2 P2 := by
  obtain ⟨bs, hp1⟩ := groundHoldsAt_peel_sepExists hp
  have hp2 : _root_.X86.GroundHoldsAt sf h
      (_root_.X86.sepConj (_root_.X86.pure (codecStateBytes base64BinX86Pl cpu bs))
        (_root_.X86.sepConj (_root_.X86.ptsTo (base64BinX86Pl.atomAddr codecAtomId) .full bs) P2)) :=
    hp1.entails (by rw [_root_.X86.sepConj_assoc]; exact _root_.X86.Entails.rfl)
  obtain ⟨hbytes, hp3⟩ := groundHoldsAt_peel_pure hp2
  have hlen : bs.length ≤ 2 ^ 64 := by rw [codecStateBytes_length hbytes]; decide
  obtain ⟨h1, h2, hd, hsub, hpts, hP2⟩ := groundHoldsAt_peel_ptsToBytes hlen hp3
  refine ⟨h1, h2, hd, hsub, ⟨bs, SpecsX86.Heap.empty, ofGroundHeap h1, ?_, ?_, ⟨rfl, hbytes⟩, hpts⟩, hP2⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ hc => by rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0⟩
  · rcases ofGroundHeap h1 with ⟨p, au, fr⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]

theorem groundHoldsAt_to_codecState {sf : _root_.X86.State} {h : AtomSep.GroundHeap}
    {cpu : _root_.X86.CpuProfile}
    (hp : _root_.X86.GroundHoldsAt sf h (codecStateX86 base64BinX86Pl cpu)) :
    ∃ h1 : AtomSep.GroundHeap, h1.Sub h ∧
      (codecStateSpecs cpu).holds (ofGroundHeap h1) := by
  have hp' : _root_.X86.GroundHoldsAt sf h (codecStateX86 base64BinX86Pl cpu ∗ _root_.X86.emp) :=
    hp.entails (by rw [_root_.X86.sepConj_emp]; exact _root_.X86.Entails.rfl)
  obtain ⟨h1, h2, _, hsub, hcs, _⟩ := groundHoldsAt_peel_codecState hp'
  exact ⟨h1, groundHeap_sub_trans (by
    refine ⟨fun a c hc => ?_, fun γ m hm => ?_, fun γ k v hv => ?_⟩
    · simp only [AtomSep.GroundHeap.union, hc]; exact Or.inl trivial
    · simp only [AtomSep.GroundHeap.union, hm]
    · simp only [AtomSep.GroundHeap.union, hv]) hsub, hcs⟩

end

/-! ## 5. `.bss` Initialization Entailment (`elfRwInitSep base64X86Img ⊢ codecStateSpecs cpu ∗ anyHeap`) -/

private theorem specsHeap_empty_disjoint_left (h : SpecsX86.Heap) :
    SpecsX86.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ _ _ hc => by rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ <;> cases h0⟩

private theorem specsHeap_empty_union_left (h : SpecsX86.Heap) :
    SpecsX86.Heap.empty.union h = h := by
  rcases h with ⟨p, au, fr⟩
  simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]

private theorem specsHeap_union_assoc (h1 h2 h3 : SpecsX86.Heap) :
    (h1.union h2).union h3 = h1.union (h2.union h3) := by
  rcases h1 with ⟨p1, a1, f1⟩
  rcases h2 with ⟨p2, a2, f2⟩
  rcases h3 with ⟨p3, a3, f3⟩
  simp only [SpecsX86.Heap.union]
  congr 1
  · funext x; cases p1 x <;> rfl
  · funext x; cases a1 x <;> rfl
  · funext x y; cases f1 x y <;> rfl

private theorem specsHeap_disjoint_union_left {h1 h2 h3 : SpecsX86.Heap}
    (h13 : h1.Disjoint h3) (h23 : h2.Disjoint h3) :
    (h1.union h2).Disjoint h3 := by
  rcases h13 with ⟨p13, a13, f13, c13⟩
  rcases h23 with ⟨p23, a23, f23, c23⟩
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hc => ?_⟩
  · simp only [SpecsX86.Heap.union]
    cases h1p : h1.phys a with
    | none => exact p23 a
    | some c =>
      rcases p13 a with h1n | h3n
      · rw [h1p] at h1n; cases h1n
      · rcases h3n with h3n | ⟨b, h1r, h3r⟩
        · exact Or.inr (Or.inl h3n)
        · rw [h1p] at h1r; injection h1r with hc'; subst hc'
          exact Or.inr (Or.inr ⟨b, rfl, h3r⟩)
  · simp only [SpecsX86.Heap.union]
    cases h1a : h1.auth γ with
    | none => exact a23 γ
    | some _ =>
      rcases a13 γ with h1n | h3n
      · rw [h1a] at h1n; cases h1n
      · exact Or.inr h3n
  · simp only [SpecsX86.Heap.union]
    cases h1f : h1.frag γ k with
    | none => exact f23 γ k
    | some _ =>
      rcases f13 γ k with h1n | h3n
      · rw [h1f] at h1n; cases h1n
      · exact Or.inr h3n
  · simp only [SpecsX86.Heap.union] at hc
    rcases hc with ⟨hu, hf3⟩ | ⟨ha3, hu⟩
    · cases h1a : h1.auth γ with
      | none => rw [h1a] at hu; exact c23 γ m k v (Or.inl ⟨hu, hf3⟩)
      | some m1 =>
        rw [h1a] at hu; injection hu with hm; subst hm
        exact c13 γ m1 k v (Or.inl ⟨h1a, hf3⟩)
    · cases h1f : h1.frag γ k with
      | none => rw [h1f] at hu; exact c23 γ m k v (Or.inr ⟨ha3, hu⟩)
      | some v1 =>
        rw [h1f] at hu; injection hu with hv; subst hv
        exact c13 γ m k v1 (Or.inr ⟨ha3, h1f⟩)

private theorem specsHeap_disjoint_of_union_right {h1 h2 h3 : SpecsX86.Heap}
    (hd : h1.Disjoint (h2.union h3)) (h23 : h2.Disjoint h3) :
    h1.Disjoint h2 ∧ h1.Disjoint h3 := by
  rcases hd with ⟨hp, ha, hf, hc⟩
  rcases h23 with ⟨p23, a23, f23, _⟩
  constructor
  · refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · rcases hp a with h1n | h23p
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23p
        cases h2a : h2.phys a with
        | none => exact Or.inr (Or.inl rfl)
        | some c =>
          rw [h2a] at h23p
          rcases h23p with hn | ⟨b, h1r, h2r⟩
          · cases hn
          · exact Or.inr (Or.inr ⟨b, h1r, h2r⟩)
    · rcases ha γ with h1n | h23a
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23a
        cases h2a : h2.auth γ with
        | none => exact Or.inr rfl
        | some _ => rw [h2a] at h23a; cases h23a
    · rcases hf γ k with h1n | h23f
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23f
        cases h2f : h2.frag γ k with
        | none => exact Or.inr rfl
        | some _ => rw [h2f] at h23f; cases h23f
    · rcases h with ⟨ha1, hf2⟩ | ⟨ha2, hf1⟩
      · exact hc γ m k v (Or.inl ⟨ha1, by simp [SpecsX86.Heap.union, hf2]⟩)
      · exact hc γ m k v (Or.inr ⟨by simp [SpecsX86.Heap.union, ha2], hf1⟩)
  · refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v h => ?_⟩
    · rcases hp a with h1n | h23p
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23p
        cases h2a : h2.phys a with
        | none => rw [h2a] at h23p; exact Or.inr h23p
        | some c =>
          rw [h2a] at h23p
          rcases h23p with hn | ⟨b, h1r, h2r⟩
          · cases hn
          · injection h2r with hc2; subst hc2
            rcases p23 a with h2n | h3p
            · rw [h2a] at h2n; cases h2n
            · rcases h3p with h3n | ⟨b', h2r', h3r'⟩
              · exact Or.inr (Or.inl h3n)
              · rw [h2a] at h2r'; injection h2r' with hro; injection hro with hb; subst hb
                exact Or.inr (Or.inr ⟨b, h1r, h3r'⟩)
    · rcases ha γ with h1n | h23a
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23a
        cases h2a : h2.auth γ with
        | none => rw [h2a] at h23a; exact Or.inr h23a
        | some _ => rw [h2a] at h23a; cases h23a
    · rcases hf γ k with h1n | h23f
      · exact Or.inl h1n
      · simp only [SpecsX86.Heap.union] at h23f
        cases h2f : h2.frag γ k with
        | none => rw [h2f] at h23f; exact Or.inr h23f
        | some _ => rw [h2f] at h23f; cases h23f
    · rcases h with ⟨ha1, hf3⟩ | ⟨ha3, hf1⟩
      · have h2fn : h2.frag γ k = none := by
          rcases f23 γ k with h2n | h3n
          · exact h2n
          · rw [hf3] at h3n; cases h3n
        exact hc γ m k v (Or.inl ⟨ha1, by simp [SpecsX86.Heap.union, h2fn, hf3]⟩)
      · have h2an : h2.auth γ = none := by
          rcases a23 γ with h2n | h3n
          · exact h2n
          · rw [ha3] at h3n; cases h3n
        exact hc γ m k v (Or.inr ⟨by simp [SpecsX86.Heap.union, h2an, ha3], hf1⟩)

private theorem specs_pointsToBytes_append :
    ∀ (bs1 bs2 : List (BitVec 8)) (a : BitVec 64) (h : SpecsX86.Heap),
      (SpecsX86.pointsToBytes a (bs1 ++ bs2)).holds h →
      (SpecsX86.SepProp.sepConj (SpecsX86.pointsToBytes a bs1)
        (SpecsX86.pointsToBytes (a + BitVec.ofNat 64 bs1.length) bs2)).holds h
  | [], bs2, a, h, hh => by
    have h0 : a + BitVec.ofNat 64 0 = a := by simp
    rw [List.nil_append] at hh
    rw [List.length_nil, h0]
    exact ⟨SpecsX86.Heap.empty, h, specsHeap_empty_disjoint_left h,
      specsHeap_empty_union_left h, rfl, hh⟩
  | b :: bs1, bs2, a, h, hh => by
    rw [List.cons_append] at hh
    rcases hh with ⟨hb, hrest, hdb, rfl, hhb, hhrest⟩
    obtain ⟨h1, h2, hd12, rfl, hh1, hh2⟩ := specs_pointsToBytes_append bs1 bs2 (a + 1#64) hrest hhrest
    have haddr : a + 1#64 + BitVec.ofNat 64 bs1.length = a + BitVec.ofNat 64 (bs1.length + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [List.length_cons, ← haddr]
    obtain ⟨hdb1, hdb2⟩ := specsHeap_disjoint_of_union_right hdb hd12
    refine ⟨hb.union h1, h2, specsHeap_disjoint_union_left hdb2 hd12,
      (specsHeap_union_assoc hb h1 h2).symm, ⟨hb, h1, hdb1, rfl, hhb, hh1⟩, hh2⟩

private theorem replicate_append_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x :=
  List.ext_getElem (by simp) fun i hi1 hi2 => by
    simp only [List.getElem_replicate, List.getElem_append, List.length_replicate]
    split <;> simp

private theorem fastSeg_bss_toBytes (bytes : List (BitVec 8)) :
    base64X86RwSeg.toBytes bytes = List.replicate 16 0#8 ++ List.replicate 4080 0#8 := by
  rw [FastSegDesc.toBytes_eq_append]
  dsimp only [base64X86RwSeg]
  simp only [List.take_zero, List.nil_append]
  rw [show (0x1000 : Nat) = 16 + 4080 from rfl]
  exact replicate_append_eq 16 4080 0#8

private theorem elfRwInitSep_3segs {img : ElfImage} {r0 r1 r2 : AsmCore.Snapshot.Region}
    (hsegs : img.segments = [r0, r1, r2])
    (h0 : (r0.perm == Perm.rw) = false)
    (h1 : (r1.perm == Perm.rw) = false)
    (h2 : (r2.perm == Perm.rw) = true) :
    elfRwInitSep img =
      SpecsX86.SepProp.sepConj (SpecsX86.pointsToBytes r2.start r2.bytes) SpecsX86.SepProp.emp := by
  unfold elfRwInitSep
  rw [hsegs]
  simp only [List.foldr, h0, h1, h2, Bool.false_eq_true, ↓reduceIte]

public section

/-- The initial writable `.bss` of `libbase64_x86_64.elf` (`0x209000`, 4096 zero bytes)
    establishes `codecStateSpecs cpu ∗ SpecsX86.SepProp.anyHeap` for every `cpu` (in particular
    every `cpu.Valid`). -/
theorem base64X86_elfRwInitSep_entails_codecState (cpu : _root_.X86.CpuProfile) :
    SpecsX86.SepProp.Entails (elfRwInitSep base64X86Img)
      (SpecsX86.SepProp.sepConj (codecStateSpecs cpu) SpecsX86.SepProp.anyHeap) := by
  intro h hh
  have heq := elfRwInitSep_3segs (img := base64X86Img)
    (r0 := base64X86RoSeg.toRegion libbase64X86Bytes)
    (r1 := base64X86RxSeg.toRegion libbase64X86Bytes)
    (r2 := base64X86RwSeg.toRegion libbase64X86Bytes)
    rfl rfl rfl rfl
  rw [heq] at hh
  have hstart : (base64X86RwSeg.toRegion libbase64X86Bytes).start = 0x209000#64 := rfl
  have hbytes : (base64X86RwSeg.toRegion libbase64X86Bytes).bytes =
      List.replicate 16 0#8 ++ List.replicate 4080 0#8 :=
    fastSeg_bss_toBytes libbase64X86Bytes
  rw [hstart, hbytes] at hh
  rcases hh with ⟨hrw, hemp, hd, rfl, hpts, rfl⟩
  have hrw' := specs_pointsToBytes_append (List.replicate 16 0#8) (List.replicate 4080 0#8)
    0x209000#64 hrw hpts
  rcases hrw' with ⟨h16, htail, hd16, rfl, hpts16, _⟩
  have htail_emp : htail.union SpecsX86.Heap.empty = htail := by
    rcases htail with ⟨p, au, fr⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
    congr 1 <;> funext x
    · cases p x <;> rfl
    · cases au x <;> rfl
    · funext y; cases fr x y <;> rfl
  have hu : (h16.union htail).union SpecsX86.Heap.empty = h16.union htail := by
    rw [specsHeap_union_assoc, htail_emp]
  rw [hu]
  refine ⟨h16, htail, hd16, rfl, ?_, trivial⟩
  refine ⟨List.replicate 16 0#8, SpecsX86.Heap.empty, h16, specsHeap_empty_disjoint_left h16,
    specsHeap_empty_union_left h16, ⟨rfl, Or.inl rfl⟩, ?_⟩
  rw [base64X86_codec_addr_eq]
  exact hpts16

theorem base64X86_elfRwInitSep_entails_codecState_valid :
    ∀ cpu : _root_.X86.CpuProfile, cpu.Valid →
      SpecsX86.SepProp.Entails (elfRwInitSep base64X86Img)
        (SpecsX86.SepProp.sepConj (codecStateSpecs cpu) SpecsX86.SepProp.anyHeap) :=
  fun cpu _ => base64X86_elfRwInitSep_entails_codecState cpu

end

/-! ## 6. `ElfCodeLoaded base64X86Img m` → `base64X86LoadedCtx` Bridge -/

private noncomputable def base64X86RoBytes : List (BitVec 8) :=
  base64X86RoSeg.toBytes libbase64X86Bytes

private noncomputable def base64X86RxBytes : List (BitVec 8) :=
  base64X86RxSeg.toBytes libbase64X86Bytes

private theorem base64X86RoSeg_valid :
    base64X86RoSeg.ValidFor libbase64X86Bytes.length :=
  FastSegDesc.validFor_of_fastCheckDesc base64X86_fastCheck_ok (by simp [base64X86Desc])

private theorem base64X86RxSeg_valid :
    base64X86RxSeg.ValidFor libbase64X86Bytes.length :=
  FastSegDesc.validFor_of_fastCheckDesc base64X86_fastCheck_ok (by simp [base64X86Desc])

private theorem base64X86RoBytes_length : base64X86RoBytes.length = 0x4000 :=
  FastSegDesc.toBytes_length base64X86RoSeg_valid

private theorem base64X86RxBytes_length : base64X86RxBytes.length = 0x5000 :=
  FastSegDesc.toBytes_length base64X86RxSeg_valid

private theorem fastSeg_toBytes_subslice (bytes : List (BitVec 8))
    {start : BitVec 64} {perm : Perm} {regionSize fileStart fileLen nonAnonLen off size : Nat}
    (hfit : off + size ≤ fileLen) :
    ((({ start, perm, regionSize, fileStart, fileLen, padLen := 0, nonAnonLen } :
        FastSegDesc).toBytes bytes).drop off).take size =
      (bytes.drop (fileStart + off)).take size := by
  rw [FastSegDesc.toBytes_eq_append]
  simp only [List.replicate_zero, List.append_nil, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega), Nat.add_comm]

private theorem base64X86RoBytes_subslice {off size : Nat} (hfit : off + size ≤ 0x4000) :
    (base64X86RoBytes.drop off).take size = (libbase64X86Bytes.drop off).take size := by
  have h := fastSeg_toBytes_subslice libbase64X86Bytes (start := 0x200000#64) (perm := Perm.ro)
    (regionSize := 0x4000) (fileStart := 0) (fileLen := 0x4000) (nonAnonLen := 0x4000) hfit
  rw [Nat.zero_add] at h
  exact h

private theorem base64X86RxBytes_subslice {off size : Nat} (hfit : off + size ≤ 0x5000) :
    (base64X86RxBytes.drop off).take size = (libbase64X86Bytes.drop (0x4000 + off)).take size :=
  fastSeg_toBytes_subslice libbase64X86Bytes (start := 0x204000#64) (perm := Perm.rx)
    (regionSize := 0x5000) (fileStart := 0x4000) (fileLen := 0x5000) (nonAnonLen := 0x5000) hfit

private noncomputable def base64X86FrozenSegs : _root_.X86.SepProp :=
  _root_.X86.ptsTo 0x200000#64 .discarded base64X86RoBytes ∗
  _root_.X86.codeAt 0x204000#64 base64X86RxBytes

private instance instSepPersistentFrozenSegs : _root_.X86.SepPersistent base64X86FrozenSegs := by
  unfold base64X86FrozenSegs
  infer_instance

private theorem elfCodeLoaded_memPool_to_frozenSegs_gen
    (bytes : List (BitVec 8)) (syms : List (String × BitVec 64)) (m : _root_.X86.Memory)
    (hroLen : (base64X86RoSeg.toBytes bytes).length = 0x4000)
    (hrxLen : (base64X86RxSeg.toBytes bytes).length = 0x5000)
    (hcode : SpecsX86.ElfCodeLoaded { base64X86Desc.toElfImage bytes with symbols := syms } m) :
    _root_.X86.memPool m (elfFrozenDom { base64X86Desc.toElfImage bytes with symbols := syms }) ⊢
      (_root_.X86.ptsTo 0x200000#64 .discarded (base64X86RoSeg.toBytes bytes) ∗
       _root_.X86.codeAt 0x204000#64 (base64X86RxSeg.toBytes bytes)) := by
  let roDom : BitVec 64 → Bool := fun a => decide ((a - 0x200000#64).toNat < 0x4000)
  let rxDom : BitVec 64 → Bool := fun a => decide ((a - 0x204000#64).toNat < 0x5000)
  have hdom : elfFrozenDom { base64X86Desc.toElfImage bytes with symbols := syms } =
      fun a => roDom a || rxDom a := by
    funext a
    unfold elfFrozenDom base64X86Desc FastElfDesc.toElfImage
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false,
      FastSegDesc.toRegion]
    rw [hroLen, hrxLen]
    have hp1 : (base64X86RoSeg.perm == Perm.rx || base64X86RoSeg.perm == Perm.ro) = true := rfl
    have hp2 : (base64X86RxSeg.perm == Perm.rx || base64X86RxSeg.perm == Perm.ro) = true := rfl
    have hp3 : (base64X86RwSeg.perm == Perm.rx || base64X86RwSeg.perm == Perm.ro) = false := rfl
    rw [hp1, hp2, hp3]
    simp only [Bool.true_and, Bool.false_and, Bool.or_false]
    rfl
  have hdisj : ∀ a, !(roDom a && rxDom a) = true := by
    intro a
    cases h1 : roDom a
    · rfl
    · cases h2 : rxDom a
      · rfl
      · exfalso
        have h1' : (a - 0x200000#64).toNat < 0x4000 := by simpa [roDom] using h1
        have h2' : (a - 0x204000#64).toNat < 0x5000 := by simpa [rxDom] using h2
        bv_omega
  rw [hdom, _root_.X86.memPool_disjoint m hdisj]
  have hroMem : base64X86RoSeg.toRegion bytes ∈
      ({ base64X86Desc.toElfImage bytes with symbols := syms } : ElfImage).segments :=
    List.mem_cons_self ..
  have hrxMem : base64X86RxSeg.toRegion bytes ∈
      ({ base64X86Desc.toElfImage bytes with symbols := syms } : ElfImage).segments :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hroRange : _root_.X86.memPool m roDom =
      _root_.X86.ptsTo 0x200000#64 .discarded (base64X86RoSeg.toBytes bytes) := by
    have h := _root_.X86.memPool_range_ro m 0x200000#64 (base64X86RoSeg.toBytes bytes)
      (by rw [hroLen]; decide) (fun i hi => hcode _ hroMem (Or.inr rfl) i hi)
    rw [hroLen] at h
    exact h
  have hrxRange : _root_.X86.memPool m rxDom =
      (_root_.X86.codeAt 0x204000#64 (base64X86RxSeg.toBytes bytes) ∗
       _root_.X86.ptsTo 0x204000#64 .discarded (base64X86RxSeg.toBytes bytes)) := by
    have h := _root_.X86.memPool_range_rx m 0x204000#64 (base64X86RxSeg.toBytes bytes)
      (by rw [hrxLen]; decide) (fun i hi => hcode _ hrxMem (Or.inl rfl) i hi)
    rw [hrxLen] at h
    exact h
  rw [hroRange, hrxRange]
  exact _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_elim_left _ _)

private theorem elfCodeLoaded_memPool_to_frozenSegs (m : _root_.X86.Memory)
    (hcode : SpecsX86.ElfCodeLoaded base64X86Img m) :
    _root_.X86.memPool m (elfFrozenDom base64X86Img) ⊢ base64X86FrozenSegs :=
  elfCodeLoaded_memPool_to_frozenSegs_gen libbase64X86Bytes
    (Classical.choose base64X86_parse_exists) m
    base64X86RoBytes_length base64X86RxBytes_length hcode

private theorem frozenSegs_entails_rawRo {off size : Nat} {vaddr : BitVec 64} {slice : List (BitVec 8)}
    (haddr : vaddr = 0x200000#64 + BitVec.ofNat 64 off)
    (hfit : off + size ≤ 0x4000)
    (hslice : slice = (libbase64X86Bytes.drop off).take size) :
    base64X86FrozenSegs ⊢ _root_.X86.ptsTo vaddr .discarded slice := by
  refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
  have h := _root_.X86.ptsTo_subslice_discarded (addr := 0x200000#64) (bs := base64X86RoBytes)
    (off := off) (len := size) (by rw [base64X86RoBytes_length]; exact hfit)
  rw [base64X86RoBytes_subslice hfit, ← hslice, ← haddr] at h
  exact h

private theorem frozenSegs_entails_roData {off size : Nat} {atom : ObjDataAtom} {slice : List (BitVec 8)}
    (haddr : base64BinX86Pl.atomAddr atom.id = 0x200000#64 + BitVec.ofNat 64 off)
    (hfit : off + size ≤ 0x4000)
    (hslice : slice = (libbase64X86Bytes.drop off).take size)
    (hreal : dataAtomRealizesSlice atom base64BinX86Pl slice = true) :
    base64X86FrozenSegs ⊢ RODataAtomLoaded atom base64BinX86Pl := by
  have hpts := frozenSegs_entails_rawRo haddr hfit hslice
  unfold RODataAtomLoaded AtomSep.ObjLink.RODataAtomLoadedG
  refine _root_.X86.Entails.trans hpts ?_
  refine _root_.X86.Entails.trans (_root_.X86.pure_sepConj_intro_left hreal _root_.X86.Entails.rfl) ?_
  exact _root_.X86.sepExists_intro
    (fun s => ⌜dataAtomRealizesSlice atom base64BinX86Pl s = true⌝ ∗
      _root_.X86.ptsTo (base64BinX86Pl.atomAddr atom.id) .discarded s) slice

private theorem frozenSegs_entails_code {fileOff size : Nat} {atom : CodeAtom} {slice : List (BitVec 8)}
    (hlo : 0x4000 ≤ fileOff)
    (haddr : base64BinX86Pl.atomAddr atom.id = 0x204000#64 + BitVec.ofNat 64 (fileOff - 0x4000))
    (hfit : (fileOff - 0x4000) + size ≤ 0x5000)
    (hslice : slice = (libbase64X86Bytes.drop fileOff).take size)
    (hreal : codeAtomRealizesSlice atom base64BinX86Pl slice = true) :
    base64X86FrozenSegs ⊢ CodeAtomLoaded atom base64BinX86Pl := by
  refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) ?_
  have h := _root_.X86.ObjLink.codeAt_subslice (base := 0x204000#64) (bs := base64X86RxBytes)
    (off := fileOff - 0x4000) (len := size)
    (by rw [base64X86RxBytes_length]; exact hfit)
    (by rw [base64X86RxBytes_length]; decide)
  rw [base64X86RxBytes_subslice hfit, Nat.add_sub_of_le hlo, ← hslice, ← haddr] at h
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine _root_.X86.Entails.trans h ?_
  refine _root_.X86.Entails.trans (_root_.X86.pure_sepConj_intro_left hreal _root_.X86.Entails.rfl) ?_
  exact _root_.X86.sepExists_intro
    (fun s => ⌜codeAtomRealizesSlice atom base64BinX86Pl s = true⌝ ∗
      _root_.X86.codeAt (base64BinX86Pl.atomAddr atom.id) s) slice

private inductive FrozenAtomSpec where
  | rawRo (off size : Nat) (vaddr : BitVec 64) (slice : List (BitVec 8))
      (haddr : vaddr = 0x200000#64 + BitVec.ofNat 64 off) (hfit : off + size ≤ 0x4000)
  | roData (off size : Nat) (atom : ObjDataAtom) (slice : List (BitVec 8))
      (haddr : base64BinX86Pl.atomAddr atom.id = 0x200000#64 + BitVec.ofNat 64 off)
      (hfit : off + size ≤ 0x4000)
      (hreal : dataAtomRealizesSlice atom base64BinX86Pl slice = true)
  | code (fileOff size : Nat) (atom : CodeAtom) (slice : List (BitVec 8))
      (hlo : 0x4000 ≤ fileOff)
      (haddr : base64BinX86Pl.atomAddr atom.id = 0x204000#64 + BitVec.ofNat 64 (fileOff - 0x4000))
      (hfit : (fileOff - 0x4000) + size ≤ 0x5000)
      (hreal : codeAtomRealizesSlice atom base64BinX86Pl slice = true)

private def FrozenAtomSpec.toSep : FrozenAtomSpec → _root_.X86.SepProp
  | .rawRo _ _ vaddr slice _ _ => _root_.X86.ptsTo vaddr .discarded slice
  | .roData _ _ atom _ _ _ _ => RODataAtomLoaded atom base64BinX86Pl
  | .code _ _ atom _ _ _ _ _ => CodeAtomLoaded atom base64BinX86Pl

private def FrozenAtomSpec.toLeaf : FrozenAtomSpec → SliceTree
  | .rawRo off size _ slice _ _ => .leaf off size slice
  | .roData off size _ slice _ _ _ => .leaf off size slice
  | .code fileOff size _ slice _ _ _ _ => .leaf fileOff size slice

private def frozenSpecsToSliceTree : List FrozenAtomSpec → SliceTree
  | [] => .empty
  | e :: rest => .node e.toLeaf (frozenSpecsToSliceTree rest)

private theorem frozenSegs_entails_spec (e : FrozenAtomSpec)
    (hm : FastElfCore.AllSlicesMatch libbase64X86Bytes e.toLeaf) :
    base64X86FrozenSegs ⊢ e.toSep := by
  cases e with
  | rawRo off size vaddr slice haddr hfit =>
    exact frozenSegs_entails_rawRo haddr hfit hm.2
  | roData off size atom slice haddr hfit hreal =>
    exact frozenSegs_entails_roData haddr hfit hm.2 hreal
  | code fileOff size atom slice hlo haddr hfit hreal =>
    exact frozenSegs_entails_code hlo haddr hfit hm.2 hreal

private theorem frozenSegs_entails_mem :
    ∀ (xs : List FrozenAtomSpec),
      FastElfCore.AllSlicesMatch libbase64X86Bytes (frozenSpecsToSliceTree xs) →
      ∀ P ∈ xs.map FrozenAtomSpec.toSep, base64X86FrozenSegs ⊢ P
  | [], _, _, hmem => by cases hmem
  | e :: rest, hm, P, hmem => by
    rw [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact frozenSegs_entails_spec e hm.left
    · exact frozenSegs_entails_mem rest hm.right P hrest

private theorem roDataRealizes_of_checkPhdr {hdrBytes slice : List (BitVec 8)} {off : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (h : checkPhdrSliceRODataAtom hdrBytes off atom pl slice = true) :
    dataAtomRealizesSlice atom pl slice = true :=
  (Bool.and_eq_true_iff.mp h).2

private theorem codeRealizes_of_checkPhdr {hdrBytes slice : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    (h : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true :=
  (Bool.and_eq_true_iff.mp h).2

private noncomputable def mkRoSpec (off size : Nat) (atom : ObjDataAtom) (slice : List (BitVec 8))
    (hcheck : checkPhdrSliceRODataAtom base64BinX86HdrBytes off atom base64BinX86Pl slice = true)
    (haddr : base64BinX86Pl.atomAddr atom.id = 0x200000#64 + BitVec.ofNat 64 off := by decide)
    (hfit : off + size ≤ 0x4000 := by decide) : FrozenAtomSpec :=
  .roData off size atom slice haddr hfit (roDataRealizes_of_checkPhdr hcheck)

private noncomputable def mkCodeSpec (fileOff size : Nat) (atom : CodeAtom) (slice : List (BitVec 8))
    (hcheck : checkPhdrSliceCodeAtom base64BinX86HdrBytes fileOff atom base64BinX86Pl slice = true)
    (hlo : 0x4000 ≤ fileOff := by decide)
    (haddr : base64BinX86Pl.atomAddr atom.id =
      0x204000#64 + BitVec.ofNat 64 (fileOff - 0x4000) := by decide)
    (hfit : (fileOff - 0x4000) + size ≤ 0x5000 := by decide) : FrozenAtomSpec :=
  .code fileOff size atom slice hlo haddr hfit (codeRealizes_of_checkPhdr hcheck)

private noncomputable def base64X86FrozenSpecs : List FrozenAtomSpec := [
  .rawRo 64 280 0x200040#64 base64BinX86PhdrBytes (by decide) (by decide),
  mkRoSpec 0x160 65 base64_table_enc_6bitAtom base64BinX86Base64TableEnc6bitSlice base64BinX86_base64_table_enc_6bit_slice_ok,
  mkRoSpec 0x1b0 256 base64_table_dec_8bitAtom base64BinX86Base64TableDec8bitSlice base64BinX86_base64_table_dec_8bit_slice_ok,
  mkRoSpec 0x2b0 1024 base64_table_dec_32bit_d0Atom base64BinX86Base64TableDec32bitD0Slice base64BinX86_base64_table_dec_32bit_d0_slice_ok,
  mkRoSpec 0x6b0 1024 base64_table_dec_32bit_d1Atom base64BinX86Base64TableDec32bitD1Slice base64BinX86_base64_table_dec_32bit_d1_slice_ok,
  mkRoSpec 0xab0 1024 base64_table_dec_32bit_d2Atom base64BinX86Base64TableDec32bitD2Slice base64BinX86_base64_table_dec_32bit_d2_slice_ok,
  mkRoSpec 0xeb0 1024 base64_table_dec_32bit_d3Atom base64BinX86Base64TableDec32bitD3Slice base64BinX86_base64_table_dec_32bit_d3_slice_ok,
  mkRoSpec 0x12b0 8192 base64_table_enc_12bitAtom base64BinX86Base64TableEnc12bitSlice base64BinX86_base64_table_enc_12bit_slice_ok,
  mkRoSpec 0x32b0 32 generic_base64_stream_decode_plainAtom base64BinX86GenericBase64StreamDecodePlainSlice base64BinX86_generic_base64_stream_decode_plain_slice_ok,
  mkRoSpec 0x32d0 16 cst16_off0Atom base64BinX86Cst16Off0Slice base64BinX86_cst16_off0_slice_ok,
  mkRoSpec 0x32e0 16 cst16_off10Atom base64BinX86Cst16Off10Slice base64BinX86_cst16_off10_slice_ok,
  mkRoSpec 0x32f0 16 cst16_off20Atom base64BinX86Cst16Off20Slice base64BinX86_cst16_off20_slice_ok,
  mkRoSpec 0x3300 16 cst16_off30Atom base64BinX86Cst16Off30Slice base64BinX86_cst16_off30_slice_ok,
  mkRoSpec 0x3310 16 cst16_off40Atom base64BinX86Cst16Off40Slice base64BinX86_cst16_off40_slice_ok,
  mkRoSpec 0x3320 16 cst16_off50Atom base64BinX86Cst16Off50Slice base64BinX86_cst16_off50_slice_ok,
  mkRoSpec 0x3330 16 cst16_off60Atom base64BinX86Cst16Off60Slice base64BinX86_cst16_off60_slice_ok,
  mkRoSpec 0x3340 16 cst16_off70Atom base64BinX86Cst16Off70Slice base64BinX86_cst16_off70_slice_ok,
  mkRoSpec 0x3350 16 cst16_off80Atom base64BinX86Cst16Off80Slice base64BinX86_cst16_off80_slice_ok,
  mkRoSpec 0x3360 16 cst16_off90Atom base64BinX86Cst16Off90Slice base64BinX86_cst16_off90_slice_ok,
  mkRoSpec 0x3370 16 cst16_offa0Atom base64BinX86Cst16Offa0Slice base64BinX86_cst16_offa0_slice_ok,
  mkRoSpec 0x3380 16 cst16_offb0Atom base64BinX86Cst16Offb0Slice base64BinX86_cst16_offb0_slice_ok,
  mkRoSpec 0x3390 16 cst16_offc0Atom base64BinX86Cst16Offc0Slice base64BinX86_cst16_offc0_slice_ok,
  mkRoSpec 0x33a0 16 cst16_offd0Atom base64BinX86Cst16Offd0Slice base64BinX86_cst16_offd0_slice_ok,
  mkRoSpec 0x33b0 16 cst16_offe0Atom base64BinX86Cst16Offe0Slice base64BinX86_cst16_offe0_slice_ok,
  mkRoSpec 0x33c0 16 cst16_offf0Atom base64BinX86Cst16Offf0Slice base64BinX86_cst16_offf0_slice_ok,
  mkRoSpec 0x33d0 16 cst16_off100Atom base64BinX86Cst16Off100Slice base64BinX86_cst16_off100_slice_ok,
  mkRoSpec 0x33e0 32 ssse3_base64_stream_decode_ssse3Atom base64BinX86Ssse3Base64StreamDecodeSsse3Slice base64BinX86_ssse3_base64_stream_decode_ssse3_slice_ok,
  mkRoSpec 0x3400 32 cst32_off0Atom base64BinX86Cst32Off0Slice base64BinX86_cst32_off0_slice_ok,
  mkRoSpec 0x3420 32 cst32_off20Atom base64BinX86Cst32Off20Slice base64BinX86_cst32_off20_slice_ok,
  mkRoSpec 0x3440 32 cst32_off40Atom base64BinX86Cst32Off40Slice base64BinX86_cst32_off40_slice_ok,
  mkRoSpec 0x3460 32 cst32_off60Atom base64BinX86Cst32Off60Slice base64BinX86_cst32_off60_slice_ok,
  mkRoSpec 0x3480 32 cst32_off80Atom base64BinX86Cst32Off80Slice base64BinX86_cst32_off80_slice_ok,
  mkRoSpec 0x34a0 32 cst32_offa0Atom base64BinX86Cst32Offa0Slice base64BinX86_cst32_offa0_slice_ok,
  mkRoSpec 0x34c0 32 cst32_offc0Atom base64BinX86Cst32Offc0Slice base64BinX86_cst32_offc0_slice_ok,
  mkRoSpec 0x34e0 32 cst32_offe0Atom base64BinX86Cst32Offe0Slice base64BinX86_cst32_offe0_slice_ok,
  mkRoSpec 0x3500 32 cst32_off100Atom base64BinX86Cst32Off100Slice base64BinX86_cst32_off100_slice_ok,
  mkRoSpec 0x3520 32 cst32_off120Atom base64BinX86Cst32Off120Slice base64BinX86_cst32_off120_slice_ok,
  mkRoSpec 0x3540 32 cst32_off140Atom base64BinX86Cst32Off140Slice base64BinX86_cst32_off140_slice_ok,
  mkRoSpec 0x3560 32 cst32_off160Atom base64BinX86Cst32Off160Slice base64BinX86_cst32_off160_slice_ok,
  mkRoSpec 0x3580 32 cst32_off180Atom base64BinX86Cst32Off180Slice base64BinX86_cst32_off180_slice_ok,
  mkRoSpec 0x35a0 32 cst32_off1a0Atom base64BinX86Cst32Off1a0Slice base64BinX86_cst32_off1a0_slice_ok,
  mkRoSpec 0x35c0 32 cst32_off1c0Atom base64BinX86Cst32Off1c0Slice base64BinX86_cst32_off1c0_slice_ok,
  mkRoSpec 0x35e0 32 cst32_off1e0Atom base64BinX86Cst32Off1e0Slice base64BinX86_cst32_off1e0_slice_ok,
  mkRoSpec 0x3600 32 cst32_off200Atom base64BinX86Cst32Off200Slice base64BinX86_cst32_off200_slice_ok,
  mkRoSpec 0x3620 32 cst32_off220Atom base64BinX86Cst32Off220Slice base64BinX86_cst32_off220_slice_ok,
  mkRoSpec 0x3640 4 cst4_off0Atom base64BinX86Cst4Off0Slice base64BinX86_cst4_off0_slice_ok,
  mkRoSpec 0x3644 4 cst4_off4Atom base64BinX86Cst4Off4Slice base64BinX86_cst4_off4_slice_ok,
  mkRoSpec 0x3648 4 cst4_off8Atom base64BinX86Cst4Off8Slice base64BinX86_cst4_off8_slice_ok,
  mkRoSpec 0x364c 4 cst4_offcAtom base64BinX86Cst4OffcSlice base64BinX86_cst4_offc_slice_ok,
  mkRoSpec 0x3650 4 cst4_off10Atom base64BinX86Cst4Off10Slice base64BinX86_cst4_off10_slice_ok,
  mkRoSpec 0x3654 6 avx2_rodata_s3Atom base64BinX86Avx2RodataS3Slice base64BinX86_avx2_rodata_s3_slice_ok,
  mkRoSpec 0x3660 32 avx2_base64_stream_decode_avx2Atom base64BinX86Avx2Base64StreamDecodeAvx2Slice base64BinX86_avx2_base64_stream_decode_avx2_slice_ok,
  mkCodeSpec 0x4000 61 base64_stream_encode_initAtom base64BinX86Base64StreamEncodeInitSlice base64BinX86_base64_stream_encode_init_slice_ok,
  mkCodeSpec 0x4040 14 base64_stream_encodeAtom base64BinX86Base64StreamEncodeSlice base64BinX86_base64_stream_encode_slice_ok,
  mkCodeSpec 0x4050 73 base64_stream_encode_finalAtom base64BinX86Base64StreamEncodeFinalSlice base64BinX86_base64_stream_encode_final_slice_ok,
  mkCodeSpec 0x40a0 61 base64_stream_decode_initAtom base64BinX86Base64StreamDecodeInitSlice base64BinX86_base64_stream_decode_init_slice_ok,
  mkCodeSpec 0x40e0 14 base64_stream_decodeAtom base64BinX86Base64StreamDecodeSlice base64BinX86_base64_stream_decode_slice_ok,
  mkCodeSpec 0x40f0 211 base64_encodeAtom base64BinX86Base64EncodeSlice base64BinX86_base64_encode_slice_ok,
  mkCodeSpec 0x41d0 141 base64_decodeAtom base64BinX86Base64DecodeSlice base64BinX86_base64_decode_slice_ok,
  mkCodeSpec 0x4260 309 codec_chooseAtom base64BinX86CodecChooseSlice base64BinX86_codec_choose_slice_ok,
  mkCodeSpec 0x43a0 2046 base64_stream_encode_plainAtom base64BinX86Base64StreamEncodePlainSlice base64BinX86_base64_stream_encode_plain_slice_ok,
  mkCodeSpec 0x4ba0 1679 base64_stream_decode_plainAtom base64BinX86Base64StreamDecodePlainSlice base64BinX86_base64_stream_decode_plain_slice_ok,
  mkCodeSpec 0x5230 2776 base64_stream_encode_ssse3Atom base64BinX86Base64StreamEncodeSsse3Slice base64BinX86_base64_stream_encode_ssse3_slice_ok,
  mkCodeSpec 0x5d10 4023 base64_stream_decode_ssse3Atom base64BinX86Base64StreamDecodeSsse3Slice base64BinX86_base64_stream_decode_ssse3_slice_ok,
  mkCodeSpec 0x6cd0 2690 base64_stream_encode_avx2Atom base64BinX86Base64StreamEncodeAvx2Slice base64BinX86_base64_stream_encode_avx2_slice_ok,
  mkCodeSpec 0x7760 3625 base64_stream_decode_avx2Atom base64BinX86Base64StreamDecodeAvx2Slice base64BinX86_base64_stream_decode_avx2_slice_ok,
  mkCodeSpec 0x8590 13 base64_stream_encode_avxAtom base64BinX86Base64StreamEncodeAvxSlice base64BinX86_base64_stream_encode_avx_slice_ok,
  mkCodeSpec 0x85a0 18 base64_stream_decode_avxAtom base64BinX86Base64StreamDecodeAvxSlice base64BinX86_base64_stream_decode_avx_slice_ok,
  mkCodeSpec 0x85c0 13 base64_stream_encode_avx512Atom base64BinX86Base64StreamEncodeAvx512Slice base64BinX86_base64_stream_encode_avx512_slice_ok,
  mkCodeSpec 0x85d0 18 base64_stream_decode_avx512Atom base64BinX86Base64StreamDecodeAvx512Slice base64BinX86_base64_stream_decode_avx512_slice_ok,
  mkCodeSpec 0x85f0 13 base64_stream_encode_sse41Atom base64BinX86Base64StreamEncodeSse41Slice base64BinX86_base64_stream_encode_sse41_slice_ok,
  mkCodeSpec 0x8600 18 base64_stream_decode_sse41Atom base64BinX86Base64StreamDecodeSse41Slice base64BinX86_base64_stream_decode_sse41_slice_ok,
  mkCodeSpec 0x8620 13 base64_stream_encode_sse42Atom base64BinX86Base64StreamEncodeSse42Slice base64BinX86_base64_stream_encode_sse42_slice_ok,
  mkCodeSpec 0x8630 18 base64_stream_decode_sse42Atom base64BinX86Base64StreamDecodeSse42Slice base64BinX86_base64_stream_decode_sse42_slice_ok,
  mkCodeSpec 0x8650 13 base64_stream_encode_neon32Atom base64BinX86Base64StreamEncodeNeon32Slice base64BinX86_base64_stream_encode_neon32_slice_ok,
  mkCodeSpec 0x8660 18 base64_stream_decode_neon32Atom base64BinX86Base64StreamDecodeNeon32Slice base64BinX86_base64_stream_decode_neon32_slice_ok,
  mkCodeSpec 0x8680 13 base64_stream_encode_neon64Atom base64BinX86Base64StreamEncodeNeon64Slice base64BinX86_base64_stream_encode_neon64_slice_ok,
  mkCodeSpec 0x8690 18 base64_stream_decode_neon64Atom base64BinX86Base64StreamDecodeNeon64Slice base64BinX86_base64_stream_decode_neon64_slice_ok
]

set_option maxRecDepth 200000 in
private theorem base64X86FrozenSpecs_slices_ok :
    checkSliceTree libbase64X86Bytes (frozenSpecsToSliceTree base64X86FrozenSpecs) = true := by
  x86_exact_refl_true

private theorem base64X86FrozenSpecs_match :
    FastElfCore.AllSlicesMatch libbase64X86Bytes (frozenSpecsToSliceTree base64X86FrozenSpecs) :=
  checkSliceTree_sound base64X86FrozenSpecs_slices_ok

private theorem frozenSegs_entails_rawLoadedCtx :
    base64X86FrozenSegs ⊢ base64X86RawLoadedCtx := by
  have hmem := frozenSegs_entails_mem base64X86FrozenSpecs base64X86FrozenSpecs_match
  unfold base64X86RawLoadedCtx
  repeat first
    | refine persistent_entails_sepConj base64X86FrozenSegs ?_ ?_
    | (refine hmem _ ?_; simp only [base64X86FrozenSpecs, mkRoSpec, mkCodeSpec,
        FrozenAtomSpec.toSep, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true])

public section

/-- Persistent read-only code and `.rodata` separation-logic context carved from
    `libbase64_x86_64.elf` (covering all 24 `.text` code atoms and all 51 `.rodata` table/constant
    atoms under `base64BinX86Pl`). -/
def base64X86LoadedCtx : _root_.X86.SepProp := base64X86RawLoadedCtx

instance instSepPersistentBase64X86LoadedCtx : _root_.X86.SepPersistent base64X86LoadedCtx :=
  instSepPersistentBase64X86RawLoadedCtx

/-- Core `ElfCodeLoaded` bridge: for any memory `m` satisfying `SpecsX86.ElfCodeLoaded base64X86Img m`,
    the frozen ELF memory pool entails `|==> base64X86LoadedCtx`. -/
theorem elfCodeLoaded_memPool_base64X86LoadedCtx (m : _root_.X86.Memory)
    (hcode : SpecsX86.ElfCodeLoaded base64X86Img m) :
    _root_.X86.Entails (_root_.X86.memPool m (elfFrozenDom base64X86Img))
      (_root_.X86.bupd base64X86LoadedCtx) :=
  _root_.X86.Entails.trans
    (_root_.X86.Entails.trans (elfCodeLoaded_memPool_to_frozenSegs m hcode)
      frozenSegs_entails_rawLoadedCtx)
    (_root_.X86.bupd_intro _)

/-! ### Per-Atom Context Extractions from `base64X86LoadedCtx` -/

theorem base64X86LoadedCtx_base64_encode : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_encodeAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_base64_decode : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_decodeAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_codec_choose : base64X86LoadedCtx ⊢ CodeAtomLoaded codec_chooseAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_encode_plain : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encode_plainAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_decode_plain : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_decode_plainAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_encode_ssse3 : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encode_ssse3Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_decode_ssse3 : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_decode_ssse3Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_encode_avx2 : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encode_avx2Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_decode_avx2 : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_decode_avx2Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_stream_encode_init : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encode_initAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_stream_encode : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encodeAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_stream_encode_final : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_encode_finalAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_stream_decode_init : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_decode_initAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_stream_decode : base64X86LoadedCtx ⊢ CodeAtomLoaded base64_stream_decodeAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _

theorem base64X86LoadedCtx_table_enc_6bit : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_dec_8bit : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_dec_32bit_d0 : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_dec_32bit_d1 : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_dec_32bit_d2 : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_dec_32bit_d3 : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_table_enc_12bit : base64X86LoadedCtx ⊢ RODataAtomLoaded base64_table_enc_12bitAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_generic_decode_plain_rodata : base64X86LoadedCtx ⊢ RODataAtomLoaded generic_base64_stream_decode_plainAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_ssse3_decode_rodata : base64X86LoadedCtx ⊢ RODataAtomLoaded ssse3_base64_stream_decode_ssse3Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_avx2_rodata_s3 : base64X86LoadedCtx ⊢ RODataAtomLoaded avx2_rodata_s3Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_avx2_decode_rodata : base64X86LoadedCtx ⊢ RODataAtomLoaded avx2_base64_stream_decode_avx2Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _

theorem base64X86LoadedCtx_cst16_off0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off10 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off10Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off20 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off20Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off30 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off30Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off40 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off40Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off50 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off50Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off60 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off60Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off70 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off70Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off80 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off80Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off90 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off90Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offa0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offa0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offb0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offb0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offc0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offc0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offd0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offd0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offe0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offe0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_offf0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_offf0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst16_off100 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst16_off100Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _

theorem base64X86LoadedCtx_cst32_off0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off20 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off20Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off40 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off40Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off60 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off60Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off80 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off80Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_offa0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_offa0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_offc0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_offc0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_offe0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_offe0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off100 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off100Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off120 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off120Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off140 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off140Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off160 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off160Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off180 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off180Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off1a0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off1a0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off1c0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off1c0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off1e0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off1e0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off200 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off200Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst32_off220 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst32_off220Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _

theorem base64X86LoadedCtx_cst4_off0 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst4_off0Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst4_off4 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst4_off4Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst4_off8 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst4_off8Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst4_offc : base64X86LoadedCtx ⊢ RODataAtomLoaded cst4_offcAtom base64BinX86Pl := base64X86RawLoadedCtx_extract _
theorem base64X86LoadedCtx_cst4_off10 : base64X86LoadedCtx ⊢ RODataAtomLoaded cst4_off10Atom base64BinX86Pl := base64X86RawLoadedCtx_extract _

/-! ### Ready-to-Use `subroutineOkCpu` Adequacy Lifting Wrappers -/

/-- Lift a dependent `FnSpecAt` proof for `base64_encode` over `base64X86LoadedCtx ∗ cpuOwn c`
    directly into `subroutineOkCpu libbase64X86 "base64_encode" (base64EncodeSpec codecStateSpecs)`. -/
theorem base64_encode_subroutineOkCpu_of_fnSpecAt_dep
    {ccId : ProofLib.V4.CallConvId} {fnSpec : EncodeArgs → _root_.X86.CpuProfile → FnSpec}
    (hccLookup : ∀ (x : EncodeArgs) (c : _root_.X86.CpuProfile), c.Valid →
      ProofLib.X86.V4.x86CallConvTable.lookup ccId = some (fnSpec x c).cc)
    (hlm : ∀ (x : EncodeArgs) (c : _root_.X86.CpuProfile), c.Valid → (fnSpec x c).lm = .erased)
    (htls : ∀ (x : EncodeArgs) (c : _root_.X86.CpuProfile), c.Valid → (fnSpec x c).tls = none)
    (hfn : ∀ (x : EncodeArgs) (c : _root_.X86.CpuProfile), c.Valid →
      FnSpecAt { prog := _root_.X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }
        (base64BinX86Pl.atomAddr base64_encodeAtomId)
        (_root_.X86.sepConj base64X86LoadedCtx (_root_.X86.cpuOwn c)) (fnSpec x c))
    (hcap : ∀ (x : EncodeArgs) (s0 : _root_.X86.State),
      SpecsX86.SysvEntry s0 (base64BinX86Pl.atomAddr base64_encodeAtomId) →
      SpecsX86.WellFormedEntry s0 → s0.cpu.Valid →
      SpecsX86.ElfCodeLoaded base64X86Img s0.mem →
      ∃ cap : Nat, (fnSpec x s0.cpu).stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, ((base64EncodeSpec codecStateSpecs).pre x s0).holds h →
          _root_.X86.GroundHoldsExact (toGroundHeap h)
            (_root_.X86.bupd (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.pre
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          _root_.X86.SepNoStop (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
            ((fnSpec x s0.cpu).spec.post
              (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
              (readCallConvRets (fnSpec x s0.cpu).cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : _root_.X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved (fnSpec x s0.cpu).cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          _root_.X86.GroundHoldsAt sf h_post
            (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.post
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
                (readCallConvRets (fnSpec x s0.cpu).cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧
            ((base64EncodeSpec codecStateSpecs).post x s0 sf).holds (ofGroundHeap h_spec))) :
    subroutineOkCpu libbase64X86 "base64_encode" (base64EncodeSpec codecStateSpecs) :=
  ⟨base64X86Img, base64BinX86Pl.atomAddr base64_encodeAtomId,
    base64X86Img_parse_ok, base64X86Img_findSymbol_encode,
    subroutine_ok_with_elf_of_fnSpecAt_dep base64X86Img
      (base64BinX86Pl.atomAddr base64_encodeAtomId)
      (base64EncodeSpec codecStateSpecs)
      hccLookup hlm htls hfn elfCodeLoaded_memPool_base64X86LoadedCtx hcap⟩

/-- Lift a dependent `FnSpecAt` proof for `base64_decode` over `base64X86LoadedCtx ∗ cpuOwn c`
    directly into `subroutineOkCpu libbase64X86 "base64_decode" (base64DecodeSpec codecStateSpecs)`. -/
theorem base64_decode_subroutineOkCpu_of_fnSpecAt_dep
    {ccId : ProofLib.V4.CallConvId} {fnSpec : DecodeArgs → _root_.X86.CpuProfile → FnSpec}
    (hccLookup : ∀ (x : DecodeArgs) (c : _root_.X86.CpuProfile), c.Valid →
      ProofLib.X86.V4.x86CallConvTable.lookup ccId = some (fnSpec x c).cc)
    (hlm : ∀ (x : DecodeArgs) (c : _root_.X86.CpuProfile), c.Valid → (fnSpec x c).lm = .erased)
    (htls : ∀ (x : DecodeArgs) (c : _root_.X86.CpuProfile), c.Valid → (fnSpec x c).tls = none)
    (hfn : ∀ (x : DecodeArgs) (c : _root_.X86.CpuProfile), c.Valid →
      FnSpecAt { prog := _root_.X86.Program.pureMem, onExit := fun _ => False, oom := fun _ => False }
        (base64BinX86Pl.atomAddr base64_decodeAtomId)
        (_root_.X86.sepConj base64X86LoadedCtx (_root_.X86.cpuOwn c)) (fnSpec x c))
    (hcap : ∀ (x : DecodeArgs) (s0 : _root_.X86.State),
      SpecsX86.SysvEntry s0 (base64BinX86Pl.atomAddr base64_decodeAtomId) →
      SpecsX86.WellFormedEntry s0 → s0.cpu.Valid →
      SpecsX86.ElfCodeLoaded base64X86Img s0.mem →
      ∃ cap : Nat, (fnSpec x s0.cpu).stackNeed ≤ cap ∧
        (∀ h : SpecsX86.Heap, ((base64DecodeSpec codecStateSpecs).pre x s0).holds h →
          _root_.X86.GroundHoldsExact (toGroundHeap h)
            (_root_.X86.bupd (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.pre
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0)))))) ∧
        (∀ rb',
          _root_.X86.SepNoStop (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
            ((fnSpec x s0.cpu).spec.post
              (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
              (readCallConvRets (fnSpec x s0.cpu).cc rb')))) ∧
        (∀ (retAddr : BitVec 64) (sf : _root_.X86.State) (h_post : AtomSep.GroundHeap),
          sf.status = .Running → sf.rip = retAddr →
          SysvPreserved (fnSpec x s0.cpu).cc (X86Regs.ofState s0) (X86Regs.ofState sf) →
          _root_.X86.GroundHoldsAt sf h_post
            (_root_.X86.sepConj (_root_.X86.stackBytes (s0.readReg64 .rsp) cap)
              ((fnSpec x s0.cpu).spec.post
                (readCallConvArgs (fnSpec x s0.cpu).cc (X86Regs.ofState s0))
                (readCallConvRets (fnSpec x s0.cpu).cc (X86Regs.ofState sf)))) →
          ∃ h_spec : AtomSep.GroundHeap,
            h_spec.Sub h_post ∧
            ((base64DecodeSpec codecStateSpecs).post x s0 sf).holds (ofGroundHeap h_spec))) :
    subroutineOkCpu libbase64X86 "base64_decode" (base64DecodeSpec codecStateSpecs) :=
  ⟨base64X86Img, base64BinX86Pl.atomAddr base64_decodeAtomId,
    base64X86Img_parse_ok, base64X86Img_findSymbol_decode,
    subroutine_ok_with_elf_of_fnSpecAt_dep base64X86Img
      (base64BinX86Pl.atomAddr base64_decodeAtomId)
      (base64DecodeSpec codecStateSpecs)
      hccLookup hlm htls hfn elfCodeLoaded_memPool_base64X86LoadedCtx hcap⟩

end

end CaseStudies.Base64SimdX86.Proofs.ElfCarve
