/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Process.FastPlacement

/-!
# Regression Tests for Direct Resolved-Relocation Placement Checkers (`FastPlacement`)

Exercises `DataRelocsResolved`, `ResolvedCodeReloc`, `CodeRelocsResolvedAdj`, and all six
direct resolved soundness wrappers (`fastCodeAtomRealizesSlice_of_resolved_adj`,
`fastCheckCodeAtomWithLoads_of_resolved_adj`, `fastCheckPhdrSliceCodeAtom_of_resolved_adj`,
`fastDataAtomRealizesSlice_of_resolved`, `fastCheckRODataAtomWithLoads_of_resolved`,
`fastCheckPhdrSliceRODataAtom_of_resolved`) across:
1. Defined `call26`, same-target relaxable `ADRP+ADD`, differing-target adjacent `ADRP+ADD`,
   unpaired `ADRP`, undef-weak `call26`, veneered `call26`, GOT pairs, TLS-IE pairs, and
   `.atom` targets with zero and non-zero section offsets.
2. Sorted and unsorted data atoms with `.abs64`, `.abs32`, and `.prel32` relocations.
3. 250-character symbol names verified in `O(L)` without synthetic `_pl` / `_rs` bindings.
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace ProofLib.Testing.FastPlacementResolvedTests

open Arm64
open Arm64.Process
open AtomSep.ObjLink

private def sym0 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm0"

private def sym1 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm1"

private def symWeak : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklmW"

private def longUnit : String :=
  "widget_crate_very_long_codegen_unit_name_exceeding_threshold_0.rcgu.o"

private def d4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

private def d16 (bs : List UInt8) : List UInt8 :=
  d4 (d4 (d4 (d4 bs)))

private def hcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

private def drop249 (bs : List UInt8) : List UInt8 :=
  let bs := d16 (d16 (d16 (d16 (d16 bs))))
  let bs := d16 (d16 (d16 (d16 (d16 bs))))
  let bs := d16 (d16 (d16 (d16 (d16 bs))))
  (d4 (d4 bs)).tail

private def symAddrBytes (bs : List UInt8) : BitVec 64 :=
  let c := hcode (drop249 bs)
  bif Nat.beq c 49 then 0x200100#64
  else bif Nat.beq c 50 then 0x200140#64
  else 0#64

private def undefWeakBytes (bs : List UInt8) : Bool :=
  Nat.beq (hcode (drop249 bs)) 88

private def gotSlotSymBytes (weak : Bool) (bs : List UInt8) : BitVec 64 :=
  bif weak then 0#64
  else bif Nat.beq (hcode (drop249 bs)) 50 then 0x201200#64
  else 0#64

private def atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  bif Nat.beq (hcode unitBytes) 120 then
    bif Nat.beq idx 0 then 0x2000c0#64
    else bif Nat.beq idx 1 then 0x2001c0#64
    else bif Nat.beq idx 2 then 0x2001e0#64
    else bif Nat.beq idx 3 then 0x200180#64
    else 0#64
  else 0#64

private def tstPl : LinkPlacement where
  atomAddr id := atomAddrBytes id.idx id.unit.toByteArray.data.toList
  symAddr name := symAddrBytes name.toByteArray.data.toList
  undefWeak name := undefWeakBytes name.toByteArray.data.toList
  gotSlot t :=
    match t with
    | .atom _ _ => 0#64
    | .sym name weak => gotSlotSymBytes weak name.toByteArray.data.toList

private def tstPlVen : LinkPlacement :=
  { tstPl with
    veneerAt := fun id off =>
      if id.idx == 3 && off == 0 then some 0x2001a0#64 else none }

private def mkU16 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 2 (BitVec.ofNat 64 n)
private def mkU32 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 4 (BitVec.ofNat 64 n)
private def mkU64 (n : Nat) : List (BitVec 8) := Arm64.Obj.bytesLE 8 (BitVec.ofNat 64 n)

private def mkPhdr (pFlags pOff pVaddr pFilesz pMemsz : Nat) : List (BitVec 8) :=
  mkU32 1 ++ mkU32 pFlags ++ mkU64 pOff ++ mkU64 pVaddr ++
  mkU64 pVaddr ++ mkU64 pFilesz ++ mkU64 pMemsz ++ mkU64 0x1000

private def tstHdrBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
  mkU16 2 ++ mkU16 183 ++ mkU32 1 ++
  mkU64 0x2000c0 ++ mkU64 64 ++ mkU64 0 ++ mkU32 0 ++
  mkU16 64 ++ mkU16 56 ++ mkU16 2 ++ mkU16 0 ++ mkU16 0 ++ mkU16 0 ++
  mkPhdr 5 0 0x200000 0x200 0x200 ++
  mkPhdr 6 0x200 0x201200 0x40 0x80

private def tstPtLoads : List ParsedPtLoad := [
  { pFlags := 5, pOffset := 0,     pVaddr := 0x200000, pFilesz := 0x200, pMemsz := 0x200 },
  { pFlags := 6, pOffset := 0x200, pVaddr := 0x201200, pFilesz := 0x40,  pMemsz := 0x80 }
]

private theorem tst_phdr_valid : ParsedPhdrValid tstHdrBytes 2 tstPtLoads :=
  fastParsedPhdrValid_sound (by exact_refl_true)

private theorem h_sym0 : tstPl.symAddr sym0 = 0x200100#64 := by fast_pl
private theorem h_sym1 : tstPl.symAddr sym1 = 0x200140#64 := by fast_pl
private theorem h_weak_addr : tstPl.symAddr symWeak = 0#64 := by fast_pl
private theorem h_weak_flag : tstPl.undefWeak symWeak = true := by fast_pl
private theorem h_got1 : tstPl.gotSlot (.sym sym1 false) = 0x201200#64 := by fast_pl
private theorem h_atom0 : tstPl.atomAddr ⟨longUnit, 0⟩ = 0x2000c0#64 := by fast_pl
private theorem h_atom1 : tstPl.atomAddr ⟨longUnit, 1⟩ = 0x2001c0#64 := by fast_pl
private theorem h_atom2 : tstPl.atomAddr ⟨longUnit, 2⟩ = 0x2001e0#64 := by fast_pl
private theorem h_atom3 : tstPlVen.atomAddr ⟨longUnit, 3⟩ = 0x200180#64 := by fast_pl
private theorem h_sym0_ne_sym1 :
    ((TargetRef.sym sym0 false) == (TargetRef.sym sym1 false)) = false := by fast_pl

-- Code atom exercising: call26, ADRP+ADD same target, ADRP+ADD diff target, undef-weak call26,
-- GOT pair, TLS-IE pair, ADRP+ADD to `.atom` target (secOff=0 and secOff=8), and unpaired ADRP.
private def tstCodeAtom : CodeAtom :=
  { id := ⟨longUnit, 0⟩
    align := 4
    bytes :=
      Arm64.leBytes32 0x94000000#32 ++ -- +0x00: BL sym0 (callDef)
      Arm64.leBytes32 0x90000000#32 ++ -- +0x04: ADRP x0, sym0 (adrpSame)
      Arm64.leBytes32 0x91000000#32 ++ -- +0x08: ADD x0, x0, :lo12:sym0 (plain)
      Arm64.leBytes32 0x90000001#32 ++ -- +0x0c: ADRP x1, sym0 (adrpDiff)
      Arm64.leBytes32 0x91000021#32 ++ -- +0x10: ADD x1, x1, :lo12:sym1 (plain)
      Arm64.leBytes32 0x94000000#32 ++ -- +0x14: BL symWeak (branch undefWeak=true)
      Arm64.leBytes32 0x90000002#32 ++ -- +0x18: ADRP x2, :got:sym1 (got sameNext=true)
      Arm64.leBytes32 0xf9400042#32 ++ -- +0x1c: LDR x2, [x2, :got_lo12:sym1] (got sameNext=false)
      Arm64.leBytes32 0x90000003#32 ++ -- +0x20: ADRP x3, :gottprel:sym1 (tlsie got sameNext=true)
      Arm64.leBytes32 0xf9400063#32 ++ -- +0x24: LDR x3, [x3, :gottprel_lo12:sym1] (tlsie got)
      Arm64.leBytes32 0x90000004#32 ++ -- +0x28: ADRP x4, atom1@0 (adrpNoPair)
      Arm64.leBytes32 0xd503201f#32 ++ -- +0x2c: NOP (gap)
      Arm64.leBytes32 0x91000084#32    -- +0x30: ADD x4, x4, :lo12:(atom1+8) (plain atom_off)
    relocs := [
      { offset := 0x00, kind := .call26,                   target := .sym sym0 false,      addend := 0 },
      { offset := 0x04, kind := .adrpHi21,                 target := .sym sym0 false,      addend := 0 },
      { offset := 0x08, kind := .addLo12,                  target := .sym sym0 false,      addend := 0 },
      { offset := 0x0c, kind := .adrpHi21,                 target := .sym sym0 false,      addend := 0 },
      { offset := 0x10, kind := .addLo12,                  target := .sym sym1 false,      addend := 0 },
      { offset := 0x14, kind := .call26,                   target := .sym symWeak true,    addend := 0 },
      { offset := 0x18, kind := .adrGotPage,               target := .sym sym1 false,      addend := 0 },
      { offset := 0x1c, kind := .ld64GotLo12Nc,            target := .sym sym1 false,      addend := 0 },
      { offset := 0x20, kind := .tlsieAdrGottprelPage21,   target := .sym sym1 false,      addend := 0 },
      { offset := 0x24, kind := .tlsieLd64GottprelLo12Nc,  target := .sym sym1 false,      addend := 0 },
      { offset := 0x28, kind := .adrpHi21,                 target := .atom ⟨longUnit, 1⟩ 0, addend := 0 },
      { offset := 0x30, kind := .addLo12,                  target := .atom ⟨longUnit, 1⟩ 8, addend := 0 }
    ] }

private def tstCodeSlice : List (BitVec 8) :=
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x94000000#32 0x2000c0#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000000#32 0x2000c4#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 0 0x91000000#32 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000001#32 0x2000cc#64 0x200100#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 0 0x91000021#32 0x200140#64) ++
  Arm64.leBytes32 0xd503201f#32 ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000002#32 0x2000d8#64 0x201200#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 3 0xf9400042#32 0x201200#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000003#32 0x2000e0#64 0x201200#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 3 0xf9400063#32 0x201200#64) ++
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000004#32 0x2000e8#64 0x2001c0#64) ++
  Arm64.leBytes32 0xd503201f#32 ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 0 0x91000084#32 0x2001c8#64)

private def tstCodeRes : List ResolvedCodeReloc := [
  .plain 0x200100#64,
  .relaxSame 0x200100#64,
  .plain 0x200100#64,
  .plain 0x200100#64,
  .plain 0x200140#64,
  .branch 0#64 true none,
  .got 0x200140#64 0x201200#64 true,
  .got 0x200140#64 0x201200#64 false,
  .got 0x200140#64 0x201200#64 true,
  .got 0x200140#64 0x201200#64 false,
  .plain 0x2001c0#64,
  .plain 0x2001c8#64
]

private theorem tst_code_rel_adj :
    CodeRelocsResolvedAdj tstCodeAtom.id tstPl tstCodeAtom.relocs tstCodeRes :=
  .callDef rfl h_sym0 rfl rfl
    (.adrpSame rfl h_sym0 rfl
      (.plain rfl h_sym0
        (.adrpDiff rfl h_sym0 h_sym0_ne_sym1
          (.plain rfl h_sym1
            (.branch rfl h_weak_addr h_weak_flag rfl
              (.got rfl h_sym1 h_got1 (targetRef_beq_of_eq rfl)
                (.got rfl h_sym1 h_got1 trivial
                  (.got rfl h_sym1 h_got1 (targetRef_beq_of_eq rfl)
                    (.got rfl h_sym1 h_got1 trivial
                      (.adrpNoPair rfl (targetBase_atom0_eq h_atom1) rfl
                        (.plain rfl (targetBase_atom_off_eq h_atom1 rfl) .nil)))))))))))

private theorem tst_code_with_loads :
    checkPhdrSliceCodeAtom tstHdrBytes 0xc0 tstCodeAtom tstPl tstCodeSlice = true := by
  exact fastCheckCodeAtomWithLoads_of_resolved_adj tst_phdr_valid
    (base := 0x2000c0#64) (res := tstCodeRes) h_atom0 tst_code_rel_adj (by exact_refl_true)

private theorem tst_code_phdr_slice :
    checkPhdrSliceCodeAtom tstHdrBytes 0xc0 tstCodeAtom tstPl tstCodeSlice = true := by
  exact fastCheckPhdrSliceCodeAtom_of_resolved_adj
    (base := 0x2000c0#64) (res := tstCodeRes) h_atom0 tst_code_rel_adj (by exact_refl_true)

private theorem tst_code_realizes :
    codeAtomRealizesSlice tstCodeAtom tstPl tstCodeSlice = true := by
  exact fastCodeAtomRealizesSlice_of_resolved_adj
    (base := 0x2000c0#64) (res := tstCodeRes) h_atom0 tst_code_rel_adj (by exact_refl_true)

-- Veneered call26 test
private def tstVenCodeAtom : CodeAtom :=
  { id := ⟨longUnit, 3⟩
    align := 4
    bytes := Arm64.leBytes32 0x94000000#32
    relocs := [{ offset := 0x00, kind := .call26, target := .sym sym0 false, addend := 0 }] }

private def tstVenCodeSlice : List (BitVec 8) :=
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x94000000#32 0x200180#64 0x2001a0#64)

private theorem tst_ven_code_realizes :
    codeAtomRealizesSlice tstVenCodeAtom tstPlVen tstVenCodeSlice = true := by
  exact fastCodeAtomRealizesSlice_of_resolved_adj
    (base := 0x200180#64) (res := [.branch 0x200100#64 false (some 0x2001a0#64)])
    h_atom3
    (.branch rfl h_sym0 rfl rfl .nil)
    (by exact_refl_true)

-- Sorted data atom with .abs64, .abs32, .prel32
private def tstRoAtom : ObjDataAtom :=
  { id := ⟨longUnit, 1⟩
    kind := .rodata
    align := 8
    size := 16
    bytes := List.replicate 16 0#8
    relocs := [
      { offset := 0,  kind := .abs64,  target := .sym sym0 false,       addend := 0 },
      { offset := 8,  kind := .abs32,  target := .atom ⟨longUnit, 0⟩ 0, addend := 4 },
      { offset := 12, kind := .prel32, target := .sym sym1 false,       addend := 0 }
    ] }

private def tstRoSlice : List (BitVec 8) :=
  Arm64.leBytes64 0x200100#64 ++
  Arm64.leBytes32 0x002000c4#32 ++
  Arm64.leBytes32 ((0x200140#64 - (0x2001c0#64 + 12#64)).setWidth 32)

private theorem tst_ro_with_loads :
    checkPhdrSliceRODataAtom tstHdrBytes 0x1c0 tstRoAtom tstPl tstRoSlice = true := by
  exact fastCheckRODataAtomWithLoads_of_resolved tst_phdr_valid
    (base := 0x2001c0#64) (bases := [0x200100#64, 0x2000c0#64, 0x200140#64])
    h_atom1
    (.cons h_sym0 (.cons (targetBase_atom0_eq h_atom0) (.cons h_sym1 .nil)))
    (by exact_refl_true)

private theorem tst_ro_phdr_slice :
    checkPhdrSliceRODataAtom tstHdrBytes 0x1c0 tstRoAtom tstPl tstRoSlice = true := by
  exact fastCheckPhdrSliceRODataAtom_of_resolved
    (base := 0x2001c0#64) (bases := [0x200100#64, 0x2000c0#64, 0x200140#64])
    h_atom1
    (.cons h_sym0 (.cons (targetBase_atom0_eq h_atom0) (.cons h_sym1 .nil)))
    (by exact_refl_true)

-- Unsorted data atom (exercises `fastDataBytesLoopResolved` fallback)
private def tstUnsortedDataAtom : ObjDataAtom :=
  { id := ⟨longUnit, 2⟩
    kind := .writableData
    align := 8
    size := 16
    bytes := List.replicate 16 0#8
    relocs := [
      { offset := 8, kind := .abs64, target := .sym sym1 false, addend := 0 },
      { offset := 0, kind := .abs64, target := .sym sym0 false, addend := 0 }
    ] }

private def tstUnsortedDataSlice : List (BitVec 8) :=
  Arm64.leBytes64 0x200100#64 ++ Arm64.leBytes64 0x200140#64

private theorem tst_unsorted_data_realizes :
    dataAtomRealizesSlice tstUnsortedDataAtom tstPl tstUnsortedDataSlice = true := by
  exact fastDataAtomRealizesSlice_of_resolved
    (base := 0x2001e0#64) (bases := [0x200140#64, 0x200100#64])
    h_atom2
    (.cons h_sym1 (.cons h_sym0 .nil))
    (by exact_refl_true)

-- Strided gap-jump test (128-byte non-relocated span exercising `fastMatchN` >= 32B path
-- for both `fastCodeWordsSorted` and `fastCodeWordsSortedResolved`).
private def nop32Bytes : List (BitVec 8) :=
  let nop := Arm64.leBytes32 0xd503201f#32
  let nop4 := nop ++ nop ++ nop ++ nop
  nop4 ++ nop4

private def nop128Bytes : List (BitVec 8) :=
  nop32Bytes ++ nop32Bytes ++ nop32Bytes ++ nop32Bytes

private def tstGapCodeAtom : CodeAtom :=
  { id := ⟨longUnit, 0⟩
    align := 4
    bytes := nop128Bytes ++ Arm64.leBytes32 0x94000000#32 ++ nop128Bytes
    relocs := [{ offset := 128, kind := .call26, target := .sym sym0 false, addend := 0 }] }

private def tstGapCodeSlice : List (BitVec 8) :=
  nop128Bytes ++
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x94000000#32 (0x2000c0#64 + 128#64) 0x200100#64) ++
  nop128Bytes

private theorem tst_gap_code_resolved :
    codeAtomRealizesSlice tstGapCodeAtom tstPl tstGapCodeSlice = true := by
  exact fastCodeAtomRealizesSlice_of_resolved_adj
    (base := 0x2000c0#64) (res := [.plain 0x200100#64])
    h_atom0 (.callDef rfl h_sym0 rfl rfl .nil) (by exact_refl_true)

private def tstGapShortPl : LinkPlacement :=
  { atomAddr := fun _ => 0x2000c0#64, symAddr := fun _ => 0x200100#64 }

private def tstGapShortAtom : CodeAtom :=
  { id := ⟨"u", 0⟩
    align := 4
    bytes := nop128Bytes ++ Arm64.leBytes32 0x94000000#32 ++ nop128Bytes
    relocs := [{ offset := 128, kind := .call26, target := .sym "f" false, addend := 0 }] }

private theorem tst_gap_code_sorted :
    codeAtomRealizesSlice tstGapShortAtom tstGapShortPl tstGapCodeSlice = true := by
  exact fastCodeAtomRealizesSlice_sound (by exact_refl_true)

end ProofLib.Testing.FastPlacementResolvedTests
