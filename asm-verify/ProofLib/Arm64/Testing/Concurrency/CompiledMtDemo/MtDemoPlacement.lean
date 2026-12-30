/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.StaticTypes
public import ProofLib.Arm64.Process.FastElf
public import ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo.MtDemoAtoms
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# Compiled Multi-Threaded AArch64 Demo — ELF64 Placement Witness

- **Crate directory**: `ProofLib/Arm64/Testing/Concurrency/CompiledMtDemo` (build.sh sha256:550d3f0963348f84, mt_demo.c sha256:a8b1304ee62e03ab)
- **Object `mt_demo.o` (archive)**: archive `build/libmt_demo.a` member `mt_demo.o`, 4440 bytes, sha256 fac78c164cd5669b6641dac9c57dfc864cadfe1056772772f3b42cd513d7656a; 15 sections (`.text`, `.text.upper_buf`, `.text.spin_lock`, `.text.spin_unlock`, `.text.latch_signal`, `.text.latch_wait`, `.text.child_main`, `.text.parent_main`, `.text._start`, `.bss.g_lock`, `.bss.g_done`, `.bss.g_total`, `.data.g_buf_parent`, `.data.g_buf_child`, `.bss.g_worker_stack`), 46 symbols, 31 relocations
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 f5cb2096281e9740c4ff20858405b659b270776d7361a8d503fd02a3a4ce1b51
- **Translation config**: `ProofLib/Arm64/Testing/Concurrency/CompiledMtDemo/translation.toml` sha256 506feddaeda2f37c24898e21e1ed07a6c6b9b7337ec516e860ec99e841d5cf85
- **ELF binary**: `mt_demo.elf` sha256 c81cba280a2866c8e67723934891905346be43d42f68445322f5dc646aff0fda
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option compiler.extract_closed false

namespace ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo

@[expose] def mtDemoHdrBytes : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0 344

@[expose] def mtDemoPhdrBytes : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 64 280

@[expose] noncomputable def mtDemoUpperBufSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x158 44

@[expose] noncomputable def mtDemoSpinLockSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x184 16

@[expose] noncomputable def mtDemoSpinUnlockSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x194 8

@[expose] noncomputable def mtDemoLatchSignalSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x19c 28

@[expose] noncomputable def mtDemoLatchWaitSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x1b8 48

@[expose] noncomputable def mtDemoChildMainSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x1e8 96

@[expose] noncomputable def mtDemoParentMainSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x248 96

@[expose] noncomputable def mtDemoStartSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x2a8 68

@[expose] noncomputable def mtDemoGBufParentSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x2ec 8

@[expose] noncomputable def mtDemoGBufChildSlice : List (BitVec 8) :=
  include_bytes% "mt_demo.elf" 0x2f4 8

section
set_option maxRecDepth 65536

@[expose] def _mtDemo_pl_d4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

@[expose] def _mtDemo_pl_d16 (bs : List UInt8) : List UInt8 :=
  _mtDemo_pl_d4 (_mtDemo_pl_d4 (_mtDemo_pl_d4 (_mtDemo_pl_d4 bs)))

@[expose] def _mtDemo_pl_hcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

@[expose] def _mtDemo_pl_withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

@[expose] def _mtDemo_pl_withU8 {α : Type} (bs : List UInt8) (k : List UInt8 → α) : α :=
  List.casesOn bs (k []) fun b rest => k (b :: rest)

@[expose] def _mtDemo_pl_eqBytes : List UInt8 → List Nat → Bool
  | [], [] => true
  | b :: bs, c :: cs => bif Nat.beq b.toBitVec.toFin.val c then _mtDemo_pl_eqBytes bs cs else false
  | _, _ => false

@[expose] def _mtDemo_pl_matchPfx {α : Type} : List UInt8 → List Nat → (List UInt8 → α) → α → α
  | bs, [], k, _ => k bs
  | [], _ :: _, _, d => d
  | b :: bs, c :: cs, k, d =>
    bif Nat.beq b.toBitVec.toFin.val c then _mtDemo_pl_matchPfx bs cs k d else d

@[expose] def _mtDemo_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  _mtDemo_pl_withNat idx fun _idx =>
  bif Nat.ble _idx 7 then
    bif Nat.ble _idx 4 then
      bif Nat.ble _idx 2 then
        bif Nat.ble _idx 1 then
          bif Nat.beq _idx 1 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1010158#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 2 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1010184#64 else 0#64
          else 0#64
      else
        bif Nat.ble _idx 3 then
          bif Nat.beq _idx 3 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1010194#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 4 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x101019c#64 else 0#64
          else 0#64
    else
      bif Nat.ble _idx 6 then
        bif Nat.ble _idx 5 then
          bif Nat.beq _idx 5 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x10101b8#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 6 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x10101e8#64 else 0#64
          else 0#64
      else
        bif Nat.beq _idx 7 then
          _mtDemo_pl_withU8 unitBytes fun _u0 =>
          bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1010248#64 else 0#64
        else 0#64
  else
    bif Nat.ble _idx 11 then
      bif Nat.ble _idx 9 then
        bif Nat.ble _idx 8 then
          bif Nat.beq _idx 8 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x10102a8#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 9 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1020300#64 else 0#64
          else 0#64
      else
        bif Nat.ble _idx 10 then
          bif Nat.beq _idx 10 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1020304#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 11 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1020308#64 else 0#64
          else 0#64
    else
      bif Nat.ble _idx 13 then
        bif Nat.ble _idx 12 then
          bif Nat.beq _idx 12 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x10202ec#64 else 0#64
          else 0#64
        else
          bif Nat.beq _idx 13 then
            _mtDemo_pl_withU8 unitBytes fun _u0 =>
            bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x10202f4#64 else 0#64
          else 0#64
      else
        bif Nat.beq _idx 14 then
          _mtDemo_pl_withU8 unitBytes fun _u0 =>
          bif _mtDemo_pl_eqBytes _u0 [109, 116, 95, 100, 101, 109, 111] then 0x1020310#64 else 0#64
        else 0#64

@[expose] def _mtDemo_pl_symAddrBytes (nameBytes : List UInt8) : BitVec 64 :=
  _mtDemo_pl_withU8 nameBytes fun _s0 =>
  _mtDemo_pl_withNat (_mtDemo_pl_hcode _s0) fun _c0 =>
  bif Nat.ble _c0 109 then
    bif Nat.ble _c0 100 then
      bif Nat.ble _c0 96 then
        bif Nat.beq _c0 96 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          bif _mtDemo_pl_eqBytes _bt0 [115, 116, 97, 114, 116] then 0x10102a8#64 else 0#64
        else 0#64
      else
        bif Nat.beq _c0 100 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          bif Nat.beq (_mtDemo_pl_hcode _bt0) 105 && Nat.beq (_mtDemo_pl_hcode _bt0.tail) 106 then 0x10101e8#64 else 0#64
        else 0#64
    else
      bif Nat.ble _c0 104 then
        bif Nat.beq _c0 104 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          _mtDemo_pl_withU8 ((_bt0).tail) fun _bs1 =>
          _mtDemo_pl_withNat (_mtDemo_pl_hcode _bs1) fun _c1 =>
          bif Nat.ble _c1 109 then
            bif Nat.ble _c1 101 then
              bif Nat.ble _c1 99 then
                bif Nat.beq _c1 99 then
                  _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
                  _mtDemo_pl_withU8 ((((_bt1).tail).tail).tail) fun _bs2 =>
                  _mtDemo_pl_withNat (_mtDemo_pl_hcode _bs2) fun _c2 =>
                  bif Nat.ble _c2 100 then
                    bif Nat.beq _c2 100 then
                      _mtDemo_pl_withU8 _bs2.tail fun _bt2 =>
                      bif _mtDemo_pl_eqBytes _bt2 [104, 105, 108, 100] then 0x10202f4#64 else 0#64
                    else 0#64
                  else
                    bif Nat.beq _c2 113 then
                      _mtDemo_pl_withU8 _bs2.tail fun _bt2 =>
                      bif _mtDemo_pl_eqBytes _bt2 [97, 114, 101, 110, 116] then 0x10202ec#64 else 0#64
                    else 0#64
                else 0#64
              else
                bif Nat.beq _c1 101 then
                  _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
                  bif _mtDemo_pl_eqBytes _bt1 [111, 110, 101] then 0x1020304#64 else 0#64
                else 0#64
            else
              bif Nat.beq _c1 109 then
                _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
                bif _mtDemo_pl_eqBytes _bt1 [111, 99, 107] then 0x1020300#64 else 0#64
              else 0#64
          else
            bif Nat.ble _c1 117 then
              bif Nat.beq _c1 117 then
                _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
                bif _mtDemo_pl_eqBytes _bt1 [111, 116, 97, 108] then 0x1020308#64 else 0#64
              else 0#64
            else
              bif Nat.beq _c1 120 then
                _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
                bif Nat.beq (_mtDemo_pl_hcode _bt1) 112 && Nat.beq (_mtDemo_pl_hcode _bt1.tail) 115 then 0x1020310#64 else 0#64
              else 0#64
        else 0#64
      else
        bif Nat.beq _c0 109 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          _mtDemo_pl_withU8 ((_mtDemo_pl_d4 (_bt0)).tail) fun _bs1 =>
          _mtDemo_pl_withNat (_mtDemo_pl_hcode _bs1) fun _c1 =>
          bif Nat.ble _c1 116 then
            bif Nat.beq _c1 116 then
              _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
              bif _mtDemo_pl_eqBytes _bt1 [105, 103, 110, 97, 108] then 0x101019c#64 else 0#64
            else 0#64
          else
            bif Nat.beq _c1 120 then
              _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
              bif _mtDemo_pl_eqBytes _bt1 [97, 105, 116] then 0x10101b8#64 else 0#64
            else 0#64
        else 0#64
  else
    bif Nat.ble _c0 116 then
      bif Nat.ble _c0 113 then
        bif Nat.beq _c0 113 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          bif Nat.beq (_mtDemo_pl_hcode _bt0) 98 && Nat.beq (_mtDemo_pl_hcode _bt0.tail) 115 then 0x1010248#64 else 0#64
        else 0#64
      else
        bif Nat.beq _c0 116 then
          _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
          _mtDemo_pl_withU8 (_mtDemo_pl_d4 (_bt0)) fun _bs1 =>
          _mtDemo_pl_withNat (_mtDemo_pl_hcode _bs1) fun _c1 =>
          bif Nat.ble _c1 109 then
            bif Nat.beq _c1 109 then
              _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
              bif _mtDemo_pl_eqBytes _bt1 [111, 99, 107] then 0x1010184#64 else 0#64
            else 0#64
          else
            bif Nat.beq _c1 118 then
              _mtDemo_pl_withU8 _bs1.tail fun _bt1 =>
              bif _mtDemo_pl_eqBytes _bt1 [110, 108, 111, 99, 107] then 0x1010194#64 else 0#64
            else 0#64
        else 0#64
    else
      bif Nat.beq _c0 118 then
        _mtDemo_pl_withU8 _s0.tail fun _bt0 =>
        bif _mtDemo_pl_eqBytes _bt0 [112, 112, 101, 114, 95, 98, 117, 102] then 0x1010158#64 else 0#64
      else 0#64

@[expose] def mtDemoPl : AtomSep.ObjLink.LinkPlacement where
  atomAddr id := _mtDemo_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList
  symAddr name := _mtDemo_pl_symAddrBytes name.toByteArray.data.toList

theorem _mtDemo_pl_atomAddr_eq (id : AtomSep.ObjLink.AtomId) :
    mtDemoPl.atomAddr id = _mtDemo_pl_atomAddrBytes id.idx id.unit.toByteArray.data.toList := rfl

theorem _mtDemo_pl_symAddr_eq (name : String) :
    mtDemoPl.symAddr name = _mtDemo_pl_symAddrBytes name.toByteArray.data.toList := rfl

end

section
set_option Elab.async true
set_option maxRecDepth 65536

@[expose] def mtDemoPtLoads : List AtomSep.ObjLink.ParsedPtLoad := [
  { pFlags := 4, pOffset := 0x0, pVaddr := 0x1000000, pFilesz := 0x158, pMemsz := 0x158 },
  { pFlags := 5, pOffset := 0x158, pVaddr := 0x1010158, pFilesz := 0x194, pMemsz := 0x194 },
  { pFlags := 6, pOffset := 0x2ec, pVaddr := 0x10202ec, pFilesz := 0x10, pMemsz := 0x1024 }
]

theorem mtDemo_phdr_valid :
    AtomSep.ObjLink.ParsedPhdrValid mtDemoHdrBytes 5 mtDemoPtLoads := by
  exact AtomSep.ObjLink.fastParsedPhdrValid_sound (by exact_refl_true)

theorem mtDemo_phdr_maps_ro :
    AtomSep.ObjLink.phdrMapsFileSlice mtDemoHdrBytes 5 64 0x1000040#64 280 4 2 = true := by
  exact AtomSep.ObjLink.fastPhdrMapsWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_upper_buf_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x158 upper_bufAtom mtDemoPl mtDemoUpperBufSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_spin_lock_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x184 spin_lockAtom mtDemoPl mtDemoSpinLockSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_spin_unlock_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x194 spin_unlockAtom mtDemoPl mtDemoSpinUnlockSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_latch_signal_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x19c latch_signalAtom mtDemoPl mtDemoLatchSignalSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_latch_wait_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x1b8 latch_waitAtom mtDemoPl mtDemoLatchWaitSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_child_main_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x1e8 child_mainAtom mtDemoPl mtDemoChildMainSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_parent_main_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x248 parent_mainAtom mtDemoPl mtDemoParentMainSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_start_slice_ok :
    AtomSep.ObjLink.checkPhdrSliceCodeAtom mtDemoHdrBytes 0x2a8 startAtom mtDemoPl mtDemoStartSlice = true := by
  exact AtomSep.ObjLink.fastCheckCodeAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_lock_bss_ok :
    AtomSep.ObjLink.checkPhdrBssDataAtom mtDemoHdrBytes g_lockAtom mtDemoPl = true := by
  exact AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_done_bss_ok :
    AtomSep.ObjLink.checkPhdrBssDataAtom mtDemoHdrBytes g_doneAtom mtDemoPl = true := by
  exact AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_total_bss_ok :
    AtomSep.ObjLink.checkPhdrBssDataAtom mtDemoHdrBytes g_totalAtom mtDemoPl = true := by
  exact AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_buf_parent_phdr_ok :
    AtomSep.ObjLink.phdrMapsFileSlice mtDemoHdrBytes 5 0x2ec (mtDemoPl.atomAddr g_buf_parentAtom.id) g_buf_parentAtom.size 6 1 = true := by
  exact AtomSep.ObjLink.fastPhdrMapsWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_buf_parent_realizes_ok :
    AtomSep.ObjLink.dataAtomRealizesSlice g_buf_parentAtom mtDemoPl mtDemoGBufParentSlice = true := by
  exact AtomSep.ObjLink.fastDataAtomRealizesSlice_sound (by exact_refl_true)

theorem mtDemo_g_buf_child_phdr_ok :
    AtomSep.ObjLink.phdrMapsFileSlice mtDemoHdrBytes 5 0x2f4 (mtDemoPl.atomAddr g_buf_childAtom.id) g_buf_childAtom.size 6 1 = true := by
  exact AtomSep.ObjLink.fastPhdrMapsWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

theorem mtDemo_g_buf_child_realizes_ok :
    AtomSep.ObjLink.dataAtomRealizesSlice g_buf_childAtom mtDemoPl mtDemoGBufChildSlice = true := by
  exact AtomSep.ObjLink.fastDataAtomRealizesSlice_sound (by exact_refl_true)

theorem mtDemo_g_worker_stack_bss_ok :
    AtomSep.ObjLink.checkPhdrBssDataAtom mtDemoHdrBytes g_worker_stackAtom mtDemoPl = true := by
  exact AtomSep.ObjLink.fastCheckBssAtomWithLoads_sound mtDemo_phdr_valid (by exact_refl_true)

end

@[expose] def mtDemoStaticEntries : Array AtomSep.ObjLink.StaticAtomEntry := #[
  { vaddr := 0x1000040#64, size := 280, kind := .rawRoSlice 64 ``mtDemoPhdrBytes ``mtDemo_phdr_maps_ro },
  { vaddr := 0x1010158#64, size := 44, kind := .codeSlice 0x158 ``upper_bufAtom ``mtDemoUpperBufSlice ``mtDemo_upper_buf_slice_ok },
  { vaddr := 0x1010184#64, size := 16, kind := .codeSlice 0x184 ``spin_lockAtom ``mtDemoSpinLockSlice ``mtDemo_spin_lock_slice_ok },
  { vaddr := 0x1010194#64, size := 8, kind := .codeSlice 0x194 ``spin_unlockAtom ``mtDemoSpinUnlockSlice ``mtDemo_spin_unlock_slice_ok },
  { vaddr := 0x101019c#64, size := 28, kind := .codeSlice 0x19c ``latch_signalAtom ``mtDemoLatchSignalSlice ``mtDemo_latch_signal_slice_ok },
  { vaddr := 0x10101b8#64, size := 48, kind := .codeSlice 0x1b8 ``latch_waitAtom ``mtDemoLatchWaitSlice ``mtDemo_latch_wait_slice_ok },
  { vaddr := 0x10101e8#64, size := 96, kind := .codeSlice 0x1e8 ``child_mainAtom ``mtDemoChildMainSlice ``mtDemo_child_main_slice_ok },
  { vaddr := 0x1010248#64, size := 96, kind := .codeSlice 0x248 ``parent_mainAtom ``mtDemoParentMainSlice ``mtDemo_parent_main_slice_ok },
  { vaddr := 0x10102a8#64, size := 68, kind := .codeSlice 0x2a8 ``startAtom ``mtDemoStartSlice ``mtDemo_start_slice_ok },
  { vaddr := 0x10202ec#64, size := 8, kind := .rwDataAtom 0x2ec ``g_buf_parentAtom ``mtDemoGBufParentSlice ``mtDemo_g_buf_parent_phdr_ok ``mtDemo_g_buf_parent_realizes_ok },
  { vaddr := 0x10202f4#64, size := 8, kind := .rwDataAtom 0x2f4 ``g_buf_childAtom ``mtDemoGBufChildSlice ``mtDemo_g_buf_child_phdr_ok ``mtDemo_g_buf_child_realizes_ok },
  { vaddr := 0x1020300#64, size := 4, kind := .bssDataAtom ``g_lockAtom ``mtDemo_g_lock_bss_ok },
  { vaddr := 0x1020304#64, size := 4, kind := .bssDataAtom ``g_doneAtom ``mtDemo_g_done_bss_ok },
  { vaddr := 0x1020308#64, size := 8, kind := .bssDataAtom ``g_totalAtom ``mtDemo_g_total_bss_ok },
  { vaddr := 0x1020310#64, size := 4096, kind := .bssDataAtom ``g_worker_stackAtom ``mtDemo_g_worker_stack_bss_ok }
]

@[expose] def mtDemoStaticConfig : AtomSep.ObjLink.StaticElfConfig where
  placementConst := ``mtDemoPl
  hdrBytesConst := ``mtDemoHdrBytes
  phdrBytesConst? := some ``mtDemoPhdrBytes
  phdrVaddr := 0x1000040#64
  entryVaddr := 0x10102a8#64
  ePhnum := 5
  elfFileSize := 2272
  elfRelPath := some "mt_demo.elf"
  entries := mtDemoStaticEntries

end ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo
end
