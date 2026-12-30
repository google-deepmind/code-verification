/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# Compiled Multi-Threaded AArch64 Demo — AtomSep.ObjLink Atoms

- **Crate directory**: `ProofLib/Arm64/Testing/Concurrency/CompiledMtDemo` (build.sh sha256:550d3f0963348f84, mt_demo.c sha256:a8b1304ee62e03ab)
- **Object `mt_demo.o` (archive)**: archive `build/libmt_demo.a` member `mt_demo.o`, 4440 bytes, sha256 fac78c164cd5669b6641dac9c57dfc864cadfe1056772772f3b42cd513d7656a; 15 sections (`.text`, `.text.upper_buf`, `.text.spin_lock`, `.text.spin_unlock`, `.text.latch_signal`, `.text.latch_wait`, `.text.child_main`, `.text.parent_main`, `.text._start`, `.bss.g_lock`, `.bss.g_done`, `.bss.g_total`, `.data.g_buf_parent`, `.data.g_buf_child`, `.bss.g_worker_stack`), 46 symbols, 31 relocations
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/elf2lean/src/{trusted_common,trusted_extractor}` sha256 f5cb2096281e9740c4ff20858405b659b270776d7361a8d503fd02a3a4ce1b51
- **Translation config**: `ProofLib/Arm64/Testing/Concurrency/CompiledMtDemo/translation.toml` sha256 506feddaeda2f37c24898e21e1ed07a6c6b9b7337ec516e860ec99e841d5cf85
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option compiler.extract_closed false

namespace ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo

@[expose] def mt_demo_text_s0AtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 0⟩
@[expose] def upper_bufAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 1⟩
@[expose] def spin_lockAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 2⟩
@[expose] def spin_unlockAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 3⟩
@[expose] def latch_signalAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 4⟩
@[expose] def latch_waitAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 5⟩
@[expose] def child_mainAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 6⟩
@[expose] def parent_mainAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 7⟩
@[expose] def startAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 8⟩
@[expose] def g_lockAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 9⟩
@[expose] def g_doneAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 10⟩
@[expose] def g_totalAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 11⟩
@[expose] def g_buf_parentAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 12⟩
@[expose] def g_buf_childAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 13⟩
@[expose] def g_worker_stackAtomId : AtomSep.ObjLink.AtomId := ⟨"mt_demo", 14⟩

@[expose] def mt_demo_text_s0Atom : AtomSep.ObjLink.CodeAtom :=
  { id := mt_demo_text_s0AtomId
    debugName := ".text"
    align := 4
    bytes := []
    relocs := []  }

@[expose] def upper_bufAtom : AtomSep.ObjLink.CodeAtom :=
  { id := upper_bufAtomId
    debugName := ".text.upper_buf"
    align := 4
    bytes := [0x41#8, 0x01#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8, 0x40#8, 0x39#8, 0x09#8, 0x85#8, 0x01#8, 0x51#8, 0x3f#8, 0x65#8, 0x00#8, 0x71#8,
      0x68#8, 0x00#8, 0x00#8, 0x54#8, 0x08#8, 0x81#8, 0x00#8, 0x51#8, 0x08#8, 0x00#8, 0x00#8, 0x39#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8,
      0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def spin_lockAtom : AtomSep.ObjLink.CodeAtom :=
  { id := spin_lockAtomId
    debugName := ".text.spin_lock"
    align := 4
    bytes := [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x80#8, 0xa8#8, 0xb8#8, 0xe9#8, 0xff#8, 0xff#8, 0x35#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def spin_unlockAtom : AtomSep.ObjLink.CodeAtom :=
  { id := spin_unlockAtomId
    debugName := ".text.spin_unlock"
    align := 4
    bytes := [0x1f#8, 0xfc#8, 0x9f#8, 0x88#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def latch_signalAtom : AtomSep.ObjLink.CodeAtom :=
  { id := latch_signalAtomId
    debugName := ".text.latch_signal"
    align := 4
    bytes := [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x21#8, 0x10#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0xfc#8, 0x9f#8, 0x88#8,
      0x48#8, 0x0c#8, 0x80#8, 0x52#8, 0x01#8, 0x00#8, 0x00#8, 0xd4#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def latch_waitAtom : AtomSep.ObjLink.CodeAtom :=
  { id := latch_waitAtomId
    debugName := ".text.latch_wait"
    align := 4
    bytes := [0x08#8, 0xfc#8, 0xdf#8, 0x88#8, 0x48#8, 0x01#8, 0x00#8, 0x35#8, 0xe9#8, 0x03#8, 0x00#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1f#8, 0xaa#8,
      0xe3#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x09#8, 0xaa#8, 0x01#8, 0x10#8, 0x80#8, 0x52#8, 0x48#8, 0x0c#8, 0x80#8, 0x52#8,
      0x01#8, 0x00#8, 0x00#8, 0xd4#8, 0x28#8, 0xfd#8, 0xdf#8, 0x88#8, 0x68#8, 0xff#8, 0xff#8, 0x34#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := []  }

@[expose] def child_mainAtom : AtomSep.ObjLink.CodeAtom :=
  { id := child_mainAtomId
    debugName := ".text.child_main"
    align := 4
    bytes := include_bytes% "MtDemoAtoms.bin" 0 96
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .sym "g_buf_child" false, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .sym "g_buf_child" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "upper_buf" false, addend := 0 },
      { offset := 0x1c, kind := .adrpHi21, target := .sym "g_lock" false, addend := 0 },
      { offset := 0x20, kind := .addLo12, target := .sym "g_lock" false, addend := 0 },
      { offset := 0x28, kind := .call26, target := .sym "spin_lock" false, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .sym "g_total" false, addend := 0 },
      { offset := 0x38, kind := .ldst64Lo12, target := .sym "g_total" false, addend := 0 },
      { offset := 0x40, kind := .ldst64Lo12, target := .sym "g_total" false, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "spin_unlock" false, addend := 0 },
      { offset := 0x48, kind := .adrpHi21, target := .sym "g_done" false, addend := 0 },
      { offset := 0x4c, kind := .addLo12, target := .sym "g_done" false, addend := 0 },
      { offset := 0x50, kind := .call26, target := .sym "latch_signal" false, addend := 0 }
    ]  }

@[expose] def parent_mainAtom : AtomSep.ObjLink.CodeAtom :=
  { id := parent_mainAtomId
    debugName := ".text.parent_main"
    align := 4
    bytes := include_bytes% "MtDemoAtoms.bin" 96 96
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .sym "g_buf_parent" false, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .sym "g_buf_parent" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "upper_buf" false, addend := 0 },
      { offset := 0x1c, kind := .adrpHi21, target := .sym "g_lock" false, addend := 0 },
      { offset := 0x20, kind := .addLo12, target := .sym "g_lock" false, addend := 0 },
      { offset := 0x28, kind := .call26, target := .sym "spin_lock" false, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .sym "g_total" false, addend := 0 },
      { offset := 0x38, kind := .ldst64Lo12, target := .sym "g_total" false, addend := 0 },
      { offset := 0x40, kind := .ldst64Lo12, target := .sym "g_total" false, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "spin_unlock" false, addend := 0 },
      { offset := 0x48, kind := .adrpHi21, target := .sym "g_done" false, addend := 0 },
      { offset := 0x4c, kind := .addLo12, target := .sym "g_done" false, addend := 0 },
      { offset := 0x50, kind := .call26, target := .sym "latch_wait" false, addend := 0 },
      { offset := 0x54, kind := .ldst64Lo12, target := .sym "g_total" false, addend := 0 }
    ]  }

@[expose] def startAtom : AtomSep.ObjLink.CodeAtom :=
  { id := startAtomId
    debugName := ".text._start"
    align := 4
    bytes := include_bytes% "MtDemoAtoms.bin" 192 68
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .sym "g_worker_stack" false, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .sym "g_worker_stack" false, addend := 0 },
      { offset := 0x2c, kind := .jump26, target := .sym "child_main" false, addend := 0 },
      { offset := 0x34, kind := .jump26, target := .sym "parent_main" false, addend := 0 }
    ]  }

@[expose] def g_lockAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_lockAtomId
    debugName := ".bss.g_lock"
    kind := .bss
    align := 4
    size := 4
    bytes := []
    relocs := []  }

@[expose] def g_doneAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_doneAtomId
    debugName := ".bss.g_done"
    kind := .bss
    align := 4
    size := 4
    bytes := []
    relocs := []  }

@[expose] def g_totalAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_totalAtomId
    debugName := ".bss.g_total"
    kind := .bss
    align := 8
    size := 8
    bytes := []
    relocs := []  }

@[expose] def g_buf_parentAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_buf_parentAtomId
    debugName := ".data.g_buf_parent"
    kind := .writableData
    align := 4
    size := 8
    bytes := [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x21#8, 0x31#8, 0x32#8]
    relocs := []  }

@[expose] def g_buf_childAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_buf_childAtomId
    debugName := ".data.g_buf_child"
    kind := .writableData
    align := 4
    size := 8
    bytes := [0x77#8, 0x6f#8, 0x72#8, 0x6c#8, 0x64#8, 0x3f#8, 0x33#8, 0x34#8]
    relocs := []  }

@[expose] def g_worker_stackAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := g_worker_stackAtomId
    debugName := ".bss.g_worker_stack"
    kind := .bss
    align := 16
    size := 4096
    bytes := []
    relocs := []  }

@[expose] def upper_bufExport : AtomSep.ObjLink.ExportDef :=
  { name := "upper_buf", atom := upper_bufAtomId, offset := 0, weak := false }

@[expose] def spin_lockExport : AtomSep.ObjLink.ExportDef :=
  { name := "spin_lock", atom := spin_lockAtomId, offset := 0, weak := false }

@[expose] def spin_unlockExport : AtomSep.ObjLink.ExportDef :=
  { name := "spin_unlock", atom := spin_unlockAtomId, offset := 0, weak := false }

@[expose] def latch_signalExport : AtomSep.ObjLink.ExportDef :=
  { name := "latch_signal", atom := latch_signalAtomId, offset := 0, weak := false }

@[expose] def latch_waitExport : AtomSep.ObjLink.ExportDef :=
  { name := "latch_wait", atom := latch_waitAtomId, offset := 0, weak := false }

@[expose] def child_mainExport : AtomSep.ObjLink.ExportDef :=
  { name := "child_main", atom := child_mainAtomId, offset := 0, weak := false }

@[expose] def g_buf_childExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_buf_child", atom := g_buf_childAtomId, offset := 0, weak := false }

@[expose] def g_lockExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_lock", atom := g_lockAtomId, offset := 0, weak := false }

@[expose] def g_totalExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_total", atom := g_totalAtomId, offset := 0, weak := false }

@[expose] def g_doneExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_done", atom := g_doneAtomId, offset := 0, weak := false }

@[expose] def parent_mainExport : AtomSep.ObjLink.ExportDef :=
  { name := "parent_main", atom := parent_mainAtomId, offset := 0, weak := false }

@[expose] def g_buf_parentExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_buf_parent", atom := g_buf_parentAtomId, offset := 0, weak := false }

@[expose] def startExport : AtomSep.ObjLink.ExportDef :=
  { name := "_start", atom := startAtomId, offset := 0, weak := false }

@[expose] def g_worker_stackExport : AtomSep.ObjLink.ExportDef :=
  { name := "g_worker_stack", atom := g_worker_stackAtomId, offset := 0, weak := false }

end ProofLib.Arm64.Testing.Concurrency.CompiledMtDemo
end
