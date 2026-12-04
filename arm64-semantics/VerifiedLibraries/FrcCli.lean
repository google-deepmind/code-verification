/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Pure
public import VerifiedLibraries.FrcCli.Proofs.RuntimeDeps
public import VerifiedLibraries.FrcCli.Proofs.ReadWrite
public import VerifiedLibraries.FrcCli.Proofs.InitLibc
public import VerifiedLibraries.FrcCli.Proofs.Streq
public import VerifiedLibraries.FrcCli.Proofs.WriteAll
public import VerifiedLibraries.FrcCli.Proofs.Iface
public import VerifiedLibraries.FrcCli.Proofs.ReadAll
public import VerifiedLibraries.FrcCli.Proofs.Main
public import VerifiedLibraries.FrcCli.Proofs.CodecBridge

/-!
# Verified Bidirectional C Codec CLI Driver Umbrella (`VerifiedLibraries.FrcCli`)

- **Layer / Role**: Reusable verified C CLI driver and hybrid static `musl` runtime library
  (`VerifiedLibraries.FrcCli`, paired with `VerifiedLibraries.Mallocng`).
- **Purpose**:
  1. Re-exports all verified `FrcCli` C driver modules (`frc_streq`, `frc_read_all`,
     `frc_write_all`, `main`), hybrid `musl` CRT / `__init_libc` / allocator-dependency / stdio
     transports (`RuntimeDeps`, `ReadWrite`, `InitLibc`), the codec adapter contract
     (`FrcCCodecIface` in `Iface`), and the end-to-end whole-binary `Specs.Codec.CodecSpec` bridge
     (`CodecBridge`).
  2. Verifies `@[fn_spec]` registry completeness across all 58 carved `CodeAtom`s in
     `libfrc_cli_runtime.a` via `#check_fn_specs`.
  3. Provides turnkey whole-binary linking bundles (`FrcCWholeElfPlacement`, `FrcCDriverLoadedCtx`,
     `FrcCDriverWritableInit`, `FrcWorldInitOk`) and whole-ELF theorems (`frc_c_decode_stmt`,
     `frc_c_encode_stmt`, `frc_c_codec_stmt`) discharging `CodecSpec.{DecodeStmt, EncodeStmt,
     CodecStmt}` from `elab_static_carve` outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

-- Verify `@[fn_spec]` coverage across all 58 `CodeAtom`s in `libfrc_cli_runtime.a`
-- (`frc_codec` is caller-supplied per codec library; `_start_c` is an internal non-ABI jump target
-- entered solely from `startAtom`).
#check_fn_specs [
  frc_cli_text_s0Atom,
  mainAtom,
  frc_streqAtom,
  frc_read_allAtom,
  frc_write_allAtom,
  startAtom,
  start_cAtom,
  libc_start_main_text_s0Atom,
  initAtom,
  init_sspAtom,
  init_libcAtom,
  libc_start_initAtom,
  libc_start_mainAtom,
  libc_start_main_stage2Atom,
  init_tls_text_s0Atom,
  init_tpAtom,
  copy_tlsAtom,
  init_tlsAtom,
  exit_text_s0Atom,
  funcs_on_exitAtom,
  libc_exit_finiAtom,
  exitAtom,
  exit_exit_text_s0Atom,
  exit_exitAtom,
  set_thread_areaAtom,
  read_text_s0Atom,
  readAtom,
  write_text_s0Atom,
  writeAtom,
  syscall_cp_text_s0Atom,
  syscall_cp_cAtom,
  syscall_cpAtom,
  default_attr_text_s0Atom,
  environ_text_s0Atom,
  defsysinfo_text_s0Atom,
  libc_text_s0Atom,
  errno_location_text_s0Atom,
  errno_locationAtom,
  lock_text_s0Atom,
  lockAtom,
  unlockAtom,
  memcpyAtom,
  memsetAtom,
  memmove_text_s0Atom,
  memmoveAtom,
  mmap_text_s0Atom,
  vm_waitAtom,
  mmapAtom,
  mprotect_text_s0Atom,
  mprotectAtom,
  mremap_text_s0Atom,
  mremap_vm_waitAtom,
  mremapAtom,
  munmap_text_s0Atom,
  munmap_vm_waitAtom,
  munmapAtom,
  syscall_ret_text_s0Atom,
  syscall_retAtom
] ignoring ["_start_c", "frc_codec"]

end VerifiedLibraries.FrcCli

end
