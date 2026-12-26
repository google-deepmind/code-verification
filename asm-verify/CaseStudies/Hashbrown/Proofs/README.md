# Hashbrown Machine Proofs (`CaseStudies/Hashbrown/Proofs/`)

- **Layer / Role**: Untrusted verification proofs (`Role::Proof`, `0` TCB surface). Trusted whole-binary contracts live in [`../Spec/Top.lean`](../Spec/Top.lean), and the AArch64 ProofLib V5 theorem (`hashbrown_cli_universal`) lives in [`../Theorems/Top.lean`](../Theorems/Top.lean) (alongside x86-64 ProofLib V5 in [`../Theorems/TopX86.lean`](../Theorems/TopX86.lean)).

## Proof Layout

- **Shared pure models & contracts (`Proofs/`)**:
  - [`Pure/`](Pure): Zero-ISA/zero-SepLogic mathematical models (`Defs.lean`, `ControlGroup.lean`, `SwissTable.lean`, `CliModel.lean`).
  - [`Base.lean`](Base.lean): `RawMapHdr`, `rawMapHdrOwn`, `TableBackingOwn`, `TableBucketsOwn`, and `U64MapOwn` tying the 32-byte `RawTable` header (`ctrl`, `bucketMask`, `growthLeft`, `items`) and backing allocation to `SwissTableInv` and `RefinesAssocMap`, plus `HashbrownAppPlacement`.
  - [`MapSpecs.lean`](MapSpecs.lean): Shared AAPCS64 contracts (`hbNewSpec`, `hbLenSpec`, `hbIsEmptySpec`, `hbClearSpec`, `hbContainsKeySpec`, `hbGetSpec`, `hbRemoveSpec`, `hbDropSpec`, `hbWithCapacitySpec`, `hbInsertSpec`) and `HashbrownMapOps`.
  - [`AllocShims.lean`](AllocShims.lean): 1-insn `ret` + 4 tail-jump26 allocator shims (`HashbrownAllocShimCtx`).
  - [`Build/decompile.toml`](Build/decompile.toml): Declarative out-of-source ProofLib V5 (`v4 = true`, `v4_atom_bridge = true`, `v4_no_tpidr = true`, `v4_emit_with = true`, `v4_l2 = true`) `arm64-decompile` config wired into [`../lakefile.lean`](../lakefile.lean) via `ensureDecompiles`, generating `.gitignore`d `Generated/*Decomp.lean`.
- **AArch64 ProofLib V5 proofs (`Proofs/V2/`, module paths preserved for zero-TCB compatibility with `Theorems/Top.lean` & `Testing/`)**:
  - SwissTable operations (ProofLib V5 `MidProg` + built-in `Arm64RawStep` 8B NEON steppers): [`V2/Len.lean`](V2/Len.lean), [`V2/IsEmpty.lean`](V2/IsEmpty.lean), [`V2/New.lean`](V2/New.lean), [`V2/Drop.lean`](V2/Drop.lean), [`V2/Clear.lean`](V2/Clear.lean), [`V2/ContainsKey.lean`](V2/ContainsKey.lean), [`V2/Get.lean`](V2/Get.lean), [`V2/Remove.lean`](V2/Remove.lean), [`V2/Insert.lean`](V2/Insert.lean), and [`V2/RehashInPlace.lean`](V2/RehashInPlace.lean) (`hashbrown_with_capacity` and `RawTable::reserve_rehash` adapt the upstream ProofLib V5 templates in `VerifiedLibraries.RustStd.Proofs.Collections.{RawTableWithCapacity, RawTableReserveRehash16Fx}`).
  - CLI & whole-binary link: [`V2/CliHelpers.lean`](V2/CliHelpers.lean), [`V2/CliPrint.lean`](V2/CliPrint.lean), [`V2/Stderr.lean`](V2/Stderr.lean), [`V2/RustMain.lean`](V2/RustMain.lean), [`V2/RustMainTop.lean`](V2/RustMainTop.lean), [`V2/Main.lean`](V2/Main.lean), [`V2/ExecveLink.lean`](V2/ExecveLink.lean), [`V2/Link.lean`](V2/Link.lean).
- **X86-64 ProofLib V5 proofs (`Proofs/X86/`, backing `Theorems/TopX86.lean`)**: Full x86-64 SwissTable + CLI + whole-binary link proofs over `ProofLib.X86.Program.Tiers` and `ProofLib.Core.V5.MidProg`.
