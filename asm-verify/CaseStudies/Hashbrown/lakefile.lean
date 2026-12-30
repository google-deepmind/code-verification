/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL
open System (FilePath)

open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

-- Shared export helpers (`ensureRustExports` passes `--module-prefix` to `elf2lean`).
include_lake_file "../../scripts/LakeExports.lean"

def hashbrownUpstreamInputs : Array String := #[
  "../../../third_party/hashbrown-0.17.1/Cargo.toml",
  "../../../third_party/hashbrown-0.17.1/src/alloc.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/bitmask.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/group/generic.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/group/lsx.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/group/mod.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/group/neon.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/group/sse2.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/mod.rs",
  "../../../third_party/hashbrown-0.17.1/src/control/tag.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/mod.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/helpers.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/map.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/mod.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/raw.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/set.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/rayon/table.rs",
  "../../../third_party/hashbrown-0.17.1/src/external_trait_impls/serde.rs",
  "../../../third_party/hashbrown-0.17.1/src/hasher.rs",
  "../../../third_party/hashbrown-0.17.1/src/lib.rs",
  "../../../third_party/hashbrown-0.17.1/src/macros.rs",
  "../../../third_party/hashbrown-0.17.1/src/map.rs",
  "../../../third_party/hashbrown-0.17.1/src/raw.rs",
  "../../../third_party/hashbrown-0.17.1/src/raw_entry.rs",
  "../../../third_party/hashbrown-0.17.1/src/rustc_entry.rs",
  "../../../third_party/hashbrown-0.17.1/src/scopeguard.rs",
  "../../../third_party/hashbrown-0.17.1/src/set.rs",
  "../../../third_party/hashbrown-0.17.1/src/table.rs",
  "../../../third_party/hashbrown-0.17.1/src/util.rs"
]

def exportTargetSpecs : Array ExportTargetSpec := #[
  { name := "hashbrown_cli"
    config := "Proofs/Build/translation.toml"
    inputs := #[
      "Proofs/Build/translation.toml",
      "Proofs/Build/build_atoms.sh",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/.cargo/config.toml",
      "Implementation/build.rs",
      "Implementation/src/lib.rs",
      "Implementation/src/main.rs",
      "Implementation/hashbrown_cli.elf"
    ] ++ hashbrownUpstreamInputs
    outputs := #[
      "Generated/HashbrownAtoms.lean",
      "Generated/HashbrownAtoms.bin"
    ] },
  { name := "hashbrown_cli_x86"
    config := "Proofs/Build/translation_x86.toml"
    inputs := #[
      "Proofs/Build/translation_x86.toml",
      "Proofs/Build/build_atoms_x86.sh",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/.cargo/config.toml",
      "Implementation/build.rs",
      "Implementation/src/lib.rs",
      "Implementation/src/main.rs",
      "Implementation/hashbrown_cli_x86_64.elf"
    ] ++ hashbrownUpstreamInputs
    outputs := #[
      "Generated/HashbrownX86Atoms.lean",
      "Generated/HashbrownX86Atoms.bin",
      "Generated/HashbrownX86Placement.lean"
    ] }
]

def elfPlacementSpecs : Array ElfPlacementSpec := #[
  { name := "hashbrown_cli"
    elf := "Implementation/hashbrown_cli.elf"
    elfSha256 := "9c0415743bb4bfd56f8166494597606ec6682f063f31acb02f27749c10089d92"
    placementOut := "Generated/HashbrownBinPlacement.lean"
    prefixIdent := "hashbrownBin"
    placementNamespace := "CaseStudies.Hashbrown"
    units := #[
      "VerifiedLibraries/MuslRust/Implementation/translation.toml=VerifiedLibraries.MuslRust.Generated.MuslRustAtoms:VerifiedLibraries.MuslRust",
      "VerifiedLibraries/Mallocng/Implementation/translation.toml=VerifiedLibraries.Mallocng.Generated.MallocngAtoms:VerifiedLibraries.Mallocng",
      "VerifiedLibraries/RustStd/Implementation/translation.toml=VerifiedLibraries.RustStd.Generated.RustStdAtoms:VerifiedLibraries.RustStd",
      "CaseStudies/Hashbrown/Proofs/Build/translation.toml=CaseStudies.Hashbrown.Generated.HashbrownAtoms:CaseStudies.Hashbrown"
    ] },
  { name := "hashbrown_cli_x86"
    elf := "Implementation/hashbrown_cli_x86_64.elf"
    elfSha256 := "a1a1ff213642a51737d08d87864cf6b10dfb56c8f86817a6d2a28005a8f52f26"
    placementOut := "Generated/HashbrownBinX86Placement.lean"
    prefixIdent := "hashbrownBinX86"
    placementNamespace := "CaseStudies.Hashbrown.X86"
    requireExports := #[
      "_start", "main",
      "hashbrown_new", "hashbrown_with_capacity", "hashbrown_insert",
      "hashbrown_get", "hashbrown_contains_key", "hashbrown_remove",
      "hashbrown_len", "hashbrown_is_empty", "hashbrown_clear", "hashbrown_drop",
      "malloc", "realloc", "free",
      "_RNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internal",
      "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin",
      "_RNvXs3_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end",
      "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio6__print",
      "_RNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmt",
      "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc",
      "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc",
      "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc",
      "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed",
      "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc",
      "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc",
      "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc",
      "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed",
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2",
      "_RNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all",
      "_RNvXsp_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"
    ]
    units := #[
      "VerifiedLibraries/MuslRustX86/Implementation/translation.toml=VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms:VerifiedLibraries.MuslRustX86",
      "VerifiedLibraries/MallocngX86/Implementation/translation.toml=VerifiedLibraries.MallocngX86.Generated.MallocngX86Atoms:VerifiedLibraries.MallocngX86",
      "VerifiedLibraries/RustStdX86/Implementation/translation.toml=VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms:VerifiedLibraries.RustStdX86",
      "CaseStudies/Hashbrown/Proofs/Build/translation_x86.toml=CaseStudies.Hashbrown.Generated.HashbrownX86Atoms:CaseStudies.Hashbrown.X86"
    ] }
]

def allGeneratedOutputs : Array String :=
  exportTargetSpecs.foldl (fun acc s => acc ++ s.outputs) #[] ++
    elfPlacementSpecs.map (·.placementOut)

package «casestudy-hashbrown» where
  version := v!"0.1.0"
  srcDir := "../.."
  packagesDir := "../../.lake/packages"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require arm64 from "../../Arm64"
require «prooflib-core» from "../../ProofLib/Core"
require «prooflib-arm64» from "../../ProofLib/Arm64"
require x86 from "../../X86"
require «prooflib-x86» from "../../ProofLib/X86"
require «verified-libraries-x86» from "../../VerifiedLibraries/X86"
require «verified-libraries-arm64» from "../../VerifiedLibraries/Arm64"

meta if get_config? env = some "dev" then
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "v4.37.0"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let genRelDir := "Generated"
  let genModPrefix := "CaseStudies.Hashbrown.Generated"
  let (depTrace, outFiles) ←
    ensureRustExports pkg.dir exportTargetSpecs "rustExports" #["hashbrown"] repoRoot genRelDir genModPrefix
  addTrace depTrace
  let (plTrace, plFiles) ←
    ensureElfPlacements pkg.dir elfPlacementSpecs depTrace "rustExports" repoRoot genRelDir (fetchTargets := #["hashbrown"])
  addTrace plTrace
  let (decTrace, decFiles, decRelOutputs) ←
    ensureDecompiles pkg.dir "Proofs/Build/decompile.toml" (depTrace.mix plTrace) "rustExports" repoRoot genRelDir
  addTrace decTrace
  let (decX86Trace, decX86Files, decX86RelOutputs) ←
    ensureX86Decompiles pkg.dir "Proofs/Build/decompile_x86.toml" (depTrace.mix plTrace) "rustExports" repoRoot genRelDir
  addTrace decX86Trace
  let knownOutputs := allGeneratedOutputs ++ decRelOutputs ++ decX86RelOutputs
  cleanupStaleGeneratedFiles (pkg.dir / "Generated") genRelDir knownOutputs
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" knownOutputs
  addTrace outTrace
  return outFiles ++ plFiles ++ decFiles ++ decX86Files

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `CaseStudies.Hashbrown.Generated

lean_lib Generated where
  roots := #[`CaseStudies.Hashbrown.Generated.HashbrownAtoms,
             `CaseStudies.Hashbrown.Generated.HashbrownBinPlacement,
             `CaseStudies.Hashbrown.Generated.HashbrownX86Atoms,
             `CaseStudies.Hashbrown.Generated.HashbrownX86Placement,
             `CaseStudies.Hashbrown.Generated.HashbrownBinX86Placement,
             `CaseStudies.Hashbrown.Generated.X86.HbAllocShimCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbBasicCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbClearDropCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbCliParseCmdCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbCliRet2Certs,
             `CaseStudies.Hashbrown.Generated.X86.HbContainsKeyCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbGetRemoveCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbInsertCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbRustMainCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbStderrCerts,
             `CaseStudies.Hashbrown.Generated.X86.HbWithCapacityCerts]
  globs := #[.submodules `CaseStudies.Hashbrown.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib HashbrownSpecX86 where
  roots := #[`CaseStudies.Hashbrown.Spec.Core,
             `CaseStudies.Hashbrown.Spec.TopX86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib HashbrownProofsX86 where
  roots := #[`CaseStudies.Hashbrown.Proofs.X86.SwissTable16,
             `CaseStudies.Hashbrown.Proofs.X86.Base,
             `CaseStudies.Hashbrown.Proofs.X86.MapSpecs,
             `CaseStudies.Hashbrown.Proofs.X86.Len,
             `CaseStudies.Hashbrown.Proofs.X86.IsEmpty,
             `CaseStudies.Hashbrown.Proofs.X86.New,
             `CaseStudies.Hashbrown.Proofs.X86.Clear,
             `CaseStudies.Hashbrown.Proofs.X86.Drop,
             `CaseStudies.Hashbrown.Proofs.X86.WithCapacity,
             `CaseStudies.Hashbrown.Proofs.X86.CliParseLeaf,
             `CaseStudies.Hashbrown.Proofs.X86.CliParseSplitDec,
             `CaseStudies.Hashbrown.Proofs.X86.CliParseCmd,
             `CaseStudies.Hashbrown.Proofs.X86.CliPrintBool,
             `CaseStudies.Hashbrown.Proofs.X86.StderrWriteAll,
             `CaseStudies.Hashbrown.Proofs.X86.StepHelpers,
             `CaseStudies.Hashbrown.Proofs.X86.Main,
             `CaseStudies.Hashbrown.Proofs.X86.CliPrintU64,
             `CaseStudies.Hashbrown.Proofs.X86.StderrUnix,
             `CaseStudies.Hashbrown.Proofs.X86.Simd,
             `CaseStudies.Hashbrown.Proofs.X86.Probe16,
             `CaseStudies.Hashbrown.Proofs.X86.ContainsKey,
             `CaseStudies.Hashbrown.Proofs.X86.Get,
             `CaseStudies.Hashbrown.Proofs.X86.Erase16,
             `CaseStudies.Hashbrown.Proofs.X86.Remove,
             `CaseStudies.Hashbrown.Proofs.X86.RehashPure16,
             `CaseStudies.Hashbrown.Proofs.X86.RehashInPlacePure16,
             `CaseStudies.Hashbrown.Proofs.X86.ReserveRehash,
             `CaseStudies.Hashbrown.Proofs.X86.Insert,
             `CaseStudies.Hashbrown.Proofs.X86.RustMainDefs,
             `CaseStudies.Hashbrown.Proofs.X86.RustMain,
             `CaseStudies.Hashbrown.Proofs.X86.LinkAlloc,
             `CaseStudies.Hashbrown.Proofs.X86.LinkIo,
             `CaseStudies.Hashbrown.Proofs.X86.LinkCrt,
             `CaseStudies.Hashbrown.Proofs.X86.ExecveLink]
  globs := #[.submodules `CaseStudies.Hashbrown.Proofs.X86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib HashbrownTheoremsX86 where
  roots := #[`CaseStudies.Hashbrown.Theorems.TopX86]
  globs := #[.one `CaseStudies.Hashbrown.Theorems.TopX86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «CaseStudies.Hashbrown» where
  roots := #[`CaseStudies.Hashbrown.Spec]
  globs := #[.one `CaseStudies.Hashbrown.SpecExamples,
             .andSubmodules `CaseStudies.Hashbrown.Spec,
             .submodules `CaseStudies.Hashbrown.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Theorems where
  roots := #[`CaseStudies.Hashbrown.Theorems]
  globs := #[.andSubmodules `CaseStudies.Hashbrown.Theorems]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
