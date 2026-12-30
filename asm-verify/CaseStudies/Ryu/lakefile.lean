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

include_lake_file "../../scripts/LakeExports.lean"

def exportTargetSpecs : Array ExportTargetSpec := #[
  { name := "ryu"
    config := "Proofs/Build/ryu_atoms.toml"
    inputs := #[
      "Proofs/Build/ryu_atoms.toml",
      "Proofs/Build/build_ryu.sh",
      "Implementation/.cargo/config.toml",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/src/lib.rs",
      "../../../third_party/ryu-1.0.23/Cargo.toml",
      "../../../third_party/ryu-1.0.23/src/buffer/mod.rs",
      "../../../third_party/ryu-1.0.23/src/common.rs",
      "../../../third_party/ryu-1.0.23/src/d2s.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_full_table.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_intrinsics.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_small_table.rs",
      "../../../third_party/ryu-1.0.23/src/digit_table.rs",
      "../../../third_party/ryu-1.0.23/src/f2s.rs",
      "../../../third_party/ryu-1.0.23/src/f2s_intrinsics.rs",
      "../../../third_party/ryu-1.0.23/src/lib.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/exponent.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/mantissa.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/mod.rs",
      "../../../third_party/ryu-1.0.23/src/s2d.rs",
      "../../../third_party/ryu-1.0.23/src/s2f.rs"
    ]
    outputs := #[
      "Generated/RyuAtoms.lean",
      "Generated/RyuAtoms.bin"
    ] },
  { name := "ryu_cli_main"
    config := "Proofs/Build/main_atom.toml"
    inputs := #[
      "Proofs/Build/main_atom.toml",
      "Proofs/Build/build_main.sh",
      "Implementation/ryu_cli.c"
    ]
    outputs := #[
      "Generated/RyuCliMainAtoms.lean",
      "Generated/RyuCliMainAtoms.bin"
    ] },
  { name := "ryu_x86"
    config := "Proofs/Build/ryu_atoms_x86.toml"
    inputs := #[
      "Proofs/Build/ryu_atoms_x86.toml",
      "Proofs/Build/build_ryu_x86.sh",
      "Implementation/.cargo/config.toml",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/src/lib.rs",
      "Implementation/ryu_cli_x86_64.elf",
      "../../../third_party/ryu-1.0.23/Cargo.toml",
      "../../../third_party/ryu-1.0.23/src/buffer/mod.rs",
      "../../../third_party/ryu-1.0.23/src/common.rs",
      "../../../third_party/ryu-1.0.23/src/d2s.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_full_table.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_intrinsics.rs",
      "../../../third_party/ryu-1.0.23/src/d2s_small_table.rs",
      "../../../third_party/ryu-1.0.23/src/digit_table.rs",
      "../../../third_party/ryu-1.0.23/src/f2s.rs",
      "../../../third_party/ryu-1.0.23/src/f2s_intrinsics.rs",
      "../../../third_party/ryu-1.0.23/src/lib.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/exponent.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/mantissa.rs",
      "../../../third_party/ryu-1.0.23/src/pretty/mod.rs",
      "../../../third_party/ryu-1.0.23/src/s2d.rs",
      "../../../third_party/ryu-1.0.23/src/s2f.rs"
    ]
    outputs := #[
      "Generated/RyuX86Atoms.lean",
      "Generated/RyuX86Atoms.bin",
      "Generated/RyuX86Placement.lean"
    ] },
  { name := "ryu_cli_main_x86"
    config := "Proofs/Build/main_atom_x86.toml"
    inputs := #[
      "Proofs/Build/main_atom_x86.toml",
      "Proofs/Build/build_main_x86.sh",
      "Implementation/ryu_cli.c",
      "Implementation/ryu_cli_x86_64.elf"
    ]
    outputs := #[
      "Generated/RyuCliMainX86Atoms.lean",
      "Generated/RyuCliMainX86Atoms.bin",
      "Generated/RyuCliMainX86Placement.lean"
    ] }
]

def elfPlacementSpecs : Array ElfPlacementSpec := #[
  { name := "ryu_cli"
    elf := "Implementation/ryu_cli.elf"
    elfSha256 := "1fb11effc62773fd279c46c271f0b410ff0f73b75e586d71dd6076193bb9be2b"
    placementOut := "Generated/RyuCliBinPlacement.lean"
    prefixIdent := "ryuCliBin"
    placementNamespace := "CaseStudies.Ryu"
    requireExports := #["_start", "main", "ryu_format_f64", "ryu_format_f32"]
    units := #[
      "VerifiedLibraries/Musl/Implementation/translation.toml=VerifiedLibraries.Musl.Generated.MuslAtoms:VerifiedLibraries.Musl",
      "CaseStudies/Ryu/Proofs/Build/ryu_atoms.toml=CaseStudies.Ryu.Generated.RyuAtoms:CaseStudies.Ryu",
      "CaseStudies/Ryu/Proofs/Build/main_atom.toml=CaseStudies.Ryu.Generated.RyuCliMainAtoms:CaseStudies.Ryu"
    ] },
  { name := "ryu_cli_x86"
    elf := "Implementation/ryu_cli_x86_64.elf"
    elfSha256 := "90aef57a0cc0f10f28114227f5ba61d62e19c81555836f0401ab8f5399f9ed09"
    placementOut := "Generated/RyuBinX86Placement.lean"
    prefixIdent := "ryuBinX86"
    placementNamespace := "CaseStudies.Ryu.X86"
    requireExports := #["_start", "main", "ryu_format_f64", "ryu_format_f32"]
    units := #[
      "VerifiedLibraries/MuslX86/Implementation/translation.toml=VerifiedLibraries.MuslX86.Generated.MuslX86Atoms:VerifiedLibraries.MuslX86",
      "CaseStudies/Ryu/Proofs/Build/ryu_atoms_x86.toml=CaseStudies.Ryu.Generated.RyuX86Atoms:CaseStudies.Ryu.X86",
      "CaseStudies/Ryu/Proofs/Build/main_atom_x86.toml=CaseStudies.Ryu.Generated.RyuCliMainX86Atoms:CaseStudies.Ryu.X86"
    ] }
]

def allGeneratedOutputs : Array String :=
  exportTargetSpecs.foldl (fun acc s => acc ++ s.outputs) #[] ++
    elfPlacementSpecs.map (·.placementOut)

package «casestudy-ryu» where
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
require «verified-libraries-arm64» from "../../VerifiedLibraries/Arm64"
require «verified-libraries-x86» from "../../VerifiedLibraries/X86"

meta if get_config? env = some "dev" then
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "v4.37.0"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let genRelDir := "Generated"
  let genModPrefix := "CaseStudies.Ryu.Generated"
  let (depTrace, outFiles) ←
    ensureRustExports pkg.dir exportTargetSpecs "rustExports" #["ryu"] repoRoot genRelDir genModPrefix
  addTrace depTrace
  let (plTrace, plFiles) ←
    ensureElfPlacements pkg.dir elfPlacementSpecs depTrace "rustExports" repoRoot genRelDir (fetchTargets := #["ryu"])
  addTrace plTrace
  let (decTrace, decFiles, decRelOutputs) ←
    ensureDecompiles pkg.dir "Proofs/Build/decompile.toml" (depTrace.mix plTrace) "rustExports" repoRoot genRelDir
  addTrace decTrace
  let (decX86Trace, decX86Files, decX86RelOutputs) ←
    ensureX86Decompiles pkg.dir "Proofs/Build/decompile_x86.toml" (depTrace.mix plTrace) "rustExportsX86" repoRoot genRelDir
  addTrace decX86Trace
  let knownOutputs := allGeneratedOutputs ++ decRelOutputs ++ decX86RelOutputs
  cleanupStaleGeneratedFiles (pkg.dir / "Generated") genRelDir knownOutputs
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" knownOutputs
  addTrace outTrace
  return outFiles ++ plFiles ++ decFiles ++ decX86Files

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `CaseStudies.Ryu.Generated

lean_lib Generated where
  roots := #[`CaseStudies.Ryu.Generated.RyuAtoms,
             `CaseStudies.Ryu.Generated.RyuCliMainAtoms,
             `CaseStudies.Ryu.Generated.RyuCliBinPlacement,
             `CaseStudies.Ryu.Generated.RyuX86Atoms,
             `CaseStudies.Ryu.Generated.RyuX86Placement,
             `CaseStudies.Ryu.Generated.RyuX86LeafCerts,
             `CaseStudies.Ryu.Generated.RyuX86EntryCerts,
             `CaseStudies.Ryu.Generated.RyuX86Format32Certs,
             `CaseStudies.Ryu.Generated.RyuX86Format64Certs,
             `CaseStudies.Ryu.Generated.RyuCliMainX86Atoms,
             `CaseStudies.Ryu.Generated.RyuCliMainX86Placement,
             `CaseStudies.Ryu.Generated.RyuBinX86Placement]
  globs := #[.submodules `CaseStudies.Ryu.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib RyuSpecX86 where
  roots := #[`CaseStudies.Ryu.Spec.Model,
             `CaseStudies.Ryu.Spec.Core,
             `CaseStudies.Ryu.Spec.TopX86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib RyuProofsX86 where
  roots := #[`CaseStudies.Ryu.Proofs.X86.RoTables,
             `CaseStudies.Ryu.Proofs.X86.Memmove,
             `CaseStudies.Ryu.Proofs.X86.WriteMantissaLong,
             `CaseStudies.Ryu.Proofs.X86.Format32,
             `CaseStudies.Ryu.Proofs.X86.Format64,
             `CaseStudies.Ryu.Proofs.X86.MainSteps,
             `CaseStudies.Ryu.Proofs.X86.MainHelpers,
             `CaseStudies.Ryu.Proofs.X86.MainLoop,
             `CaseStudies.Ryu.Proofs.X86.Main,
             `CaseStudies.Ryu.Proofs.X86.Link]
  globs := #[.submodules `CaseStudies.Ryu.Proofs.X86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib RyuTheoremsX86 where
  roots := #[`CaseStudies.Ryu.Theorems.TopX86]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «CaseStudies.Ryu» where
  roots := #[`CaseStudies.Ryu.Spec]
  globs := #[.andSubmodules `CaseStudies.Ryu.Spec,
             .submodules `CaseStudies.Ryu.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Theorems where
  roots := #[`CaseStudies.Ryu.Theorems]
  globs := #[.andSubmodules `CaseStudies.Ryu.Theorems]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
