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

structure SubLibExport where
  subDir : String
  stampName : String
  genModPrefix : String
  specs : Array ExportTargetSpec

def x86SubLibExports : Array SubLibExport := #[
  { subDir := "MuslX86"
    stampName := "rustExports_musl_x86"
    genModPrefix := "VerifiedLibraries.MuslX86.Generated"
    specs := #[
      { name := "musl_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslX86Atoms.lean",
          "Generated/MuslX86Atoms.bin"
        ] }
    ] },
  { subDir := "CxxAbiX86"
    stampName := "rustExports_cxx_abi_x86"
    genModPrefix := "VerifiedLibraries.CxxAbiX86.Generated"
    specs := #[
      { name := "cxx_abi_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh",
          "../CxxAbi/Implementation/cxx_abi.cc"
        ]
        outputs := #[
          "Generated/CxxAbiX86Atoms.lean"
        ] }
    ] },
  { subDir := "MuslRustX86"
    stampName := "rustExports_musl_rust_x86"
    genModPrefix := "VerifiedLibraries.MuslRustX86.Generated"
    specs := #[
      { name := "musl_rust_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslRustX86Atoms.lean",
          "Generated/MuslRustX86Atoms.bin"
        ] }
    ] },
  { subDir := "MallocngX86"
    stampName := "rustExports_mallocng_x86"
    genModPrefix := "VerifiedLibraries.MallocngX86.Generated"
    specs := #[
      { name := "mallocng_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MallocngX86Atoms.lean",
          "Generated/MallocngX86Atoms.bin"
        ] }
    ] },
  { subDir := "RustStdX86"
    stampName := "rustExports_rust_std_x86"
    genModPrefix := "VerifiedLibraries.RustStdX86.Generated"
    specs := #[
      { name := "rust_std_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/RustStdX86Atoms.lean",
          "Generated/RustStdX86Atoms.bin"
        ] }
    ] },
  { subDir := "LibcxxX86"
    stampName := "rustExports_libcxx_x86"
    genModPrefix := "VerifiedLibraries.LibcxxX86.Generated"
    specs := #[
      { name := "libcxx_x86"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/LibcxxX86Atoms.lean",
          "Generated/LibcxxX86Atoms.bin"
        ] }
    ] }
]

package «verified-libraries-x86» where
  version := v!"0.1.0"
  srcDir := "../.."
  packagesDir := "../../.lake/packages"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require «asm-core» from "../../AsmCore"
require x86 from "../../X86"
require «prooflib-core» from "../../ProofLib/Core"
require «prooflib-x86» from "../../ProofLib/X86"
require «verified-libraries-core» from "../Core"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let vlDir := pkg.dir / ".."
  let genRelDir := "Generated"
  let buildDir := pkg.dir / ".lake" / "build"
  let mut allOutFiles : Array FilePath := #[]
  for entry in x86SubLibExports do
    let libDir := vlDir / entry.subDir
    let libOutputs := entry.specs.foldl (fun acc s => acc ++ s.outputs) #[]
    let (depTrace, outFiles) ←
      ensureRustExports libDir entry.specs entry.stampName #["none"] repoRoot genRelDir entry.genModPrefix buildDir
    addTrace depTrace
    let (x86DecTrace, x86DecFiles, x86DecRelOutputs) ←
      ensureX86Decompiles libDir "Proofs/Build/decompile_x86.toml" depTrace entry.stampName repoRoot genRelDir buildDir
    addTrace x86DecTrace
    let knownOutputs := libOutputs ++ x86DecRelOutputs
    cleanupStaleGeneratedFiles (libDir / "Generated") genRelDir knownOutputs
    let outTrace ← computeRelativeFilesTrace libDir s!"outputs:{entry.subDir}" knownOutputs
    addTrace outTrace
    allOutFiles := allOutFiles ++ outFiles ++ x86DecFiles
  return allOutFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `VerifiedLibraries.MuslX86.Generated

lean_lib Generated where
  roots := #[`VerifiedLibraries.MuslX86.Generated.MuslX86Atoms,
             `VerifiedLibraries.CxxAbiX86.Generated.CxxAbiX86Atoms,
             `VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms,
             `VerifiedLibraries.MallocngX86.Generated.MallocngX86Atoms,
             `VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms,
             `VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms]
  globs := #[.submodules `VerifiedLibraries.MuslX86.Generated,
             .submodules `VerifiedLibraries.CxxAbiX86.Generated,
             .submodules `VerifiedLibraries.MuslRustX86.Generated,
             .submodules `VerifiedLibraries.MallocngX86.Generated,
             .submodules `VerifiedLibraries.RustStdX86.Generated,
             .submodules `VerifiedLibraries.LibcxxX86.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesMuslX86 where
  roots := #[`VerifiedLibraries.MuslX86]
  globs := #[.one `VerifiedLibraries.MuslX86, .submodules `VerifiedLibraries.MuslX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesCxxAbiX86 where
  roots := #[`VerifiedLibraries.CxxAbiX86]
  globs := #[.one `VerifiedLibraries.CxxAbiX86, .submodules `VerifiedLibraries.CxxAbiX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesMuslRustX86 where
  roots := #[`VerifiedLibraries.MuslRustX86]
  globs := #[.one `VerifiedLibraries.MuslRustX86, .submodules `VerifiedLibraries.MuslRustX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesMallocngX86 where
  roots := #[`VerifiedLibraries.MallocngX86]
  globs := #[.one `VerifiedLibraries.MallocngX86, .submodules `VerifiedLibraries.MallocngX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesRustStdX86 where
  roots := #[`VerifiedLibraries.RustStdX86]
  globs := #[.one `VerifiedLibraries.RustStdX86, .submodules `VerifiedLibraries.RustStdX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib VerifiedLibrariesLibcxxX86 where
  roots := #[`VerifiedLibraries.LibcxxX86]
  globs := #[.one `VerifiedLibraries.LibcxxX86, .submodules `VerifiedLibraries.LibcxxX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
