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
  { name := "base64_simd_x86"
    config := "Proofs/Build/translation_x86.toml"
    inputs := #[
      "Proofs/Build/translation_x86.toml",
      "Proofs/Build/build_atoms_x86.sh",
      "Implementation/config.h",
      "Implementation/libbase64_x86_64.elf"
    ]
    outputs := #[
      "Generated/Base64X86Atoms.lean",
      "Generated/Base64X86Atoms.bin",
      "Generated/Base64X86Placement.lean"
    ] }
]

def elfPlacementSpecs : Array ElfPlacementSpec := #[
  { name := "base64_simd_x86"
    elf := "Implementation/libbase64_x86_64.elf"
    elfSha256 := "c7e5667c28b5563697419f87912c592068830473a45a5fafe0a43732edd73f34"
    placementOut := "Generated/Base64BinX86Placement.lean"
    prefixIdent := "base64BinX86"
    placementNamespace := "CaseStudies.Base64SimdX86.X86"
    requireExports := #[
      "base64_encode",
      "base64_decode",
      "codec_choose",
      "base64_stream_encode_plain",
      "base64_stream_decode_plain",
      "base64_stream_encode_ssse3",
      "base64_stream_decode_ssse3",
      "base64_stream_encode_avx2",
      "base64_stream_decode_avx2"
    ]
    units := #[
      "CaseStudies/Base64SimdX86/Proofs/Build/translation_x86.toml=CaseStudies.Base64SimdX86.Generated.Base64X86Atoms:CaseStudies.Base64SimdX86.X86"
    ] }
]

def allGeneratedOutputs : Array String :=
  exportTargetSpecs.foldl (fun acc s => acc ++ s.outputs) #[] ++
    elfPlacementSpecs.map (·.placementOut)

package «casestudy-base64simdx86» where
  version := v!"0.1.0"
  srcDir := "../.."
  packagesDir := "../../.lake/packages"
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs
  leanOptions := standardLeanOptions

require «asm-core» from "../../AsmCore"
require x86 from "../../X86"
require «prooflib-core» from "../../ProofLib/Core"
require «prooflib-x86» from "../../ProofLib/X86"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let genRelDir := "Generated"
  let genModPrefix := "CaseStudies.Base64SimdX86.Generated"
  let (depTrace, outFiles) ←
    ensureRustExports pkg.dir exportTargetSpecs "rustExports" #["base64"] repoRoot genRelDir genModPrefix
  addTrace depTrace
  let (plTrace, plFiles) ←
    ensureElfPlacements pkg.dir elfPlacementSpecs depTrace "rustExports" repoRoot genRelDir (fetchTargets := #["base64"])
  addTrace plTrace
  let (decX86Trace, decX86Files, decX86RelOutputs) ←
    ensureX86Decompiles pkg.dir "Proofs/Build/decompile_x86.toml" (depTrace.mix plTrace) "rustExports" repoRoot genRelDir
  addTrace decX86Trace
  let knownOutputs := allGeneratedOutputs ++ decX86RelOutputs
  cleanupStaleGeneratedFiles (pkg.dir / "Generated") genRelDir knownOutputs
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" knownOutputs
  addTrace outTrace
  return outFiles ++ plFiles ++ decX86Files

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `CaseStudies.Base64SimdX86.Generated

lean_lib Generated where
  roots := #[`CaseStudies.Base64SimdX86.Generated.Base64X86Atoms,
             `CaseStudies.Base64SimdX86.Generated.Base64X86Placement,
             `CaseStudies.Base64SimdX86.Generated.Base64BinX86Placement,
             `CaseStudies.Base64SimdX86.Generated.Base64X86TopCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86PlainEncodeCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86PlainDecodeCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3EncodeCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3DecodeCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86Avx2EncodeCerts,
             `CaseStudies.Base64SimdX86.Generated.Base64X86Avx2DecodeCerts]
  globs := #[.submodules `CaseStudies.Base64SimdX86.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «CaseStudies.Base64SimdX86» where
  roots := #[`CaseStudies.Base64SimdX86.Spec]
  globs := #[.andSubmodules `CaseStudies.Base64SimdX86.Spec,
             .submodules `CaseStudies.Base64SimdX86.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Theorems where
  roots := #[`CaseStudies.Base64SimdX86.Theorems]
  globs := #[.andSubmodules `CaseStudies.Base64SimdX86.Theorems]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
