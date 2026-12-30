/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.AllocLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RawVecLeaves
public import VerifiedLibraries.RustStdX86.Proofs.StdLeaves
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.FmtLeaves
public import VerifiedLibraries.RustStdX86.Proofs.WriteFmtLeaves
public import VerifiedLibraries.RustStdX86.Proofs.PrintLeaves
public import VerifiedLibraries.RustStdX86.Proofs.StdinLeaves
public import VerifiedLibraries.RustStdX86.Proofs.MemchrLeaves
public import VerifiedLibraries.RustStdX86.Proofs.StepExtras
public import VerifiedLibraries.RustStdX86.Proofs.FmtWrite
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv
public import VerifiedLibraries.RustStdX86.Proofs.BuiltinsDivMod
public import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultRead
public import VerifiedLibraries.RustStdX86.Proofs.StdinReadToEnd
public import VerifiedLibraries.RustStdX86.Proofs.LangStart
public import VerifiedLibraries.RustStdX86.Proofs.FullIface
public import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
public import VerifiedLibraries.RustStdX86.Proofs.OnceCall
public import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
public import VerifiedLibraries.RustStdX86.Proofs.TlsGd
public import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
public import VerifiedLibraries.RustStdX86.Proofs.DropHandler
public import VerifiedLibraries.RustStdX86.Proofs.MakeHandler
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupSwap
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupWarm
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDeps
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain2
public import VerifiedLibraries.RustStdX86.Proofs.StdoutLockWriteAll
public import VerifiedLibraries.RustStdX86.Proofs.U64FmtInner
public import VerifiedLibraries.RustStdX86.Proofs.StdoutFmtChain
public import VerifiedLibraries.RustStdX86.Proofs.DisplayU64
public import VerifiedLibraries.RustStdX86.Proofs.StdoutPrintChain
public import VerifiedLibraries.RustStdX86.Proofs.StdioRefWrappers
public import VerifiedLibraries.RustStdX86.Proofs.ArgsOs

/-!
# Verified Rust `1.98.1` `x86_64-unknown-linux-musl` `std` Runtime (`VerifiedLibraries.RustStdX86`)

Umbrella module re-exporting the extracted `RustStdX86Atoms` object units, canonical
`ProofLib.X86.ABI.FnSpec` contracts and `RustStdX86Iface` / `RustStdX86FullIface` bundles
(`Spec`, `FullIface`), and verified placement-generic runtime proofs (`AllocLeaves`,
`RawVecLeaves`, `RawVecGrow`, `StdLeaves`, `BuiltinsLeaves`, `BuiltinsDiv`, `BuiltinsDivMod`,
`RuntimeLeaves`, `FmtLeaves`, `FmtWrite`, `WriteFmtLeaves`, `PrintLeaves`, `StdinLeaves`,
`StdinDefaultRead`, `StdinReadToEnd`, `MemchrLeaves`, `OnceLeaves`, `OnceCallTail`, `OnceCall`,
`OnceLockInit`, `TlsGd`, `DropHandler`, `MakeHandler`, `LangStart`, `LangStartCleanupBase`,
`LangStartCleanupSwap`, `LangStartCleanupWarm`, `LangStartDeps`, `StdoutWriteChain`,
`StdoutWriteChain2`, `StdoutLockWriteAll`, `U64FmtInner`, `DisplayU64`, `StdoutPrintChain`,
`StepExtras`, `StepExtrasW5`, `StepHelpers`).
-/
