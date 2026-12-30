/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Malformed-Subcommand Word Comparison Helpers (`Cli.MainExecParse6`)

Pure word-comparison lemmas showing that `"send"` / `"recv"` / `"init"` / `"keygen"` little-endian
word tests reject any `PrintableAsciiArg` string distinct from those subcommands in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse6

open Arm64 ProofLib
open Arm64.Process (bytesOfString)
open CryptoVerification.SignalSession (PrintableAsciiArg)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  printableAscii_eq_of_bytesOfString_eq four_bytes_eq_of_word32 six_bytes_eq_of_words
)

theorem bytesOfString_send : bytesOfString "send" = leBytes32 0x646e6573#32 := by decide
theorem bytesOfString_recv : bytesOfString "recv" = leBytes32 0x76636572#32 := by decide
theorem bytesOfString_init : bytesOfString "init" = leBytes32 0x74696e69#32 := by decide
theorem bytesOfString_keygen :
    bytesOfString "keygen" = leBytes32 0x6779656b#32 ++ leBytes16 0x6e65#16 := by decide

private theorem literal_ascii_lt256 {lit : String}
    (h : lit.toList.all (fun c => decide (c.toNat < 256)) = true) :
    ∀ c ∈ lit.toList, c.toNat < 256 := fun c hc =>
  of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem word32_ne_send {s : String} (hs : PrintableAsciiArg s) (hne : s ≠ "send")
    (hlen : (bytesOfString s).length = 4) :
    word32OfBytesLE (bytesOfString s) 0 ≠ 0x646e6573#32 := by
  intro hw
  have hbs : bytesOfString s = bytesOfString "send" := by
    rw [bytesOfString_send]
    exact four_bytes_eq_of_word32 hlen hw
  exact hne (printableAscii_eq_of_bytesOfString_eq hs (literal_ascii_lt256 (by decide)) hbs)

theorem word32_ne_recv {s : String} (hs : PrintableAsciiArg s) (hne : s ≠ "recv")
    (hlen : (bytesOfString s).length = 4) :
    word32OfBytesLE (bytesOfString s) 0 ≠ 0x76636572#32 := by
  intro hw
  have hbs : bytesOfString s = bytesOfString "recv" := by
    rw [bytesOfString_recv]
    exact four_bytes_eq_of_word32 hlen hw
  exact hne (printableAscii_eq_of_bytesOfString_eq hs (literal_ascii_lt256 (by decide)) hbs)

theorem word32_ne_init {s : String} (hs : PrintableAsciiArg s) (hne : s ≠ "init")
    (hlen : (bytesOfString s).length = 4) :
    word32OfBytesLE (bytesOfString s) 0 ≠ 0x74696e69#32 := by
  intro hw
  have hbs : bytesOfString s = bytesOfString "init" := by
    rw [bytesOfString_init]
    exact four_bytes_eq_of_word32 hlen hw
  exact hne (printableAscii_eq_of_bytesOfString_eq hs (literal_ascii_lt256 (by decide)) hbs)

theorem words_ne_keygen {s : String} (hs : PrintableAsciiArg s) (hne : s ≠ "keygen")
    {b0 b1 b2 b3 b4 b5 : BitVec 8}
    (heq : bytesOfString s = [b0, b1, b2, b3, b4, b5]) :
    word32OfBytesLE [b0, b1, b2, b3] 0 ≠ 0x6779656b#32 ∨
    word16OfBytesLE [b4, b5] 0 ≠ 0x6e65#16 := by
  by_cases h4 : word32OfBytesLE [b0, b1, b2, b3] 0 = 0x6779656b#32
  · right
    intro h2
    have hbs : bytesOfString s = bytesOfString "keygen" := by
      rw [heq, bytesOfString_keygen]
      exact six_bytes_eq_of_words h4 h2
    exact hne (printableAscii_eq_of_bytesOfString_eq hs (literal_ascii_lt256 (by decide)) hbs)
  · exact Or.inl h4

end LibsignalBinary.Proofs.Cli.MainExecParse6
