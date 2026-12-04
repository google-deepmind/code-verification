/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Reduce
public import Lean.Exception

/-!
# Binary-Dependent Niche Constants

**Checked by Lean.** Rust niche discriminant constants and the `asm64%` compile-time elaborator
consumed by `LibsignalBinary/Proofs/` layout and codec proofs.

Each constant in section `(a)` is written `abbrev NAME : Nat := VALUE` on a single line and checked
against `rustc` 1.98.1 const-eval (`third_party/libsignal/libsignal-session/tools/layout-replica/`).
The `asm64%` elaborator reduces closed `Nat` expressions over `AsmConstants` to inline `BitVec 64`
numerals at elaboration time.
-/

public section

namespace AsmConstants

/-! ## (a) Rust type layout (rustc 1.98.1, `aarch64-unknown-linux-gnu`)

Checked by rustc const-eval against the real vendored types and layout replica (`check_asm_constants.sh`). -/

/-- `None` of an `Option<Vec-like>` (`Option<Chain>`, `Option<chain::ChainKey>`,
    `Option<PendingPreKey>`, ...): the capacity word `usize::MAX`. -/
abbrev optionVecNoneWord : Nat := 0xFFFFFFFFFFFFFFFF
/-- The `Err` tag word of `Result<T, SPE>` for `T` = `SignalMessage` / `OutgoingTripleRatchet`. -/
abbrev resultErrTag : Nat := 0xFFFFFFFFFFFFFFFF
/-- The `Ok` tag word of `Result<Vec<u8>, SPE>`. -/
abbrev resultVecOkTag : Nat := 0xFFFFFFFFFFFFFFFE
/-- SPE word 0 of the non-dataful variant with index `i` is `speNicheBase + i`. -/
abbrev speNicheBase : Nat := 0x8000000000000000

/-! ## (b) The `asm64%` elaborator -/

open Lean Elab Term Meta

public meta section

/-- The value of a closed `Nat` term over the constants above (`AsmConstants` is open in it). -/
def evalAsmNat (stx : Syntax) : TermElabM Nat := do
  let e ← elabTermEnsuringType (← `(open AsmConstants in ($(⟨stx⟩) : Nat))) (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then
    throwErrorAt stx "asm64%: `{e}` is not a closed `Nat` term"
  let r ← withTransparency .default <| Meta.reduce e
  match r.rawNatLit?, r.nat? with
  | some n, _ => return n
  | none, some n => return n
  | none, none => throwErrorAt stx "asm64%: `{e}` does not evaluate to a numeral (got `{r}`)"

/-- `asm64% e`: the `BitVec 64` literal `n#64`, where `n` is the value of `e`. -/
syntax (name := asmBv64) "asm64% " term:max : term

/-- The literal `n#w` (elaborated as written: `BitVec.ofNat w n`). -/
def elabBvLit (w n : Nat) : TermElabM Expr := do
  elabTerm (← `($(Syntax.mkNumLit (toString n)):num#$(Syntax.mkNumLit (toString w)))) none

@[term_elab asmBv64]
def elabAsmBv64 : TermElab := fun stx _ => do elabBvLit 64 (← evalAsmNat stx[1])

end

end AsmConstants
