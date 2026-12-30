/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcmp
import VerifiedLibraries.MuslRust.Proofs.Leaves.Strlen

/-!
# `memcmp`, `bcmp`, and `strlen` Proofs (`LibsignalBinary.Proofs.Runtime.MemcmpStrlen`)

Delegates the `RuntimeAtoms` `memcmp`, `bcmp`, and `strlen` contracts to
`VerifiedLibraries.MuslRust.Proofs.Leaves.{Memcmp,Strlen}` via `codeAtomLoaded_rebindSym`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Runtime.MemcmpStrlen

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk CodeAtomLoaded Entails)
open AtomSep.ObjLink (LinkPlacement rebindPlSym codeAtomLoaded_rebindSym)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom strlenAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec strlenPaddedSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

private theorem bcmpSpec_eq (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    bcmpSpec p1 p2 dq1 dq2 bs1 bs2 =
      VerifiedLibraries.MuslRust.bcmpSpec p1 p2 dq1 dq2 bs1 bs2 :=
  rfl

private theorem strlenPaddedSpec_eq (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    strlenPaddedSpec ptr dq s pad =
      VerifiedLibraries.MuslRust.strlenPaddedSpec ptr dq s pad :=
  rfl

public section

/-- `memcmp` satisfies `bcmpSpec` (`w0 = 0 ↔ bs1 = bs2`). -/
theorem memcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let pl' := rebindPlSym pl memcmpAtom.id VerifiedLibraries.MuslRust.memcmpAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcmpAtom pl' :=
    Entails.trans hcode codeAtomLoaded_rebindSym
  rw [bcmpSpec_eq]
  simpa [pl'] using
    VerifiedLibraries.MuslRust.memcmp_atom_ok (onExit := onExit) (pl := pl') hcode'
      p1 p2 dq1 dq2 bs1 bs2

/-- `memcmp` symbol contract (delegating to `memcmp_atom_ok` via `hpl.sym_memcmp`). -/
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_memcmp]
  exact memcmp_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `bcmp` tail-calls `memcmp` (`b memcmp`) and satisfies `bcmpSpec`. -/
theorem bcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hpl : RuntimePlacement pl)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :
    AbiCallOk onExit (pl.atomAddr bcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let pl' := rebindPlSym pl bcmpAtom.id VerifiedLibraries.MuslRust.bcmpAtom.id
  have hbcmp' : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.bcmpAtom pl' :=
    Entails.trans hbcmp codeAtomLoaded_rebindSym
  have hven' : pl'.veneerAt VerifiedLibraries.MuslRust.bcmpAtom.id 0 = none := by
    simpa [pl'] using hpl.ven_bcmp
  have hmemcmp' :
      AbiCallOk onExit (pl'.symAddr "memcmp") ctx
        (VerifiedLibraries.MuslRust.bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
    rw [← bcmpSpec_eq]
    simpa [pl'] using hmemcmp
  rw [bcmpSpec_eq]
  simpa [pl'] using
    VerifiedLibraries.MuslRust.bcmp_atom_ok (onExit := onExit) (pl := pl') hven' hbcmp' hmemcmp'

/-- `bcmp` symbol contract (delegating to `bcmp_atom_ok` and `memcmp_sym_ok`). -/
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]
  exact bcmp_atom_ok hpl hbcmp (memcmp_sym_ok hpl hmemcmp p1 p2 dq1 dq2 bs1 bs2)

/-- Mycroft zero-byte detection mask (`(w - 0x0101…01) &&& ~~~w &&& 0x8080…80`). -/
@[expose] def mycroftZeroMask (w : BitVec 64) : BitVec 64 :=
  VerifiedLibraries.MuslRust.Pure.mycroftZeroMask w

/-- `mycroftZeroMask w = 0#64` iff all 8 bytes of `w` are non-zero. -/
theorem mycroftZeroMask_eq_zero_iff (w : BitVec 64) :
    mycroftZeroMask w = 0#64 ↔ ∀ i < 8, w.extractLsb' (8 * i) 8 ≠ 0#8 :=
  VerifiedLibraries.MuslRust.Pure.mycroftZeroMask_eq_zero_iff w

/-- `strlen` satisfies `strlenPaddedSpec`. -/
theorem strlen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx (strlenPaddedSpec ptr dq s pad) := by
  let pl' := rebindPlSym pl strlenAtom.id VerifiedLibraries.MuslRust.strlenAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.strlenAtom pl' :=
    Entails.trans hcode codeAtomLoaded_rebindSym
  rw [strlenPaddedSpec_eq]
  simpa [pl'] using
    VerifiedLibraries.MuslRust.strlen_atom_ok (onExit := onExit) (pl := pl') hcode' ptr dq s pad

/-- `strlen` symbol contract (delegating to `strlen_atom_ok` via `hpl.sym_strlen`). -/
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) := by
  rw [hpl.sym_strlen]
  exact strlen_atom_ok hcode ptr dq s pad

/-- `memcmp` in `RuntimeLoadedCtx`. -/
theorem memcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    p1 p2 dq1 dq2 bs1 bs2

/-- `bcmp` in `RuntimeLoadedCtx`. -/
theorem bcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_sym_ok hpl
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    p1 p2 dq1 dq2 bs1 bs2

/-- `strlen` in `RuntimeLoadedCtx`. -/
theorem strlen_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) :=
  strlen_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) ptr dq s pad

end -- public section

end LibsignalBinary.Proofs.Runtime.MemcmpStrlen
