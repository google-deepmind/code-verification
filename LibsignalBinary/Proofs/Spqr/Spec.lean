/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` SPQR v1.6.0 Subsystem Specification

Module-level placement, loaded-code context, writable `Once` storage (`use_accelerated::STORAGE`),
and specification contract for `GeneratedLean.SpqrAtoms` (`spqr` v1.6.0 in `LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Spec

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RWDataAtomInit)
open LibsignalBinary.Proofs.Spqr.Varint (
  decodeVarintSlowAtom spqrDecodeVarintSlowSym prostDecodeErrorFromSym
  prostErrFromCallSpec decodeVarintSlowSpec decodeVarintSlowSomeSpec
)
open LibsignalBinary.Generated.Spqr (
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0Atom
)

/-- Static placement invariants for the `SpqrAtoms` subsystem (`spqr` v1.6.0). -/
structure SpqrPlacement (pl : LinkPlacement) : Prop where
  storage_align :
    (pl.atomAddr
      rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0Atom.id).toNat %
        8 = 0 := by decide

/-- Persistent entry-point code context for `SpqrAtoms` (`prost::encoding::varint::decode_varint_slow`;
full 32-export carved context in `Spqr.BundleLoadedCtx.SpqrFullLoadedCtx`). -/
@[expose] def SpqrLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decodeVarintSlowAtom pl

instance instSepPersistentSpqrLoadedCtx (pl : LinkPlacement) :
    SepPersistent (SpqrLoadedCtx pl) := by
  unfold SpqrLoadedCtx
  infer_instance

/-- Initial writable `.data` global owned by `SpqrAtoms` (`use_accelerated::STORAGE`, 24 bytes). -/
@[expose] def SpqrWritableInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit
    rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0Atom pl

/-- Module-level `SatisfiesModule` contract for the SPQR v1.6.0 subsystem (`spqr` v1.6.0 in
`LibsignalBinary`; full 32-export contract bundle in `Spqr.BundleSpec.SpqrFullContracts`). -/
structure SpqrSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : SpqrPlacement pl
  decode_varint_slow_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outerPtr sliceCellPtr dataPtr : BitVec 64)
      (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
      (errStackNeed : Nat) (errPre : SepProp)
      (errPost : List (BitVec 8) → BitVec 64 → SepProp),
      pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id →
      (ctx ⊢ SpqrLoadedCtx pl) →
      pl.veneerAt decodeVarintSlowAtom.id 0x58 = none →
      (∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
          (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost)) →
      AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
        (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          errStackNeed errPre errPost)
  decode_varint_slow_some_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (outerPtr sliceCellPtr dataPtr : BitVec 64)
      (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat),
      pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id →
      (ctx ⊢ SpqrLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
        (decodeVarintSlowSomeSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k)

end LibsignalBinary.Proofs.Spqr.Spec
