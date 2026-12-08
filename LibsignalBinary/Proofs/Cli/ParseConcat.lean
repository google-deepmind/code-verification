/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Spqr.KdfConcat3

/-!
# `libsignal_cli` 3-Slice `<[&[u8]] as Concat<u8>>::concat` Contract (`Cli.ParseConcat`)

Transfers `cli_slice_concat3_atom_ok` for `cliSliceConcatAtom` (`124i`) from
`Spqr.KdfConcat3.slice_concat3_exact_atom_ok` via `AutoCliTransfer` (`rfl_kernel`)
and re-exports `Cli.ParseConcat2` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseConcat

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom optAllocPhysCost optAllocSlotsCost CliExactByteVecOwn cliExactByteVecOwn_to_vec
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (sliceConcatAtom)
open LibsignalBinary.Proofs.Spqr.KdfConcat3 (slice_concat3_exact_atom_ok)

/-! ## 3-Slice Concatenation (`cliSliceConcat3Spec`) -/

@[expose] def cliSliceConcat3ExactSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let tot := s0.length + s1.length + s2.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧ tot ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost tot ≤ physAvail ∧ optAllocSlotsCost tot ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    CliExactByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

@[expose] def cliSliceConcat3Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := (cliSliceConcat3ExactSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
    physAvail slotsAvail allocStackNeed).pre
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    RustVecU8Own block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost tot) (slotsAvail - optAllocSlotsCost tot)

private def cliConcat3Remap : PlRemap where
  atoms := [
    (sliceConcatAtom.id, .atom cliSliceConcatAtom.id 0),
    ({ unit := "spqr", idx := 63 }, .atom { unit := "libsignal_cli", idx := 22 } 0),
    ({ unit := "spqr", idx := 380 }, .atom { unit := "libsignal_cli", idx := 91 } 0)
  ]

/-- Generic 3-slice `cliSliceConcatAtom` exact-capacity contract (twin-transferred from
`Spqr.KdfConcat3.slice_concat3_exact_atom_ok`). -/
theorem cli_slice_concat3_exact_raw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail allocStackNeed) :=
  abiCallOk_of_twin_entry (m := cliConcat3Remap) (aSrc := cliSliceConcatAtom)
    (aDst := sliceConcatAtom) (by rfl_kernel)
    (slice_concat3_exact_atom_ok (pl := cliConcat3Remap.apply pl) (cliConcat3Remap.liftMallocng m)
      sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 physAvail slotsAvail allocStackNeed
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (cliConcat3Remap.apply_no_veneers hno_ven _ _)
      (cliConcat3Remap.apply_no_veneers hno_ven _ _)
      (cliConcat3Remap.apply_no_veneers hno_ven _ _)
      (cliConcat3Remap.apply_no_veneers hno_ven _ _)
      (cliConcat3Remap.apply_no_veneers hno_ven _ _)
      hshim halloc hmemcpy)

theorem cli_slice_concat3_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3Spec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hexact := cli_slice_concat3_exact_raw_ok m sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2
    s0 s1 s2 physAvail slotsAvail m.mallocStackNeed hcode hpl.no_veneers
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
    (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
    (fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy))
  refine AbiCallOk.conseq
    (spec := cliSliceConcat3ExactSpec m.Heap m.Block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2
      s0 s1 s2 physAvail slotsAvail m.mallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hexact
  dsimp only [cliSliceConcat3ExactSpec, cliSliceConcat3Spec]
  sep_rw [cliExactByteVecOwn_to_vec]; exact Entails.rfl

end LibsignalBinary.Proofs.Cli.ParseConcat
