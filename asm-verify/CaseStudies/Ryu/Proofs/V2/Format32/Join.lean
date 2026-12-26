/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Shared.Interfaces
public import CaseStudies.Ryu.Proofs.Shared.RoTables
public import CaseStudies.Ryu.Proofs.Math.F2DModel
public import CaseStudies.Ryu.Generated.RyuAtoms

/-!
# `ryu::pretty::format32` Segment Join Contracts (`CaseStudies.Ryu.Proofs.Format32.Join`)

- **Role:** `Role::Proof` (untrusted).
- **Split points inside `format32Atom` (`2908` B / `727` insns):**
  - `f32J1CommonOff = 0x3f0`: common Step 4 (`!vmTz && !vrTz`)
  - `f32J1GeneralOff = 0x450`: general Step 4 (`vmTz || vrTz`)
  - `f32J2Off = 0x65c`: pretty-printing dispatch (after decimal-length cascade)
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Atom Aliases, Placement, & Persistent Context -/

abbrev format32Atom : CodeAtom := rNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32Atom

abbrev format32AtomId : AtomId := rNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32AtomId

/-- Abstract link-placement hypotheses required by `ryu::pretty::format32` (1 direct `.call26`
    site: `memmove` at `+0x924`). -/
structure Format32Placement (pl : LinkPlacement) : Prop where
  sym_format32 : pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32" =
                   pl.atomAddr format32AtomId := by rfl
  ven_0x924    : pl.veneerAt format32AtomId 0x924 = none := by rfl

/-- Persistent code & `.rodata` context for `ryu::pretty::format32`. -/
@[expose] def Format32Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove")) : SepProp :=
  CodeAtomLoaded format32Atom pl ∗
  RODataAtomLoaded digitTableAtom pl ∗
  RODataAtomLoaded pow5SplitAtom pl ∗
  RODataAtomLoaded invPow5SplitAtom pl ∗
  mm.Ctx

instance instSepPersistentFormat32Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove")) :
    SepPersistent (Format32Ctx onExit pl mm) := by
  unfold Format32Ctx; infer_instance

/-! ## 2. Join Offsets, Saved Stack Frame, & Exit Postcondition -/

abbrev f32J1CommonOff : BitVec 64 := 0x3f0#64
abbrev f32J1GeneralOff : BitVec 64 := 0x450#64
abbrev f32J2Off : BitVec 64 := 0x65c#64

/-- The 48-byte stack frame of `format32` after prologue (`sp = rb0.sp - 48`) plus `StackBelow`
    at `rb0.sp - 48` with `0` remaining stack bytes.
    Slot `[sp+24, sp+32)` is untouched padding (`ptsToUninit (rb0.sp - 24#64) 8`). -/
@[expose] def f32Frame (rb0 : MachineRegs) : SepProp :=
  StackBelow (rb0.sp - 48#64) 0 ∗
  ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x29) ∗
  ptsTo (rb0.sp - 40#64) .full (Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x21) ∗
  ptsToUninit (rb0.sp - 24#64) 8 ∗
  ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20) ∗
  ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x19)

/-- Callee-saved registers `format32` never writes (`x22..x28`, `d8..d15`). -/
@[expose] def F32Hi (rb0 rb : MachineRegs) : Prop :=
  rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧
  rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- Output buffer invariant at join points: 24 bytes in bounds, with `'-'` at `bs[0]` if `sign`. -/
@[expose] def F32Buf (buf : BitVec 64) (bs : List (BitVec 8)) (sign : Bool) : Prop :=
  bs.length = ryuBufferBytes ∧
  buf.toNat + ryuBufferBytes ≤ 2 ^ 64 ∧
  (sign = true → bs[0]? = some 45#8)

/-- Register facts at both J1 entries for `st : F2DStep3`. -/
@[expose] def Format32J1Regs (rb0 rb : MachineRegs) (buf : BitVec 64) (st : F2DStep3)
    (sign : Bool) : Prop :=
  rb.sp = rb0.sp - 48#64 ∧
  rb.x0 = buf ∧
  rb.x8 = (if sign then 1#64 else 0#64) ∧
  rb.x9.setWidth 32 = BitVec.ofInt 32 st.e10 ∧
  rb.x11.setWidth 32 = BitVec.ofNat 32 st.vm ∧
  rb.x12.setWidth 32 = BitVec.ofNat 32 st.lrd ∧
  rb.x13.setWidth 32 = BitVec.ofNat 32 st.vp ∧
  rb.x14.setWidth 32 = BitVec.ofNat 32 st.vr ∧
  F32Hi rb0 rb

/-- Side conditions on the Step 3 state and Step 4 result (from `f2dStep3_sane` & `f2d_bounds`). -/
@[expose] def Format32Step4Side (st : F2DStep3) (acceptBounds : Bool) : Prop :=
  st.Sane ∧ st.vr < 2 ^ 32 ∧ st.vp < 2 ^ 32 ∧ st.vm < 2 ^ 32 ∧ st.lrd < 10 ∧
  1 ≤ (f2dStep4 st acceptBounds).1 ∧ (f2dStep4 st acceptBounds).1 < 10 ^ 9 ∧
  -45 ≤ (f2dStep4 st acceptBounds).2 ∧ (f2dStep4 st acceptBounds).2 ≤ 38

/-- Register facts at J2 (`format32 + 0x65c`). -/
@[expose] def Format32J2Regs (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (d : Nat) (k : Int) : Prop :=
  rb.sp = rb0.sp - 48#64 ∧
  rb.x0 = buf ∧
  rb.x8 = (if sign then 1#64 else 0#64) ∧
  rb.x9.setWidth 32 = BitVec.ofInt 32 k ∧
  rb.x10 = 99999999#64 ∧
  rb.x11 = BitVec.ofNat 64 d ∧
  rb.x12 = BitVec.ofNat 64 (decimalLength d) ∧
  F32Hi rb0 rb

/-- Postcondition at function return (`pc' = rb0.x30`), matching `AbiCallOk.of_exact_stack` for
    `format32Spec` with output generalized from `render32 x` to `out`. -/
@[expose] def f32ExitPost (rb0 : MachineRegs) (buf : BitVec 64) (out : List (BitVec 8)) :
    BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp 48 ∗
      (∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧
         rb'.x0.toNat = out.length ∧
         rb'.x0.toNat ≤ ryuMaxF32Len ∧
         buf1.take rb'.x0.toNat = out⌝ ∗
        ptsTo buf .full buf1)

/-! ## 3. Continuation Contracts (`J2 → ret`, `J1_com → ret`, `J1_gen → ret`) -/

/-- J2 (`format32 + 0x65c`) → `ret`: pretty-printing dispatch for `(d, k)`. -/
@[expose] def Format32PrettyOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove")) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int),
    rb0.sp.toNat % 16 = 0 →
    Format32J2Regs rb0 rb buf sign d k →
    1 ≤ d → d < 10 ^ 9 → -45 ≤ k → k ≤ 38 →
    (ryuLayout32 sign d k).length ≤ ryuMaxF32Len →
    F32Buf buf bs sign →
    Reaches onExit (pl.atomAddr format32AtomId + f32J2Off)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k))

/-- J1 common (`format32 + 0x3f0`, `!vmTz && !vrTz`) → `ret`. -/
@[expose] def Format32Step4CommonOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove")) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (st : F2DStep3) (acceptBounds sign : Bool),
    rb0.sp.toNat % 16 = 0 →
    (st.vmTz || st.vrTz) = false →
    Format32J1Regs rb0 rb buf st sign →
    Format32Step4Side st acceptBounds →
    (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2).length ≤
      ryuMaxF32Len →
    F32Buf buf bs sign →
    Reaches onExit (pl.atomAddr format32AtomId + f32J1CommonOff)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf
        (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2))

/-- J1 general (`format32 + 0x450`, `vmTz || vrTz`) → `ret`. -/
@[expose] def Format32Step4GeneralOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove")) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (st : F2DStep3) (acceptBounds sign : Bool),
    rb0.sp.toNat % 16 = 0 →
    (st.vmTz || st.vrTz) = true →
    Format32J1Regs rb0 rb buf st sign →
    rb.x15.setWidth 32 = (if st.vmTz then 1#32 else 0#32) →
    rb.x16.setWidth 32 = (if st.vrTz then 1#32 else 0#32) →
    rb.x10.getLsbD 0 = !acceptBounds →
    Format32Step4Side st acceptBounds →
    (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2).length ≤
      ryuMaxF32Len →
    F32Buf buf bs sign →
    Reaches onExit (pl.atomAddr format32AtomId + f32J1GeneralOff)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf
        (ryuLayout32 sign (f2dStep4 st acceptBounds).1 (f2dStep4 st acceptBounds).2))

end CaseStudies.Ryu.Proofs.V2

end
