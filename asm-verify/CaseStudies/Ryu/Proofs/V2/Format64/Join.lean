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
public import CaseStudies.Ryu.Proofs.Math.D2DModel
public import CaseStudies.Ryu.Generated.RyuAtoms

/-!
# `ryu::pretty::format64` Segment Join Contracts (`CaseStudies.Ryu.Proofs.Format64.Join`)

- **Role:** `Role::Proof` (untrusted).
- **Split points inside `format64Atom` (`2472` B / `618` insns):**
  - `f64J1CommonOff = 0x368`: common Step 4 (`!vmTz && !vrTz`)
  - `f64J1GeneralOff = 0x3c8`: general Step 4 (`vmTz || vrTz`)
  - `f64J2Off = 0x598`: decimal-length cascade & pretty formatting
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Atom Aliases, Placement, & Persistent Context -/

abbrev format64Atom : CodeAtom := rNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64Atom

abbrev format64AtomId : AtomId := rNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64AtomId

abbrev writeMantissaLongAtomId : AtomId :=
  rNvNtNtCsjwhwT8Uq2Ur_3ryu6pretty8mantissa19write_mantissa_longAtomId

/-- Abstract link-placement hypotheses required by `ryu::pretty::format64` (5 direct `.call26`
    sites: 4 calls to `write_mantissa_long` and 1 call to `memmove`). -/
structure Format64Placement (pl : LinkPlacement) : Prop where
  sym_format64  : pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64" =
                    pl.atomAddr format64AtomId := by rfl
  ven_0x72c     : pl.veneerAt format64AtomId 0x72c = none := by rfl
  ven_0x790     : pl.veneerAt format64AtomId 0x790 = none := by rfl
  ven_0x7a4     : pl.veneerAt format64AtomId 0x7a4 = none := by rfl
  ven_0x820     : pl.veneerAt format64AtomId 0x820 = none := by rfl
  ven_0x884     : pl.veneerAt format64AtomId 0x884 = none := by rfl

/-- Persistent code & `.rodata` context for `ryu::pretty::format64`. -/
@[expose] def Format64Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) : SepProp :=
  CodeAtomLoaded format64Atom pl ∗
  RODataAtomLoaded digitTableAtom pl ∗
  RODataAtomLoaded pow5SplitAtom pl ∗
  RODataAtomLoaded invPow5SplitAtom pl ∗
  mm.Ctx ∗
  wm.Ctx

instance instSepPersistentFormat64Ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) :
    SepPersistent (Format64Ctx onExit pl mm wm) := by
  unfold Format64Ctx; infer_instance

/-! ## 2. Join Offsets, Saved Stack Frame, & Exit Postcondition -/

abbrev f64J1CommonOff : BitVec 64 := 0x368#64
abbrev f64J1GeneralOff : BitVec 64 := 0x3c8#64
abbrev f64J2Off : BitVec 64 := 0x598#64

/-- The 64-byte stack frame of `format64` after prologue (`sp = rb0.sp - 64`) plus `StackBelow`
    at `rb0.sp - 64` with `0` remaining stack bytes. -/
@[expose] def f64Frame (rb0 : MachineRegs) : SepProp :=
  StackBelow (rb0.sp - 64#64) 0 ∗
  ptsTo (rb0.sp - 64#64) .full (Arm64.leBytes64 rb0.x29) ∗
  ptsTo (rb0.sp - 56#64) .full (Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x24) ∗
  ptsTo (rb0.sp - 40#64) .full (Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x22) ∗
  ptsTo (rb0.sp - 24#64) .full (Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20) ∗
  ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x19)

/-- Callee-saved registers `format64` never writes (`x25..x28`, `d8..d15`). -/
@[expose] def F64Hi (rb0 rb : MachineRegs) : Prop :=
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
@[expose] def F64Buf (buf : BitVec 64) (bs : List (BitVec 8)) (sign : Bool) : Prop :=
  bs.length = ryuBufferBytes ∧
  buf.toNat + ryuBufferBytes ≤ 2 ^ 64 ∧
  (sign = true → bs[0]? = some 45#8)

/-- Step-4 result range handled by the pretty-printing stage. -/
@[expose] def F64ResultOk (st : D2DStep3) (ab : Bool) : Prop :=
  (d2dStep4 st ab).1 < 10 ^ 17 ∧ -324 ≤ (d2dStep4 st ab).2 ∧ (d2dStep4 st ab).2 ≤ 308

/-- Postcondition at function return (`pc' = rb0.x30`), matching `AbiCallOk.of_exact_stack` for
    `format64Spec` with output generalized from `render64 x` to `out`. -/
@[expose] def f64ExitPost (rb0 : MachineRegs) (buf : BitVec 64) (out : List (BitVec 8)) :
    BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp 64 ∗
      (∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧
         rb'.x0.toNat = out.length ∧
         rb'.x0.toNat ≤ ryuMaxF64Len ∧
         buf1.take rb'.x0.toNat = out⌝ ∗
        ptsTo buf .full buf1)

/-! ## 3. Continuation Contracts (`J2 → ret`, `J1_com → ret`, `J1_gen → ret`) -/

/-- J2 (`format64 + 0x598`) → `ret`: decimal-length cascade and pretty output for `(d, k)`. -/
@[expose] def Format64PrettyOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int),
    rb0.sp.toNat % 16 = 0 →
    rb.sp = rb0.sp - 64#64 →
    F64Hi rb0 rb →
    rb.x8 = BitVec.ofNat 64 d →
    rb.x10 = 9999999999999999#64 →
    rb.x21 = (BitVec.ofInt 32 k).setWidth 64 →
    rb.x20 = BitVec.ofNat 64 sign.toNat →
    rb.x0 = buf →
    F64Buf buf bs sign →
    d < 10 ^ 17 → -324 ≤ k → k ≤ 308 →
    Reaches onExit (pl.atomAddr format64AtomId + f64J2Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k))

/-- J1 common (`format64 + 0x368`, `!vmTz && !vrTz`) → `ret`. -/
@[expose] def Format64Step4CommonOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (st : D2DStep3),
    rb0.sp.toNat % 16 = 0 →
    rb.sp = rb0.sp - 64#64 →
    F64Hi rb0 rb →
    rb.x10 = BitVec.ofNat 64 st.vr →
    rb.x15 = BitVec.ofNat 64 st.vp →
    rb.x11 = BitVec.ofNat 64 st.vm →
    rb.x9.setWidth 32 = BitVec.ofInt 32 st.e10 →
    rb.x20 = BitVec.ofNat 64 sign.toNat →
    rb.x0 = buf →
    F64Buf buf bs sign →
    st.vr < 2 ^ 64 → st.vp < 2 ^ 64 → st.vm < 2 ^ 64 →
    st.vmTz = false → st.vrTz = false →
    F64ResultOk st ab →
    Reaches onExit (pl.atomAddr format64AtomId + f64J1CommonOff)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 st ab).1 (d2dStep4 st ab).2))

/-- J1 general (`format64 + 0x3c8`, `vmTz || vrTz`) → `ret`. -/
@[expose] def Format64Step4GeneralOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign ab : Bool) (st : D2DStep3),
    rb0.sp.toNat % 16 = 0 →
    rb.sp = rb0.sp - 64#64 →
    F64Hi rb0 rb →
    rb.x10 = BitVec.ofNat 64 st.vr →
    rb.x15 = BitVec.ofNat 64 st.vp →
    rb.x11 = BitVec.ofNat 64 st.vm →
    rb.x9.setWidth 32 = BitVec.ofInt 32 st.e10 →
    rb.x13 = BitVec.ofNat 64 st.vmTz.toNat →
    rb.x14 = BitVec.ofNat 64 st.vrTz.toNat →
    (rb.x8 &&& 1#64 = 0#64 ↔ ab = true) →
    rb.x20 = BitVec.ofNat 64 sign.toNat →
    rb.x0 = buf →
    F64Buf buf bs sign →
    st.vr < 2 ^ 64 → st.vp < 2 ^ 64 → st.vm < 2 ^ 64 →
    (st.vmTz || st.vrTz) = true → st.Sane →
    F64ResultOk st ab →
    Reaches onExit (pl.atomAddr format64AtomId + f64J1GeneralOff)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign (d2dStep4 st ab).1 (d2dStep4 st ab).2))

end CaseStudies.Ryu.Proofs.V2

end
