/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralV4

/-!
# `core::fmt::Formatter::pad_integral` (`VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral`)

Verifies the unpadded non-negative fast path of `core::fmt::Formatter::pad_integral`
(`rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom`,
`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"]`):
when `SIGN_PLUS` (`bit 21`) and `DEBUG_LOWER_HEX`/`ALTERNATE` (`bit 23`) are clear in `Formatter.flags`,
`Formatter.width = 0#16`, `is_nonnegative` (`w1 = 1#32`), and `prefix_ptr = 0#64`, `pad_integral`
calls `write_prefix` (verified in `WritePrefix.lean`) and tail-jumps (`br x3`) to the `Formatter`'s
`fmt::Write::write_str` vtable slot (`+0x18`) with `(dataPtr, digitsPtr, digits.length)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

public section

/-! ## `Formatter::pad_integral` Specification & Verification -/

/-- Guarded AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded
    non-negative non-alternate fast path (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0,
    `width = 0#16`, `w1 = 1#32`), with arbitrary unused prefix arguments `(x2, x3)`. -/
@[expose] def padIntegralAnyPrefixGuardedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {σ : Type} (vt : FmtWriteGuardedVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralAnyPrefixGuardedSpec

/-- Guarded AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded
    non-negative fast path (`x3 = 0#64`). -/
@[expose] def padIntegralGuardedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {σ : Type} (vt : FmtWriteGuardedVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralGuardedSpec

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    non-alternate fast path (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`,
    `w1 = 1#32`), with arbitrary unused prefix arguments `(x2, x3)`. -/
@[expose] def padIntegralAnyPrefixSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralAnyPrefixSpec

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    fast path (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`, `w1 = 1#32`,
    `x3 = 0#64`). Preserves both `Formatter` and `digits` slices and invokes `vt.writeStrFn`
    on `(dataPtr, digitsPtr, digits.length)`. -/
@[expose] def padIntegralSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralSpec

end

/-! ## Private Formatter Slice & Bitwise Helpers -/

private theorem flags_bit21_zero_and {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [htr, h21]

private theorem flags_bit23_zero_and {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 = 0#32) :
    BitVec.zeroExtend 64 flags &&& 0x800000#64 = 0#64 := by
  have htr : BitVec.zeroExtend 64 flags &&& 0x800000#64 =
      BitVec.zeroExtend 64 (flags &&& 0x800000#32) := by
    bv_solve
  rw [htr, h23]; rfl

private theorem fmtBytes_slice_0_8 (dataPtr vtPtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    ((formatterBytes dataPtr vtPtr flags width prec).drop 0).take 8 = leBytes64 dataPtr := rfl

private theorem fmtBytes_slice_8_8 (dataPtr vtPtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    ((formatterBytes dataPtr vtPtr flags width prec).drop 8).take 8 = leBytes64 vtPtr := rfl

private theorem fmtBytes_slice_16_4 (dataPtr vtPtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    ((formatterBytes dataPtr vtPtr flags width prec).drop 16).take 4 = leBytes32 flags := by
  simp [formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem fmtBytes_slice_20_2 (dataPtr vtPtr : BitVec 64) (flags : BitVec 32)
    (width prec : BitVec 16) :
    ((formatterBytes dataPtr vtPtr flags width prec).drop 20).take 2 = leBytes16 width := by
  simp [formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem wp_load_slice {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load w addrVar :: rest) env k :=
  ProofLib.Core.V5.wpOps_load_slice_erased (A := arm64V4Arch) hAddr hBound hCont

private theorem wp_load_pts {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : (ptsTo a dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (Val.decodeLE w bs :: env) k) :
    (ptsTo a dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load w addrVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen hCont

public section

/-- Guarded atom-level verification of `core::fmt::Formatter::pad_integral` on the non-alternate
    unpadded fast path for arbitrary (ignored) prefix arguments `(x2, x3)`. -/
theorem pad_integral_any_prefix_guarded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteGuardedVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcan : vt.canWrite s digits)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralAnyPrefixGuardedSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  let wpV4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 5 1
    pre := fun args =>
      ⌜args.length = 5 ∧ (args.getD 2 (.int .w64 0#64)).as64.truncate 32 = 0xffffffff#32 ∧
        (args.getD 3 (.int .w64 0#64)).as64 = 0#64⌝
    post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝
  }
  let writeStrV4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 dataPtr, .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
        digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
      ptsTo digitsPtr ddq digits ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ptsTo digitsPtr ddq digits ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜vt.onWrite s digits s' failed ∧
          (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 5 1 ∧ spec = wpV4Spec
    callsInd := fun fnPtr cc spec => fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ spec = writeStrV4Spec
  }
  have hLower := padIntegral_lower_l2 (onExit := onExit) pl ctx envCtx
    (Nat.max 48 (vt.stackNeed - 112)) 48 vt.stackNeed
    (Nat.le_max_left _ _)
    (by simp only [Nat.max_def]; split <;> omega)
    hcode_pad hven_wp
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hId : rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId =
          rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id := rfl
      rw [hId]
      exact fnSpecAt_of_abiCallOk_v4 (abiSpec := writePrefixSpec) hSig (Nat.le_refl _)
        (fun rb => by
          dsimp only [wpV4Spec, writePrefixSpec, readCallConvArgs, cc5_1, aapcs64CallConv,
            List.map, Arm64Loc.readMachineRegs]
          exact pure_elim fun ⟨_, hw2, hx3⟩ => pure_intro ⟨hw2, hx3⟩)
        (fun rb rb' => by
          dsimp only [wpV4Spec, writePrefixSpec, readCallConvRets, cc5_1, aapcs64CallConv,
            List.map, Arm64Loc.readMachineRegs]
          exact pure_elim fun hx0 => pure_intro (by
            change [Val.int W.w64 rb'.x0] = [Val.int W.w64 0#64]
            rw [hx0]))
        (write_prefix_atom_ok onExit pl ctx hcode_wp))
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨rfl, _, rfl⟩
      exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
        (fun rb => by
          dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvArgs, cc3_1, aapcs64CallConv,
            List.map, Arm64Loc.readMachineRegs]
          refine sepConj_mono_left _ (pure_elim fun ⟨heq, hbnd⟩ => ?_)
          injection heq with h0 hrest
          injection hrest with h1 hrest2
          injection hrest2 with h2 _
          injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
          exact pure_intro ⟨h0, h1, h2, hbnd⟩)
        (fun rb rb' => by
          dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvRets, cc3_1, aapcs64CallConv,
            List.map, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        (vt.hwrite_str dataPtr digitsPtr ddq digits s hcan))
  let abiSpec := padIntegralAnyPrefixGuardedSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 6 1
    pre := fun args =>
      ctx ∗
      ⌜(args.getD 0 (.int .w64 0#64)).as64 = fmtPtr ∧
        (args.getD 1 (.int .w64 0#64)).as64.truncate 32 = 1#32 ∧
        (args.getD 4 (.int .w64 0#64)).as64 = digitsPtr ∧
        (args.getD 5 (.int .w64 0#64)).as64 = BitVec.ofNat 64 digits.length ∧
        fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧
        flags &&& 0x800000#32 = 0#32 ∧
        args.length = 6 ∧
        ∃ x0 x1 x2 x3 x4 x5 : BitVec 64,
          args = [.int .w64 x0, .int .w64 x1, .int .w64 x2,
                  .int .w64 x3, .int .w64 x4, .int .w64 x5]⌝ ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo digitsPtr ddq digits ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo digitsPtr ddq digits ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜vt.onWrite s digits s' failed ∧
          (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed
  }
  let abiSpecCtx : AbiSpec := {
    stackNeed := abiSpec.stackNeed
    pre := fun rb => ctx ∗ abiSpec.pre rb
    post := abiSpec.post
  }
  have hokCtx : AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx abiSpecCtx := by
    refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) rfl
      (hStack := by
        dsimp only [abiSpecCtx, abiSpec, padIntegralAnyPrefixGuardedSpec]
        simp only [Nat.max_def]; split <;> split <;> omega)
      (hPre := fun rb => by
        dsimp only [abiSpecCtx, abiSpec, padIntegralAnyPrefixGuardedSpec, v4Spec,
          readCallConvArgs, cc6_1, List.map, Arm64Loc.readMachineRegs]
        refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun h => pure_intro ?_))
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, rfl,
          rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rfl⟩)
      (hPost := fun _ rb' => by
        dsimp only [abiSpecCtx, abiSpec, padIntegralAnyPrefixGuardedSpec, v4Spec,
          readCallConvRets, cc6_1, List.map, Arm64Loc.readMachineRegs]
        exact Entails.refl _)
      hLower ?_
    intro args ab
    dsimp only [v4Spec]
    rw [sepConj_comm ctx _, sepConj_assoc]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hx0, hw1, hx4, hx5, hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23, _,
      x0, x1, x2, x3, x4, x5, rfl⟩
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.as64] at hx0 hw1 hx4 hx5
    subst x0; subst x4; subst x5
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags 0#16 prec
    let vtBs := leBytes64 vt.writeStrFn
    have hPack :
        ((ptsTo fmtPtr fdq fmtBs ∗ ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false) ∗ ctx) ⊢
        (ptsTo fmtPtr fdq fmtBs ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
            ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false)) := by
      refine Entails.trans (sepConj_mono_right _ vt.hvtable_slot) ?_
      sep_perm
    refine Entails.trans hPack ?_
    -- Block 0: load flags at [fmtPtr + 16], check SIGN_PLUS & ALTERNATE = 0 -> Block 1
    wp_erased_steps
    refine wp_load_slice (base := fmtPtr) (off := 16)
      rfl (by simp [fmtBs, MemW.bytes]) ?_
    rw [fmtBytes_slice_16_4, val_decodeLE_leBytes32]
    wp_erased_steps
    have h21_and := flags_bit21_zero_and hf21
    have h23_and := flags_bit23_zero_and hf23
    simp only [BitVec.zero_or, h21_and, hw1, h23_and, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
      show BitVec.zeroExtend 64 (0xffffffff#32 : BitVec 32) = 0xffffffff#64 from rfl]
    -- Block 1: load width = 0#16 at [fmtPtr + 20], check len < 0 -> false -> Block 2
    wp_erased_steps
    refine wp_load_slice (base := fmtPtr) (off := 20)
      rfl (by simp [fmtBs, MemW.bytes]) ?_
    rw [fmtBytes_slice_20_2, val_decodeLE_leBytes16]
    wp_erased_steps
    simp only [show BitVec.zeroExtend 64 (0#16 : BitVec 16) = 0#64 from rfl,
      show ∀ x : BitVec 64, x.ult 0#64 = false from fun x => by simp [BitVec.ult],
      Bool.false_eq_true, ↓reduceIte]
    -- Block 2: load dataPtr at [fmtPtr + 0], vtablePtr at [fmtPtr + 8], call write_prefix
    wp_erased_steps
    refine wp_load_slice (base := fmtPtr) (off := 0)
      (by simp) (by simp [fmtBs, MemW.bytes]) ?_
    rw [fmtBytes_slice_0_8, val_decodeLE_leBytes64]
    wp_erased_steps
    refine wp_load_slice (base := fmtPtr) (off := 8)
      rfl (by simp [fmtBs, MemW.bytes]) ?_
    rw [fmtBytes_slice_8_8, val_decodeLE_leBytes64]
    wp_erased_steps
    refine ProofLib.V4.Tactics.wpOps_call_rule arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab _
      (spec := wpV4Spec)
      (F := ptsTo fmtPtr fdq fmtBs ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
          ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false))
      ⟨rfl, rfl, rfl⟩
      (by
        dsimp only [wpV4Spec]
        exact pure_sepConj_intro_left (by simp [BitVec.zero_or]) (Entails.refl _))
      fun retVals => ?_
    dsimp only [wpV4Spec]
    change (⌜retVals = _⌝ ∗ _) ⊢ _
    refine pure_sepConj_elim_left ?_
    rintro rfl
    wp_erased_steps
    simp only [show ((0#64 &&& 1#64) != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- Block 3: load writeStrFn at [vt.vtablePtr + 0x18], tail-call writeStrFn
    wp_erased_steps
    refine wpTerm_tailCallInd_mid (A := arm64V4Arch) (spec := writeStrV4Spec)
      (F := ptsTo fmtPtr fdq fmtBs)
      ⟨by simp [envGet, vtBs, val_decodeLE_leBytes64], rfl, rfl⟩
      (by
        dsimp only [writeStrV4Spec]
        refine Entails.trans (Q := (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false) ∗
            ptsTo fmtPtr fdq fmtBs) ?_ ?_
        · refine Entails.trans (by sep_perm : _ ⊢
            ((ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false) ∗ ptsTo fmtPtr fdq fmtBs) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (sepConj_elim_left _ _)
        · exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [BitVec.zero_or, hdig_bnd]) (Entails.refl _)))
      fun retVals => ?_
    dsimp only [writeStrV4Spec]
    change (_ ∗ _) ⊢ _
    sep_perm
  -- Eliminate duplicated ctx from abiSpecCtx
  intro rb cap hsp hcap
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
  dsimp only [abiSpecCtx]
  sep_perm

/-- Guarded atom-level verification of `core::fmt::Formatter::pad_integral` (with `x3 = 0#64`). -/
theorem pad_integral_guarded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteGuardedVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcan : vt.canWrite s digits)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralGuardedSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  have hgen := pad_integral_any_prefix_guarded_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcan hcode_pad hcode_wp hven_wp
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hgen rb cap hsp hcap)
  dsimp only [padIntegralGuardedSpec, padIntegralAnyPrefixGuardedSpec]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (pure_elim (fun ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10⟩ =>
      pure_intro ⟨h1, h2, h4, h5, h6, h7, h8, h9, h10⟩)))))

/-- Guarded symbol-level `AbiCallOk` for `Formatter::pad_integral` (with `x3 = 0#64`). -/
theorem pad_integral_guarded_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteGuardedVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcan : vt.canWrite s digits)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralGuardedSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_guarded_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcan hcode_pad hcode_wp hven_wp

/-- Atom-level verification of `core::fmt::Formatter::pad_integral` on the non-alternate unpadded
    fast path for arbitrary (ignored) prefix arguments `(x2, x3)`. -/
theorem pad_integral_any_prefix_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralAnyPrefixSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) :=
  pad_integral_any_prefix_guarded_atom_ok onExit pl ctx vt.toGuarded fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s trivial hcode_pad hcode_wp hven_wp

/-- Atom-level verification of `core::fmt::Formatter::pad_integral` (with `x3 = 0#64`). -/
theorem pad_integral_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) :=
  pad_integral_guarded_atom_ok onExit pl ctx vt.toGuarded fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s trivial hcode_pad hcode_wp hven_wp

/-- Symbol-level `AbiCallOk` for `_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral`
    with arbitrary (ignored) prefix arguments `(x2, x3)` when `ALTERNATE = 0`. -/
theorem pad_integral_any_prefix_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralAnyPrefixSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_any_prefix_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcode_pad hcode_wp hven_wp

/-- Symbol-level `AbiCallOk` for `_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral`. -/
@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"]
theorem pad_integral_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcode_pad hcode_wp hven_wp

end

end VerifiedLibraries.RustStd
