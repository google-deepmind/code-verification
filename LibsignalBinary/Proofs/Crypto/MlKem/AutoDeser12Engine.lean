/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64

/-!
# Generic 16-Iteration NEON `deserialize_12` Loop Engine (`AutoDeser12Engine`)

Provides the unified 16-iteration induction & subslice-lift driver `step_deser12_loop16`
(plus `let_goal_rb` and pre-offset address arithmetic helpers) shared across all raw and
mod-`3329` Kyber-1024 `deserialize_12` loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoDeser12Engine

open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails Reaches SepPersistent regsOwn MachineRegs ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (shiftPl uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  reaches_keep_ctx_subslice reaches_drop_sub shiftPl_addr_zero shiftPl_addr_off
  polyPairPrefixBytes polyPairPrefixBytes_length
)

private theorem step_deser12_from {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sub : CodeAtom} {R : SepProp} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (len : Nat) (pairAt : Nat → BitVec 128 × BitVec 128) (regInv : Nat → MachineRegs → Prop)
    (hStep : ∀ (c : Nat) (_hc : c < 16) (rbC : MachineRegs), regInv c rbC →
      (c < 15 → ∀ rb' : MachineRegs, regInv (c + 1) rb' →
        Reaches onExit (plSub.atomAddr sub.id + 0#64)
          (CodeAtomLoaded sub plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes pairAt (c + 1)) ∗
            uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post) →
      (c = 15 → ∀ rb' : MachineRegs, regInv 16 rb' →
        Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 len)
          (CodeAtomLoaded sub plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes pairAt 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub plSub ∗ regsOwn rbC ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes pairAt c) ∗
          uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post) :
    ∀ (m : Nat), m < 16 → ∀ {rb : MachineRegs}, regInv (15 - m) rb →
      (∀ rb' : MachineRegs, regInv 16 rb' →
        Reaches onExit (plSub.atomAddr sub.id + BitVec.ofNat 64 len)
          (CodeAtomLoaded sub plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes pairAt 16) ∗ R) post) →
      Reaches onExit (plSub.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes pairAt (15 - m)) ∗
          uninitSlots dstPtr (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R) post := by
  intro m; induction m with
  | zero =>
    intro _ rb hrb hcont
    exact hStep 15 (by decide) rb hrb (fun hlt => absurd hlt (by decide)) (fun _ => hcont)
  | succ m' ih =>
    intro hm rb hrb hcont
    exact hStep (15 - (m' + 1)) (by omega) rb hrb
      (fun _ rb' hrb' => by
        rw [show 15 - (m' + 1) + 1 = 15 - m' by omega] at hrb' ⊢
        exact ih (by omega) hrb' hcont)
      (fun heq => by omega)

/-- Generic 16-iteration NEON `deserialize_12` loop driver with subslice framing and `512`-byte
    output initialization. -/
theorem step_deser12_loop16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {parentAtom sub : CodeAtom} {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (start len endOff : Nat)
    (pairAt : Nat → BitVec 128 × BitVec 128)
    (regInv : Nat → MachineRegs → Prop)
    (hInit512 : ptsToUninit dstPtr 512 =
      (ptsTo dstPtr .full (polyPairPrefixBytes pairAt 0) ∗ uninitSlots dstPtr 0 32 16))
    (hsub : ctx ⊢ CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff)
    (hInit : regInv 0 rb)
    (hStep : ∀ (c : Nat) (_hc : c < 16) (rbC : MachineRegs), regInv c rbC →
      (c < 15 → ∀ rb' : MachineRegs, regInv (c + 1) rb' →
        Reaches onExit ((shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr sub.id + 0#64)
          (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes pairAt (c + 1)) ∗
            uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ (R ∗ ctx)) post) →
      (c = 15 → ∀ rb' : MachineRegs, regInv 16 rb' →
        Reaches onExit ((shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr sub.id + BitVec.ofNat 64 len)
          (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
            ptsTo dstPtr .full (polyPairPrefixBytes pairAt 16) ∗ (R ∗ ctx)) post) →
      Reaches onExit ((shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
          regsOwn rbC ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes pairAt c) ∗
          uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ (R ∗ ctx)) post)
    (hExit : ∀ rb' : MachineRegs, regInv 16 rb' →
      (polyPairPrefixBytes pairAt 16).length = 512 →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (ctx ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes pairAt 16) ∗ R) post) :
    Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ (regsOwn rb ∗ ptsTo srcPtr dq bs ∗ ptsToUninit dstPtr 512 ∗ R)) post := by
  apply reaches_keep_ctx_subslice hsub
  nth_rw 1 [← shiftPl_addr_zero pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start) sub]
  sep_rw [hInit512]
  have hloop := step_deser12_from len pairAt regInv hStep 15 (by decide) hInit
    (fun rb' hrb' => by
      apply reaches_drop_sub
      rw [shiftPl_addr_off pl parentAtom.id sub start len endOff hend]
      refine Reaches.mono_pre ?_ (hExit rb' hrb' (polyPairPrefixBytes_length pairAt 16))
      sep_perm)
  refine Reaches.mono_pre ?_ hloop
  simp only [Nat.sub_self, Nat.mul_zero]
  sep_perm

theorem deser12_preoff12_0 (srcPtr : BitVec 64) {c : Nat} (hc : c < 16) :
    srcPtr + BitVec.ofNat 64 (24 * c) =
      srcPtr + BitVec.ofNat 64 (24 * c + 12 + 18446744073709551604) := by
  have hall : ∀ j : Fin 16,
      BitVec.ofNat 64 (24 * j.val) = BitVec.ofNat 64 (24 * j.val + 12 + 18446744073709551604) := by
    decide
  exact congrArg (srcPtr + ·) (hall ⟨c, hc⟩)

theorem deser12_preoff12_8 (srcPtr : BitVec 64) {c : Nat} (hc : c < 16) :
    srcPtr + BitVec.ofNat 64 (24 * c + 8) =
      srcPtr + BitVec.ofNat 64 (24 * c + 12) - 4#64 := by
  have hall : ∀ j : Fin 16,
      BitVec.ofNat 64 (24 * j.val + 8) = BitVec.ofNat 64 (24 * j.val + 12) - 4#64 := by decide
  rw [hall ⟨c, hc⟩, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

open Lean Meta Elab Tactic in
/-- Bind the `MachineRegs` expression from the first `regsOwn` in the current `Reaches` goal. -/
elab "deser12_let_goal_rb" id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (ty.getArg! 2) (ty.getArg! 2)
    | throwError "deser12_let_goal_rb: no regsOwn in goal"
  let (_, gIntro) ← (← g.define id.getId (mkConst ``MachineRegs) rbExpr).intro1P
  replaceMainGoal [gIntro]

end LibsignalBinary.Proofs.Crypto.MlKem.AutoDeser12Engine
