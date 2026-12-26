/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `hashbrown_is_empty` (`CaseStudies.Hashbrown.Proofs.X86.IsEmpty`)

Verifies `hbIsEmptyAtom` (`cmp qword [rdi + 0x18], 0; sete al; ret`) directly from
`hashbrown_is_emptyLowerCert`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
open scoped X86.SepNotation

private theorem insertBits_low8_truncate8 (sAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (base : Val) (b : BitVec 8) :
    ∃ r : BitVec 64,
      evalCorePureOp sAddr ab tls
        (.insertBits .w64 0 8) [base, .int .w64 (b.zeroExtend 64)] = .int .w64 r ∧
      r.truncate 8 = b := by
  dsimp only [evalCorePureOp, Val.asInt, argAt, bvInsertBits]
  refine ⟨_, rfl, ?_⟩
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and, Nat.sub_zero]
  have hMask : ∀ j : Nat, j < 8 → (BitVec.ofNat W.w64.bits (2 ^ 8 - 1)).getLsbD j = true := by decide
  simp [hMask i hi]; omega

public section

/-- Whole-atom ProofLib V5 proof of `hashbrown_is_empty`. -/
theorem hbIsEmpty_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (hCode : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr hbIsEmptyAtom.id) ctx (hbIsEmptyFnSpec block mapPtr entries m tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr hbIsEmptyAtom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_is_emptyCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => hashbrown_is_emptyLowerCert (calleeStack := env.stackOf)
        (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [hbIsEmptyV4Spec]; split
  · rename_i p a1 a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun hp => ?_; subst hp
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold U64MapOwn rawMapHdrOwn
    refine X86.sepExists_elim fun h => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    have hItemsEq : h.items.toNat = m.length := SwissTableInv16_items_eq_length hInv hRef
    have hZero : (h.items == 0#64) = m.isEmpty := by
      cases m with
      | nil =>
        have h0 : h.items = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hItemsEq)
        simp [h0]
      | cons hd tl =>
        have hne : h.items ≠ 0#64 := fun h0 => by rw [h0] at hItemsEq; simp at hItemsEq
        simp [hne]
    unfold X86.ptsToU64
    prog_steps
    rename_i uVal _
    let b : BitVec 8 := if m.isEmpty then 1#8 else 0#8
    have hIte : (if (h.items == 0#64) = true then 1#64 else 0#64) = b.zeroExtend 64 := by
      dsimp only [b]; rw [hZero]; cases m.isEmpty <;> rfl
    have hIns := insertBits_low8_truncate8
      ((progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).symAddr env.toV4)
      ab
      ((progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).tlsBase env.callCfg)
      uVal b
    rw [← hIte] at hIns
    rcases hIns with ⟨r, hEqR, hTrR⟩
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ r)
    refine X86.pure_sepConj_intro_left ⟨congrArg List.singleton hEqR, hTrR⟩ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
    refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv, hRef⟩ ?_
    sep_perm
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
