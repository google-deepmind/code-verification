/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
public import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRetCore

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.SavedRet`

Internal `SlotPermInv` preservation, edge `SavedRetEq` lemmas, and zero-instruction block soundness.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

public section

theorem slotPerm_of_savedRetEq {trackSlots : Bool} {hints : Arm64AtomHints}
    {st st' : Arm64StepState} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hEq : SavedRetEq st st') :
    SlotPermInv trackSlots hints st'.savedMap st'.retState freeSlots d64Spills := by
  rw [hEq.1, hEq.2]; exact hSlots

end -- public section


public section

theorem checkArm64PrologueStpSpill_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {eaOff : Int} {freeSlots fs1 fs2 : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64PrologueStpSpill cc insn st = some (eaOff, st'))
    (hRem1 : removeSlot? eaOff freeSlots = some fs1)
    (hRem2 : removeSlot? (eaOff + 8) fs1 = some fs2)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs2 d64Spills := by
  unfold checkArm64PrologueStpSpill at hPro
  cases insn <;> try cases hPro
  rename_i w rt1 rt2 addr
  cases w <;> try cases hPro
  dsimp only at hPro
  split at hPro
  · cases hPro
  · cases addr <;> try cases hPro
    all_goals
      rename_i rn imm
      cases rn <;> try cases hPro
      dsimp only at hPro
      split at hPro
      · cases hPro
      · cases hSp1 : spillSingleReg cc rt1 (st.spOffset + imm.toInt) st with
        | none => simp [hSp1] at hPro
        | some st1 =>
            simp only [hSp1] at hPro
            cases hSp2 : spillSingleReg cc rt2 (st.spOffset + imm.toInt + 8) st1 with
            | none => simp [hSp2] at hPro
            | some st2 =>
                simp only [hSp2, Option.some.injEq, Prod.mk.injEq] at hPro
                rcases hPro with ⟨rfl, rfl⟩
                dsimp only
                have h1 := slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp1) hRem1 hSlots
                exact slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp2) hRem2 h1

theorem checkArm64PrologueStrSpill_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {eaOff : Int} {freeSlots fs1 : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64PrologueStrSpill cc insn st = some (eaOff, st'))
    (hRem1 : removeSlot? eaOff freeSlots = some fs1)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs1 d64Spills := by
  unfold checkArm64PrologueStrSpill at hPro
  cases insn <;> try cases hPro
  rename_i sz rt addr
  cases sz <;> try cases hPro
  dsimp only at hPro
  cases addr <;> try cases hPro
  all_goals
    rename_i rn imm
    cases rn <;> try cases hPro
    dsimp only at hPro
    split at hPro
    · cases hPro
    · cases hSp1 : spillSingleReg cc rt (st.spOffset + imm.toInt) st with
      | none => simp [hSp1] at hPro
      | some st1 =>
          simp only [hSp1, Option.some.injEq, Prod.mk.injEq] at hPro
          rcases hPro with ⟨rfl, rfl⟩
          dsimp only
          exact slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp1) hRem1 hSlots

theorem checkArm64EpilogueLdpReload_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {eaOff : Int} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hEpi : checkArm64EpilogueLdpReload cc insn st = some (eaOff, st'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState (eaOff :: (eaOff + 8) :: freeSlots) d64Spills := by
  unfold checkArm64EpilogueLdpReload at hEpi
  cases insn <;> try cases hEpi
  rename_i w signed rt1 rt2 addr
  cases w <;> try cases hEpi
  cases signed <;> try cases hEpi
  dsimp only at hEpi
  split at hEpi
  · cases hEpi
  · cases addr <;> try cases hEpi
    all_goals
      rename_i rn imm
      cases rn <;> try cases hEpi
      dsimp only at hEpi
      cases hG1 : arm64GprLoc? rt1 <;> cases hG2 : arm64GprLoc? rt2 <;> simp only [hG1, hG2] at hEpi
      all_goals try cases hEpi
      split at hEpi
      · cases hEpi
      · split at hEpi
        · cases hEpi
        · rename_i st1 hRl1
          split at hEpi
          · cases hEpi
          · rename_i st2 hRl2
            simp only [Option.some.injEq, Prod.mk.injEq] at hEpi
            rcases hEpi with ⟨rfl, rfl⟩
            dsimp only
            have h1 := slotPerm_of_reload_cons (reloadSingleReg_occupiedSlots_perm hRl1) hSlots
            have h2 := slotPerm_of_reload_cons (reloadSingleReg_occupiedSlots_perm hRl2) h1
            intro hTr
            exact (List.Perm.append_left _ (List.Perm.swap ..)).trans (h2 hTr)

theorem checkArm64EpilogueLdrReload_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {eaOff : Int} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hEpi : checkArm64EpilogueLdrReload cc insn st = some (eaOff, st'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState (eaOff :: freeSlots) d64Spills := by
  unfold checkArm64EpilogueLdrReload at hEpi
  cases insn <;> try cases hEpi
  rename_i w sz signed rt addr
  cases w <;> try cases hEpi
  cases sz <;> try cases hEpi
  cases signed <;> try cases hEpi
  dsimp only at hEpi
  cases addr <;> try cases hEpi
  all_goals
    rename_i rn imm
    cases rn <;> try cases hEpi
    dsimp only at hEpi
    cases hG : arm64GprLoc? rt <;> simp only [hG] at hEpi
    · cases hEpi
    · split at hEpi
      · cases hEpi
      · split at hEpi
        · cases hEpi
        · rename_i st1 hRl
          simp only [Option.some.injEq, Prod.mk.injEq] at hEpi
          rcases hEpi with ⟨rfl, rfl⟩
          dsimp only
          exact slotPerm_of_reload_cons (reloadSingleReg_occupiedSlots_perm hRl) hSlots

end -- public section

private theorem checkArm64MixedStpHalf_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {localBaseOff : Int} {rtSaved rtLocal : Reg}
    {savedEaOff localEaOff newSpOff : Int} {isPre : Bool}
    {st st' : Arm64StepState} {remOps opsRest : List Op} {eaOut : Int}
    {freeSlots fs1 : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hHalf : checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st remOps =
      some (eaOut, st', opsRest))
    (hRem : removeSlot? eaOut freeSlots = some fs1)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs1 d64Spills := by
  unfold checkArm64MixedStpHalf at hHalf
  cases hSp : spillSingleReg cc rtSaved savedEaOff st with
  | none => simp [hSp] at hHalf
  | some st1 =>
      simp only [hSp] at hHalf
      cases hLu : lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => simp [hLu] at hHalf
      | some v =>
          rcases v with ⟨vOps, kv, vVar⟩
          simp only [hLu] at hHalf
          split at hHalf
          · cases hHalf
          · simp only [Option.some.injEq, Prod.mk.injEq] at hHalf
            rcases hHalf with ⟨rfl, rfl, rfl⟩
            dsimp only
            exact slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp) hRem hSlots

private theorem checkArm64MixedLdpHalf_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {localBaseOff : Int} {rtSaved rtLocal : Reg}
    {savedEaOff localEaOff newSpOff : Int} {isPost : Bool}
    {st st' : Arm64StepState} {remOps opsRest : List Op} {eaOut : Int}
    {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hHalf : checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st remOps =
      some (eaOut, st', opsRest))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState (eaOut :: freeSlots) d64Spills := by
  unfold checkArm64MixedLdpHalf at hHalf
  cases hG : arm64GprLoc? rtSaved <;> simp only [hG] at hHalf
  · cases hHalf
  · split at hHalf
    · cases hHalf
    · cases hRl : reloadSingleReg cc rtSaved savedEaOff st with
      | none => simp [hRl] at hHalf
      | some st1 =>
          simp only [hRl] at hHalf
          split at hHalf
          · cases hHalf
          · split at hHalf
            · cases hHalf
            · simp only [Option.some.injEq, Prod.mk.injEq] at hHalf
              rcases hHalf with ⟨rfl, rfl, rfl⟩
              dsimp only
              exact slotPerm_of_reload_cons (reloadSingleReg_occupiedSlots_perm hRl) hSlots

public section

theorem checkArm64AtomMixedStep_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {localBaseOff? : Option Int} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    {remOps opsRest : List Op}
    (hMix : checkArm64AtomMixedStep cc localBaseOff? insn st freeSlots remOps = some (st', fs', opsRest))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomMixedStep at hMix
  cases localBaseOff? with
  | none => simp at hMix
  | some lb =>
      simp only [Option.bind_some] at hMix
      cases hSp : checkArm64MixedStpSpill cc lb insn st remOps with
      | some res =>
          rcases res with ⟨eaOff, st1, ops1⟩
          simp only [hSp] at hMix
          cases hRem : removeSlot? eaOff freeSlots with
          | none => simp [hRem] at hMix
          | some fs1 =>
              simp only [hRem, Option.some.injEq, Prod.mk.injEq] at hMix
              rcases hMix with ⟨rfl, rfl, rfl⟩
              unfold checkArm64MixedStpSpill at hSp
              split at hSp
              · cases hSp
              · cases insn <;> try cases hSp
                rename_i w rt1 rt2 addr; cases w <;> try cases hSp
                dsimp only at hSp
                split at hSp
                · cases hSp
                · split at hSp
                  · cases hSp
                  · split at hSp
                    · rename_i hH1; simp only [Option.some.injEq] at hSp; subst hSp
                      exact checkArm64MixedStpHalf_slotPerm hH1 hRem hSlots
                    · exact checkArm64MixedStpHalf_slotPerm hSp hRem hSlots
      | none =>
          simp only [hSp] at hMix
          cases hRl : checkArm64MixedLdpReload cc lb insn st remOps with
          | none => simp [hRl] at hMix
          | some res =>
              rcases res with ⟨eaOff, st1, ops1⟩
              simp only [hRl, Option.some.injEq, Prod.mk.injEq] at hMix
              rcases hMix with ⟨rfl, rfl, rfl⟩
              unfold checkArm64MixedLdpReload at hRl
              split at hRl
              · cases hRl
              · cases insn <;> try cases hRl
                rename_i w signed rt1 rt2 addr
                cases w <;> try cases hRl
                cases signed <;> try cases hRl
                dsimp only at hRl
                split at hRl
                · cases hRl
                · split at hRl
                  · cases hRl
                  · split at hRl
                    · cases hRl
                    · split at hRl
                      · rename_i hH1; simp only [Option.some.injEq] at hRl; subst hRl
                        exact checkArm64MixedLdpHalf_slotPerm hH1 hSlots
                      · exact checkArm64MixedLdpHalf_slotPerm hRl hSlots

theorem checkArm64AtomD64Prologue_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills d64' : List (Arm64Loc × Int)}
    (hPro : checkArm64AtomD64Prologue insn st freeSlots d64Spills = some (st', fs', d64'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64' := by
  unfold checkArm64AtomD64Prologue at hPro
  cases hStp : checkArm64PrologueStpSimdD64Spill insn st with
  | some q =>
      rcases q with ⟨l1, l2, eaOff, st1⟩
      simp only [hStp] at hPro
      split at hPro
      · cases hRem1 : removeSlot? eaOff freeSlots with
        | none => simp [hRem1] at hPro
        | some fs1 =>
            simp only [hRem1] at hPro
            cases hRem2 : removeSlot? (eaOff + 8) fs1 with
            | none => simp [hRem2] at hPro
            | some fs2 =>
                simp only [hRem2, Option.some.injEq, Prod.mk.injEq] at hPro
                rcases hPro with ⟨rfl, rfl, rfl⟩
                unfold checkArm64PrologueStpSimdD64Spill at hStp
                cases insn <;> try cases hStp
                rename_i sz vt1 vt2 addr; cases sz <;> try cases hStp
                dsimp only at hStp
                split at hStp
                · cases hStp
                · cases addr <;> try cases hStp
                  all_goals
                    rename_i rn imm
                    cases rn <;> try cases hStp
                    dsimp only at hStp
                    split at hStp
                    · cases hStp
                    · rename_i hNotPre1
                      have hLu1 : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) = some .inReg :=
                        option_savedLocState_beq_eq (by
                          cases hB : (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) == some .inReg) <;>
                            simp_all)
                      split at hStp
                      · cases hStp
                      · rename_i hNot2
                        have hLu2 : @PreservedMap.lookup Arm64Loc arm64LocDecEq
                            (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt1)) (Arm64Loc.ofVReg vt2) = some .inReg :=
                          option_savedLocState_beq_eq (by
                            cases hB : (@PreservedMap.lookup Arm64Loc arm64LocDecEq
                              (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt1)) (Arm64Loc.ofVReg vt2) == some .inReg) <;>
                              simp_all)
                        simp only [Option.some.injEq, Prod.mk.injEq] at hStp
                        rcases hStp with ⟨rfl, rfl, _, rfl⟩
                        intro hTr
                        have hPm1 := preservedMapSlots_removeFirst_inReg hLu1
                        have hPm2 := preservedMapSlots_removeFirst_inReg hLu2
                        have hR1 := removeSlot?_perm hRem1
                        have hR2 := removeSlot?_perm hRem2
                        have hStep1 : List.Perm
                            (occupiedSlots (savedMapRemoveFirst (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt1)) (Arm64Loc.ofVReg vt2))
                              st.retState ((Arm64Loc.ofVReg vt1, eaOff) :: (Arm64Loc.ofVReg vt2, eaOff + 8) :: d64Spills) ++ fs2)
                            (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
                          simp only [occupiedSlots, hPm2, hPm1, List.map_cons, List.append_assoc]
                          refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
                          have hSwap : List.Perm (eaOff :: (eaOff + 8) :: (d64Spills.map Prod.snd ++ fs2))
                              (d64Spills.map Prod.snd ++ (eaOff :: (eaOff + 8) :: fs2)) :=
                            (List.Perm.cons eaOff (List.perm_middle.symm)).trans List.perm_middle.symm
                          exact hSwap.trans (List.Perm.append_left _
                            ((List.Perm.cons eaOff hR2.symm).trans hR1.symm))
                        exact hStep1.trans (hSlots hTr)
      · cases hPro
  | none =>
      simp only [hStp] at hPro
      cases hStr : checkArm64PrologueStrSimdD64Spill insn st with
      | none => simp [hStr] at hPro
      | some t =>
          rcases t with ⟨loc, eaOff, st1⟩
          simp only [hStr] at hPro
          split at hPro
          · cases hRem1 : removeSlot? eaOff freeSlots with
            | none => simp [hRem1] at hPro
            | some fs1 =>
                simp only [hRem1, Option.some.injEq, Prod.mk.injEq] at hPro
                rcases hPro with ⟨rfl, rfl, rfl⟩
                unfold checkArm64PrologueStrSimdD64Spill at hStr
                cases insn <;> try cases hStr
                rename_i sz vt addr; cases sz <;> try cases hStr
                dsimp only at hStr
                split at hStr
                · cases hStr
                · cases addr <;> try cases hStr
                  all_goals
                    rename_i rn imm
                    cases rn <;> try cases hStr
                    dsimp only at hStr
                    split at hStr
                    · cases hStr
                    · rename_i hNotPre1
                      have hLu1 : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) = some .inReg :=
                        option_savedLocState_beq_eq (by
                          cases hB : (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) == some .inReg) <;>
                            simp_all)
                      simp only [Option.some.injEq, Prod.mk.injEq] at hStr
                      rcases hStr with ⟨rfl, _, rfl⟩
                      intro hTr
                      have hPm1 := preservedMapSlots_removeFirst_inReg hLu1
                      have hR1 := removeSlot?_perm hRem1
                      have hStep1 : List.Perm
                          (occupiedSlots (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) st.retState
                            ((Arm64Loc.ofVReg vt, eaOff) :: d64Spills) ++ fs1)
                          (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
                        simp only [occupiedSlots, hPm1, List.map_cons, List.append_assoc]
                        refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
                        exact List.perm_middle.symm.trans (List.Perm.append_left _ hR1.symm)
                      exact hStep1.trans (hSlots hTr)
          · cases hPro

theorem checkArm64AtomD64Epilogue_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills d64' : List (Arm64Loc × Int)}
    (hEpi : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills = some (st', fs', d64'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64' := by
  unfold checkArm64AtomD64Epilogue at hEpi
  cases hLdp : checkArm64EpilogueLdpSimdD64Reload cc insn st with
  | some q =>
      rcases q with ⟨l1, l2, eaOff, st1⟩
      simp only [hLdp] at hEpi
      split at hEpi
      · cases hRem1 : removeD64Spill? l1 eaOff d64Spills with
        | none => simp [hRem1] at hEpi
        | some d1 =>
            simp only [hRem1] at hEpi
            cases hRem2 : removeD64Spill? l2 (eaOff + 8) d1 with
            | none => simp [hRem2] at hEpi
            | some d2 =>
                simp only [hRem2, Option.some.injEq, Prod.mk.injEq] at hEpi
                rcases hEpi with ⟨rfl, rfl, rfl⟩
                unfold checkArm64EpilogueLdpSimdD64Reload at hLdp
                cases insn <;> try cases hLdp
                rename_i sz vt1 vt2 addr; cases sz <;> try cases hLdp
                dsimp only at hLdp
                split at hLdp
                · cases hLdp
                · cases addr <;> try cases hLdp
                  all_goals
                    rename_i rn imm
                    cases rn <;> try cases hLdp
                    dsimp only at hLdp
                    split at hLdp
                    · cases hLdp
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hLdp
                      rcases hLdp with ⟨rfl, rfl, _, rfl⟩
                      intro hTr
                      have hIns1 := preservedMapSlots_insertByOrder_inReg cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1)
                      have hIns2 := preservedMapSlots_insertByOrder_inReg cc.preservedLocs
                        (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg) (Arm64Loc.ofVReg vt2)
                      have hD1 := removeD64Spill?_perm_snd hRem1
                      have hD2 := removeD64Spill?_perm_snd hRem2
                      have hStep1 : List.Perm
                          (occupiedSlots (savedMapInsertByOrder cc.preservedLocs
                              (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg)
                              (Arm64Loc.ofVReg vt2) .inReg)
                            st.retState d2 ++ (eaOff :: (eaOff + 8) :: freeSlots))
                          (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
                        simp only [occupiedSlots, hIns2, hIns1, List.append_assoc]
                        refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
                        have hMid : List.Perm (d2.map Prod.snd ++ (eaOff :: (eaOff + 8) :: freeSlots))
                            ((eaOff :: (eaOff + 8) :: d2.map Prod.snd) ++ freeSlots) :=
                          List.perm_middle.trans (List.Perm.cons eaOff List.perm_middle)
                        exact hMid.trans (List.Perm.append_right _
                          ((List.Perm.cons eaOff hD2.symm).trans hD1.symm))
                      exact hStep1.trans (hSlots hTr)
      · cases hEpi
  | none =>
      simp only [hLdp] at hEpi
      cases hLdr : checkArm64EpilogueLdrSimdD64Reload cc insn st with
      | none => simp [hLdr] at hEpi
      | some t =>
          rcases t with ⟨loc, eaOff, st1⟩
          simp only [hLdr] at hEpi
          split at hEpi
          · cases hRem1 : removeD64Spill? loc eaOff d64Spills with
            | none => simp [hRem1] at hEpi
            | some d1 =>
                simp only [hRem1, Option.some.injEq, Prod.mk.injEq] at hEpi
                rcases hEpi with ⟨rfl, rfl, rfl⟩
                unfold checkArm64EpilogueLdrSimdD64Reload at hLdr
                cases insn <;> try cases hLdr
                rename_i sz vt addr; cases sz <;> try cases hLdr
                dsimp only at hLdr
                split at hLdr
                · cases hLdr
                · cases addr <;> try cases hLdr
                  all_goals
                    rename_i rn imm
                    cases rn <;> try cases hLdr
                    dsimp only at hLdr
                    split at hLdr
                    · cases hLdr
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hLdr
                      rcases hLdr with ⟨rfl, _, rfl⟩
                      intro hTr
                      have hIns1 := preservedMapSlots_insertByOrder_inReg cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt)
                      have hD1 := removeD64Spill?_perm_snd hRem1
                      have hStep1 : List.Perm
                          (occupiedSlots (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt) .inReg)
                            st.retState d1 ++ (eaOff :: freeSlots))
                          (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
                        simp only [occupiedSlots, hIns1, List.append_assoc]
                        refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
                        exact List.perm_middle.trans (List.Perm.append_right _ hD1.symm)
                      exact hStep1.trans (hSlots hTr)
          · cases hEpi

theorem checkArm64AtomStpD64Spill_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hSp : checkArm64AtomStpD64Spill insn st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomStpD64Spill at hSp
  cases insn <;> try cases hSp
  rename_i sz rt1 rt2 addr; cases sz <;> try cases hSp
  dsimp only at hSp
  cases addr <;> try cases hSp
  all_goals
    rename_i rn imm
    cases rn <;> try cases hSp
    dsimp only at hSp
    split at hSp
    · split at hSp
      · rename_i hLu1
        have hLu1' := option_savedLocState_beq_eq hLu1
        split at hSp
        · rename_i hLu2
          have hLu2' := option_savedLocState_beq_eq hLu2
          cases hRem1 : removeSlot? (st.spOffset + imm.toInt) freeSlots with
          | none => simp [hRem1] at hSp
          | some fs1 =>
              simp only [hRem1] at hSp
              cases hRem2 : removeSlot? (st.spOffset + imm.toInt + 8) fs1 with
              | none => simp [hRem2] at hSp
              | some fs2 =>
                  simp only [hRem2, Option.some.injEq, Prod.mk.injEq] at hSp
                  rcases hSp with ⟨rfl, rfl⟩
                  intro hTr
                  have hPm1 := preservedMapSlots_setState_spill (st.spOffset + imm.toInt) hLu1'
                  have hPm2 := preservedMapSlots_setState_spill (st.spOffset + imm.toInt + 8) hLu2'
                  have hR1 := removeSlot?_perm hRem1
                  have hR2 := removeSlot?_perm hRem2
                  have hMid : List.Perm
                      (occupiedSlots (@PreservedMap.setState Arm64Loc arm64LocDecEq
                          (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap
                            (Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩) (.spilled (st.spOffset + imm.toInt) .w64))
                          (Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩) (.spilled (st.spOffset + imm.toInt + 8) .w64))
                        st.retState d64Spills ++ fs2)
                      (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
                    simp only [occupiedSlots, List.append_assoc]
                    refine (List.Perm.append_right _ (hPm2.trans (List.Perm.cons _ hPm1))).trans ?_
                    have hMove : List.Perm
                        ((((st.spOffset + imm.toInt + 8) :: (st.spOffset + imm.toInt) :: preservedMapSlots st.savedMap) ++ savedLocSlots st.retState) ++
                          (d64Spills.map Prod.snd ++ fs2))
                        ((preservedMapSlots st.savedMap ++ savedLocSlots st.retState) ++
                          (d64Spills.map Prod.snd ++ ((st.spOffset + imm.toInt + 8) :: (st.spOffset + imm.toInt) :: fs2))) := by
                      let L := preservedMapSlots st.savedMap ++ savedLocSlots st.retState ++ d64Spills.map Prod.snd
                      have h1 : List.Perm ((st.spOffset + imm.toInt + 8) :: (st.spOffset + imm.toInt) :: (L ++ fs2))
                          (L ++ ((st.spOffset + imm.toInt + 8) :: (st.spOffset + imm.toInt) :: fs2)) :=
                        (List.Perm.cons _ (List.perm_middle (l₁ := L) (l₂ := fs2)).symm).trans
                          (List.perm_middle (l₁ := L) (l₂ := (st.spOffset + imm.toInt) :: fs2)).symm
                      simpa only [L, List.cons_append, List.append_assoc] using h1
                    simpa only [List.append_assoc] using hMove.trans (List.Perm.append_left _ (List.Perm.append_left _
                      (((List.Perm.swap ..).trans (List.Perm.cons _ hR2.symm)).trans hR1.symm)))
                  exact hMid.trans (hSlots hTr)
        · cases hSp
      · cases hSp
    · cases hSp

theorem checkArm64AtomLdpD64Reload_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hRl : checkArm64AtomLdpD64Reload insn st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomLdpD64Reload at hRl
  cases insn <;> try cases hRl
  rename_i sz rt1 rt2 addr; cases sz <;> try cases hRl
  dsimp only at hRl
  cases addr <;> try cases hRl
  all_goals
    rename_i rn imm
    cases rn <;> try cases hRl
    dsimp only at hRl
    split at hRl
    · split at hRl
      · rename_i hCond1
        simp only [Bool.and_eq_true] at hCond1
        have hLu1' := option_savedLocState_beq_eq hCond1.2
        split at hRl
        · rename_i hLu2
          have hLu2' := option_savedLocState_beq_eq hLu2
          simp only [Option.some.injEq, Prod.mk.injEq] at hRl
          rcases hRl with ⟨rfl, rfl⟩
          intro hTr
          have hPm1 := preservedMapSlots_setState_reload hLu1'
          have hPm2 := preservedMapSlots_setState_reload hLu2'
          let ea := st.spOffset + imm.toInt
          let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq
            (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap
              (Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩) .inReg)
            (Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩) .inReg
          have hMid : List.Perm
              (occupiedSlots sm2 st.retState d64Spills ++ (ea :: (ea + 8) :: freeSlots))
              (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
            simp only [occupiedSlots]
            have hMove : List.Perm
                ((preservedMapSlots sm2 ++ savedLocSlots st.retState ++ d64Spills.map Prod.snd) ++ (ea :: (ea + 8) :: freeSlots))
                (((ea :: (ea + 8) :: preservedMapSlots sm2) ++ savedLocSlots st.retState ++ d64Spills.map Prod.snd) ++ freeSlots) := by
              have h1 := List.perm_middle (a := ea)
                (l₁ := preservedMapSlots sm2 ++ savedLocSlots st.retState ++ d64Spills.map Prod.snd)
                (l₂ := (ea + 8) :: freeSlots)
              have h2 := List.Perm.cons ea (List.perm_middle (a := ea + 8)
                (l₁ := preservedMapSlots sm2 ++ savedLocSlots st.retState ++ d64Spills.map Prod.snd)
                (l₂ := freeSlots))
              simpa only [List.cons_append] using h1.trans h2
            refine hMove.trans (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _ ?_)))
            exact (List.Perm.cons ea hPm2.symm).trans hPm1.symm
          exact hMid.trans (hSlots hTr)
        · cases hRl
      · cases hRl
    · cases hRl

theorem checkArm64AtomGoMedPrologue_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {i0 i1 i2 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64AtomGoMedPrologue cc i0 i1 i2 st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomGoMedPrologue at hPro
  split at hPro <;> try cases hPro
  rename_i imm12 shift12 addr
  dsimp only at hPro
  cases addr <;> try cases hPro
  all_goals
    rename_i rn imm
    cases rn <;> try cases hPro
    split at hPro <;> try cases hPro
    split at hPro <;> try cases hPro
    split at hPro
    · cases hPro
    · rename_i st1 hSp1
      split at hPro
      · cases hPro
      · rename_i st2 hSp2
        split at hPro
        · cases hPro
        · rename_i fs1 hRem1
          split at hPro
          · cases hPro
          · rename_i fs2 hRem2
            simp only [Option.some.injEq, Prod.mk.injEq] at hPro
            rcases hPro with ⟨rfl, rfl⟩
            dsimp only
            exact slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp2) hRem2
              (slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp1) hRem1 hSlots)

end -- public section

private theorem checkArm64AtomGoLargePrologueTail_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {deltaBv : BitVec 64} {i1 i2 i3 : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64AtomGoLargePrologueTail cc deltaBv i1 i2 i3 st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomGoLargePrologueTail at hPro
  split at hPro <;> try cases hPro
  rename_i addr
  dsimp only at hPro
  cases addr <;> try cases hPro
  all_goals
    rename_i rn imm
    cases rn <;> try cases hPro
    split at hPro <;> try cases hPro
    split at hPro <;> try cases hPro
    split at hPro
    · cases hPro
    · rename_i st1 hSp1
      split at hPro
      · cases hPro
      · rename_i st2 hSp2
        split at hPro
        · cases hPro
        · rename_i fs1 hRem1
          split at hPro
          · cases hPro
          · rename_i fs2 hRem2
            simp only [Option.some.injEq, Prod.mk.injEq] at hPro
            rcases hPro with ⟨rfl, rfl⟩
            dsimp only
            exact slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp2) hRem2
              (slotPerm_of_spill_remove (spillSingleReg_occupiedSlots_perm hSp1) hRem1 hSlots)

public section

theorem checkArm64AtomGoLargePrologue_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {i0 i1 i2 i3 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64AtomGoLargePrologue cc i0 i1 i2 i3 st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomGoLargePrologue at hPro
  split at hPro
  · exact checkArm64AtomGoLargePrologueTail_slotPerm hPro hSlots
  · cases hPro

theorem checkArm64AtomGoLargePrologueMovk_slotPerm {trackSlots : Bool} {hints : Arm64AtomHints}
    {cc : CallConv Arm64Loc} {i0 i1 i2 i3 i4 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {freeSlots fs' : List Int} {d64Spills : List (Arm64Loc × Int)}
    (hPro : checkArm64AtomGoLargePrologueMovk cc i0 i1 i2 i3 i4 st freeSlots = some (st', fs'))
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills) :
    SlotPermInv trackSlots hints st'.savedMap st'.retState fs' d64Spills := by
  unfold checkArm64AtomGoLargePrologueMovk at hPro
  split at hPro
  · exact checkArm64AtomGoLargePrologueTail_slotPerm hPro hSlots
  · cases hPro

end -- public section

private theorem checkBranchTarget_saved_ret {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {lm : LocMap Arm64Loc} {st : Arm64StepState} {expPc : BitVec 64}
    {tgt : BlockId} {argVars : List VarId}
    (h : checkBranchTarget mcfg entryLocs blkSpOff blkSaved blkRetState lm st expPc tgt argVars = true) :
    st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt := by
  unfold checkBranchTarget at h
  cases hMb : mcfg.blocks[tgt]? with
  | none => simp [hMb] at h
  | some mb =>
      simp only [hMb, Bool.and_eq_true] at h
      exact ⟨arm64SavedMapEq_sound' h.1.1.2, savedLocState_beq_sound' h.1.2⟩

private theorem checkArm64Fallthrough_edge_saved_ret {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {nextPc : BitVec 64} {st : Arm64StepState} {ops : List Op} {term : Term}
    (h : checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState nextPc st ops term = true)
    {tgt : BlockId} (hMem : tgt ∈ termTargets term) :
    st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt := by
  cases term with
  | br t a =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      unfold checkArm64Fallthrough at h
      split at h
      · exact checkBranchTarget_saved_ret h
      · cases h
  | unreachable => simp [termTargets] at hMem
  | _ => simp [checkArm64Fallthrough] at h

public section

theorem checkArm64Term_edge_saved_ret {cc : CallConv Arm64Loc} {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {pc : BitVec 64} {insn : _root_.Arm64.Instr} {st : Arm64StepState} {ops : List Op} {term : Term}
    (h : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState pc insn st ops term = true)
    {tgt : BlockId} (hMem : tgt ∈ termTargets term) :
    st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt := by
  cases term with
  | br t a =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      cases insn <;> cases ops <;> simp only [checkArm64Term] at h <;> try cases h
      exact checkBranchTarget_saved_ret h
  | condBr c t ta e ea =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      cases insn <;> simp only [checkArm64Term] at h <;> try cases h
      all_goals
        split at h <;> try cases h
        simp only [Bool.and_eq_true] at h
        rcases hMem with rfl | rfl
        · exact checkBranchTarget_saved_ret h.1.2
        · exact checkBranchTarget_saved_ret h.2
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => simp [termTargets] at hMem
  | switch _ _ _ => cases insn <;> cases ops <;> simp [checkArm64Term] at h

end -- public section

private theorem checkSwitchStrideArms_edge_saved_ret {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {lm : LocMap Arm64Loc} {st : Arm64StepState} {base : BitVec 64} {shift : Nat} :
    ∀ {idx : Nat} {arms : List (BlockId × List VarId)},
      checkSwitchStrideArms mcfg entryLocs blkSpOff blkSaved blkRetState lm st base shift idx arms = true →
      ∀ {tgt}, tgt ∈ arms.map Prod.fst →
        st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt
  | _, [], _, _, hMem => by simp at hMem
  | idx, (t, a) :: rest, h, tgt, hMem => by
      simp only [checkSwitchStrideArms, Bool.and_eq_true] at h
      simp only [List.map_cons, List.mem_cons] at hMem
      rcases hMem with rfl | hR
      · exact checkBranchTarget_saved_ret h.1
      · exact checkSwitchStrideArms_edge_saved_ret h.2 hR

private theorem checkSwitchTableArms_edge_saved_ret {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {lm : LocMap Arm64Loc} {st : Arm64StepState} {symBase : BitVec 64} :
    ∀ {addrs : List Arm64SwitchAddr} {arms : List (BlockId × List VarId)},
      checkSwitchTableArms mcfg entryLocs blkSpOff blkSaved blkRetState lm st symBase addrs arms = true →
      ∀ {tgt}, tgt ∈ arms.map Prod.fst →
        st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt
  | _, [], _, _, hMem => by simp at hMem
  | [], _ :: _, h, _, _ => by simp [checkSwitchTableArms] at h
  | _ :: addrs, (t, a) :: rest, h, tgt, hMem => by
      simp only [checkSwitchTableArms, Bool.and_eq_true] at h
      simp only [List.map_cons, List.mem_cons] at hMem
      rcases hMem with rfl | hR
      · exact checkBranchTarget_saved_ret h.1
      · exact checkSwitchTableArms_edge_saved_ret h.2 hR

public section

theorem checkArm64SwitchTerm_edge_saved_ret {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {symBase : BitVec 64} {insn : _root_.Arm64.Instr} {st : Arm64StepState}
    {ops : List Op} {term : Term}
    (h : checkArm64SwitchTerm mcfg entryLocs blkSpOff blkSaved blkRetState symBase insn st ops term = true)
    {tgt : BlockId} (hMem : tgt ∈ termTargets term) :
    st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt := by
  cases insn <;> cases term <;> try (simp [checkArm64SwitchTerm] at h)
  rename_i rn scrut arms defTgt
  cases hG : arm64GprLoc? rn with
  | none => simp [hG] at h
  | some rnLoc =>
      simp only [hG] at h
      cases hM : matchArm64SwitchOps scrut defTgt.isSome ops with
      | none => simp [hM] at h
      | some kind =>
          simp only [hM] at h
          cases kind with
          | empty =>
              simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
              rcases h with ⟨hNil, hDef⟩; subst hNil; subst hDef; simp [termTargets] at hMem
          | stride anchor shift tgtVar scrutVar pushed =>
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
              rcases h with ⟨⟨⟨⟨hDef, _⟩, _⟩, _⟩, hArms⟩
              subst hDef; simp only [termTargets, List.append_nil] at hMem
              exact checkSwitchStrideArms_edge_saved_ret hArms hMem
          | table initAddr restAddrs startIdx tgtVar scrutVar pushed =>
              simp only [Bool.and_eq_true] at h
              rcases h with ⟨_, hDefCase⟩
              cases defTgt with
              | none =>
                  simp only [Bool.and_eq_true] at hDefCase
                  simp only [termTargets, List.append_nil] at hMem
                  exact checkSwitchTableArms_edge_saved_ret hDefCase.2 hMem
              | some dPair =>
                  rcases dPair with ⟨defBlk, defArgs⟩
                  simp only [Bool.and_eq_true] at hDefCase
                  simp only [termTargets, List.mem_append, List.mem_singleton] at hMem
                  rcases hMem with hArm | rfl
                  · exact checkSwitchTableArms_edge_saved_ret hDefCase.2 hArm
                  · exact checkBranchTarget_saved_ret hDefCase.1.2

end -- public section

private theorem checkJumpTableArms_edge_saved_ret {mcfg0 : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {lm : LocMap Arm64Loc} {st : Arm64StepState} {anchorOff : BitVec 64}
    {shiftAmt : Nat} {entrySigned : Bool} :
    ∀ {es : List (BitVec 16)} {bs : List BlockId} {arms : List (BlockId × List VarId)},
      checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState lm st anchorOff shiftAmt entrySigned es bs arms = true →
      ∀ {tgt}, tgt ∈ arms.map Prod.fst →
        st.savedMap = blkSaved tgt ∧ st.retState = blkRetState tgt
  | [], [], [], _, _, hMem => by simp at hMem
  | _ :: es, _ :: bs, (t, a) :: rest, h, tgt, hMem => by
      simp only [checkJumpTableArms, Bool.and_eq_true] at h
      simp only [List.map_cons, List.mem_cons] at hMem
      rcases hMem with rfl | hR
      · exact checkBranchTarget_saved_ret h.1.2
      · exact checkJumpTableArms_edge_saved_ret h.2 hR
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ | [], [], _ :: _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [checkJumpTableArms] at h

public section

theorem checkArm64AtomJumpTable_edge_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {mcfg0 : MachCFG Instr} {off : Nat}
    {st : Arm64StepState} {scrut : VarId} {arms : List (BlockId × List VarId)}
    (h : checkArm64AtomJumpTable atom cc hints mcfg0 off st (.switch scrut arms none) = true)
    {tgt : BlockId} (hMem : tgt ∈ termTargets (.switch scrut arms none))
    {bh : Arm64AtomBlockHint} (hBh : hints.blocks[tgt]? = some bh) :
    st.savedMap = bh.saved ∧ st.retState = bh.retState := by
  unfold checkArm64AtomJumpTable at h
  dsimp only at h
  repeat (first
    | (rename_i hTail; unfold checkArm64AtomJumpTableTail at hTail;
       repeat (first
         | (simp only [Bool.and_eq_true] at hTail;
            have hE := checkJumpTableArms_edge_saved_ret hTail.2 (by simpa [termTargets] using hMem);
            simpa [hBh] using hE)
         | cases hTail
         | (split at hTail <;> try cases hTail)))
    | cases h
    | (split at h <;> try cases h))
  -- Fallback when `h` itself reaches `checkArm64AtomJumpTableTail` directly:
  unfold checkArm64AtomJumpTableTail at h
  repeat (first
    | (simp only [Bool.and_eq_true] at h
       have hE := checkJumpTableArms_edge_saved_ret h.2 (by simpa [termTargets] using hMem)
       simpa [hBh] using hE)
    | cases h
    | (split at h <;> try cases h))

theorem slotPerm_of_edge {trackSlots : Bool} {hints : Arm64AtomHints}
    {st : Arm64StepState} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hSaved : st.savedMap = bh.saved)
    (hRet : st.retState = bh.retState)
    (hTermFs : checkTermFreeSlots hints.blocks
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) freeSlots term = true)
    (hTermD64 : checkTermD64Spills hints.blocks d64Spills term = true)
    (hMem : tgt ∈ termTargets term)
    (hBh : hints.blocks[tgt]? = some bh) :
    SlotPermInv trackSlots hints bh.saved bh.retState bh.freeSlots bh.d64Spills := by
  intro hTr
  have hFsPerm := permSlots_to_perm (checkTermFreeSlots_jump hTermFs hMem hBh)
  have hD64Perm := permD64Spills_to_perm_snd (checkTermD64Spills_jump hTermD64 hMem hBh)
  have hStep : List.Perm
      (occupiedSlots bh.saved bh.retState bh.d64Spills ++ bh.freeSlots)
      (occupiedSlots st.savedMap st.retState d64Spills ++ freeSlots) := by
    rw [hSaved, hRet]
    simp only [occupiedSlots, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _
      (List.Perm.append hD64Perm.symm hFsPerm.symm))
  exact hStep.trans (hSlots hTr)

theorem checkArm64AtomBlockInsns_sound_zero
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap : Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint) (fs : FrameState Arm64Loc)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bh →
      FsCompatOpt exactPres rb0 ab fs →
      SlotPermInv trackSlots hints bh.saved bh.retState bh.freeSlots bh.d64Spills →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        d64SpillsRes fs bh.d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hChk : checkArm64Fallthrough (mcfgOfBase 0#64 fn.entry hints.blocks)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        (BitVec.ofNat 64 curOff) st remOps term = true ∧
      checkTermFreeSlots hints.blocks (frameChunksInitSlots hints.frameBaseOff hints.chunks) freeSlots term = true ∧
      checkTermD64Spills hints.blocks d64Spills term = true) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
      freeSlotsRes rb0.sp freeSlots ∗
      d64SpillsRes fs d64Spills ∗
      tpidrOpt tpidrMode tp ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
  rcases hChk with ⟨hFall0, hTermFs, hTermD64⟩
  let base := pl.atomAddr atom.id
  let mcfg := mcfgOfBase base fn.entry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
    frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hFall := checkArm64Fallthrough_shiftBase base fn.entry hints.blocks
    entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff) st remOps term hFall0
  let R := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
  have hFrameWp :
      (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
            term env') :=
    Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
      (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
        arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
      R remOps env _)
      (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
        remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R term env'))
  have hSim := checkArm64Fallthrough_soundOpt false .erased (effErased ∗ ctx) cc mcfg
    entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
    st remOps term hFall envCtx { tlsBase := tp } fs
    (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
    (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
    (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
      rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
      rcases hMb with ⟨bh, hBh, rfl⟩
      have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_jump hTermFs hMem hBh)
      have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
      have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
      have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
      have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
      have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
      rw [hEntryEq, hSpEq, hSavEq, hRetEq]
      simp only []
      have hEdgeSr := checkArm64Fallthrough_edge_saved_ret hFall0 hMem
      have hSlots' := slotPerm_of_edge hSlots (by simpa [hBh] using hEdgeSr.1) (by simpa [hBh] using hEdgeSr.2)
        hTermFs hTermD64 hMem hBh
      refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat hSlots')
      dsimp only [R, StackRem]; rw [hPerm, hPermD]; sep_perm)
  simp only [arm64L0MachineOpt_wpAtEff_eq] at hSim
  refine Entails.trans ?_ hSim
  refine Entails.trans
    (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (R ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
    (by dsimp only [R, StackRem]; sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx
      { tlsBase := tp } fs.ab (fun out _ => onExit out) remOps env _)) hFrameWp))

end -- public section

end ProofLib.Arm64.V4
