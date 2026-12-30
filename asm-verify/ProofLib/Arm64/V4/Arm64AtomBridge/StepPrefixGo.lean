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

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase

/-!
# `Arm64AtomBridge.StepPrefixGo`

Internal op-prefix monotonicity and Go prologue/epilogue soundness lemmas.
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

private theorem standaloneRelocOps?_head_symAddr {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {off : Nat} {r : RelocSite} {sym : SymId} {symAddend : Int}
    {st st1 : Arm64StepState} {expected : List Op}
    (h : standaloneRelocOps? atom cc off r sym symAddend st = some (expected, st1)) :
    ∃ es, expected = .pure (.symAddr sym symAddend) [] :: es := by
  unfold standaloneRelocOps? at h
  split at h
  · split at h
    · split at h
      · split at h
        · dsimp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
        · cases h
      · cases h
    · cases h
  · dsimp only at h
    cases hK : r.kind with
    | adrpHi21 =>
        rw [hK] at h; dsimp only at h
        split at h
        · split at h
          · cases h
          · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
        · cases h
    | addLo12 =>
        rw [hK] at h; dsimp only at h
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · try dsimp only at h
              split at h
              · cases h
              · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
        · cases h
    | ldst64Lo12 =>
        rw [hK] at h; dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · try dsimp only at h
              split at h
              · cases h
              · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
            · split at h
              · split at h
                · cases h
                · try dsimp only at h
                  injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
              · split at h
                · split at h
                  · cases h
                  · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
                · split at h
                  · split at h
                    · cases h
                    · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
                  · cases h
    | ldst128Lo12 =>
        rw [hK] at h; dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
            · split at h
              · split at h
                · cases h
                · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
              · cases h
    | ldst32Lo12 =>
        rw [hK] at h; dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · try dsimp only at h
              split at h
              · cases h
              · injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
            · split at h
              · split at h
                · cases h
                · try dsimp only at h
                  injection h with hEq; injection hEq with hOps _; exact ⟨_, hOps.symm⟩
              · cases h
    | _ => rw [hK] at h; cases h

public section

theorem checkArm64AtomStandaloneReloc_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {r : RelocSite} {st st' : Arm64StepState}
    {remOps opsRest : List Op}
    (h : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomStandaloneReloc atom cc hints off r st pfx = some (st', []) := by
  unfold checkArm64AtomStandaloneReloc at h
  split at h
  · rename_i sym symAddend opsTail
    cases hFind : hints.dataRefs.find? _ with
    | none => rw [hFind] at h; cases h
    | some d =>
        rw [hFind] at h; dsimp only at h
        cases hOps : standaloneRelocOps? atom cc off r sym symAddend st with
        | none => rw [hOps] at h; cases h
        | some p =>
            rcases p with ⟨expected, st1⟩
            rw [hOps] at h; dsimp only at h
            cases hStrip : stripArm64OpsPrefix expected (.pure (.symAddr sym symAddend) [] :: opsTail) with
            | none => rw [hStrip] at h; cases h
            | some r1 =>
                rw [hStrip] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hEq := stripArm64OpsPrefix_sound hStrip
                obtain ⟨es, hExp⟩ := standaloneRelocOps?_head_symAddr hOps
                subst hExp
                refine ⟨.pure (.symAddr sym symAddend) [] :: es, hEq, ?_⟩
                unfold checkArm64AtomStandaloneReloc
                simp only [hFind, hOps, stripArm64OpsPrefix_self]
  · cases h

theorem checkArm64AtomSingleAdrp_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSingleAdrp atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomSingleAdrp atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomSingleAdrp at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => rw [hRel] at h; cases h
  | some r =>
      rw [hRel] at h; dsimp only at h
      split at h
      · rename_i hHdr
        cases hM : matchSingleAdrpOps? remOps with
        | none => simp only [hM] at h; cases h
        | some res =>
          rcases res with ⟨sym, symAddend, opsRest'⟩
          simp only [hM] at h
          have hRemEq := matchSingleAdrpOps?_eq_some.mp hM
          subst hRemEq
          cases hMat : (if r.kind == .adrpHi21 then
                matchAtomDataOrSymRef hints sym symAddend r.target r.addend
              else if r.kind == .adrGotPage then
                hints.gotPairs.any fun g =>
                  (g.sym == sym) && (g.symAddend == symAddend) &&
                  (g.target == r.target) && (g.addend == r.addend)
              else false) with
          | false => simp only [hMat, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hMat, ↓reduceIte] at h
              cases hG : arm64GprLoc? _ with
              | none => rw [hG] at h; cases h
              | some loc =>
                  rw [hG] at h; dsimp only at h
                  split at h
                  · rename_i hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨[.pure (.symAddr sym symAddend) [],
                      .pure (.const .w64 0xfffffffffffff000#64) [],
                      .pure (.bin .and .w64) [1, 0]], rfl, ?_⟩
                    unfold checkArm64AtomSingleAdrp
                    simp only [hRel, hHdr, ↓reduceIte, matchSingleAdrpOps?_eq_some.mpr rfl, hMat, hG, hc]
                  · cases h
      · cases h

theorem checkArm64AtomSingleAddLo12_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSingleAddLo12 atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomSingleAddLo12 atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomSingleAddLo12 at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => rw [hRel] at h; cases h
  | some r =>
      rw [hRel] at h; dsimp only at h
      split at h
      · rename_i hHdr
        cases hRd : arm64GprLoc? (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)) with
        | none => rw [hRd] at h; cases h
        | some rdLoc =>
            rw [hRd] at h
            cases hRn : arm64GprLoc? (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)) with
            | none => rw [hRn] at h; cases h
            | some rnLoc =>
                rw [hRn] at h; dsimp only at h
                cases hLu : arm64Lookup st.locMap rnLoc with
                | none => rw [hLu] at h; cases h
                | some rnVar =>
                    rw [hLu] at h; dsimp only at h
                    cases hM : matchLo12AddOps? remOps with
                    | none => simp only [hM] at h; cases h
                    | some res =>
                      rcases res with ⟨sym, symAddend, lhsV, r4⟩
                      simp only [hM] at h
                      have hRemEq := matchLo12AddOps?_eq_some.mp hM
                      subst hRemEq
                      split at h
                      · rename_i hCond
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        refine ⟨[.pure (.symAddr sym symAddend) [], .pure (.const .w64 0xfff#64) [],
                          .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [lhsV, 0]], rfl, ?_⟩
                        unfold checkArm64AtomSingleAddLo12
                        simp only [hRel, hHdr, ↓reduceIte, hRd, hRn, hLu, matchLo12AddOps?_eq_some.mpr rfl, hCond]
                      · cases h
      · cases h

theorem checkArm64AtomLdstLo12_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomLdstLo12 atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomLdstLo12 atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomLdstLo12 at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => rw [hRel] at h; cases h
  | some r =>
      rw [hRel] at h; dsimp only at h
      cases hSc : lo12RelocScale? r.kind with
      | none => rw [hSc] at h; cases h
      | some scale =>
          rw [hSc] at h; dsimp only at h
          split at h
          · cases h
          · rename_i hGuard
            cases hDec : decodeLo12MemWord? scale (word32OfBytesLE atom.bytes off) 0#64 with
            | none => rw [hDec] at h; cases h
            | some inst0 =>
                rw [hDec] at h
                cases inst0 with
                | ldr rw sz signed rt addr0 =>
                    cases addr0 with
                    | Offset rn imm0 =>
                        dsimp only at h
                        cases hRn : arm64GprLoc? rn with
                        | none => rw [hRn] at h; cases h
                        | some rnLoc =>
                            rw [hRn] at h; dsimp only at h
                            cases hLu : arm64Lookup st.locMap rnLoc with
                            | none => rw [hLu] at h; cases h
                            | some rnVar =>
                                rw [hLu] at h; dsimp only at h
                                cases hM : matchLo12LoadOps? remOps with
                                | none => simp only [hM] at h; cases h
                                | some res =>
                                  rcases res with ⟨sym, symAddend, lhsV, mw, tailOps⟩
                                  simp only [hM] at h
                                  have hRemEq := matchLo12LoadOps?_eq_some.mp hM
                                  subst hRemEq
                                  split at h
                                  · rename_i hCond
                                    cases hPref : matchArm64OpPrefix (loadExtOps rw sz signed) tailOps with
                                    | none => rw [hPref] at h; cases h
                                    | some r5 =>
                                        rw [hPref] at h; dsimp only at h
                                        cases hUpd : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap (5 + (loadExtOps rw sz signed).length)) 0 with
                                        | none => rw [hUpd] at h; cases h
                                        | some lm' =>
                                            rw [hUpd] at h
                                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                                            rcases h with ⟨rfl, rfl⟩
                                            have hTailEq := matchArm64OpPrefix_sound hPref
                                            refine ⟨.pure (.symAddr sym symAddend) [] ::
                                              .pure (.const .w64 0xfff#64) [] ::
                                              .pure (.bin .and .w64) [1, 0] ::
                                              .pure (.bin .add .w64) [lhsV, 0] ::
                                              .load mw 0 :: loadExtOps rw sz signed,
                                              by simp [hTailEq], ?_⟩
                                            simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                              matchLo12LoadOps?_eq_some.mpr rfl, hCond, matchArm64OpPrefix_self, hUpd]
                                  · cases h
                    | _ => cases h
                | str sz rt addr0 =>
                    cases addr0 with
                    | Offset rn imm0 =>
                        dsimp only at h
                        cases hRn : arm64GprLoc? rn with
                        | none => rw [hRn] at h; cases h
                        | some rnLoc =>
                            rw [hRn] at h; dsimp only at h
                            cases hLu : arm64Lookup st.locMap rnLoc with
                            | none => rw [hLu] at h; cases h
                            | some rnVar =>
                                rw [hLu] at h; dsimp only at h
                                cases hM : matchLo12AddOps? remOps with
                                | none => simp only [hM] at h; cases h
                                | some res =>
                                  rcases res with ⟨sym, symAddend, lhsV, tailOps⟩
                                  simp only [hM] at h
                                  have hRemEq := matchLo12AddOps?_eq_some.mp hM
                                  subst hRemEq
                                  split at h
                                  · rename_i hCond
                                    cases rt with
                                    | xzr =>
                                        cases hPref : matchArm64OpPrefix [.pure (.const (arm64MemWidthToW sz) 0) [], .store (arm64MemWidthToMemW sz) 1 0] tailOps with
                                        | none => rw [hPref] at h; cases h
                                        | some r5 =>
                                            rw [hPref] at h
                                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                                            rcases h with ⟨rfl, rfl⟩
                                            have hTailEq := matchArm64OpPrefix_sound hPref
                                            refine ⟨.pure (.symAddr sym symAddend) [] ::
                                              .pure (.const .w64 0xfff#64) [] ::
                                              .pure (.bin .and .w64) [1, 0] ::
                                              .pure (.bin .add .w64) [lhsV, 0] ::
                                              [.pure (.const (arm64MemWidthToW sz) 0) [], .store (arm64MemWidthToMemW sz) 1 0],
                                              by simp [hTailEq], ?_⟩
                                            simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                              matchLo12AddOps?_eq_some.mpr rfl, hCond, matchArm64OpPrefix_self]
                                    | gpr idx =>
                                        cases hRt : arm64GprLoc? (.gpr idx) with
                                        | none => rw [hRt] at h; cases h
                                        | some rtLoc =>
                                            rw [hRt] at h; dsimp only at h
                                            cases hRtLu : arm64Lookup st.locMap rtLoc with
                                            | none => rw [hRtLu] at h; cases h
                                            | some rtVar =>
                                                rw [hRtLu] at h; dsimp only at h
                                                cases sz with
                                                | X64 =>
                                                    cases hPref : matchArm64OpPrefix [.store .w64 0 (rtVar + 4)] tailOps with
                                                    | none => rw [hPref] at h; cases h
                                                    | some r5 =>
                                                        rw [hPref] at h
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        have hTailEq := matchArm64OpPrefix_sound hPref
                                                        refine ⟨.pure (.symAddr sym symAddend) [] ::
                                                          .pure (.const .w64 0xfff#64) [] ::
                                                          .pure (.bin .and .w64) [1, 0] ::
                                                          .pure (.bin .add .w64) [lhsV, 0] ::
                                                          [.store .w64 0 (rtVar + 4)],
                                                          by simp [hTailEq], ?_⟩
                                                        simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                                          matchLo12AddOps?_eq_some.mpr rfl, hCond, hRt, hRtLu, matchArm64OpPrefix_self]
                                                | B8 =>
                                                    cases hPref : matchArm64OpPrefix [.pure (.trunc .w64 (arm64MemWidthToW .B8)) [rtVar + 4], .store (arm64MemWidthToMemW .B8) 1 0] tailOps with
                                                    | none => rw [hPref] at h; cases h
                                                    | some r5 =>
                                                        rw [hPref] at h
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        have hTailEq := matchArm64OpPrefix_sound hPref
                                                        refine ⟨.pure (.symAddr sym symAddend) [] ::
                                                          .pure (.const .w64 0xfff#64) [] ::
                                                          .pure (.bin .and .w64) [1, 0] ::
                                                          .pure (.bin .add .w64) [lhsV, 0] ::
                                                          [.pure (.trunc .w64 (arm64MemWidthToW .B8)) [rtVar + 4], .store (arm64MemWidthToMemW .B8) 1 0],
                                                          by simp [hTailEq], ?_⟩
                                                        simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                                          matchLo12AddOps?_eq_some.mpr rfl, hCond, hRt, hRtLu, matchArm64OpPrefix_self]
                                                | H16 =>
                                                    cases hPref : matchArm64OpPrefix [.pure (.trunc .w64 (arm64MemWidthToW .H16)) [rtVar + 4], .store (arm64MemWidthToMemW .H16) 1 0] tailOps with
                                                    | none => rw [hPref] at h; cases h
                                                    | some r5 =>
                                                        rw [hPref] at h
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        have hTailEq := matchArm64OpPrefix_sound hPref
                                                        refine ⟨.pure (.symAddr sym symAddend) [] ::
                                                          .pure (.const .w64 0xfff#64) [] ::
                                                          .pure (.bin .and .w64) [1, 0] ::
                                                          .pure (.bin .add .w64) [lhsV, 0] ::
                                                          [.pure (.trunc .w64 (arm64MemWidthToW .H16)) [rtVar + 4], .store (arm64MemWidthToMemW .H16) 1 0],
                                                          by simp [hTailEq], ?_⟩
                                                        simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                                          matchLo12AddOps?_eq_some.mpr rfl, hCond, hRt, hRtLu, matchArm64OpPrefix_self]
                                                | W32 =>
                                                    cases hPref : matchArm64OpPrefix [.pure (.trunc .w64 (arm64MemWidthToW .W32)) [rtVar + 4], .store (arm64MemWidthToMemW .W32) 1 0] tailOps with
                                                    | none => rw [hPref] at h; cases h
                                                    | some r5 =>
                                                        rw [hPref] at h
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                        rcases h with ⟨rfl, rfl⟩
                                                        have hTailEq := matchArm64OpPrefix_sound hPref
                                                        refine ⟨.pure (.symAddr sym symAddend) [] ::
                                                          .pure (.const .w64 0xfff#64) [] ::
                                                          .pure (.bin .and .w64) [1, 0] ::
                                                          .pure (.bin .add .w64) [lhsV, 0] ::
                                                          [.pure (.trunc .w64 (arm64MemWidthToW .W32)) [rtVar + 4], .store (arm64MemWidthToMemW .W32) 1 0],
                                                          by simp [hTailEq], ?_⟩
                                                        simp [checkArm64AtomLdstLo12, hRel, hSc, hGuard, hDec, hRn, hLu,
                                                          matchLo12AddOps?_eq_some.mpr rfl, hCond, hRt, hRtLu, matchArm64OpPrefix_self]
                                    | sp => cases h
                                  · cases h
                    | _ => cases h
                | _ => cases h

theorem checkArm64AtomLdstLo12Ext_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomLdstLo12Ext atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomLdstLo12Ext atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomLdstLo12Ext at h
  split at h
  · rename_i sym symAddend rest
    cases hRel : relocSiteAt atom.relocs off with
    | none => rw [hRel] at h; cases h
    | some r =>
        rw [hRel] at h; dsimp only at h
        split at h
        · rename_i hHdr
          cases hMat : (if r.kind == .ld64GotLo12Nc then
                hints.gotPairs.any fun g =>
                  (g.sym == sym) && (g.symAddend == symAddend) &&
                  (g.target == r.target) && (g.addend == r.addend)
              else
                matchAtomDataOrSymRef hints sym symAddend r.target r.addend) with
          | false => simp only [hMat, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
              simp only [hMat, ↓reduceIte] at h
              cases hTmpl : ldstLo12DecodeTemplate r.kind (word32OfBytesLE atom.bytes off) 0#64 with
              | none => rw [hTmpl] at h; cases h
              | some tmpl =>
                  rw [hTmpl] at h; dsimp only at h
                  cases hRn : arm64GprLoc? _ with
                  | none => rw [hRn] at h; cases h
                  | some rnLoc =>
                      rw [hRn] at h; dsimp only at h
                      cases hLu : arm64Lookup st.locMap rnLoc with
                      | none => rw [hLu] at h; cases h
                      | some rnVar =>
                          rw [hLu] at h; dsimp only at h
                          cases hTail : ldstLo12TailCheck cc st tmpl with
                          | none => rw [hTail] at h; cases h
                          | some p =>
                              rcases p with ⟨tailOps, st1⟩
                              rw [hTail] at h; dsimp only at h
                              cases hPref : atomMatchOpsPrefix ([.pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [rnVar + 3, 0]] ++ tailOps) rest with
                              | none => rw [hPref] at h; cases h
                              | some r1 =>
                                  rw [hPref] at h
                                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  have hRestEq := atomMatchOpsPrefix_sound hPref
                                  refine ⟨.pure (.symAddr sym symAddend) [] ::
                                    ([.pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0],
                                      .pure (.bin .add .w64) [rnVar + 3, 0]] ++ tailOps),
                                    by simp [hRestEq], ?_⟩
                                  unfold checkArm64AtomLdstLo12Ext
                                  simp only [hRel, hHdr, ↓reduceIte, hMat, hTmpl, hRn, hLu, hTail,
                                    atomMatchOpsPrefix_self, Option.map_some]
        · cases h
  · cases h

theorem checkArm64AtomAdrpGot_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomAdrpGot atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomAdrpGot atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomAdrpGot at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => rw [hRel] at h; cases h
  | some r =>
      rw [hRel] at h; dsimp only at h
      split at h
      · rename_i hHdr
        split at h
        · rename_i pageSym r1
          cases hFind : hints.gotRefs.find? _ with
          | none => rw [hFind] at h; cases h
          | some d =>
              rw [hFind] at h; dsimp only at h
              cases hRd : arm64GprLoc? _ with
              | none => rw [hRd] at h; cases h
              | some loc =>
                  rw [hRd] at h; dsimp only at h
                  split at h
                  · rename_i hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨[.pure (.symAddr pageSym 0) []], rfl, ?_⟩
                    unfold checkArm64AtomAdrpGot
                    simp only [hRel, hHdr, ↓reduceIte, hFind, hRd, hc]
                  · cases h
        · cases h
      · cases h

theorem checkArm64AtomGotPair_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomGotPair atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomGotPair atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomGotPair at h
  split at h
  · rename_i sym symAddend r1
    cases hPair : relaxableGotPairAt atom off with
    | none => rw [hPair] at h; cases h
    | some p =>
        rcases p with ⟨rdBits, r0⟩
        rw [hPair] at h; dsimp only at h
        cases hFind : hints.gotPairs.find? _ with
        | none => rw [hFind] at h; cases h
        | some d =>
            rw [hFind] at h; dsimp only at h
            cases hRd : arm64GprLoc? _ with
            | none => rw [hRd] at h; cases h
            | some loc =>
                rw [hRd] at h; dsimp only at h
                split at h
                · rename_i hc
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  refine ⟨[.pure (.symAddr sym symAddend) [], .load .w64 0], rfl, ?_⟩
                  unfold checkArm64AtomGotPair
                  simp only [hPair, hFind, hRd, hc, ↓reduceIte]
                · cases h
  · cases h

theorem checkArm64AtomGotLdr_prefix {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomGotLdr atom cc hints off st remOps = some (st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomGotLdr atom cc hints off st pfx = some (st', []) := by
  unfold checkArm64AtomGotLdr at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => rw [hRel] at h; cases h
  | some r =>
      rw [hRel] at h; dsimp only at h
      split at h
      · rename_i hHdr
        cases hRn : arm64GprLoc? _ with
        | none => rw [hRn] at h; cases h
        | some rnLoc =>
            rw [hRn] at h
            cases hRt : arm64GprLoc? _ with
            | none => rw [hRt] at h; cases h
            | some rtLoc =>
                rw [hRt] at h; dsimp only at h
                cases hLu : arm64Lookup st.locMap rnLoc with
                | none => rw [hLu] at h; cases h
                | some rnVar =>
                    rw [hLu] at h; dsimp only at h
                    cases hM : matchGotLdrOps? remOps with
                    | none => simp only [hM] at h; cases h
                    | some res =>
                      rcases res with ⟨pageSym, lhsV, targetSym, r4⟩
                      simp only [hM] at h
                      have hRemEq := matchGotLdrOps?_eq_some.mp hM
                      subst hRemEq
                      split at h
                      · rename_i hCond
                        cases hFind : hints.gotRefs.find? _ with
                        | none => rw [hFind] at h; cases h
                        | some d =>
                            rw [hFind] at h
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            refine ⟨[.pure (.symAddr pageSym 0) [], .pure (.cmp .eq .w64) [lhsV, 0],
                              .assert 0, .pure (.symAddr targetSym 0) []], rfl, ?_⟩
                            unfold checkArm64AtomGotLdr
                            simp only [hRel, hHdr, ↓reduceIte, hRn, hRt, hLu, matchGotLdrOps?_eq_some.mpr rfl, hCond, hFind]
                      · cases h
      · cases h

end -- public section

private theorem checkArm64MixedStpHalf_prefix {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPre : Bool}
    {st st' : Arm64StepState} {eaOut : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st remOps =
      some (eaOut, st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st pfx =
        some (eaOut, st', []) := by
  unfold checkArm64MixedStpHalf at h
  cases hSp : spillSingleReg cc rtSaved savedEaOff st with
  | none => rw [hSp] at h; cases h
  | some st1 =>
      rw [hSp] at h; dsimp only at h
      cases hLu : lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => rw [hLu] at h; cases h
      | some q =>
          rcases q with ⟨vOps, kv, vVar⟩
          rw [hLu] at h; dsimp only at h
          cases hPref : matchArm64OpsPrefix ([.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar]) remOps with
          | none => rw [hPref] at h; cases h
          | some r1 =>
              rw [hPref] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨[.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar],
                matchArm64OpsPrefix_sound_local hPref, ?_⟩
              unfold checkArm64MixedStpHalf
              simp only [hSp, hLu, matchArm64OpsPrefix_self]

private theorem checkArm64MixedStpHalf_append_none {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPre : Bool}
    {st : Arm64StepState} {xs ys : List Op}
    (h : checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st (xs ++ ys) = none) :
    checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st xs = none := by
  unfold checkArm64MixedStpHalf at h ⊢
  cases hSp : spillSingleReg cc rtSaved savedEaOff st with
  | none => rfl
  | some st1 =>
      rw [hSp] at h; dsimp only at h ⊢
      cases hLu : lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => rfl
      | some q =>
          rcases q with ⟨vOps, kv, vVar⟩
          rw [hLu] at h; dsimp only at h ⊢
          have hNone : matchArm64OpsPrefix ([.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar]) (xs ++ ys) = none := by
            cases hP : matchArm64OpsPrefix _ (xs ++ ys) with
            | none => rfl
            | some _ => rw [hP] at h; cases h
          rw [matchArm64OpsPrefix_append_none hNone]

private theorem checkArm64MixedLdpHalf_prefix {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPost : Bool}
    {st st' : Arm64StepState} {eaOut : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st remOps =
      some (eaOut, st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st pfx =
        some (eaOut, st', []) := by
  unfold checkArm64MixedLdpHalf at h
  cases hG : arm64GprLoc? rtSaved with
  | none => rw [hG] at h; cases h
  | some lSaved =>
      rw [hG] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hDisj
        cases hRel : reloadSingleReg cc rtSaved savedEaOff st with
        | none => rw [hRel] at h; cases h
        | some st1 =>
            rw [hRel] at h; dsimp only at h
            cases hPref : matchArm64OpsPrefix [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0] remOps with
            | none => rw [hPref] at h; cases h
            | some r1 =>
                rw [hPref] at h; dsimp only at h
                let lm0 := LocMap.shift st1.locMap 2
                let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq lm0 lSaved
                let lm2 := if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                cases hUpd : checkGprWriteUpdate cc st rtLocal lm2 0 with
                | none => rw [hUpd] at h; cases h
                | some lm' =>
                    rw [hUpd] at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    refine ⟨[.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0],
                      matchArm64OpsPrefix_sound_local hPref, ?_⟩
                    simp [checkArm64MixedLdpHalf, hG, hDisj, hRel, matchArm64OpsPrefix_self, lm0, lm1, lm2, hUpd]

private theorem checkArm64MixedLdpHalf_append_none {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPost : Bool}
    {st : Arm64StepState} {xs ys : List Op}
    (h : checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st (xs ++ ys) = none) :
    checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st xs = none := by
  unfold checkArm64MixedLdpHalf at h ⊢
  cases hG : arm64GprLoc? rtSaved with
  | none => rfl
  | some lSaved =>
      rw [hG] at h; dsimp only at h ⊢
      split at h
      · rename_i hc; simp only [hc, ↓reduceIte]
      · rename_i hc; simp only [hc]
        cases hRel : reloadSingleReg cc rtSaved savedEaOff st with
        | none => rfl
        | some st1 =>
            rw [hRel] at h; dsimp only at h ⊢
            cases hP : matchArm64OpsPrefix [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0] xs with
            | none => rfl
            | some r1 =>
                have h2 := matchArm64OpsPrefix_append_some (ys := ys) hP
                rw [h2] at h; dsimp only at h ⊢
                let lm0 := LocMap.shift st1.locMap 2
                let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq lm0 lSaved
                let lm2 := if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                cases hU : checkGprWriteUpdate cc st rtLocal lm2 0 with
                | none => rfl
                | some _ => rw [hU] at h; cases h

private theorem checkArm64MixedStpSpill_prefix {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {eaOut : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedStpSpill cc localBaseOff insn st remOps = some (eaOut, st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64MixedStpSpill cc localBaseOff insn st pfx = some (eaOut, st', []) := by
  unfold checkArm64MixedStpSpill at h
  split at h
  · cases h
  · rename_i hMod
    cases insn with
    | stp w rt1 rt2 addr =>
        cases w with
        | W32 => cases h
        | W64 =>
            dsimp only at h
            split at h
            · cases h
            · rename_i eaOff newSpOff isPre hAddr
              split at h
              · cases h
              · rename_i hSp
                cases h1 : checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st remOps with
                | some res =>
                    rw [h1] at h; injection h with hEq; subst hEq
                    rcases checkArm64MixedStpHalf_prefix h1 with ⟨pfx, hApp, hPfx⟩
                    refine ⟨pfx, hApp, ?_⟩
                    simp [checkArm64MixedStpSpill, hMod, hAddr, hSp, hPfx]
                | none =>
                    rw [h1] at h
                    rcases checkArm64MixedStpHalf_prefix h with ⟨pfx, hApp, hPfx⟩
                    have h1' : checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st pfx = none :=
                      checkArm64MixedStpHalf_append_none (hApp ▸ h1)
                    refine ⟨pfx, hApp, ?_⟩
                    simp [checkArm64MixedStpSpill, hMod, hAddr, hSp, h1', hPfx]
    | _ => cases h

private theorem checkArm64MixedLdpReload_prefix {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {eaOut : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedLdpReload cc localBaseOff insn st remOps = some (eaOut, st', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64MixedLdpReload cc localBaseOff insn st pfx = some (eaOut, st', []) := by
  unfold checkArm64MixedLdpReload at h
  split at h
  · cases h
  · rename_i hMod
    cases insn with
    | ldp w isSigned rt1 rt2 addr =>
        cases w with
        | W32 => cases h
        | W64 =>
            cases isSigned with
            | true => cases h
            | false =>
                dsimp only at h
                split at h
                · cases h
                · rename_i hNe
                  split at h
                  · cases h
                  · rename_i eaOff newSpOff isPost hAddr
                    split at h
                    · cases h
                    · rename_i hSp
                      cases h1 : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st remOps with
                      | some res =>
                          rw [h1] at h; injection h with hEq; subst hEq
                          rcases checkArm64MixedLdpHalf_prefix h1 with ⟨pfx, hApp, hPfx⟩
                          refine ⟨pfx, hApp, ?_⟩
                          simp [checkArm64MixedLdpReload, hMod, hNe, hAddr, hSp, hPfx]
                      | none =>
                          rw [h1] at h
                          rcases checkArm64MixedLdpHalf_prefix h with ⟨pfx, hApp, hPfx⟩
                          have h1' : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st pfx = none :=
                            checkArm64MixedLdpHalf_append_none (hApp ▸ h1)
                          refine ⟨pfx, hApp, ?_⟩
                          simp [checkArm64MixedLdpReload, hMod, hNe, hAddr, hSp, h1', hPfx]
    | _ => cases h

public section

theorem checkArm64AtomMixedStep_prefix {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {freeSlots fs' : List Int} {remOps opsRest : List Op}
    (h : checkArm64AtomMixedStep cc (some localBaseOff) insn st freeSlots remOps = some (st', fs', opsRest)) :
    ∃ pfx : List Op, remOps = pfx ++ opsRest ∧
      checkArm64AtomMixedStep cc (some localBaseOff) insn st freeSlots pfx = some (st', fs', []) := by
  unfold checkArm64AtomMixedStep at h
  simp only [Option.bind_some] at h
  cases hStp : checkArm64MixedStpSpill cc localBaseOff insn st remOps with
  | some p =>
      rcases p with ⟨ea, st1, r1⟩
      rw [hStp] at h; dsimp only at h
      cases hRem : removeSlot? ea freeSlots with
      | none => rw [hRem] at h; cases h
      | some fs1 =>
          rw [hRem] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rcases checkArm64MixedStpSpill_prefix hStp with ⟨pfx, hApp, hPfx⟩
          refine ⟨pfx, hApp, ?_⟩
          unfold checkArm64AtomMixedStep
          simp only [Option.bind_some, hPfx, hRem]
  | none =>
      rw [hStp] at h; dsimp only at h
      cases hLdp : checkArm64MixedLdpReload cc localBaseOff insn st remOps with
      | none => rw [hLdp] at h; cases h
      | some p =>
          rcases p with ⟨ea, st1, r1⟩
          rw [hLdp] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rcases checkArm64MixedLdpReload_prefix hLdp with ⟨pfx, hApp, hPfx⟩
          have hStpNone : checkArm64MixedStpSpill cc localBaseOff insn st pfx = none := by
            cases hS : checkArm64MixedStpSpill cc localBaseOff insn st pfx with
            | none => rfl
            | some q =>
                rcases q with ⟨ea', st', r'⟩
                unfold checkArm64MixedStpSpill at hS
                unfold checkArm64MixedLdpReload at hLdp
                cases insn <;> simp at hS hLdp
          refine ⟨pfx, hApp, ?_⟩
          unfold checkArm64AtomMixedStep
          simp only [Option.bind_some, hStpNone, hPfx]

end -- public section

private theorem findArm64FlagsSplitAux_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (revPref ops ops1 ops2 : List Op)
    (h : findArm64FlagsSplitAux lm cc insn st revPref ops = some (st', ops1, ops2)) :
    checkArm64FlagsInsn lm cc insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ ops := by
  induction ops generalizing revPref with
  | nil =>
      simp only [findArm64FlagsSplitAux] at h
      cases hChk : checkArm64FlagsInsn lm cc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, by simp⟩
  | cons op more ih =>
      simp only [findArm64FlagsSplitAux] at h
      cases hChk : checkArm64FlagsInsn lm cc insn st revPref.reverse with
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          rcases ih (op :: revPref) h with ⟨hc, happ⟩
          exact ⟨hc, by simpa [List.reverse_cons, List.append_assoc] using happ⟩

private theorem findArm64FlagsSplit_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64FlagsSplit lm cc insn st ops = some (st', ops1, ops2)) :
    checkArm64FlagsInsn lm cc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops :=
  findArm64FlagsSplitAux_sound lm cc insn st st' [] ops ops1 ops2 h

private theorem checkArm64AtomSpFlagsStep_elim {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps = some (st', opsRest)) :
    ∃ (rest : List Op) (st1 : Arm64StepState) (ops1 : List Op),
      remOps = .pure (.allocaAddr 0 (st.spOffset - localBaseOff)) [] :: rest ∧
      findArm64FlagsSplit .erased cc insn
        { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0 } rest =
        some (st1, ops1, opsRest) ∧
      st' = { st1 with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp } := by
  unfold checkArm64AtomSpFlagsStep at h
  dsimp only at h
  cases remOps with
  | nil =>
      dsimp only at h; simp only [ite_self] at h; cases h
  | cons op0 rest =>
      dsimp only at h
      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) with
      | false =>
          rw [hOp0] at h; simp only [Bool.false_eq_true, ↓reduceIte, ite_self] at h; cases h
      | true =>
          rw [hOp0] at h; simp only [↓reduceIte] at h
          cases hSp : findArm64FlagsSplit .erased cc insn
              { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0 } rest with
          | none =>
              rw [hSp] at h; dsimp only at h; simp only [ite_self] at h; cases h
          | some r =>
              rcases r with ⟨st1, ops1, ops2⟩
              rw [hSp] at h; dsimp only at h
              have hEq : ({ st1 with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp }, ops2) =
                  (st', opsRest) :=
                (by intro P _ a b hIte; by_cases hP : P <;> simp [hP] at hIte; exact hIte :
                  ∀ {P : Prop} [Decidable P] {a b : Arm64StepState × List Op},
                    (if P then none else some a) = some b → a = b) h
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              rw [arm64OpEq_iff] at hOp0; subst hOp0
              exact ⟨rest, st1, ops1, rfl, hSp, rfl⟩

public section

theorem checkArm64AtomSpFlagsStep_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps = some (st', opsRest)) :
    ∀ o ∈ opsRest, o ∈ remOps := by
  rcases checkArm64AtomSpFlagsStep_elim h with ⟨rest, st1, ops1, rfl, hSp, rfl⟩
  have hApp := (findArm64FlagsSplit_sound .erased cc insn _ st1 rest ops1 opsRest hSp).2
  intro o ho
  exact List.mem_cons_of_mem _ (by rw [← hApp]; exact List.mem_append_right _ ho)

theorem checkArm64AtomSpFlagsStep_step
    {svcNoTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {pc : BitVec 64} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAb0 : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        F ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  rcases checkArm64AtomSpFlagsStep_elim hChk with ⟨rest, st1, ops1, rfl, hSplit, rfl⟩
  let stWithSp : Arm64StepState :=
    { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0 }
  have ⟨hFlg, hApp⟩ := findArm64FlagsSplit_sound .erased cc insn stWithSp st1 rest ops1 opsRest hSplit
  rw [← hApp]
  have hSim := checkArm64FlagsInsn_soundOpt false .erased (effErased ∗ ctx) cc pc insn
    stWithSp st1 ops1 hFlg envCtx cfg fs (fun out _ => onExit out)
    (.int .w64 s.sp :: env) tr s
    (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
      (fun out _ => onExit out) opsRest env' k)
  have hPeekSp :
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ⊢
      ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s := by
    simp only [L1StepRel, l0_readSp]
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left h.2.1 (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPeekSp)) ?_
  refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
  have hAddrEq : fs.ab 0 + intToBv64 (st.spOffset - localBaseOff) = s.sp := by
    rw [hAb0, BitVec.add_assoc, ← intToBv64_add, hSpEq]
    have hSubAdd : localBaseOff + (st.spOffset - localBaseOff) = st.spOffset := by omega
    rw [hSubAdd]
  have hStepOp0 :
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab (fun out _ => onExit out)
        (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) [] :: (ops1 ++ opsRest)) env k ⊢
      wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
        ops1 (.int .w64 s.sp :: env) (fun env' =>
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
            (fun out _ => onExit out) opsRest env' k) := by
    simp only [wpOps]
    refine Entails.trans (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx
      cfg fs.ab (fun out _ => onExit out)
      (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) env _) ?_
    simp only [wpOp, evalCorePureOp]
    rw [show fs.ab 0 + BitVec.ofInt 64 (st.spOffset - localBaseOff) = s.sp from hAddrEq]
    rw [wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
      (fun out _ => onExit out) ops1 opsRest (.int .w64 s.sp :: env) k]
    exact wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx cfg fs.ab
      (fun out _ => onExit out) ops1 (.int .w64 s.sp :: env) _
  have hL1Shift :
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ⊢
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset stWithSp.spOffset)
        stWithSp.locMap stWithSp.savedMap stWithSp.retState (.int .w64 s.sp :: env) tr s := by
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, stWithSp]
    refine pure_sepConj_elim_left fun ⟨hMatch, hSpM, hTlsM⟩ => ?_
    have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0)
        (.int .w64 s.sp :: env) s := by
      intro l v hLu
      by_cases hEq : l = .sp
      · subst hEq
        rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLu
        injection hLu with hV; subst hV
        rfl
      · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq] at hLu
        have hSh := @LocMap.lookup_shift Arm64Loc arm64LocDecEq st.locMap 1 l
        rw [hSh] at hLu
        cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
        | none => rw [hOrig] at hLu; cases hLu
        | some v0 =>
            rw [hOrig] at hLu
            simp only [Option.map_some, Option.some.injEq] at hLu
            subst hLu
            simpa using hMatch l v0 hOrig
    exact pure_sepConj_intro_left ⟨hMatch', hSpM, hTlsM⟩ Entails.rfl
  let FrameStep := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ F
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
    (pc1 := pc + 4#64)
    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
      ∃ₛ tr' : List (AsmCore.Effect RegWidth),
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc
        (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap
        st1.retState env' tr' s' ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
        (fun out _ => onExit out) opsRest env' k) ∗ FrameStep) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
    refine Entails.trans
      (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
          (fun out _ => onExit out)
          (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) [] :: (ops1 ++ opsRest)) env k) ∗
        FrameStep)
      (by dsimp only [FrameStep]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left FrameStep
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono hL1Shift hStepOp0))))) ?_
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSim
  · simp only [sepExists_sepConj_left]
    apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
    have hKillSp :
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env' tr' s' ⊢
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          (fs.withSpOffset st1.spOffset)
          (@LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp)
          st1.savedMap st1.retState env' tr' s' := by
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine pure_sepConj_elim_left fun ⟨hMatch, hSpM, hTlsM⟩ => ?_
      have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (@LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp) env' s' := by
        intro l v hLu
        by_cases hEq : l = .sp
        · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
          exact hMatch l v hLu
      exact pure_sepConj_intro_left ⟨hMatch', hSpM, hTlsM⟩ Entails.rfl
    refine Entails.trans ?_
      (by rw [arm64L0MachineOpt_wpAtEff_eq]
          exact hCont s' env' tr')
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env' tr' s' ∗
        F ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab
          (fun out _ => onExit out) opsRest env' k)
      (by dsimp only [FrameStep]; sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ hKillSp)

end -- public section

private theorem go_preservedMap_interp_ext_state {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s s' : _root_.Arm64.State}
    (h : ∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
      Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      cases st with
      | inReg =>
          have hSelf : Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
            apply h l; simp [PreservedMap.hasInReg]
          have hRest : ∀ l', @PreservedMap.hasInReg Arm64Loc arm64LocDecEq rest l' = true →
              Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l' := by
            intro l' hl'; apply h l'
            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]; exact Or.inr hl'
          simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, hSelf, ih hRest]
      | spilled off w =>
          have hRest : ∀ l', @PreservedMap.hasInReg Arm64Loc arm64LocDecEq rest l' = true →
              Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l' := by
            intro l' hl'; apply h l'
            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]; exact Or.inr hl'
          simp only [PreservedMap.interp, PreservedMap.entryRes, ih hRest]

private theorem go_retAddrRes_ext_state {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {rs : SavedLocState} {s s' : _root_.Arm64.State}
    (h : cc.callerReturnSlot = false → rs = .inReg →
      Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s := by
  unfold retAddrRes
  cases hC : cc.callerReturnSlot with
  | true => rfl
  | false =>
      cases rs with
      | inReg => have hEq := h hC rfl; simp only [arm64L0MachineOpt, hEq]
      | spilled off w => rfl

private theorem go_preservedMap_interp_withSpOffset {useTpidr : Bool} {fs : FrameState Arm64Loc}
    {off : Int} {pm : PreservedMap Arm64Loc} {s : _root_.Arm64.State} :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      cases st with
      | inReg =>
          change (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) l .inReg s ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) rest s) = _
          rw [ih]; rfl
      | spilled soff w =>
          change (PreservedMap.entryRes (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) l (.spilled soff w) s ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset off) rest s) = _
          rw [ih]; rfl

private theorem go_retAddrRes_withSpOffset {useTpidr : Bool} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {off : Int} {rs : SavedLocState} {s : _root_.Arm64.State} :
    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset off) rs s =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s := by
  unfold retAddrRes
  cases cc.callerReturnSlot <;> cases rs <;> rfl

private theorem go_readLoc_writeReg64_gpr (s : _root_.Arm64.State)
    (r : BitVec 5) (hr : r.toNat < 31) (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((MachineRegs.ofState s).writeReg .W64 (.gpr r) v) s) l =
      if l = .x ⟨r.toNat, hr⟩ then .int .w64 v else Arm64Loc.readLoc s l := by
  have hW : (MachineRegs.ofState s).writeReg .W64 (.gpr r) v =
      (MachineRegs.ofState s).writeReg64 (.gpr r) v := rfl
  rw [hW, arm64ApplyRegs_readLoc, ← AtomSep.MachineRegs.ofState_writeReg64,
      Arm64Loc.readMachineRegs_ofState]
  have hne31 : (r == 31#5) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have : r.toNat = 31 := by rw [heq]; rfl
    omega
  cases l with
  | x n =>
      simp only [Arm64Loc.readLoc, CpuState.writeReg64, RegFile.read, RegFile.write, hne31,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : BitVec.ofNat 5 n.val = r
      · have hfin : (⟨r.toNat, hr⟩ : Fin 31) = n := by
          ext
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n.val < 32)] at this
          exact this.symm
        subst hfin; simp [hEq]
      · have hneLoc : Arm64Loc.x n ≠ Arm64Loc.x ⟨r.toNat, hr⟩ := by
          intro h; cases h; apply hEq; simp [BitVec.ofNat_toNat]
        simp [hEq, hneLoc]
  | v _ | sp | flagN | flagZ | flagC | flagV =>
      simp [Arm64Loc.readLoc, CpuState.writeReg64]

private theorem go_readLoc_writeReg64_sp (s : _root_.Arm64.State) (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((MachineRegs.ofState s).writeReg .W64 .sp v) s) l =
      if l = .sp then .int .w64 v else Arm64Loc.readLoc s l := by
  have hW : (MachineRegs.ofState s).writeReg .W64 .sp v =
      (MachineRegs.ofState s).writeReg64 .sp v := rfl
  rw [hW, arm64ApplyRegs_readLoc, ← AtomSep.MachineRegs.ofState_writeReg64,
      Arm64Loc.readMachineRegs_ofState]
  cases l <;> simp [Arm64Loc.readLoc, CpuState.writeReg64]

private theorem go_hasInReg_setState_ne {l1 l2 : Arm64Loc} (hne : l1 ≠ l2)
    (pm : PreservedMap Arm64Loc) (newSt : SavedLocState) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq
      (@PreservedMap.setState Arm64Loc arm64LocDecEq pm l1 newSt) l2 =
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l2 := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', st'⟩
      simp only [PreservedMap.setState]
      split
      · rename_i hEq; subst l'
        have hDec : @decide (l1 = l2) (arm64LocDecEq l1 l2) = false :=
          @decide_eq_false (l1 = l2) (arm64LocDecEq l1 l2) hne
        simp only [PreservedMap.hasInReg, List.any_cons]
        cases newSt <;> cases st'
        · rfl
        · simp [hDec]
        · simp [hDec]
        · rfl
      · simp only [PreservedMap.hasInReg, List.any_cons] at ih ⊢
        rw [ih]

private theorem spillSingleReg_go_sound
    (useTpidr : Bool) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (r : Reg) (off : Int)
    (st st' : Arm64StepState) (s : _root_.Arm64.State)
    (hSpill : spillSingleReg cc r off st = some st') :
    st'.locMap = st.locMap ∧ st'.spOffset = st.spOffset ∧
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
      ptsTo (fs.entrySp + intToBv64 off) .full
        (AsmCore.leBytes64 ((MachineRegs.ofState s).readReg64 r))) ⊢
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st'.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st'.retState s) := by
  dsimp only [spillSingleReg] at hSpill
  rcases hLoc : arm64GprLoc? r with _ | loc
  · rw [hLoc] at hSpill; cases hSpill
  · rw [hLoc] at hSpill
    dsimp only at hSpill
    have hEnc : Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc) =
        AsmCore.leBytes64 ((MachineRegs.ofState s).readReg64 r) := by
      have hRead : Arm64Loc.readLoc s loc = .int .w64 ((MachineRegs.ofState s).readReg64 r) := by
        cases r with
        | sp | xzr => simp [arm64GprLoc?] at hLoc
        | gpr idx =>
            have hLt : idx.toNat < 31 := by
              by_cases h : idx.toNat < 31
              · exact h
              · simp [arm64GprLoc?, h] at hLoc
            have hLoc' : Arm64Loc.x ⟨idx.toNat, hLt⟩ = loc := by
              simp only [arm64GprLoc?, hLt, ↓reduceDIte, Option.some.injEq] at hLoc
              exact hLoc
            subst hLoc'
            generalize hk : idx.toNat = k at hLt ⊢
            have hIdxEq : idx = BitVec.ofNat 5 k := by
              apply BitVec.eq_of_toNat_eq; simp [hk, Nat.mod_eq_of_lt (by omega : k < 32)]
            subst hIdxEq
            match k, hLt with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
            | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
            | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
            | 30, _ => rfl
            | _ + 31, h => omega
      change Val.encodeLE .w64 (Arm64Loc.readLoc s loc) = _
      rw [hRead]; rfl
    split at hSpill
    · rename_i hCond
      simp only [Option.some.injEq] at hSpill; subst hSpill
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨hNoSlot, hX30⟩, hInReg⟩
      have hRetEq : st.retState = .inReg := by
        cases hR : st.retState with
        | inReg => rfl
        | spilled _ _ => rw [hR] at hInReg; cases hInReg
      subst hX30; rw [hRetEq]
      refine ⟨rfl, rfl, ?_⟩
      rw [← hEnc]
      exact sepConj_mono (Entails.refl _)
        (retAddrRes_spill (arm64L0MachineOpt useTpidr) cc fs Arm64Loc.x30 off .w64 s hNoSlot rfl)
    · split at hSpill
      · rename_i hLk
        simp only [Option.some.injEq] at hSpill; subst hSpill
        have hLkEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc = some .inReg := by
          rcases h : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc with _ | v
          · rw [h] at hLk; cases hLk
          · rw [h] at hLk
            cases v with
            | inReg => rfl
            | spilled _ _ => cases hLk
        refine ⟨rfl, rfl, ?_⟩
        rw [← hEnc]
        have hPerm :
            (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s ∗
              ptsTo (fs.entrySp + intToBv64 off) .full
                (Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc))) =
            ((PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∗
              ptsTo (fs.entrySp + intToBv64 off) .full
                (Val.encodeLE .w64 ((arm64L0MachineOpt useTpidr).readLoc s loc))) ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s) := by sep_perm
        rw [hPerm]
        exact sepConj_mono
          (PreservedMap.spill (arm64L0MachineOpt useTpidr) fs st.savedMap loc off .w64 s hLkEq)
          (Entails.refl _)
      · cases hSpill

public section

theorem checkArm64AtomGoFramePtrSetup_soundOpt
    (ctx : SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState)
    (hChk : checkArm64AtomGoFramePtrSetup cc insn st = some st') :
    Arm64InsnSimOkOpt false .erased ctx cc pc (pc + 4#64) insn st st' [] := by
  have hForm : ∃ (imm12 : BitVec 12) (shift12 : Bool),
      insn = .addSubImm .W64 .SUB (.gpr 29#5) .sp imm12 shift12 ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x29 = false ∧
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x29] = true ∧
      st' = { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29 } := by
    cases insn with
    | addSubImm w op rd rn imm12 shift12 =>
        cases w with
        | W32 => simp [checkArm64AtomGoFramePtrSetup] at hChk
        | W64 =>
            cases op with
            | SUB =>
                cases rd with
                | gpr idx =>
                    by_cases h29 : idx = 29#5
                    · subst h29
                      cases rn with
                      | sp =>
                          simp only [checkArm64AtomGoFramePtrSetup, Option.ite_none_right_eq_some,
                            Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq] at hChk
                          rcases hChk with ⟨⟨hNotIn, hRetD⟩, hEq⟩
                          exact ⟨imm12, shift12, rfl, hNotIn, hRetD, hEq.symm⟩
                      | _ => simp [checkArm64AtomGoFramePtrSetup] at hChk
                    · cases rn <;> simp [checkArm64AtomGoFramePtrSetup, h29] at hChk
                | _ => simp [checkArm64AtomGoFramePtrSetup] at hChk
            | _ => simp [checkArm64AtomGoFramePtrSetup] at hChk
    | _ => simp [checkArm64AtomGoFramePtrSetup] at hChk
  rcases hForm with ⟨imm12, shift12, rfl, hNotIn, hRetD, rfl⟩
  intro envCtx cfg fs onExit env tr s k
  let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  let rb' := (MachineRegs.ofState s).writeReg .W64 (.gpr 29#5) (s.sp - imm64)
  let s' := arm64ApplyRegs rb' s
  have hEval : evalPureInstr? pc (.addSubImm .W64 .SUB (.gpr 29#5) .sp imm12 shift12)
      (MachineRegs.ofState s) = some (pc + 4#64, rb') := rfl
  have hStep := arm64_step_pure_wp_opt false .erased (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (insn := .addSubImm .W64 .SUB (.gpr 29#5) .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
    hEval rfl (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
  have hRead : ∀ l', Arm64Loc.readLoc s' l' =
      if l' = .x29 then .int .w64 (s.sp - imm64) else Arm64Loc.readLoc s l' := fun l' =>
    go_readLoc_writeReg64_gpr s 29#5 (by decide) (s.sp - imm64) l'
  have hSp' : s'.sp = s.sp := rfl
  have hTls' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb' s
  have hPres' : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s := by
    apply go_preservedMap_interp_ext_state
    intro l' hIn
    have hNe : l' ≠ .x29 := by intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
    rw [hRead l']; simp [hNe]
  have hRet' : retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s' =
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s := by
    apply go_retAddrRes_ext_state
    intro _ _; rw [hRead .x30]; simp
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, wpOps]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
  have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29) env s' := by
    intro l' v hLu
    by_cases hEq : l' = .x29
    · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
      rw [hRead l']; simp [hEq]; exact hMatch l' v hLu
  let R := PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗ k env
  refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt false) ?_
    (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) R hStep) ?_
  · refine Entails.trans (Q := ((arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
        arm64DecodedAt pc (.addSubImm .W64 .SUB (.gpr 29#5) .sp imm12 shift12) ∗
        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ R) ∗
        l1Ctx (arm64L0MachineOpt false) .erased ctx)
      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased]
          dsimp only [R]; sep_perm)
      (sepConj_elim_left _ _)
  · refine Entails.trans ?_ (sepExists_intro _ s')
    refine Entails.trans ?_ (sepExists_intro _ env)
    refine Entails.trans ?_ (sepExists_intro _ (tr ++ [.pc pc]))
    change _ ⊢ ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29) env s' ∧
        s'.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s'.tpidrEl0 = cfg.tlsBase⌝ ∗
        arm64StateOwnOpt false s' ∗ emp ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s' ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s') ∗ k env)
    rw [hPres', hRet']
    refine Entails.trans (Q := (arm64StateOwnOpt false s' ∗ emp ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗ k env)
      (by change ((arm64StateOwnOpt false s' ∗ emp) ∗ R) ⊢ _; dsimp only [R]; sep_perm) ?_
    exact sepConj_mono_left (k env)
      (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSp, hTls'.trans hTls⟩ Entails.rfl)

end -- public section

private theorem l1Ctx_dup_step_erased1 {useTpidr : Bool} {ctx P : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ P) :
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ P) :=
  Entails.trans (l1Ctx_dup_step_erased (useTpidr := useTpidr) h) (sepConj_elim_right _ _)

private theorem spillSingleReg_hasInReg_false_of_ne {cc : CallConv Arm64Loc} {r : Reg}
    {off : Int} {st st' : Arm64StepState} {l : Arm64Loc}
    (hSp : spillSingleReg cc r off st = some st')
    (hNe : arm64GprLoc? r ≠ some l)
    (hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l = false) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st'.savedMap l = false := by
  unfold spillSingleReg at hSp
  cases hLoc : arm64GprLoc? r with
  | none => rw [hLoc] at hSp; cases hSp
  | some loc =>
      rw [hLoc] at hSp; dsimp only at hSp
      have hLocNe : loc ≠ l := fun hEq => hNe (by rw [hLoc, hEq])
      split at hSp
      · simp only [Option.some.injEq] at hSp; subst hSp; exact hNotIn
      · split at hSp
        · simp only [Option.some.injEq] at hSp; subst hSp
          exact (go_hasInReg_setState_ne hLocNe st.savedMap (.spilled off .w64)).trans hNotIn
        · cases hSp

public section

theorem checkArm64AtomGoMedPrologue_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {insn0 insn1 insn2 : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hEntrySp : fs.entrySp = rb0.sp)
    (hCode0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hCode1 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 8#64) insn2)
    (hChk : checkArm64AtomGoMedPrologue cc insn0 insn1 insn2 st freeSlots = some (st', fs'))
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 12#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoMedPrologue at hChk
  cases insn0 <;> try cases hChk
  rename_i w0 op0 rd0 rn0 imm12 shift12
  cases w0 <;> try cases hChk
  cases op0 <;> try cases hChk
  cases rd0 <;> try cases hChk
  rename_i idx0; by_cases h20 : idx0 = 20#5; rotate_left; · simp [h20] at hChk
  subst h20
  cases rn0 <;> try cases hChk
  cases insn1 <;> try cases hChk
  rename_i w1 rt1 rt2 addr1
  cases w1 <;> try cases hChk
  cases rt1 <;> try cases hChk
  rename_i idx1; by_cases h29 : idx1 = 29#5; rotate_left; · simp [h29] at hChk
  subst h29
  cases rt2 <;> try cases hChk
  rename_i idx2; by_cases h30 : idx2 = 30#5; rotate_left; · simp [h30] at hChk
  subst h30
  cases insn2 <;> try cases hChk
  rename_i w2 op2 rd2 rn2 imm2 sh2
  cases w2 <;> try cases hChk
  cases op2 <;> try cases hChk
  cases rd2 <;> try cases hChk
  cases rn2 <;> try cases hChk
  rename_i idx3; by_cases h20b : idx3 = 20#5; rotate_left; · simp [h20b] at hChk
  subst h20b
  by_cases hImm2 : imm2 = 0#12; rotate_left; · simp [hImm2] at hChk
  subst hImm2
  cases sh2; rotate_left; · simp at hChk
  dsimp only at hChk
  have hAddrForm : ∃ imm : BitVec 64,
      (addr1 = .Offset (.gpr 20#5) imm ∨ addr1 = .UnscaledOffset (.gpr 20#5) imm) := by
    cases addr1 with
    | Offset b imm =>
        cases b with
        | gpr i =>
            by_cases hi : i = 20#5
            · subst hi; exact ⟨imm, Or.inl rfl⟩
            · simp [hi] at hChk
        | sp | xzr => simp at hChk
    | UnscaledOffset b imm =>
        cases b with
        | gpr i =>
            by_cases hi : i = 20#5
            · subst hi; exact ⟨imm, Or.inr rfl⟩
            · simp [hi] at hChk
        | sp | xzr => simp at hChk
    | _ => simp at hChk
  rcases hAddrForm with ⟨imm, hAddrCases⟩
  have hChk :
      (if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x20 &&
          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x20] then
        let deltaBv : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
        let delta : Int := deltaBv.toNat
        let newSpOff : Int := st.spOffset - delta
        let eaOff : Int := newSpOff + imm.toInt
        match spillSingleReg cc (.gpr 29#5) eaOff st with
        | none => none
        | some st1 =>
            match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
            | none => none
            | some st2 =>
                match removeSlot? eaOff freeSlots with
                | none => none
                | some fs1 =>
                    match removeSlot? (eaOff + 8) fs1 with
                    | none => none
                    | some fs2 =>
                        let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x20
                        let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                        some ({ st2 with locMap := lm2, spOffset := newSpOff }, fs2)
      else none) = some (st', fs') := by
    rcases hAddrCases with rfl | rfl <;> exact hChk
  split at hChk; rotate_left; · cases hChk
  rename_i hCond
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
  rcases hCond with ⟨⟨hNot20, hNotSp⟩, hRetD⟩
  let deltaBv : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  let delta : Int := deltaBv.toNat
  let newSpOff : Int := st.spOffset - delta
  let eaOff : Int := newSpOff + imm.toInt
  change (match spillSingleReg cc (.gpr 29#5) eaOff st with
      | none => none
      | some st1 =>
          match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
          | none => none
          | some st2 =>
              match removeSlot? eaOff freeSlots with
              | none => none
              | some fs1 =>
                  match removeSlot? (eaOff + 8) fs1 with
                  | none => none
                  | some fs2 =>
                      let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x20
                      let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                      some ({ st2 with locMap := lm2, spOffset := newSpOff }, fs2)) = some (st', fs') at hChk
  cases hSp1 : spillSingleReg cc (.gpr 29#5) eaOff st with
  | none => rw [hSp1] at hChk; cases hChk
  | some st1 =>
      rw [hSp1] at hChk; dsimp only at hChk
      cases hSp2 : spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
      | none => rw [hSp2] at hChk; cases hChk
      | some st2 =>
          rw [hSp2] at hChk; dsimp only at hChk
          cases hRem1 : removeSlot? eaOff freeSlots with
          | none => rw [hRem1] at hChk; cases hChk
          | some fs1 =>
              rw [hRem1] at hChk; dsimp only at hChk
              cases hRem2 : removeSlot? (eaOff + 8) fs1 with
              | none => rw [hRem2] at hChk; cases hChk
              | some fs2 =>
                  rw [hRem2] at hChk; dsimp only at hChk
                  simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  have hDeltaEq : intToBv64 (-delta) = -deltaBv := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [intToBv64, BitVec.toNat_ofInt, BitVec.toNat_neg, delta]
                    have hLt : deltaBv.toNat < 2 ^ 64 := deltaBv.isLt; omega
                  have hImmBv : intToBv64 imm.toInt = imm := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [intToBv64, BitVec.toNat_ofInt, BitVec.toInt]
                    have hLt : imm.toNat < 2 ^ 64 := imm.isLt; split <;> omega
                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                    (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                  refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                    (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                  have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                      (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                       ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                       freeSlotsRes rb0.sp fs2) := by
                    rw [hEntrySp, removeSlot?_sound rb0.sp hRem1, removeSlot?_sound rb0.sp hRem2]
                  rw [hSlotSplit]
                  let rb1 := (MachineRegs.ofState s).writeReg .W64 (.gpr 20#5) (s.sp - deltaBv)
                  let s1 := arm64ApplyRegs rb1 s
                  have hEval0 : evalPureInstr? pc (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12)
                      (MachineRegs.ofState s) = some (pc + 4#64, rb1) := rfl
                  have hStep0 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc) (nextPc := pc + 4#64)
                    (insn := .addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12)
                    (s := s) (rb' := rb1) (tr := tr) hEval0 rfl
                    (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
                  have hEa1 : (evalAddrModePure (MachineRegs.ofState s1) addr1).1 =
                      fs.entrySp + intToBv64 eaOff := by
                    have hX20 : (MachineRegs.ofState s1).readReg64 (.gpr 20#5) = s.sp - deltaBv := by
                      rw [arm64ApplyRegs_ofState]; rfl
                    have hCalc : (s.sp - deltaBv) + imm = fs.entrySp + intToBv64 eaOff := by
                      have hNewSp : s.sp - deltaBv = fs.entrySp + intToBv64 newSpOff := by
                        rw [hSpEq, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← hDeltaEq, ← intToBv64_add,
                            show st.spOffset + -delta = newSpOff by omega]
                      rw [hNewSp, BitVec.add_assoc, ← hImmBv, ← intToBv64_add]
                    rcases hAddrCases with rfl | rfl <;> simp [evalAddrModePure, hX20, hCalc]
                  have hWb1 : (evalAddrModePure (MachineRegs.ofState s1) addr1).2 = none := by
                    rcases hAddrCases with rfl | rfl <;> rfl
                  have hSpAl1 : checkAddrSPAlignedPure (MachineRegs.ofState s1) addr1 = true := by
                    rcases hAddrCases with rfl | rfl <;> rfl
                  have hStep1 := arm64_stp64_pair_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc + 4#64) (ea := fs.entrySp + intToBv64 eaOff)
                    (rt1 := .gpr 29#5) (rt2 := .gpr 30#5) (addr := addr1)
                    (s := s1) (tr := tr ++ [.pc pc]) hSpAl1 hEa1
                  have hS1Own : arm64StateOwnOpt false (arm64ApplyRegs
                      (applyAddrWritebackPure (MachineRegs.ofState s1)
                        (evalAddrModePure (MachineRegs.ofState s1) addr1).2) s1) =
                      arm64StateOwnOpt false s1 := by
                    rw [hWb1]; simp [applyAddrWritebackPure, arm64StateOwnOpt, arm64TpidrOwnOpt, arm64ApplyRegs_ofState]
                  dsimp only at hStep1; rw [hS1Own] at hStep1
                  let trStp := tr ++ [.pc pc] ++ [.pc (pc + 4#64), .memWrite (fs.entrySp + intToBv64 eaOff) 8, .memWrite ((fs.entrySp + intToBv64 eaOff) + 8#64) 8]
                  let rb2 := (MachineRegs.ofState s1).writeReg .W64 .sp ((MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64)
                  let s2 := arm64ApplyRegs rb2 s1
                  have hEval2 : evalPureInstr? (pc + 8#64) (.addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false)
                      (MachineRegs.ofState s1) = some ((pc + 8#64) + 4#64, rb2) := rfl
                  have hStep2 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc + 8#64) (nextPc := (pc + 8#64) + 4#64)
                    (insn := .addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false)
                    (s := s1) (rb' := rb2) (tr := trStp)
                    hEval2 rfl (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
                  have hX20Add0 : (MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64 = s.sp - deltaBv := by
                    rw [arm64ApplyRegs_ofState]; change (s.sp - deltaBv) + 0#64 = s.sp - deltaBv; bv_omega
                  have hRead1 : ∀ l', Arm64Loc.readLoc s1 l' =
                      if l' = .x20 then .int .w64 (s.sp - deltaBv) else Arm64Loc.readLoc s l' := fun l' =>
                    go_readLoc_writeReg64_gpr s 20#5 (by decide) (s.sp - deltaBv) l'
                  have hRead2 : ∀ l', Arm64Loc.readLoc s2 l' =
                      if l' = .sp then .int .w64 (s.sp - deltaBv) else Arm64Loc.readLoc s1 l' := fun l' => by
                    have hRb2 : rb2 = (MachineRegs.ofState s1).writeReg .W64 .sp (s.sp - deltaBv) := by
                      dsimp only [rb2]; rw [hX20Add0]
                    change Arm64Loc.readLoc (arm64ApplyRegs rb2 s1) l' = _
                    rw [hRb2]; exact go_readLoc_writeReg64_sp s1 (s.sp - deltaBv) l'
                  have hSp2Val : s2.sp = fs.entrySp + intToBv64 newSpOff := by
                    change (MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64 = _
                    rw [hX20Add0, hSpEq, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← hDeltaEq, ← intToBv64_add,
                        show st.spOffset + -delta = newSpOff by omega]
                  have hTls2 : s2.tpidrEl0 = s.tpidrEl0 := by rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr]
                  have hPres1 : PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s1 =
                      PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s := by
                    apply go_preservedMap_interp_ext_state; intro l' hIn
                    have hNe : l' ≠ .x20 := by intro hEq; subst hEq; rw [hIn] at hNot20; cases hNot20
                    rw [hRead1 l']; simp [hNe]
                  have hRet1 : retAddrRes (arm64L0MachineOpt false) cc fs st.retState s1 =
                      retAddrRes (arm64L0MachineOpt false) cc fs st.retState s := by
                    apply go_retAddrRes_ext_state; intro _ _; rw [hRead1 .x30]; simp
                  have ⟨hLm1, _, hSpill1⟩ := spillSingleReg_go_sound false cc fs (.gpr 29#5) eaOff st st1 s1 hSp1
                  have ⟨hLm2, _, hSpill2⟩ := spillSingleReg_go_sound false cc fs (.gpr 30#5) (eaOff + 8) st1 st2 s1 hSp2
                  have hPres2 : PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s2 =
                      PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 := by
                    apply go_preservedMap_interp_ext_state; intro l' hIn
                    have hNe : l' ≠ .sp := by
                      intro hEq; subst hEq
                      have hNoSp1 := spillSingleReg_hasInReg_false_of_ne hSp1 (by decide) hNotSp
                      have hNoSp2 := spillSingleReg_hasInReg_false_of_ne hSp2 (by decide) hNoSp1
                      rw [hNoSp2] at hIn; cases hIn
                    rw [hRead2 l']; simp [hNe]
                  have hRet2 : retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s2 =
                      retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1 := by
                    apply go_retAddrRes_ext_state; intro _ _; rw [hRead2 .x30]; simp
                  have hEa8 : (fs.entrySp + intToBv64 eaOff) + 8#64 = fs.entrySp + intToBv64 (eaOff + 8) := by
                    rw [BitVec.add_assoc]; congr 1
                    have h8 : (8#64 : BitVec 64) = intToBv64 8 := rfl
                    rw [h8, ← intToBv64_add]
                  have hPc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by bv_omega
                  have hPc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by bv_omega
                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
                  refine pure_sepConj_elim_left fun ⟨hMatch, _, hTls⟩ => ?_
                  have hMatch2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x20) .sp)
                      env s2 := by
                    intro l' v hLu
                    by_cases hSpL : l' = .sp
                    · subst hSpL; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hSpL] at hLu
                      by_cases h20L : l' = .x20
                      · subst h20L; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                      · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ h20L] at hLu
                        rw [hLm2, hLm1] at hLu
                        rw [hRead2 l']; simp only [hSpL, ↓reduceIte]
                        rw [hRead1 l']; simp only [h20L, ↓reduceIte]
                        exact hMatch l' v hLu
                  let P0 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                    ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                    ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                    freeSlotsRes rb0.sp fs2 ∗ F
                  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
                    (mid := (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗ P0) ?_ ?_
                  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCode0)) ?_
                    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                        arm64DecodedAt pc (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12) ∗
                        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ P0)
                      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
                            go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset]
                          dsimp only [P0]; sep_perm) ?_
                    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P0 hStep0
                  · let P1 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                      freeSlotsRes rb0.sp fs2 ∗ F
                    refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 8#64)
                      (mid := (arm64StateOwnOpt false s1 ∗
                        (arm64L0MachineOpt false).leakRes .erased trStp ∗
                        ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                        ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ∗ P1) ?_ ?_
                    · rw [← hPc8]
                      refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ _)
                        (by dsimp only [P0]; sep_perm) ?_
                      refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCode1)) ?_
                      refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                          arm64DecodedAt (pc + 4#64) (.stp .W64 (.gpr 29#5) (.gpr 30#5) addr1) ∗ emp ∗
                          arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗
                          wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                          wpWritable arm64V4Arch.logic ((fs.entrySp + intToBv64 eaOff) + 8#64) 8) ∗ P1)
                        (by rw [hEa8]
                            refine Entails.trans (Q := (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                              ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗
                              (arm64ModeCtx .erased ∗ arm64DecodedAt (pc + 4#64) (.stp .W64 (.gpr 29#5) (.gpr 30#5) addr1) ∗
                                arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗ P1))
                              (by dsimp only [P1]; sep_perm) ?_
                            refine Entails.trans (sepConj_mono_left _
                              (sepConj_mono (ptsToUninit_to_wpWritable _ _) (ptsToUninit_to_wpWritable _ _))) ?_
                            simp only [arm64L0MachineOpt_ditCtx_erased]; sep_perm) ?_
                      exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P1 hStep1
                    · let P2 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                        retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1 ∗
                        freeSlotsRes rb0.sp fs2 ∗ F
                      refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 12#64)
                        (mid := (arm64StateOwnOpt false s2 ∗ (arm64L0MachineOpt false).leakRes .erased
                          (trStp ++ [.pc (pc + 8#64)])) ∗ P2) ?_ ?_
                      · rw [← hPc12]
                        have hSpillBoth :
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                              ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ⊢
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1) := by
                          rw [← hPres1, ← hRet1, hEa8]
                          refine Entails.trans
                            (Q := (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s1 ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5)))) ∗
                              ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5))))
                            (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ hSpill1) ?_
                          exact Entails.trans (by sep_perm) hSpill2
                        refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                              ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ∗
                            (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased trStp ∗ freeSlotsRes rb0.sp fs2 ∗ F))
                          (by dsimp only [P1, trStp]; sep_perm) ?_
                        refine Entails.trans (sepConj_mono (l1Ctx_dup_step_erased1 (useTpidr := false) hCode2)
                          (sepConj_mono_left _ hSpillBoth)) ?_
                        refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                            arm64DecodedAt (pc + 8#64) (.addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false) ∗
                            arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased trStp) ∗ P2)
                          (by simp only [arm64L0MachineOpt_ditCtx_erased]; dsimp only [P2]; sep_perm) ?_
                        exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P2 hStep2
                      · refine Entails.trans ?_
                          (by rw [arm64L0MachineOpt_wpAtEff_eq]
                              exact hCont s2 (trStp ++ [.pc (pc + 8#64)]))
                        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                          go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset,
                          hPres2, hRet2]
                        refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            (arm64StateOwnOpt false s2 ∗
                              PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1) ∗
                            freeSlotsRes rb0.sp fs2 ∗ F)
                          (by dsimp only [P2]; sep_perm) ?_
                        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                        refine pure_sepConj_intro_left ⟨hMatch2, hSp2Val, hTls2.trans hTls⟩ (by sep_perm)

end -- public section

/-- Step `MOVZ x27, #imm16, lsl #hw`, updating `x27` to `(imm16.zeroExtend 64) <<< hw` and
    preserving `L1StepRel` (with `.x27` killed in `locMap`). -/
private theorem go_movz_x27_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {imm16 : BitVec 16} {hw : Nat}
    {st : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hNot27 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 = false)
    (hCode0 : ctx ⊢ arm64DecodedAt pc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw))
    (hCont : ∀ (s1 : _root_.Arm64.State) (tr1 : List (AsmCore.Effect RegWidth)),
      (MachineRegs.ofState s1).readReg64 (.gpr 27#5) = (imm16.zeroExtend 64) <<< hw →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) st.savedMap st.retState env tr1 s1 ∗
        F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let v27 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
  let rb1 := (MachineRegs.ofState s).writeReg .W64 (.gpr 27#5) v27
  let s1 := arm64ApplyRegs rb1 s
  have hEval0 : evalPureInstr? pc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw)
      (MachineRegs.ofState s) = some (pc + 4#64, rb1) := rfl
  have hStep0 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := pc + 4#64)
    (insn := .moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw)
    (s := s) (rb' := rb1) (tr := tr) hEval0 rfl
    (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
  have hRead1 : ∀ l', Arm64Loc.readLoc s1 l' =
      if l' = .x27 then .int .w64 v27 else Arm64Loc.readLoc s l' := fun l' =>
    go_readLoc_writeReg64_gpr s 27#5 (by decide) v27 l'
  have hX27 : (MachineRegs.ofState s1).readReg64 (.gpr 27#5) = v27 := by
    rw [arm64ApplyRegs_ofState]; rfl
  have hSp1 : s1.sp = s.sp := rfl
  have hTls1 : s1.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb1 s
  have hPres1 : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s := by
    apply go_preservedMap_interp_ext_state; intro l' hIn
    have hNe : l' ≠ .x27 := by intro hEq; subst hEq; rw [hIn] at hNot27; cases hNot27
    rw [hRead1 l']; simp [hNe]
  have hRet1 : retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s1 =
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s := by
    apply go_retAddrRes_ext_state; intro _ _; rw [hRead1 .x30]; simp
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
  have hMatch1 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) env s1 := by
    intro l' v hLu
    by_cases hEq : l' = .x27
    · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
      rw [hRead1 l']; simp [hEq]; exact hMatch l' v hLu
  let P0 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗ F
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗ P0) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCode0)) ?_
    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
        arm64DecodedAt pc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) ∗
        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ P0)
      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased]
          dsimp only [P0]; sep_perm) ?_
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P0 hStep0
  · refine Entails.trans ?_
      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s1 (tr ++ [.pc pc]) hX27)
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hPres1, hRet1]
    refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        (arm64StateOwnOpt false s1 ∗
          PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗ F)
      (by dsimp only [P0]; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    exact pure_sepConj_intro_left ⟨hMatch1, hSp1.trans hSp, hTls1.trans hTls⟩ (by sep_perm)

/-- Step `MOVK x27, #kImm, lsl #kHw` given `x27 = d0`, updating `x27` to
    `(d0 &&& ~~~(0xffff#64 <<< kHw)) ||| ((kImm.zeroExtend 64) <<< kHw)` and preserving
    `L1StepRel` (when `.x27` is already killed in `locMap`). -/
private theorem go_movk_x27_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {d0 : BitVec 64} {kImm : BitVec 16} {kHw : Nat}
    {st : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hNot27 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 = false)
    (hX27In : (MachineRegs.ofState s).readReg64 (.gpr 27#5) = d0)
    (hCode0 : ctx ⊢ arm64DecodedAt pc (.moveWide .W64 .MOVK (.gpr 27#5) kImm kHw))
    (hCont : ∀ (s1 : _root_.Arm64.State) (tr1 : List (AsmCore.Effect RegWidth)),
      (MachineRegs.ofState s1).readReg64 (.gpr 27#5) =
        ((d0 &&& ~~~(0xffff#64 <<< kHw)) ||| ((kImm.zeroExtend 64) <<< kHw)) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) st.savedMap st.retState env tr1 s1 ∗
        F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let v27 : BitVec 64 := (d0 &&& ~~~(0xffff#64 <<< kHw)) ||| ((kImm.zeroExtend 64) <<< kHw)
  let rb1 := (MachineRegs.ofState s).writeReg .W64 (.gpr 27#5) v27
  let s1 := arm64ApplyRegs rb1 s
  have hEval0 : evalPureInstr? pc (.moveWide .W64 .MOVK (.gpr 27#5) kImm kHw)
      (MachineRegs.ofState s) = some (pc + 4#64, rb1) := by
    change some (pc + 4#64, (MachineRegs.ofState s).writeReg .W64 (.gpr 27#5)
      ((((MachineRegs.ofState s).readReg .W64 (.gpr 27#5)) &&& ~~~(0xffff#64 <<< kHw)) |||
        ((kImm.zeroExtend 64) <<< kHw))) = some (pc + 4#64, rb1)
    have hR : (MachineRegs.ofState s).readReg .W64 (.gpr 27#5) = d0 := hX27In
    rw [hR]
  have hStep0 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := pc + 4#64)
    (insn := .moveWide .W64 .MOVK (.gpr 27#5) kImm kHw)
    (s := s) (rb' := rb1) (tr := tr) hEval0 rfl
    (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
  have hRead1 : ∀ l', Arm64Loc.readLoc s1 l' =
      if l' = .x27 then .int .w64 v27 else Arm64Loc.readLoc s l' := fun l' =>
    go_readLoc_writeReg64_gpr s 27#5 (by decide) v27 l'
  have hX27 : (MachineRegs.ofState s1).readReg64 (.gpr 27#5) = v27 := by
    rw [arm64ApplyRegs_ofState]; rfl
  have hSp1 : s1.sp = s.sp := rfl
  have hTls1 : s1.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb1 s
  have hPres1 : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s := by
    apply go_preservedMap_interp_ext_state; intro l' hIn
    have hNe : l' ≠ .x27 := by intro hEq; subst hEq; rw [hIn] at hNot27; cases hNot27
    rw [hRead1 l']; simp [hNe]
  have hRet1 : retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s1 =
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s := by
    apply go_retAddrRes_ext_state; intro _ _; rw [hRead1 .x30]; simp
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) env s ∧
      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
  have hMatch1 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) env s1 := by
    intro l' v hLu
    by_cases hEq : l' = .x27
    · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
    · rw [hRead1 l']; simp [hEq]; exact hMatch l' v hLu
  let P0 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗ F
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗ P0) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCode0)) ?_
    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
        arm64DecodedAt pc (.moveWide .W64 .MOVK (.gpr 27#5) kImm kHw) ∗
        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ P0)
      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased]
          dsimp only [P0]; sep_perm) ?_
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P0 hStep0
  · refine Entails.trans ?_
      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s1 (tr ++ [.pc pc]) hX27)
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hPres1, hRet1]
    refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        (arm64StateOwnOpt false s1 ∗
          PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗ F)
      (by dsimp only [P0]; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    exact pure_sepConj_intro_left ⟨hMatch1, hSp1.trans hSp, hTls1.trans hTls⟩ (by sep_perm)

/-- Soundness of the shared 3-instruction Go large-frame prologue tail
    (`sub x20, sp, x27; stp x29, x30, [x20, #imm]; mov sp, x20`) given `x27 = deltaBv`. -/
private theorem checkArm64AtomGoLargePrologueTail_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {deltaBv : BitVec 64}
    {insnSub insnStp insnMov : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hEntrySp : fs.entrySp = rb0.sp)
    (hX27 : (MachineRegs.ofState s).readReg64 (.gpr 27#5) = deltaBv)
    (hCodeSub : ctx ⊢ arm64DecodedAt pc insnSub)
    (hCodeStp : ctx ⊢ arm64DecodedAt (pc + 4#64) insnStp)
    (hCodeMov : ctx ⊢ arm64DecodedAt (pc + 8#64) insnMov)
    (hChk : checkArm64AtomGoLargePrologueTail cc deltaBv insnSub insnStp insnMov st freeSlots = some (st', fs'))
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 12#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargePrologueTail at hChk
  cases insnSub <;> try cases hChk
  rename_i w1 op1 rd1 rn1 rm1 ext1 amt1
  cases w1 <;> try cases hChk
  cases op1 <;> try cases hChk
  cases rd1 <;> try cases hChk
  rename_i idx1; by_cases h20 : idx1 = 20#5; rotate_left; · simp [h20] at hChk
  subst h20
  cases rn1 <;> try cases hChk
  cases rm1 <;> try cases hChk
  rename_i idx2; by_cases h27b : idx2 = 27#5; rotate_left; · simp [h27b] at hChk
  subst h27b
  cases ext1 <;> try cases hChk
  cases amt1; rotate_left; · simp at hChk
  cases insnStp <;> try cases hChk
  rename_i w2 rt1 rt2 addr2
  cases w2 <;> try cases hChk
  cases rt1 <;> try cases hChk
  rename_i idx3; by_cases h29 : idx3 = 29#5; rotate_left; · simp [h29] at hChk
  subst h29
  cases rt2 <;> try cases hChk
  rename_i idx4; by_cases h30 : idx4 = 30#5; rotate_left; · simp [h30] at hChk
  subst h30
  cases insnMov <;> try cases hChk
  rename_i w3 op3 rd3 rn3 imm3 sh3
  cases w3 <;> try cases hChk
  cases op3 <;> try cases hChk
  cases rd3 <;> try cases hChk
  cases rn3 <;> try cases hChk
  rename_i idx5; by_cases h20b : idx5 = 20#5; rotate_left; · simp [h20b] at hChk
  subst h20b
  by_cases hImm3 : imm3 = 0#12; rotate_left; · simp [hImm3] at hChk
  subst hImm3
  cases sh3; rotate_left; · simp at hChk
  dsimp only at hChk
  have hAddrForm : ∃ imm : BitVec 64,
      (addr2 = .Offset (.gpr 20#5) imm ∨ addr2 = .UnscaledOffset (.gpr 20#5) imm) := by
    cases addr2 with
    | Offset b imm =>
        cases b with
        | gpr i =>
            by_cases hi : i = 20#5
            · subst hi; exact ⟨imm, Or.inl rfl⟩
            · simp [hi] at hChk
        | sp | xzr => simp at hChk
    | UnscaledOffset b imm =>
        cases b with
        | gpr i =>
            by_cases hi : i = 20#5
            · subst hi; exact ⟨imm, Or.inr rfl⟩
            · simp [hi] at hChk
        | sp | xzr => simp at hChk
    | _ => simp at hChk
  rcases hAddrForm with ⟨imm, hAddrCases⟩
  have hChk :
      (if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 &&
          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x20 &&
          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x27, .x20] then
        let delta : Int := deltaBv.toNat
        let newSpOff : Int := st.spOffset - delta
        let eaOff : Int := newSpOff + imm.toInt
        match spillSingleReg cc (.gpr 29#5) eaOff st with
        | none => none
        | some st1 =>
            match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
            | none => none
            | some st2 =>
                match removeSlot? eaOff freeSlots with
                | none => none
                | some fs1 =>
                    match removeSlot? (eaOff + 8) fs1 with
                    | none => none
                    | some fs2 =>
                        let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x27
                        let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .x20
                        let lm3 := @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
                        some ({ st2 with locMap := lm3, spOffset := newSpOff }, fs2)
      else none) = some (st', fs') := by
    rcases hAddrCases with rfl | rfl <;> exact hChk
  split at hChk; rotate_left; · cases hChk
  rename_i hCond
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
  rcases hCond with ⟨⟨⟨_hNot27, hNot20⟩, hNotSp⟩, _hRetD⟩
  let delta : Int := deltaBv.toNat
  let newSpOff : Int := st.spOffset - delta
  let eaOff : Int := newSpOff + imm.toInt
  change (match spillSingleReg cc (.gpr 29#5) eaOff st with
      | none => none
      | some st1 =>
          match spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
          | none => none
          | some st2 =>
              match removeSlot? eaOff freeSlots with
              | none => none
              | some fs1 =>
                  match removeSlot? (eaOff + 8) fs1 with
                  | none => none
                  | some fs2 =>
                      let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x27
                      let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 .x20
                      let lm3 := @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
                      some ({ st2 with locMap := lm3, spOffset := newSpOff }, fs2)) = some (st', fs') at hChk
  cases hSp1 : spillSingleReg cc (.gpr 29#5) eaOff st with
  | none => rw [hSp1] at hChk; cases hChk
  | some st1 =>
      rw [hSp1] at hChk; dsimp only at hChk
      cases hSp2 : spillSingleReg cc (.gpr 30#5) (eaOff + 8) st1 with
      | none => rw [hSp2] at hChk; cases hChk
      | some st2 =>
          rw [hSp2] at hChk; dsimp only at hChk
          cases hRem1 : removeSlot? eaOff freeSlots with
          | none => rw [hRem1] at hChk; cases hChk
          | some fs1 =>
              rw [hRem1] at hChk; dsimp only at hChk
              cases hRem2 : removeSlot? (eaOff + 8) fs1 with
              | none => rw [hRem2] at hChk; cases hChk
              | some fs2 =>
                  rw [hRem2] at hChk; dsimp only at hChk
                  simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  have hDeltaEq : intToBv64 (-delta) = -deltaBv := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [intToBv64, BitVec.toNat_ofInt, BitVec.toNat_neg, delta]
                    have hLt : deltaBv.toNat < 2 ^ 64 := deltaBv.isLt; omega
                  have hImmBv : intToBv64 imm.toInt = imm := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [intToBv64, BitVec.toNat_ofInt, BitVec.toInt]
                    have hLt : imm.toNat < 2 ^ 64 := imm.isLt; split <;> omega
                  have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                      (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                       ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                       freeSlotsRes rb0.sp fs2) := by
                    rw [hEntrySp, removeSlot?_sound rb0.sp hRem1, removeSlot?_sound rb0.sp hRem2]
                  rw [hSlotSplit]
                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) env s ∧
                      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
                  refine pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTls⟩ => ?_
                  -- Step 0: sub x20, sp, x27, uxtx #0
                  let rb1 := (MachineRegs.ofState s).writeReg .W64 (.gpr 20#5) (s.sp - deltaBv)
                  let s1 := arm64ApplyRegs rb1 s
                  have hExt0 : _root_.Arm64.extendVal .W64 deltaBv .UXTX 0 = deltaBv := by
                    simp [_root_.Arm64.extendVal]
                  have hEval0 : evalPureInstr? pc (.addSubExt .W64 .SUB (.gpr 20#5) .sp (.gpr 27#5) .UXTX 0)
                      (MachineRegs.ofState s) = some (pc + 4#64, rb1) := by
                    change some (pc + 4#64,
                      applyOptPState ((MachineRegs.ofState s).writeReg .W64 (.gpr 20#5)
                        ((MachineRegs.ofState s).readReg .W64 .sp -
                          _root_.Arm64.extendVal .W64 ((MachineRegs.ofState s).readReg64 (.gpr 27#5)) .UXTX 0)) none) =
                      some (pc + 4#64, rb1)
                    rw [hX27, hExt0]; rfl
                  have hStep0 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc) (nextPc := pc + 4#64)
                    (insn := .addSubExt .W64 .SUB (.gpr 20#5) .sp (.gpr 27#5) .UXTX 0)
                    (s := s) (rb' := rb1) (tr := tr) hEval0 rfl
                    (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
                  -- Step 1: stp x29, x30, [x20, #imm]
                  have hEa1 : (evalAddrModePure (MachineRegs.ofState s1) addr2).1 =
                      fs.entrySp + intToBv64 eaOff := by
                    have hX20 : (MachineRegs.ofState s1).readReg64 (.gpr 20#5) = s.sp - deltaBv := by
                      rw [arm64ApplyRegs_ofState]; rfl
                    have hCalc : (s.sp - deltaBv) + imm = fs.entrySp + intToBv64 eaOff := by
                      have hNewSp : s.sp - deltaBv = fs.entrySp + intToBv64 newSpOff := by
                        rw [hSpEq, FrameState.currentSp, FrameState.withSpOffset, BitVec.sub_eq_add_neg,
                            BitVec.add_assoc, ← hDeltaEq, ← intToBv64_add,
                            show st.spOffset + -delta = newSpOff by omega]
                      rw [hNewSp, BitVec.add_assoc, ← hImmBv, ← intToBv64_add]
                    rcases hAddrCases with rfl | rfl <;> simp [evalAddrModePure, hX20, hCalc]
                  have hWb1 : (evalAddrModePure (MachineRegs.ofState s1) addr2).2 = none := by
                    rcases hAddrCases with rfl | rfl <;> rfl
                  have hSpAl1 : checkAddrSPAlignedPure (MachineRegs.ofState s1) addr2 = true := by
                    rcases hAddrCases with rfl | rfl <;> rfl
                  have hStep1 := arm64_stp64_pair_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc + 4#64) (ea := fs.entrySp + intToBv64 eaOff)
                    (rt1 := .gpr 29#5) (rt2 := .gpr 30#5) (addr := addr2)
                    (s := s1) (tr := tr ++ [.pc pc]) hSpAl1 hEa1
                  have hS1Own : arm64StateOwnOpt false (arm64ApplyRegs
                      (applyAddrWritebackPure (MachineRegs.ofState s1)
                        (evalAddrModePure (MachineRegs.ofState s1) addr2).2) s1) =
                      arm64StateOwnOpt false s1 := by
                    rw [hWb1]; simp [applyAddrWritebackPure, arm64StateOwnOpt, arm64TpidrOwnOpt, arm64ApplyRegs_ofState]
                  dsimp only at hStep1; rw [hS1Own] at hStep1
                  -- Step 2: mov sp, x20
                  let trStp := tr ++ [.pc pc] ++ [.pc (pc + 4#64), .memWrite (fs.entrySp + intToBv64 eaOff) 8, .memWrite ((fs.entrySp + intToBv64 eaOff) + 8#64) 8]
                  let rb2 := (MachineRegs.ofState s1).writeReg .W64 .sp ((MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64)
                  let s2 := arm64ApplyRegs rb2 s1
                  have hEval2 : evalPureInstr? (pc + 8#64) (.addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false)
                      (MachineRegs.ofState s1) = some ((pc + 8#64) + 4#64, rb2) := rfl
                  have hStep2 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
                    (pc := pc + 8#64) (nextPc := (pc + 8#64) + 4#64)
                    (insn := .addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false)
                    (s := s1) (rb' := rb2) (tr := trStp)
                    hEval2 rfl (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
                  have hX20Add0 : (MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64 = s.sp - deltaBv := by
                    rw [arm64ApplyRegs_ofState]; change (s.sp - deltaBv) + 0#64 = s.sp - deltaBv; bv_omega
                  have hRead1 : ∀ l', Arm64Loc.readLoc s1 l' =
                      if l' = .x20 then .int .w64 (s.sp - deltaBv) else Arm64Loc.readLoc s l' := fun l' =>
                    go_readLoc_writeReg64_gpr s 20#5 (by decide) (s.sp - deltaBv) l'
                  have hRead2 : ∀ l', Arm64Loc.readLoc s2 l' =
                      if l' = .sp then .int .w64 (s.sp - deltaBv) else Arm64Loc.readLoc s1 l' := fun l' => by
                    have hRb2 : rb2 = (MachineRegs.ofState s1).writeReg .W64 .sp (s.sp - deltaBv) := by
                      dsimp only [rb2]; rw [hX20Add0]
                    change Arm64Loc.readLoc (arm64ApplyRegs rb2 s1) l' = _
                    rw [hRb2]; exact go_readLoc_writeReg64_sp s1 (s.sp - deltaBv) l'
                  have hSp2Val : s2.sp = fs.entrySp + intToBv64 newSpOff := by
                    change (MachineRegs.ofState s1).readReg .W64 (.gpr 20#5) + 0#64 = _
                    rw [hX20Add0, hSpEq, FrameState.currentSp, FrameState.withSpOffset,
                        BitVec.sub_eq_add_neg, BitVec.add_assoc, ← hDeltaEq, ← intToBv64_add,
                        show st.spOffset + -delta = newSpOff by omega]
                  have hTls2 : s2.tpidrEl0 = s.tpidrEl0 := by rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr]
                  have hPres1 : PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s1 =
                      PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s := by
                    apply go_preservedMap_interp_ext_state; intro l' hIn
                    have hNe : l' ≠ .x20 := by intro hEq; subst hEq; rw [hIn] at hNot20; cases hNot20
                    rw [hRead1 l']; simp [hNe]
                  have hRet1 : retAddrRes (arm64L0MachineOpt false) cc fs st.retState s1 =
                      retAddrRes (arm64L0MachineOpt false) cc fs st.retState s := by
                    apply go_retAddrRes_ext_state; intro _ _; rw [hRead1 .x30]; simp
                  have ⟨hLm1, _, hSpill1⟩ := spillSingleReg_go_sound false cc fs (.gpr 29#5) eaOff st st1 s1 hSp1
                  have ⟨hLm2, _, hSpill2⟩ := spillSingleReg_go_sound false cc fs (.gpr 30#5) (eaOff + 8) st1 st2 s1 hSp2
                  have hPres2 : PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s2 =
                      PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 := by
                    apply go_preservedMap_interp_ext_state; intro l' hIn
                    have hNe : l' ≠ .sp := by
                      intro hEq; subst hEq
                      have hNoSp1 := spillSingleReg_hasInReg_false_of_ne hSp1 (by decide) hNotSp
                      have hNoSp2 := spillSingleReg_hasInReg_false_of_ne hSp2 (by decide) hNoSp1
                      rw [hNoSp2] at hIn; cases hIn
                    rw [hRead2 l']; simp [hNe]
                  have hRet2 : retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s2 =
                      retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1 := by
                    apply go_retAddrRes_ext_state; intro _ _; rw [hRead2 .x30]; simp
                  have hEa8 : (fs.entrySp + intToBv64 eaOff) + 8#64 = fs.entrySp + intToBv64 (eaOff + 8) := by
                    rw [BitVec.add_assoc]; congr 1
                    have h8 : (8#64 : BitVec 64) = intToBv64 8 := rfl
                    rw [h8, ← intToBv64_add]
                  have hPc12 : (pc + 8#64) + 4#64 = pc + 12#64 := by bv_omega
                  have hPc8 : (pc + 4#64) + 4#64 = pc + 8#64 := by bv_omega
                  have hMatch2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq
                        (@LocMap.kill Arm64Loc arm64LocDecEq st2.locMap .x27) .x20) .sp)
                      env s2 := by
                    intro l' v hLu
                    by_cases hSpL : l' = .sp
                    · subst hSpL; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hSpL] at hLu
                      by_cases h20L : l' = .x20
                      · subst h20L; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                      · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ h20L] at hLu
                        rw [hLm2, hLm1] at hLu
                        rw [hRead2 l']; simp only [hSpL, ↓reduceIte]
                        rw [hRead1 l']; simp only [h20L, ↓reduceIte]
                        exact hMatch l' v hLu
                  let P0 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                    ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                    ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                    freeSlotsRes rb0.sp fs2 ∗ F
                  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
                    (mid := (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗ P0) ?_ ?_
                  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCodeSub)) ?_
                    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                        arm64DecodedAt pc (.addSubExt .W64 .SUB (.gpr 20#5) .sp (.gpr 27#5) .UXTX 0) ∗
                        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ P0)
                      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
                            go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset]
                          dsimp only [P0]; sep_perm) ?_
                    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P0 hStep0
                  · let P1 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                      freeSlotsRes rb0.sp fs2 ∗ F
                    refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 8#64)
                      (mid := (arm64StateOwnOpt false s1 ∗
                        (arm64L0MachineOpt false).leakRes .erased trStp ∗
                        ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                        ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ∗ P1) ?_ ?_
                    · rw [← hPc8]
                      refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ _)
                        (by dsimp only [P0]; sep_perm) ?_
                      refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCodeStp)) ?_
                      refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                          arm64DecodedAt (pc + 4#64) (.stp .W64 (.gpr 29#5) (.gpr 30#5) addr2) ∗ emp ∗
                          arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗
                          wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                          wpWritable arm64V4Arch.logic ((fs.entrySp + intToBv64 eaOff) + 8#64) 8) ∗ P1)
                        (by rw [hEa8]
                            refine Entails.trans (Q := (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                              ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗
                              (arm64ModeCtx .erased ∗ arm64DecodedAt (pc + 4#64) (.stp .W64 (.gpr 29#5) (.gpr 30#5) addr2) ∗
                                arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc]) ∗ P1))
                              (by dsimp only [P1]; sep_perm) ?_
                            refine Entails.trans (sepConj_mono_left _
                              (sepConj_mono (ptsToUninit_to_wpWritable _ _) (ptsToUninit_to_wpWritable _ _))) ?_
                            simp only [arm64L0MachineOpt_ditCtx_erased]; sep_perm) ?_
                      exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P1 hStep1
                    · let P2 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                        retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1 ∗
                        freeSlotsRes rb0.sp fs2 ∗ F
                      refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 12#64)
                        (mid := (arm64StateOwnOpt false s2 ∗ (arm64L0MachineOpt false).leakRes .erased
                          (trStp ++ [.pc (pc + 8#64)])) ∗ P2) ?_ ?_
                      · rw [← hPc12]
                        have hSpillBoth :
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                              ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ⊢
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1) := by
                          rw [← hPres1, ← hRet1, hEa8]
                          refine Entails.trans
                            (Q := (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s1 ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5)))) ∗
                              ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5))))
                            (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ hSpill1) ?_
                          exact Entails.trans (by sep_perm) hSpill2
                        refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            (PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗
                              ptsTo (fs.entrySp + intToBv64 eaOff) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 29#5))) ∗
                              ptsTo ((fs.entrySp + intToBv64 eaOff) + 8#64) .full (AsmCore.leBytes64 ((MachineRegs.ofState s1).readReg64 (.gpr 30#5)))) ∗
                            (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased trStp ∗ freeSlotsRes rb0.sp fs2 ∗ F))
                          (by dsimp only [P1, trStp]; sep_perm) ?_
                        refine Entails.trans (sepConj_mono (l1Ctx_dup_step_erased1 (useTpidr := false) hCodeMov)
                          (sepConj_mono_left _ hSpillBoth)) ?_
                        refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
                            arm64DecodedAt (pc + 8#64) (.addSubImm .W64 .ADD .sp (.gpr 20#5) 0#12 false) ∗
                            arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased trStp) ∗ P2)
                          (by simp only [arm64L0MachineOpt_ditCtx_erased]; dsimp only [P2]; sep_perm) ?_
                        exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P2 hStep2
                      · refine Entails.trans ?_
                          (by rw [arm64L0MachineOpt_wpAtEff_eq]
                              exact hCont s2 (trStp ++ [.pc (pc + 8#64)]))
                        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                          go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset,
                          hPres2, hRet2]
                        refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            (arm64StateOwnOpt false s2 ∗
                              PreservedMap.interp (arm64L0MachineOpt false) fs st2.savedMap s1 ∗
                              retAddrRes (arm64L0MachineOpt false) cc fs st2.retState s1) ∗
                            freeSlotsRes rb0.sp fs2 ∗ F)
                          (by dsimp only [P2]; sep_perm) ?_
                        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                        exact pure_sepConj_intro_left ⟨hMatch2, hSp2Val, hTls2.trans hTls⟩ (by sep_perm)

private theorem checkArm64AtomGoLargePrologueTail_not27 {cc : CallConv Arm64Loc} {deltaBv : BitVec 64}
    {i1 i2 i3 : _root_.Arm64.Instr} {st st' : Arm64StepState} {freeSlots fs' : List Int}
    (h : checkArm64AtomGoLargePrologueTail cc deltaBv i1 i2 i3 st freeSlots = some (st', fs')) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 = false := by
  unfold checkArm64AtomGoLargePrologueTail at h
  split at h
  · rename_i addr2
    cases h27In : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 with
    | false => rfl
    | true =>
        cases addr2 with
        | Offset b _ | UnscaledOffset b _ =>
            cases b with
            | gpr i => by_cases hi : i = 20#5 <;> simp [hi, h27In] at h
            | sp | xzr => simp at h
        | _ => simp at h
  · cases h

public section

theorem checkArm64AtomGoLargePrologue_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {insn0 insn1 insn2 insn3 : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hEntrySp : fs.entrySp = rb0.sp)
    (hCode0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hCode1 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 8#64) insn2)
    (hCode3 : ctx ⊢ arm64DecodedAt (pc + 12#64) insn3)
    (hChk : checkArm64AtomGoLargePrologue cc insn0 insn1 insn2 insn3 st freeSlots = some (st', fs'))
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 16#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargePrologue at hChk
  cases insn0 <;> try cases hChk
  rename_i w0 op0 rd0 imm16 hw
  cases w0 <;> try cases hChk
  cases op0 <;> try cases hChk
  cases rd0 <;> try cases hChk
  rename_i idx0; by_cases h27 : idx0 = 27#5; rotate_left; · simp [h27] at hChk
  subst h27
  have hNot27 := checkArm64AtomGoLargePrologueTail_not27 hChk
  refine go_movz_x27_step hNot27 hCode0 (F := freeSlotsRes rb0.sp freeSlots ∗ F) (fun s1 tr1 hX27 => ?_)
  exact checkArm64AtomGoLargePrologueTail_step hEntrySp hX27 hCode1
    (by rw [show (pc + 4#64) + 4#64 = pc + 8#64 by bv_omega]; exact hCode2)
    (by rw [show (pc + 4#64) + 8#64 = pc + 12#64 by bv_omega]; exact hCode3)
    hChk (fun s' tr' => by
      rw [show (pc + 4#64) + 12#64 = pc + 16#64 by bv_omega]
      exact hCont s' tr')

theorem checkArm64AtomGoLargePrologueMovk_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {insn0 insn1 insn2 insn3 insn4 : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hEntrySp : fs.entrySp = rb0.sp)
    (hCode0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hCode1 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 8#64) insn2)
    (hCode3 : ctx ⊢ arm64DecodedAt (pc + 12#64) insn3)
    (hCode4 : ctx ⊢ arm64DecodedAt (pc + 16#64) insn4)
    (hChk : checkArm64AtomGoLargePrologueMovk cc insn0 insn1 insn2 insn3 insn4 st freeSlots = some (st', fs'))
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 20#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargePrologueMovk at hChk
  split at hChk
  · have hNot27 := checkArm64AtomGoLargePrologueTail_not27 hChk
    refine go_movz_x27_step hNot27 hCode0 (F := freeSlotsRes rb0.sp freeSlots ∗ F) (fun s1 tr1 hX27a => ?_)
    refine go_movk_x27_step hNot27 hX27a hCode1 (F := freeSlotsRes rb0.sp freeSlots ∗ F) (fun s2 tr2 hX27b => ?_)
    rw [show (pc + 4#64) + 4#64 = pc + 8#64 by bv_omega]
    exact checkArm64AtomGoLargePrologueTail_step hEntrySp hX27b hCode2
      (by rw [show (pc + 8#64) + 4#64 = pc + 12#64 by bv_omega]; exact hCode3)
      (by rw [show (pc + 8#64) + 8#64 = pc + 16#64 by bv_omega]; exact hCode4)
      hChk (fun s' tr' => by
        rw [show (pc + 8#64) + 12#64 = pc + 20#64 by bv_omega]
        exact hCont s' tr')
  · cases hChk

end -- public section

/-- Soundness of the shared 1-instruction Go large-frame epilogue tail (`add sp, sp, x27`)
    given `x27 = deltaBv`. -/
private theorem checkArm64AtomGoLargeEpilogueTail_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {deltaBv : BitVec 64}
    {insnAdd : _root_.Arm64.Instr}
    {st st' : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hX27 : (MachineRegs.ofState s).readReg64 (.gpr 27#5) = deltaBv)
    (hCodeAdd : ctx ⊢ arm64DecodedAt pc insnAdd)
    (hChk : checkArm64AtomGoLargeEpilogueTail cc deltaBv insnAdd st = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargeEpilogueTail at hChk
  split at hChk
  rotate_left
  · cases hChk
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true',
    Option.some.injEq] at hChk
  rcases hChk with ⟨⟨⟨_hNot27, hNotSp⟩, _hRetD⟩, hStEq⟩
  subst hStEq
  let delta : Int := deltaBv.toNat
  have hDeltaEq : intToBv64 delta = deltaBv := by
    apply BitVec.eq_of_toNat_eq
    simp only [intToBv64, BitVec.toNat_ofInt, delta]
    have hLt : deltaBv.toNat < 2 ^ 64 := deltaBv.isLt; omega
  let rb1 := (MachineRegs.ofState s).writeReg .W64 .sp (s.sp + deltaBv)
  let s1 := arm64ApplyRegs rb1 s
  have hExt0 : _root_.Arm64.extendVal .W64 deltaBv .UXTX 0 = deltaBv := by
    simp [_root_.Arm64.extendVal]
  have hEval0 : evalPureInstr? pc (.addSubExt .W64 .ADD .sp .sp (.gpr 27#5) .UXTX 0)
      (MachineRegs.ofState s) = some (pc + 4#64, rb1) := by
    change some (pc + 4#64,
      applyOptPState ((MachineRegs.ofState s).writeReg .W64 .sp
        ((MachineRegs.ofState s).readReg .W64 .sp +
          _root_.Arm64.extendVal .W64 ((MachineRegs.ofState s).readReg64 (.gpr 27#5)) .UXTX 0)) none) =
      some (pc + 4#64, rb1)
    rw [hX27, hExt0]; rfl
  have hStep0 := arm64_step_pure_wp_opt false .erased (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := pc + 4#64)
    (insn := .addSubExt .W64 .ADD .sp .sp (.gpr 27#5) .UXTX 0)
    (s := s) (rb' := rb1) (tr := tr) hEval0 rfl
    (AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl)
  have hRead1 : ∀ l', Arm64Loc.readLoc s1 l' =
      if l' = .sp then .int .w64 (s.sp + deltaBv) else Arm64Loc.readLoc s l' := fun l' =>
    go_readLoc_writeReg64_sp s (s.sp + deltaBv) l'
  have hTls1 : s1.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb1 s
  have hPres1 : PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s := by
    apply go_preservedMap_interp_ext_state; intro l' hIn
    have hNeSp : l' ≠ .sp := by intro hEq; subst hEq; rw [hIn] at hNotSp; cases hNotSp
    rw [hRead1 l']; simp [hNeSp]
  have hRet1 : retAddrRes (arm64L0MachineOpt false) cc fs st.retState s1 =
      retAddrRes (arm64L0MachineOpt false) cc fs st.retState s := by
    apply go_retAddrRes_ext_state; intro _ _; rw [hRead1 .x30]; simp
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) env s ∧
      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTls⟩ => ?_
  have hSp1Val : s1.sp = fs.entrySp + intToBv64 (st.spOffset + delta) := by
    change s.sp + deltaBv = _
    rw [hSpEq, FrameState.currentSp, FrameState.withSpOffset, BitVec.add_assoc, ← hDeltaEq, ← intToBv64_add]
  have hMatch1 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x27) .sp)
      env s1 := by
    intro l' v hLu
    by_cases hSpL : l' = .sp
    · subst hSpL; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hSpL] at hLu
      rw [hRead1 l']; simp only [hSpL, ↓reduceIte]
      exact hMatch l' v hLu
  let P0 := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc fs st.retState s ∗ F
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
    (mid := (arm64StateOwnOpt false s1 ∗ (arm64L0MachineOpt false).leakRes .erased (tr ++ [.pc pc])) ∗ P0) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased1 (useTpidr := false) hCodeAdd)) ?_
    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ (arm64L0MachineOpt false).ditCtx .erased ∗
        arm64DecodedAt pc (.addSubExt .W64 .ADD .sp .sp (.gpr 27#5) .UXTX 0) ∗
        arm64StateOwnOpt false s ∗ (arm64L0MachineOpt false).leakRes .erased tr) ∗ P0)
      (by simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
            go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset]
          dsimp only [P0]; sep_perm) ?_
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) P0 hStep0
  · refine Entails.trans ?_
      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s1 (tr ++ [.pc pc]))
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
      go_preservedMap_interp_withSpOffset, go_retAddrRes_withSpOffset, hPres1, hRet1]
    refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        (arm64StateOwnOpt false s1 ∗
          PreservedMap.interp (arm64L0MachineOpt false) fs st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt false) cc fs st.retState s) ∗ F)
      (by dsimp only [P0]; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    exact pure_sepConj_intro_left ⟨hMatch1, hSp1Val, hTls1.trans hTls⟩ (by sep_perm)

private theorem checkArm64AtomGoLargeEpilogueTail_not27 {cc : CallConv Arm64Loc} {deltaBv : BitVec 64}
    {i1 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    (h : checkArm64AtomGoLargeEpilogueTail cc deltaBv i1 st = some st') :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x27 = false := by
  unfold checkArm64AtomGoLargeEpilogueTail at h
  split at h
  · simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1
  · cases h

public section

theorem checkArm64AtomGoLargeEpilogue_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {insn0 insn1 : _root_.Arm64.Instr}
    {st st' : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hCode0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hCode1 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn1)
    (hChk : checkArm64AtomGoLargeEpilogue cc insn0 insn1 st = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 8#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargeEpilogue at hChk
  split at hChk
  · have hNot27 := checkArm64AtomGoLargeEpilogueTail_not27 hChk
    refine go_movz_x27_step hNot27 hCode0 (F := F) (fun s1 tr1 hX27 => ?_)
    exact checkArm64AtomGoLargeEpilogueTail_step hX27 hCode1 hChk (fun s' tr' => by
      rw [show (pc + 4#64) + 4#64 = pc + 8#64 by bv_omega]; exact hCont s' tr')
  · cases hChk

theorem checkArm64AtomGoLargeEpilogueMovk_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {insn0 insn1 insn2 : _root_.Arm64.Instr}
    {st st' : Arm64StepState}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hCode0 : ctx ⊢ arm64DecodedAt pc insn0)
    (hCode1 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 8#64) insn2)
    (hChk : checkArm64AtomGoLargeEpilogueMovk cc insn0 insn1 insn2 st = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 12#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomGoLargeEpilogueMovk at hChk
  split at hChk
  · have hNot27 := checkArm64AtomGoLargeEpilogueTail_not27 hChk
    refine go_movz_x27_step hNot27 hCode0 (F := F) (fun s1 tr1 hX27a => ?_)
    refine go_movk_x27_step hNot27 hX27a hCode1 (F := F) (fun s2 tr2 hX27b => ?_)
    rw [show (pc + 4#64) + 4#64 = pc + 8#64 by bv_omega]
    exact checkArm64AtomGoLargeEpilogueTail_step hX27b hCode2 hChk (fun s' tr' => by
      rw [show (pc + 8#64) + 4#64 = pc + 12#64 by bv_omega]; exact hCont s' tr')
  · cases hChk

theorem decodeNoRelocAt_codeAt {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
    {off : Nat} {insn : _root_.Arm64.Instr}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDec : decodeNoRelocAt atom off = some insn)
    (hNoSvc : insn ≠ .system false 0#16) :
    ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  unfold decodeNoRelocAt at hDec
  split at hDec
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨hRelNone, hOff4, hOffLen⟩
    have hNone : relocSiteAt atom.relocs off = none := Option.isNone_iff_eq_none.mp hRelNone
    exact Entails.trans hCode
      (codeAtomLoaded_decoded_noReloc hOff4 hOffLen hNone hAlignAtom hDec (fun h => absurd h hNoSvc))
  · cases hDec

theorem checkAtomNoMrsTpidrBlockInsnsSlow_step_decode {atom : CodeAtom} {m off : Nat} {i : _root_.Arm64.Instr}
    (hD : decodeNoRelocAt atom off = some i)
    (h : checkAtomNoMrsTpidrBlockInsnsSlow atom (m + 1) off = true) :
    checkAtomNoMrsTpidrBlockInsnsSlow atom m (off + 4) = true := by
  unfold decodeNoRelocAt at hD
  split at hD
  · rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    have hNone : relocSiteAt atom.relocs off = none := Option.isNone_iff_eq_none.mp hC.1
    unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
    simp only [hNone, decide_eq_true hC.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD,
      Bool.and_eq_true] at h
    exact h.2
  · cases hD

theorem checkAtomNoTpidrBlockInsnsSlow_step_decode {atom : CodeAtom} {m off : Nat} {i : _root_.Arm64.Instr}
    (hD : decodeNoRelocAt atom off = some i)
    (h : checkAtomNoTpidrBlockInsnsSlow atom (m + 1) off = true) :
    checkAtomNoTpidrBlockInsnsSlow atom m (off + 4) = true := by
  unfold decodeNoRelocAt at hD
  split at hD
  · rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    have hNone : relocSiteAt atom.relocs off = none := Option.isNone_iff_eq_none.mp hC.1
    unfold checkAtomNoTpidrBlockInsnsSlow at h
    simp only [hNone, decide_eq_true hC.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD,
      Bool.and_eq_true] at h
    exact h.2
  · cases hD

end -- public section

end ProofLib.Arm64.V4
