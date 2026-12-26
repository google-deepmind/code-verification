/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.FloatscanShlimV4

/-!
# Verified Musl `__shlim` (`VerifiedLibraries.Musl.Proofs.Floatscan.Shlim`)

ProofLib V5 (`MidProg`) machine-code verification of stock musl 1.2.5 `__shlim(FILE *f, off_t lim)`
(`shlimCanonAtom`, `11` AArch64 instructions, `1` basic block, `0` relocations, `0` B stack)
against `shlimSpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.FloatscanShlimV4

private theorem shlim_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fPtr rpos rend buf : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr shlimCanonAtom.id)
      (CodeAtomLoaded shlimCanonAtom pl) (shlimSpec fPtr rpos rend buf) := by
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      match args with
      | [.int .w64 f, .int .w64 _] =>
        ⌜f = fPtr⌝ ∗ shFilePreShlim fPtr rpos rend buf
      | _ => ⌜False⌝
    post := fun args _ =>
      match args with
      | [.int .w64 _, .int .w64 lim] =>
        let shend' := if lim ≠ 0#64 ∧ BitVec.slt lim (rend - rpos) then rpos + lim else rend
        shFileMem fPtr rpos rend buf shend' lim (buf - rpos)
      | _ => ⌜False⌝
  }
  have hLower := shlim_lowerSound onExit pl (CodeAtomLoaded shlimCanonAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) shlim_ccTable)
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame!)
  have hOk : AbiCallOk onExit (pl.atomAddr shlimCanonAtom.id)
      (CodeAtomLoaded shlimCanonAtom pl)
      (V4CallSpec.toAbiSpec shlim_cc
        (shlim_hints.frameSize + shlim_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    match args with
    | [.int .w64 f, .int .w64 lim] =>
      dsimp only [v4Spec, shFilePreShlim]
      ipm enter as [[pure hf, hRpos, hRend, hBuf, hShend, hShlim, hShcnt], hAlloca]
      subst hf
      ipm exit
      prog_enter
      prog_steps
      have hShend :
          (if (!if lim.slt (rend - rpos) = true then lim == 0#64 else true) = true then rpos + lim else rend) =
          (if lim ≠ 0#64 ∧ lim.slt (rend - rpos) = true then rpos + lim else rend) := by
        cases hSlt : lim.slt (rend - rpos) <;> by_cases hZ : lim = 0#64 <;> simp [hZ]
      rw [hShend]
      dsimp only [Val.encodeLE, Val.as64, shFileMem, ptsToU64]
      exact Entails.trans (by sep_perm) (bupd_intro _)
    | [] | [_] | _ :: _ :: _ :: _ | .v128 _ :: _ | .bool _ :: _
    | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
    | .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .bool _ :: _
    | .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w16 _ :: _
    | .int .w64 _ :: .int .w32 _ :: _ =>
      simp only [v4Spec]
      exact pure_sepConj_elim_left False.elim
  refine AbiCallOk.conseq
    (Nat.le_refl _)
    (fun rb => Entails.refl _)
    (fun rb rb' => Entails.refl _)
    hOk

public section

/-- Unrestricted verification for any zero-relocation `CodeAtom` matching `shlimCanonAtom`. -/
theorem shlim_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (fPtr rpos rend buf : BitVec 64)
    (hMatch : matchesNoRelocAtom shlimCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (shlimSpec fPtr rpos rend buf) := by
  have hcanon := shlim_canon_ok onExit (constAtomAddrPlacement atom.id pl) fPtr rpos rend buf
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded shlimCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for musl `__shlim`. -/
theorem shlim_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (fPtr rpos rend buf : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (shlimAtomOf id) pl)
      (shlimSpec fPtr rpos rend buf) :=
  shlim_codeAtom_ok onExit (shlimAtomOf id) pl fPtr rpos rend buf
    (by simp [matchesNoRelocAtom, shlimAtomOf, shlimCanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `shlimCanonAtom`. -/
theorem shlim_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__shlim" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (fPtr rpos rend buf : BitVec 64)
    (hMatch : matchesNoRelocAtom shlimCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__shlim") ctx (shlimSpec fPtr rpos rend buf) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (shlim_codeAtom_ok onExit atom pl fPtr rpos rend buf hMatch)

/-- Symbol-addressed verification for `shlimAtomOf id`. -/
theorem shlim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__shlim" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (shlimAtomOf id) pl)
    (fPtr rpos rend buf : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "__shlim") ctx (shlimSpec fPtr rpos rend buf) :=
  shlim_codeAtom_sym_ok hsym hcode fPtr rpos rend buf
    (by simp [matchesNoRelocAtom, shlimAtomOf, shlimCanonAtom])

end

end VerifiedLibraries.Musl.Floatscan
