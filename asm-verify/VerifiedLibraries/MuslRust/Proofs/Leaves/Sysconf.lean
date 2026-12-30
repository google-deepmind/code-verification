/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.SysconfDecomp

/-!
# MuslRust `sysconf(_SC_PAGESIZE)` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf`)

Verifies `sysconfAtom` against `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc` (`_SC_PAGESIZE = 30`,
reading `values_4486Atom` and `[__libc + 0x30] = 4096`) via ProofLib V5 (`MidProg`, `NoTpidr`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Generated.SysconfDecomp

private theorem values_4486_bytes_len : values_4486Atom.bytes.length = values_4486Atom.size := by
  decide +kernel

private theorem values_4486_entry30 :
    (values_4486Atom.bytes.drop 60).take 2 = leBytes16 0xff04#16 := by
  decide +kernel

private def sysconfPagesizeV4Spec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ name : BitVec 64,
      ⌜args = [.int .w64 name] ∧ name.truncate 32 = 30#32⌝ ∗
      ptsToU16 (pl.atomAddr values_4486AtomId + 60#64) .discarded 0xff04#16 ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64
  post := fun _ rets =>
    ⌜rets = [.int .w64 4096#64]⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64

private def sysconfEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s =>
      if s = 0 then pl.atomAddr values_4486AtomId
      else if s = 1 then pl.symAddr "__libc"
      else if s = 2 then pl.atomAddr sysconfAtom.id
      else 0#64)
    sysconf_ccTable

private def sysconfProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := sysconf_l2, cc := 0 }

private theorem wp_sysconf_pagesize (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) (args : List Val) :
    (sysconfPagesizeV4Spec pl dqLibc).pre args ⊢
      wpProgCall arm64V4Arch .erased sysconfProg (sysconfEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 2 0 args ((sysconfPagesizeV4Spec pl dqLibc).post args) := by
  dsimp only [sysconfPagesizeV4Spec]
  refine sepExists_elim fun name => pure_sepConj_elim_left fun ⟨hargs, hname⟩ => ?_
  subst hargs
  prog_inline
  intro ab _
  prog_steps_block
  rw [hname]
  simp only [show ((250#32).ult 30#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hname]
  change (ptsToU16 (pl.atomAddr values_4486AtomId + 60#64) .discarded 0xff04#16 ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64) ⊢ _
  have hOff60 : (BitVec.signExtend 64 30#32 <<< 1) = 60#64 := rfl
  have hSym0 : (progArch arm64V4Arch .erased sysconfProg (sysconfEnvCtx pl) { tlsBase := 0#64 }
      (fun out _ => onExit out)).symAddr (sysconfEnvCtx pl) 0 = pl.atomAddr values_4486AtomId := rfl
  rw [hSym0, hOff60]
  repeat (prog_steps_block; split <;> first | (exfalso; rename_i h; revert h; decide) | skip)
  prog_steps
  refine Entails.trans (sepConj_elim_right _ _) ?_
  exact pure_sepConj_intro_left rfl (Entails.refl _)

private def sysconfPagesizeWithTableSpec (pl : LinkPlacement) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 400
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 30#32⌝ ∗
    ptsToU16 (pl.atomAddr values_4486AtomId + 60#64) .discarded 0xff04#16 ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 4096#64⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64

public section

/-- `sysconfAtom` satisfies `sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc`. -/
theorem sysconf_pagesize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr sysconfAtom.id)
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  let ctx := CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl
  have hVen : ctx ⊢ AtomLiveVeneersLoaded sysconfAtom sysconf_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    have hnone : ∀ r ∈ sysconfAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset sysconf_hints r.offset → False := by
      unfold isLiveAtomOffset; decide
    exact False.elim (hnone r hr hkind hlive)
  have hOkV4 := abiCallOk_of_singleMidFn_noTpidr
    (ext := sysconfEnvCtx pl) (stackOf := fun _ => 400) (sym := 2) (ccId := 0)
    (spec := sysconfPagesizeV4Spec pl dqLibc)
    (fun _ _ _ _ _ hCall => nomatch hCall)
    rfl (by change some (CallSig.c 1 1 400 .sysv) = some _; rfl)
    (fun envCtx hSym _ _ _ =>
      have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit sysconfAtom pl ctx
        sysconf_ccTable sysconf_cc sysconf_hints sysconf_l1 envCtx
        rfl (fun _ h => h) (by decide) (sepConj_elim_left _ _) hVen sysconf_atom_ok
        (fun d _ _ _ hd _ _ _ => by simp [sysconf_hints] at hd)
        (hSyms := fun d hd => by
          simp only [sysconf_hints, List.mem_singleton] at hd
          subst hd
          rw [hSym]
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, sysconfEnvCtx, Arm64EnvCtx.empty])
        (hDataRefs := fun d hd => by
          simp only [sysconf_hints, List.mem_singleton] at hd
          subst hd
          rw [hSym]
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, sysconfEnvCtx, Arm64EnvCtx.empty])
      Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := sysconf_l2) (fnLo := sysconf_l1)
        (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
        (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
          (inferInstance : SepPersistent ctx) sysconf_l1 ProofLib.V4.L2.L2Hints.default
          (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
          (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
        hLower1)
    (wp_sysconf_pagesize onExit pl dqLibc)
  have hOk : AbiCallOk onExit (pl.atomAddr sysconfAtom.id) ctx
      (sysconfPagesizeWithTableSpec pl dqLibc) := by
    refine AbiCallOk.conseq (Nat.le_refl 400) ?_ ?_ hOkV4
    · intro rb
      dsimp only [sysconfPagesizeWithTableSpec, sysconfPagesizeV4Spec, readCallConvArgs, sysconf_cc,
        Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun hname => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb.x0)
      exact pure_sepConj_intro_left ⟨rfl, hname⟩ (Entails.refl _)
    · intro _ rb'
      dsimp only [sysconfPagesizeWithTableSpec, sysconfPagesizeV4Spec, readCallConvRets, sysconf_cc,
        Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 4096#64 := by
        have h := List.cons.inj hret
        exact Val.int.inj h.1 |>.2 |> eq_of_heq
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  have hslice : RODataAtomLoaded values_4486Atom pl ⊢
      ptsToU16 (pl.atomAddr values_4486AtomId + 60#64) .discarded 0xff04#16 := by
    have hs := roDataAtomLoaded_extract_slice (atom := values_4486Atom) (pl := pl)
      (off := 60) (len := 2) (by decide) rfl values_4486_bytes_len
    rw [values_4486_entry30] at hs
    exact hs
  have hdup : RODataAtomLoaded values_4486Atom pl ⊢
      RODataAtomLoaded values_4486Atom pl ∗
      ptsToU16 (pl.atomAddr values_4486AtomId + 60#64) .discarded 0xff04#16 :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hslice)
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  dsimp only [ctx, sysconfPagesizeSpec, sysconfPagesizeWithTableSpec]
  refine Entails.trans
    (sepConj_mono_left _ (sepConj_mono_right _ hdup)) ?_
  sep_perm

@[fn_spec "sysconf"]
theorem sysconf_pagesize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "sysconf" = pl.atomAddr sysconfAtom.id) :
    AbiCallOk onExit (pl.symAddr "sysconf")
      (CodeAtomLoaded sysconfAtom pl ∗ RODataAtomLoaded values_4486Atom pl)
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact sysconf_pagesize_atom_ok onExit pl dqLibc

end -- public section

end VerifiedLibraries.MuslRust
