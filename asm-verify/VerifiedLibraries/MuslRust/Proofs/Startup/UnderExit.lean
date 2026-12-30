/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64

/-!
# MuslRust `_Exit` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit`)

Verifies GCC-compiled `exitAtom` (`_Exit`: `sxtw x1, w0; mov x8, #94; mov x0, x1; svc #0`) directly
via `step_atom_pure_noReloc` and `Reaches.step_sys_exit_group` (`SYS_exit_group = 94`, requiring no
`singleThreadMode`), providing both a direct `Reaches` theorem (`under_exit_reaches`, without
requiring 16-byte stack alignment) for arbitrary continuations `post` and a non-returning
`@[fn_spec "_Exit"]` `AbiCallOk` contract (`under_exit_sym_ok`) with `post := fun _ _ => ⌜False⌝`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem sxtw_sbfm31 (dst x : BitVec 64) :
    AsmCore.evalBitfield .W64 .SBFM dst x 0 31 = (x.truncate 32).signExtend 64 := by
  simpa [BitVec.truncate_eq_setWidth] using
    AtomSep.BV.evalBitfield_W64_SBFM_sbfx_zero dst x 31 32 (by omega) rfl

public section

/-- Non-returning AAPCS64 contract for `_Exit(status)`: consumes the process output streams and
    filesystem state together with the pure `onExit` obligation for `(rb.x0.truncate 32).signExtend 64`,
    establishing `post := fun _ _ => ⌜False⌝`. -/
@[expose] def underExitSpec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dq entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames underExitSpec

/-- `exitAtom` (`_Exit`) terminates the process via `SYS_exit_group` with exit code
    `(rb.x0.truncate 32).signExtend 64`, establishing `Reaches` for any `post`. -/
theorem under_exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded exitAtom pl)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dq entries ∗ R)
      post := by
  have hpc0 : pl.atomAddr exitAtom.id = pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  -- Step 1 (+0x00): `sxtw x1, w0`
  let x1' := (rb.x0.truncate 32).signExtend 64
  let rb1 : MachineRegs := { rb with x1 := x1' }
  have hpc4 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 0)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 0) =
      some (.bitfield .W64 .SBFM (.gpr 1#5) (.gpr 0#5) 0 31))
    (by
      change some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 + 4#64,
        rb.writeReg64 (.gpr 1#5)
          (AsmCore.evalBitfield .W64 .SBFM (rb.readReg64 (.gpr 1#5)) (rb.readReg64 (.gpr 0#5)) 0 31)) =
        some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 4, rb1)
      rw [hpc4]
      have hbf : AsmCore.evalBitfield .W64 .SBFM (rb.readReg64 (.gpr 1#5)) (rb.readReg64 (.gpr 0#5)) 0 31 = x1' :=
        sxtw_sbfm31 rb.x1 rb.x0
      rw [hbf]; rfl) ?_
  -- Step 2 (+0x04): `mov x8, #94`
  let rb2 : MachineRegs := { rb1 with x8 := 94#64 }
  have hpc8 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 8 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 4)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 4) =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))
    (by
      change some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 + 4#64,
        rb1.writeReg64 (.gpr 8#5) (BitVec.zeroExtend 64 94#16)) =
        some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 8, rb2)
      rw [hpc8]; rfl) ?_
  -- Step 3 (+0x08): `mov x0, x1`
  let rb3 : MachineRegs := { rb2 with x0 := x1' }
  have hpc12 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 8 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 12 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 8)
    (nextPc := pl.atomAddr exitAtom.id + BitVec.ofNat 64 12) (rb' := rb3)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 8) =
      some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0))
    (by
      dsimp only [evalPureInstr?, evalLogicalShiftPure, Arm64.shiftVal, evalLogicalPure,
        applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        MachineRegs.writeReg64]
      rw [hpc12]
      have hShift : x1' <<< 0 = x1' := by bv_omega
      have hOr : 0#64 ||| x1' = x1' := by simp
      change some (pl.atomAddr exitAtom.id + 12#64, { rb2 with x0 := 0#64 ||| (x1' <<< 0) }) =
        some (pl.atomAddr exitAtom.id + 12#64, rb3)
      rw [hShift, hOr]) ?_
  -- Step 4 (+0x0c): `svc #0` (`SYS_exit_group`)
  have hw3 := codeAtomLoaded_word_noReloc (atom := exitAtom) (pl := pl) (off := 12)
    (by decide) (by decide) (by decide) (by decide)
  have hsvcWord : word32OfBytesLE exitAtom.bytes 12 = svc0InstrWord := by decide
  rw [hsvcWord] at hw3
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hctx (Entails.trans hw3 (sepConj_elim_left _ _))))
    fun hAl3 => ?_
  have hStep := Reaches.step_sys_exit_group (onExit := onExit)
    (pc := pl.atomAddr exitAtom.id + BitVec.ofNat 64 12) (rb := rb3)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    post hAl3 rfl hexit
  have hFramed := Reaches.frame (R := R) hStep
  refine Reaches.conseq ?_ (fun _ => sepConj_elim_left _ _) hFramed
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hctx (Entails.trans hw3 (sepConj_elim_right _ _)))) ?_
  sep_perm

/-- `exitAtom` satisfies the non-returning `underExitSpec`. -/
theorem under_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr exitAtom.id)
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  intro rb cap _ _
  dsimp only [underExitSpec]
  refine Reaches.mono_pre
    (P' := ⌜∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
                 signal := none, stdout := outBytes, stderr := errBytes, fs := fs }⌝ ∗
      (CodeAtomLoaded exitAtom pl ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dq entries ∗ StackBelow rb.sp cap))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hexit => ?_
  exact under_exit_reaches (R := StackBelow rb.sp cap) Entails.rfl hexit

@[fn_spec "_Exit"]
theorem under_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "_Exit" = pl.atomAddr exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_Exit")
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact under_exit_atom_ok onExit pl outBytes errBytes dq entries

end -- public section

end VerifiedLibraries.MuslRust
