/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Syscalls.Atoms
public import VerifiedLibraries.Musl.Proofs.Syscalls.Defs

import ProofLib.Arm64.V5
import ProofLib.Arm64.Logic.SyscallsFs
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.SyscallsGetrandomV4
import VerifiedLibraries.Musl.Generated.SyscallCpV4
import VerifiedLibraries.Musl.Proofs.SyscallRet

/-!
# Verification of `syscall(SYS_getrandom)` & `getrandom` (`VerifiedLibraries.Musl.Proofs.Syscalls.Getrandom`)

Verifies both Zig 0.17.1 / musl 1.2.5 `SYS_getrandom` (`278`) wrappers:
1. `getrandomCanonAtom` (`52` B, `13` insns, `2` relocs to `__syscall_cp`, `__syscall_ret`):
   **ProofLib V5 Tier 0 (`MidProg`)** over `Generated.SyscallsGetrandomV4` (and turnkey end-to-end
   bundles composing `syscall_cpAtom`, `syscall_cp_cAtom`, and `syscall_retAtom`).
2. `syscallCanonAtom` (`400` B, `100` insns, `1` reloc to `__syscall_ret`, raw `SVC #0`):
   placement-generic symbolic-execution proofs (`syscall_getrandom_{uninit,init,zero}_{atom,sym,codeAtom,codeAtom_sym}_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.SyscallsGetrandomV4
open VerifiedLibraries.Musl.Generated.SyscallCpV4

/-! ## 1. Shared `SYS_getrandom` Helpers -/

private theorem trunc32_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_lt_syscallErrThreshold_of_le_maxRw {n : BitVec 64}
    (h : n.toNat ≤ MAX_RW_COUNT) : n < Pure.syscallErrThreshold := by
  change n.toNat < Pure.syscallErrThreshold.toNat
  have hM : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hT : Pure.syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  omega

private def sccpGetrandomPreFn (buf buflen : BitVec 64) (flags : BitVec 32) (preSys : SepProp) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x0 = SYS_GETRANDOM ∧ x1 = buf ∧ x2 = buflen ∧
        x3 = flags.zeroExtend 64 ∧ x4 = 0#64 ∧ x5 = 0#64 ∧ x6 = 0#64⌝ ∗ preSys
  | _ => ⌜False⌝

private def sccpGetrandomPostFn (rawRet : BitVec 64) (postSys : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = rawRet⌝ ∗ postSys
  | _, _ => ⌜False⌝

private def syscallRetOkPreFn : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 < Pure.syscallErrThreshold⌝
  | _ => ⌜False⌝

private def syscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

/-! ## 2. ProofLib V5 (`MidProg`) Proofs for `getrandomCanonAtom` -/

public section

section RawGetrandom
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
  (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
  (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)

/-- Placement-generic ProofLib V5 (`MidProg`) proof of `getrandomCanonAtom` parameterized by
    arbitrary `__syscall_cp` and non-error `__syscall_ret` (`syscallRetOkSpec`) contracts. -/
theorem getrandom_raw_atom_ok
    (hCode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr getrandomCanonAtom.id) ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) := by
  have hVen : ctx ⊢ AtomVeneersLoaded getrandomCanonAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [getrandomCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven28; exact hven30
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp"
    | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr getrandomCanonAtom.id
  let stackOf : SymId → Nat
    | 0 => sccpStack
    | 1 => 0
    | _ => 16 + sccpStack
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpGetrandomPreFn buf buflen flags preSys) (sccpGetrandomPostFn rawRet postSys)
  let retV4 := mkV4GprSpec 2 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr syscallsGetrandom_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr syscallsGetrandom_ccTable stackOf)
        rfl (Nat.le_refl sccpStack) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcp)
      rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hret
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := syscallsGetrandom_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine (syscallsGetrandom_lowerSoundWith onExit pl ctx envCtx sccpStack
      (fun d => if d.sym == 0 then sccpStack else 0) hCode hVen ?_ ?_).forget
    · intro d hd
      simp only [syscallsGetrandom_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl; exact Nat.le_refl _; exact Nat.zero_le _
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [syscallsGetrandom_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
      · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    (abiSpec := getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) hLinked rfl
    (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜x0 = buf ∧ x1 = buflen ∧ x2.truncate 32 = flags ∧ rawRet < Pure.syscallErrThreshold⌝ ∗ preSys
      | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = rawRet⌝ ∗ postSys | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals, getrandomRawSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, getrandomRawSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hlt⟩ => ?_)
  rcases hx0 with rfl; rcases hx1 with rfl
  prog_inline; intro ab _; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpGetrandomPreFn x0 x1 flags preSys) (postFn := sccpGetrandomPostFn rawRet postSys)
    (xs := [SYS_GETRANDOM, x0, x1, (x2.truncate 32).zeroExtend 64, 0#64, 0#64, 0#64]) (F := emp)
    (by decide)
    (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet, SYS_GETRANDOM]) rfl ?_ ?_
  · rw [hx2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))
  · intro r0
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
    rcases hr0 with rfl; prog_steps
    refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn) (xs := [r0]) (F := postSys)
      (by decide)
      (Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl (pure_sepConj_intro_left hlt (Entails.refl _)) ?_
    intro r1; refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
    dsimp only [matchGprList]; exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Symbol-addressed parameterized ProofLib V5 proof of `getrandomCanonAtom`. -/
theorem getrandom_raw_sym_ok
    (hsym : pl.symAddr "getrandom" = pl.atomAddr getrandomCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_raw_atom_ok pl ctx sccpStack buf buflen flags preSys rawRet postSys
      hCode hven28 hven30 hcp hret)

/-- Template-transported parameterized ProofLib V5 proof of `getrandom` for any matching `CodeAtom`. -/
theorem getrandom_raw_codeAtom_ok {atom : CodeAtom}
    (hMatch : matchesGetrandom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) := by
  have hCode' := Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  exact getrandom_raw_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx sccpStack buf buflen flags
    preSys rawRet postSys hCode' hven28 hven30 hcp hret

/-- Symbol-addressed template-transported parameterized ProofLib V5 proof of `getrandom`. -/
theorem getrandom_raw_codeAtom_sym_ok {atom : CodeAtom}
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesGetrandom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_raw_codeAtom_ok pl ctx sccpStack buf buflen flags preSys rawRet postSys
      hMatch hCode hven28 hven30 hcp hret)

end RawGetrandom

end

/-! ## 3. Concrete `SYS_getrandom` Proofs for `__syscall_cp_c`, `__syscall_cp`, & `getrandom` -/

private theorem syscall_cp_c_svc_word {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl) :
    ctx ⊢ codeAt (pl.atomAddr syscall_cp_cAtom.id + 0x1c#64) (leBytes32 svc0InstrWord) := by
  have h1 := codeAtomLoaded_word_noReloc (atom := syscall_cp_cAtom) (pl := pl) (off := 0x1c)
    (by decide) (by decide) (by decide) (by decide)
  rw [show word32OfBytesLE syscall_cp_cAtom.bytes 0x1c = svc0InstrWord by decide] at h1
  exact Entails.trans (Entails.trans hcode h1) (sepConj_elim_right _ _)

private theorem with_sccp_align1c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcont : (pl.atomAddr syscall_cp_cAtom.id + 0x1c#64).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  apply Reaches.assert_pure
    (Entails.trans (sepConj_elim_left ctx R)
      (Entails.trans hcode (codeAtomLoaded_bounds syscall_cp_cAtom pl)))
  intro hb
  have hal4 : (pl.atomAddr syscall_cp_cAtom.id).toNat % 4 = 0 := hb.2.1
  exact hcont (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem sccp_pc_step (base : BitVec 64) :
    (base + 0x1c#64) + 4#64 = base + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem syscall_cp_of_cp_c_getrandom_core {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hCpC : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys)) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id) ctx
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) := by
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [syscall_cpAtom, List.mem_singleton] at hr; subst hr; exact hven
  have hCpCSym : AbiCallOk onExit (pl.symAddr "__syscall_cp_c") ctx
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) :=
    AbiCallOk.of_sym_eq hsym_c hCpC
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp_c" | _ => pl.atomAddr syscall_cpAtom.id
  let stackOf : SymId → Nat := fun _ => 0
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpGetrandomPreFn buf buflen flags preSys) (sccpGetrandomPostFn rawRet postSys)
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr syscallCp_ccTable).withCall 0 1 sccpV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr syscallCp_ccTable stackOf)
      rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCpCSym
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := syscallCp_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine syscallCp_lowerSound onExit pl ctx envCtx hcode_cp hVen ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [syscallCp_hints, List.mem_singleton] at hMem; subst hMem
    have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp_c") (V4CallSpec.toCallSpec sig spec) at hFn
    exact ⟨by simp [LinkPlacement.isUndefWeakTarget, hndef], by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 7) (nRets := 1)
    (abiSpec := sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) hLinked rfl (Nat.le_refl 0)
    (sccpGetrandomPreFn buf buflen flags preSys) (sccpGetrandomPostFn rawRet postSys)
    (fun _ => by dsimp only [aapcs64GprVals, sccpGetrandomSpec, sccpGetrandomPreFn]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, sccpGetrandomSpec, sccpGetrandomPostFn]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpGetrandomPreFn buf buflen flags preSys) (postFn := sccpGetrandomPostFn rawRet postSys)
    (xs := [x0, x1, x2, x3, x4, x5, x6]) (F := emp) (by decide)
    (Arm64EnvCtx.withCall_self _ _ _ _) (by rfl) rfl (Entails.of_eq (sepConj_emp _).symm) ?_
  intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  dsimp only [matchGprList, sccpGetrandomPostFn]; exact Entails.refl _

public section

/-- Proof of `syscall_cp_cAtom` (`sccp`) for `SYS_getrandom` into an uninitialized buffer. -/
theorem syscall_cp_c_getrandom_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (buf buflen : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (sccpGetrandomUninitSpec buf buflen flags) := by
  sym_open_inv as ⟨hnr, hx1, hx2, hx3, _, _, _, hmask, hexcl, hpos, hmax⟩
  sym_steps
  apply with_sccp_align1c hcode; intro hal
  have hsvc := syscall_cp_c_svc_word hcode
  sym_frame_keep [ptsToUninit buf] as Rframe
  have hpts_rw : ptsToUninit buf buflen.toNat = ptsToUninit rb0.x1 rb0.x2.toNat := by
    rw [hx1, hx2]
  rw [hpts_rw]
  apply Reaches.step_sys_getrandom_uninit_in_ctx hsvc hal hnr
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hmask)
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hexcl)
    (by dsimp only; rw [hx2]; exact hmax)
    (by dsimp only; rw [hx2]; exact hpos)
  intro bs hbs
  rw [hx1, hx2] at hbs ⊢
  rw [sccp_pc_step]
  dsimp only [Rframe]
  norm_regs
  sym_steps
  sym_pack_post [bs]

/-- Proof of `syscall_cp_cAtom` (`sccp`) for `SYS_getrandom` overwriting an initialized buffer. -/
theorem syscall_cp_c_getrandom_init_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (sccpGetrandomInitSpec buf buflen flags oldBs) := by
  sym_open_inv as ⟨hnr, hx1, hx2, hx3, _, _, _, hmask, hexcl, hpos, hmax, hold⟩
  sym_steps
  apply with_sccp_align1c hcode; intro hal
  have hsvc := syscall_cp_c_svc_word hcode
  sym_frame_keep [ptsTo buf] as Rframe
  have hpts_rw : ptsTo buf .full oldBs = ptsTo rb0.x1 .full oldBs := by rw [hx1]
  rw [hpts_rw]
  apply Reaches.step_sys_getrandom_in_ctx hsvc hal hnr
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hmask)
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hexcl)
    (by dsimp only; rw [hx2]; exact hmax)
    (by dsimp only; rw [hx2]; exact hold)
    (by dsimp only; rw [hx2]; exact hpos)
  intro bs hbs
  rw [hx1, hx2] at hbs ⊢
  rw [sccp_pc_step]
  dsimp only [Rframe]
  norm_regs
  sym_steps
  sym_pack_post [bs]

/-- Proof of `syscall_cp_cAtom` (`sccp`) for `SYS_getrandom` with `buflen = 0`. -/
theorem syscall_cp_c_getrandom_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (buf : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (sccpGetrandomZeroSpec buf flags) := by
  sym_open_inv as ⟨hnr, hx1, hx2, hx3, _, _, _, hmask, hexcl, hva⟩
  sym_steps
  apply with_sccp_align1c hcode; intro hal
  have hsvc := syscall_cp_c_svc_word hcode
  apply Reaches.step_sys_getrandom_zero_in_ctx hsvc hal hnr
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hmask)
    (by dsimp only; rw [hx3, trunc32_zext64_32]; exact hexcl)
    (by dsimp only; exact hx2) (by dsimp only; rw [hx1]; exact hva)
  rw [sccp_pc_step]
  norm_regs
  sym_steps
  sym_ret

/-- End-to-end ProofLib V5 proof of `getrandomCanonAtom` (uninit buffer) over `syscall_cpAtom` +
    `syscall_cp_cAtom` + `syscall_retAtom`. -/
theorem getrandom_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr getrandomCanonAtom.id) ctx
      (getrandomUninitSpec buf buflen flags) := by
  have hcp := AbiCallOk.of_sym_eq hsym_cp
    (syscall_cp_of_cp_c_getrandom_core (onExit := onExit) buf buflen flags _ buflen _ hcode_cp
      hsym_cpc hndef_cpc hven_cp
      (syscall_cp_c_getrandom_uninit_atom_ok hcode_cpc buf buflen flags))
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.of_sym_eq hsym_ret (AbiCallOk.mono_ctx hcode_ret (syscall_ret_ok_fast onExit pl))
  have hRaw := getrandom_raw_atom_ok pl ctx 0 buf buflen flags _ buflen _ hcode hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_)
    (fun _ _ => by dsimp only [getrandomUninitSpec, getrandomRawSpec]; exact Entails.refl _) hRaw
  dsimp only [getrandomUninitSpec, getrandomRawSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hmax⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hmax⟩
    (pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hmax⟩ (Entails.refl _))

/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandomCanonAtom` (uninit buffer). -/
theorem getrandom_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr getrandomCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomUninitSpec buf buflen flags) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_uninit_atom_ok hcode hcode_cp hcode_cpc hcode_ret hsym_cp hsym_cpc hsym_ret
      hndef_cpc hven_cp hven28 hven30 buf buflen flags)

/-- End-to-end ProofLib V5 proof of `getrandomCanonAtom` (initialized buffer). -/
theorem getrandom_init_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr getrandomCanonAtom.id) ctx
      (getrandomInitSpec buf buflen flags oldBs) := by
  have hcp := AbiCallOk.of_sym_eq hsym_cp
    (syscall_cp_of_cp_c_getrandom_core (onExit := onExit) buf buflen flags _ buflen _ hcode_cp
      hsym_cpc hndef_cpc hven_cp
      (syscall_cp_c_getrandom_init_atom_ok hcode_cpc buf buflen flags oldBs))
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.of_sym_eq hsym_ret (AbiCallOk.mono_ctx hcode_ret (syscall_ret_ok_fast onExit pl))
  have hRaw := getrandom_raw_atom_ok pl ctx 0 buf buflen flags _ buflen _ hcode hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_)
    (fun _ _ => by dsimp only [getrandomInitSpec, getrandomRawSpec]; exact Entails.refl _) hRaw
  dsimp only [getrandomInitSpec, getrandomRawSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hmax, hold⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hmax⟩
    (pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hmax, hold⟩ (Entails.refl _))

/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandomCanonAtom` (initialized buffer). -/
theorem getrandom_init_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr getrandomCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomInitSpec buf buflen flags oldBs) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_init_atom_ok hcode hcode_cp hcode_cpc hcode_ret hsym_cp hsym_cpc hsym_ret
      hndef_cpc hven_cp hven28 hven30 buf buflen flags oldBs)

/-- End-to-end ProofLib V5 proof of `getrandomCanonAtom` (`buflen = 0`). -/
theorem getrandom_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr getrandomCanonAtom.id) ctx (getrandomZeroSpec buf flags) := by
  have hcp := AbiCallOk.of_sym_eq hsym_cp
    (syscall_cp_of_cp_c_getrandom_core (onExit := onExit) buf 0#64 flags _ 0#64 emp hcode_cp
      hsym_cpc hndef_cpc hven_cp
      (syscall_cp_c_getrandom_zero_atom_ok hcode_cpc buf flags))
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.of_sym_eq hsym_ret (AbiCallOk.mono_ctx hcode_ret (syscall_ret_ok_fast onExit pl))
  have hRaw := getrandom_raw_atom_ok pl ctx 0 buf 0#64 flags _ 0#64 emp hcode hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_) (fun _ _ => Entails.of_eq (sepConj_emp _)) hRaw
  dsimp only [getrandomZeroSpec, getrandomRawSpec]
  refine pure_elim fun ⟨hx0, hx1, hx2, hmask, hexcl, hva⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, by decide⟩ (pure_intro ⟨hmask, hexcl, hva⟩)

/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandomCanonAtom` (`buflen = 0`). -/
theorem getrandom_zero_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr getrandomCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded getrandomCanonAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cpc : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hndef_cpc : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven28 : pl.veneerAt getrandomCanonAtom.id 0x28 = none)
    (hven30 : pl.veneerAt getrandomCanonAtom.id 0x30 = none)
    (buf : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomZeroSpec buf flags) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_zero_atom_ok hcode hcode_cp hcode_cpc hcode_ret hsym_cp hsym_cpc hsym_ret
      hndef_cpc hven_cp hven28 hven30 buf flags)

/-- Template-transported ProofLib V5 proof of `getrandom` (uninit buffer) for any matching `CodeAtom`. -/
theorem getrandom_uninit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomUninitSpec buf buflen flags))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (getrandomUninitSpec buf buflen flags) := by
  have hRaw := getrandom_raw_codeAtom_ok pl ctx 0 buf buflen flags _ buflen _ hMatch hcode
    hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_)
    (fun _ _ => by dsimp only [getrandomUninitSpec, getrandomRawSpec]; exact Entails.refl _) hRaw
  dsimp only [getrandomUninitSpec, getrandomRawSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hmax⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hmax⟩
    (pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hmax⟩ (Entails.refl _))

/-- Symbol-addressed template-transported ProofLib V5 proof of `getrandom` (uninit buffer). -/
theorem getrandom_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomUninitSpec buf buflen flags))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomUninitSpec buf buflen flags) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_uninit_codeAtom_ok hMatch hcode hven28 hven30 buf buflen flags hcp hret)

/-- Template-transported ProofLib V5 proof of `getrandom` (initialized buffer). -/
theorem getrandom_init_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8))
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomInitSpec buf buflen flags oldBs))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (getrandomInitSpec buf buflen flags oldBs) := by
  have hRaw := getrandom_raw_codeAtom_ok pl ctx 0 buf buflen flags _ buflen _ hMatch hcode
    hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_)
    (fun _ _ => by dsimp only [getrandomInitSpec, getrandomRawSpec]; exact Entails.refl _) hRaw
  dsimp only [getrandomInitSpec, getrandomRawSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hmax, hold⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hmax⟩
    (pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hmax, hold⟩ (Entails.refl _))

/-- Symbol-addressed template-transported ProofLib V5 proof of `getrandom` (initialized buffer). -/
theorem getrandom_init_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8))
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomInitSpec buf buflen flags oldBs))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomInitSpec buf buflen flags oldBs) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_init_codeAtom_ok hMatch hcode hven28 hven30 buf buflen flags oldBs hcp hret)

/-- Template-transported ProofLib V5 proof of `getrandom` (`buflen = 0`). -/
theorem getrandom_zero_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf : BitVec 64) (flags : BitVec 32)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomZeroSpec buf flags))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (getrandomZeroSpec buf flags) := by
  have hRaw := getrandom_raw_codeAtom_ok pl ctx 0 buf 0#64 flags _ 0#64 emp hMatch hcode
    hven28 hven30 hcp hret
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_)
    (fun _ _ => Entails.of_eq (sepConj_emp _)) hRaw
  dsimp only [getrandomZeroSpec, getrandomRawSpec]
  refine pure_elim fun ⟨hx0, hx1, hx2, hmask, hexcl, hva⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, by decide⟩ (pure_intro ⟨hmask, hexcl, hva⟩)

/-- Symbol-addressed template-transported ProofLib V5 proof of `getrandom` (`buflen = 0`). -/
theorem getrandom_zero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesGetrandom atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none)
    (hven30 : pl.veneerAt atom.id 0x30 = none)
    (buf : BitVec 64) (flags : BitVec 32)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomZeroSpec buf flags))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx (getrandomZeroSpec buf flags) :=
  AbiCallOk.of_sym_eq hsym
    (getrandom_zero_codeAtom_ok hMatch hcode hven28 hven30 buf flags hcp hret)

end

/-! ## 4. Variadic `syscall(SYS_getrandom, ...)` Proofs (`syscallCanonAtom`) -/

private theorem syscall_svc_word {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl) :
    ctx ⊢ codeAt (pl.atomAddr syscallCanonAtom.id + 0x17c#64) (leBytes32 svc0InstrWord) := by
  have h1 := codeAtomLoaded_word_noReloc (atom := syscallCanonAtom) (pl := pl) (off := 0x17c)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show word32OfBytesLE syscallCanonAtom.bytes 0x17c = svc0InstrWord by decide +kernel] at h1
  exact Entails.trans (Entails.trans hcode h1) (sepConj_elim_right _ _)

private theorem with_syscall_align17c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hcont : (pl.atomAddr syscallCanonAtom.id + 0x17c#64).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  apply Reaches.assert_pure
    (Entails.trans (sepConj_elim_left ctx R)
      (Entails.trans hcode (codeAtomLoaded_bounds syscallCanonAtom pl)))
  intro hb
  have hal4 : (pl.atomAddr syscallCanonAtom.id).toNat % 4 = 0 := hb.2.1
  exact hcont (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem syscall_pc_step (base : BitVec 64) :
    (base + 0x17c#64) + 4#64 = base + 0x180#64 := by
  rw [BitVec.add_assoc]; rfl

public section

/-- Placement-generic proof of `syscallCanonAtom` for `syscall(SYS_getrandom, bufPtr, len, flags)`
    into an uninitialized buffer. -/
theorem syscall_getrandom_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (len : Nat) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscallCanonAtom.id) ctx
      (syscallGetrandomUninitSpec bufPtr len flags) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hpos, hmax, hmask, hexcl⟩
  sym_stack_alloc 240
  sym_steps to 0x17c
  apply with_syscall_align17c hcode; intro hal
  have hsvc := syscall_svc_word hcode
  have hlen_lt : len < 2 ^ 64 := by unfold MAX_RW_COUNT at hmax; omega
  have hlen_eq : rb0.x2.toNat = len := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  sym_frame_keep [ptsToUninit bufPtr] as Rframe
  have hpts_rw : ptsToUninit bufPtr len = ptsToUninit rb0.x1 rb0.x2.toNat := by
    rw [hx1, hlen_eq]
  rw [hpts_rw]
  apply Reaches.step_sys_getrandom_uninit_in_ctx hsvc hal hx0
    (by rw [hx3]; exact hmask) (by rw [hx3]; exact hexcl)
    (by rw [hlen_eq]; exact hmax) (by rw [hlen_eq]; exact hpos)
  intro bs hblen
  rw [hlen_eq] at hblen
  rw [syscall_pc_step]
  dsimp only [Rframe]
  norm_regs
  have hlt_thresh : rb0.x2 < Pure.syscallErrThreshold :=
    bv64_lt_syscallErrThreshold_of_le_maxRw (by rw [hlen_eq]; exact hmax)
  sym_call hret
  sym_open_inv as ⟨hret_eq⟩
  sym_steps
  sym_stack_free
  rw [hx1]
  sym_pack_post [bs]
  · rw [hret_eq, hx2]

/-- Symbol-addressed proof of `syscallCanonAtom` for `SYS_getrandom` (uninit buffer). -/
theorem syscall_getrandom_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr syscallCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (len : Nat) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomUninitSpec bufPtr len flags) :=
  AbiCallOk.of_sym_eq hsym (syscall_getrandom_uninit_atom_ok hcode hven hret bufPtr len flags)

/-- Template-transported proof of `syscall(SYS_getrandom, ...)` (uninit buffer). -/
theorem syscall_getrandom_uninit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (len : Nat) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (syscallGetrandomUninitSpec bufPtr len flags) :=
  syscall_getrandom_uninit_atom_ok (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven hret bufPtr len flags

/-- Symbol-addressed template-transported proof of `syscall(SYS_getrandom, ...)` (uninit buffer). -/
theorem syscall_getrandom_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr atom.id)
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (len : Nat) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomUninitSpec bufPtr len flags) :=
  AbiCallOk.of_sym_eq hsym
    (syscall_getrandom_uninit_codeAtom_ok hMatch hcode hven hret bufPtr len flags)

/-- Placement-generic proof of `syscallCanonAtom` for `syscall(SYS_getrandom, bufPtr, len, flags)`
    overwriting an initialized buffer. -/
theorem syscall_getrandom_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscallCanonAtom.id) ctx
      (syscallGetrandomSpec bufPtr oldBytes flags) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hpos, hmax, hmask, hexcl⟩
  sym_stack_alloc 240
  sym_steps to 0x17c
  apply with_syscall_align17c hcode; intro hal
  have hsvc := syscall_svc_word hcode
  have hlen_lt : oldBytes.length < 2 ^ 64 := by unfold MAX_RW_COUNT at hmax; omega
  have hlen_eq : rb0.x2.toNat = oldBytes.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  sym_frame_keep [ptsTo bufPtr] as Rframe
  have hpts_rw : ptsTo bufPtr .full oldBytes = ptsTo rb0.x1 .full oldBytes := by rw [hx1]
  rw [hpts_rw]
  apply Reaches.step_sys_getrandom_in_ctx hsvc hal hx0
    (by rw [hx3]; exact hmask) (by rw [hx3]; exact hexcl)
    (by rw [hlen_eq]; exact hmax) (by rw [hlen_eq]) (by rw [hlen_eq]; exact hpos)
  intro bs hblen
  rw [hlen_eq] at hblen
  rw [syscall_pc_step]
  dsimp only [Rframe]
  norm_regs
  have hlt_thresh : rb0.x2 < Pure.syscallErrThreshold :=
    bv64_lt_syscallErrThreshold_of_le_maxRw (by rw [hlen_eq]; exact hmax)
  sym_call hret
  sym_open_inv as ⟨hret_eq⟩
  sym_steps
  sym_stack_free
  rw [hx1]
  sym_pack_post [bs]
  · rw [hret_eq, hx2]

/-- Symbol-addressed proof of `syscallCanonAtom` for `SYS_getrandom` (initialized buffer). -/
theorem syscall_getrandom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr syscallCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomSpec bufPtr oldBytes flags) :=
  AbiCallOk.of_sym_eq hsym (syscall_getrandom_atom_ok hcode hven hret bufPtr oldBytes flags)

/-- Template-transported proof of `syscall(SYS_getrandom, ...)` (initialized buffer). -/
theorem syscall_getrandom_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (syscallGetrandomSpec bufPtr oldBytes flags) :=
  syscall_getrandom_atom_ok (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven hret bufPtr oldBytes flags

/-- Symbol-addressed template-transported proof of `syscall(SYS_getrandom, ...)` (initialized buffer). -/
theorem syscall_getrandom_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr atom.id)
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomSpec bufPtr oldBytes flags) :=
  AbiCallOk.of_sym_eq hsym
    (syscall_getrandom_codeAtom_ok hMatch hcode hven hret bufPtr oldBytes flags)

/-- Placement-generic proof of `syscallCanonAtom` for `syscall(SYS_getrandom, bufPtr, 0, flags)`. -/
theorem syscall_getrandom_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscallCanonAtom.id) ctx
      (syscallGetrandomZeroSpec bufPtr flags) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hva, hmask, hexcl⟩
  sym_stack_alloc 240
  sym_steps to 0x17c
  apply with_syscall_align17c hcode; intro hal
  have hsvc := syscall_svc_word hcode
  apply Reaches.step_sys_getrandom_zero_in_ctx hsvc hal hx0
    (by rw [hx3]; exact hmask) (by rw [hx3]; exact hexcl) hx2 (by rw [hx1]; exact hva)
  rw [syscall_pc_step]
  norm_regs
  have hlt_thresh : (0#64 : BitVec 64) < Pure.syscallErrThreshold := by decide
  sym_call hret
  sym_open_inv as ⟨hret_eq⟩
  sym_steps
  sym_stack_free
  sym_pack_post

/-- Symbol-addressed proof of `syscallCanonAtom` for `SYS_getrandom` (`len = 0`). -/
theorem syscall_getrandom_zero_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr syscallCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded syscallCanonAtom pl)
    (hven : pl.veneerAt syscallCanonAtom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomZeroSpec bufPtr flags) :=
  AbiCallOk.of_sym_eq hsym (syscall_getrandom_zero_atom_ok hcode hven hret bufPtr flags)

/-- Template-transported proof of `syscall(SYS_getrandom, ..., 0, ...)` (`len = 0`). -/
theorem syscall_getrandom_zero_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (syscallGetrandomZeroSpec bufPtr flags) :=
  syscall_getrandom_zero_atom_ok (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven hret bufPtr flags

/-- Symbol-addressed template-transported proof of `syscall(SYS_getrandom, ..., 0, ...)`. -/
theorem syscall_getrandom_zero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "syscall" = pl.atomAddr atom.id)
    (hMatch : matchesSyscall atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x180 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (bufPtr : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx (syscallGetrandomZeroSpec bufPtr flags) :=
  AbiCallOk.of_sym_eq hsym
    (syscall_getrandom_zero_codeAtom_ok hMatch hcode hven hret bufPtr flags)

end

end VerifiedLibraries.Musl.Syscalls
