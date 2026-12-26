/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Drivers.Random
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Extra.GetrandomAtoms
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraGetrandomDecomp
import VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4

/-!
# ProofLib V5 Verification of `getrandom` (`VerifiedLibraries.MuslRust.Proofs.Extra.Getrandom`)

Verifies stock Rust 1.98.1 `self-contained/libc.a` `getrandom` (`getrandomCanonAtom`, 13 insns:
calls `__syscall_cp(278, buf, buflen, flags, 0, 0, 0)` and tail-calls `__syscall_ret`) via
ProofLib V5 Tier 0 (`MidProg`) over `ExtraGetrandomDecomp`, together with end-to-end
`SYS_getrandom` (`278`) specializations combining `getrandomCanonAtom` with `syscall_cpAtom`,
`syscall_cp_cAtom`, and `syscall_retAtom`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.ExtraGetrandomDecomp
open VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp

/-! ## 1. Specifications -/

public section

/-- Parameterized contract for `__syscall_cp(SYS_getrandom, buf, buflen, flags, 0, 0, 0)`. -/
@[expose] def sccpGetrandomSpec (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := sccpStack
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧ rb.x1 = buf ∧ rb.x2 = buflen ∧
      rb.x3 = flags.zeroExtend 64 ∧ rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

/-- Parameterized non-error contract for `getrandom(buf, buflen, flags)` when `__syscall_cp`
    returns `rawRet < syscallErrThreshold` (so `__syscall_ret` returns `rawRet` cleanly). -/
@[expose] def getrandomRawSpec (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := 16 + max sccpStack 32
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      rawRet < syscallErrThreshold⌝ ∗ preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (uninit buffer). -/
@[expose] def sccpGetrandomUninitSpec (buf buflen : BitVec 64) (flags : BitVec 32) : AbiSpec :=
  sccpGetrandomSpec 0 buf buflen flags
    (⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT⌝ ∗ ptsToUninit buf buflen.toNat)
    buflen (∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes)

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (init buffer). -/
@[expose] def sccpGetrandomInitSpec (buf buflen : BitVec 64) (flags : BitVec 32)
    (oldBs : List (BitVec 8)) : AbiSpec :=
  sccpGetrandomSpec 0 buf buflen flags
    (⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT ∧ oldBs.length = buflen.toNat⌝ ∗
      ptsTo buf .full oldBs)
    buflen (∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes)

/-- Concrete `__syscall_cp` / `__syscall_cp_c` contract for `SYS_getrandom` (`buflen = 0`). -/
@[expose] def sccpGetrandomZeroSpec (buf : BitVec 64) (flags : BitVec 32) : AbiSpec :=
  sccpGetrandomSpec 0 buf 0#64 flags
    ⌜flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      buf.toNat ≤ USER_VA_LIMIT⌝ 0#64 emp

/-- End-to-end `getrandom(buf, buflen, flags)` contract for an uninitialized buffer. -/
@[expose] def getrandomUninitSpec (buf buflen : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT⌝ ∗ ptsToUninit buf buflen.toNat
  post := fun _ rb' =>
    ⌜rb'.x0 = buflen⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes

/-- End-to-end `getrandom(buf, buflen, flags)` contract overwriting an initialized buffer. -/
@[expose] def getrandomSpec (buf buflen : BitVec 64) (flags : BitVec 32)
    (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = buflen ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < buflen.toNat ∧ buflen.toNat ≤ MAX_RW_COUNT ∧ oldBs.length = buflen.toNat⌝ ∗
    ptsTo buf .full oldBs
  post := fun _ rb' =>
    ⌜rb'.x0 = buflen⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes

/-- End-to-end `getrandom(buf, 0, flags)` contract (`buf.toNat ≤ USER_VA_LIMIT`). -/
@[expose] def getrandomZeroSpec (buf : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = buf ∧ rb.x1 = 0#64 ∧ rb.x2.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      buf.toNat ≤ USER_VA_LIMIT⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

end

/-! ## 2. Generic Parameterized `getrandom` Machine Proofs (ProofLib V5 `MidProg`) -/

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
  | [x0] => ⌜x0 < syscallErrThreshold⌝ | _ => ⌜False⌝

private def syscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = x0⌝ | _, _ => ⌜False⌝

private theorem bv64_lt_syscallErrThreshold_of_le_maxRw {n : BitVec 64}
    (h : n.toNat ≤ MAX_RW_COUNT) : n < syscallErrThreshold := by
  change n.toNat < syscallErrThreshold.toNat
  have hM : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hT : syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  omega

public section

section RawGetrandom
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
  (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
  (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)

/-- Placement-generic ProofLib V5 (`MidProg`) proof of `getrandomCanonAtom` parameterized by
    arbitrary `__syscall_cp` and non-error `__syscall_ret` contracts. -/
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
    intro r hr _; simp only [getrandomCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven28; exact hven30
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp" | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr getrandomCanonAtom.id
  let stackOf : SymId → Nat
    | 0 => sccpStack | 1 => 32 | _ => 16 + max sccpStack 32
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpGetrandomPreFn buf buflen flags preSys) (sccpGetrandomPostFn rawRet postSys)
  let retV4 := mkV4GprSpec 2 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr extraGetrandom_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr extraGetrandom_ccTable stackOf)
        rfl (Nat.le_refl sccpStack) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hret
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := extraGetrandom_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine (extraGetrandom_lowerSoundWith onExit pl ctx envCtx (max sccpStack 32)
      (fun d => if d.sym == 0 then sccpStack else 32) hCode hVen ?_ ?_).forget
    · intro d hd; simp only [extraGetrandom_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl; exact Nat.le_max_left _ _; exact Nat.le_max_right _ _
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [extraGetrandom_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
      · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    (abiSpec := getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2] => ⌜x0 = buf ∧ x1 = buflen ∧ x2.truncate 32 = flags ∧ rawRet < syscallErrThreshold⌝ ∗ preSys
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
    (xs := [SYS_GETRANDOM, x0, x1, (x2.truncate 32).zeroExtend 64, 0#64, 0#64, 0#64]) (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet, SYS_GETRANDOM]) rfl ?_ ?_
  · rw [hx2]; refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))
  · intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
    rcases hr0 with rfl; prog_steps
    refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn) (xs := [r0]) (F := postSys) (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl (pure_sepConj_intro_left hlt (Entails.refl _)) ?_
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
  AbiCallOk.of_sym_eq hsym (getrandom_raw_atom_ok pl ctx sccpStack buf buflen flags preSys rawRet postSys
    hCode hven28 hven30 hcp hret)

end RawGetrandom

section RawGetrandomTemplate
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (idMap : AtomId → AtomId) (atom : CodeAtom) (ctx : SepProp) [SepPersistent ctx]
  (sccpStack : Nat) (buf buflen : BitVec 64) (flags : BitVec 32)
  (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)

/-- Template-transported parameterized ProofLib V5 proof for any `CodeAtom` matching `getrandomCanonAtom`. -/
theorem getrandom_raw_codeAtom_ok
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none) (hven30 : pl.veneerAt atom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) := by
  have hAddr := remapAtomPlacement_atomAddr (pl := pl) hMatch
  have hCode' := Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hven28' : (remapAtomPlacement idMap pl).veneerAt getrandomCanonAtom.id 0x28 = none := by
    rw [remapAtomPlacement_veneerAt hMatch]; exact hven28
  have hven30' : (remapAtomPlacement idMap pl).veneerAt getrandomCanonAtom.id 0x30 = none := by
    rw [remapAtomPlacement_veneerAt hMatch]; exact hven30
  rw [← hAddr]
  exact getrandom_raw_atom_ok (remapAtomPlacement idMap pl) ctx sccpStack buf buflen flags
    preSys rawRet postSys hCode' hven28' hven30' hcp hret

/-- Symbol-addressed template-transported parameterized ProofLib V5 proof for `getrandom`. -/
theorem getrandom_raw_codeAtom_sym_ok
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide)
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id) (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven28 : pl.veneerAt atom.id 0x28 = none) (hven30 : pl.veneerAt atom.id 0x30 = none)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec sccpStack buf buflen flags preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "getrandom") ctx
      (getrandomRawSpec sccpStack buf buflen flags preSys rawRet postSys) :=
  AbiCallOk.of_sym_eq hsym (getrandom_raw_codeAtom_ok pl idMap atom ctx sccpStack buf buflen flags
    preSys rawRet postSys hMatch hCode hven28 hven30 hcp hret)

end RawGetrandomTemplate

end

/-! ## 3. Concrete `SYS_getrandom` (`278`) Proofs for `__syscall_cp_c`, `__syscall_cp`, & `getrandom` -/

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val)
    (k : List (BitVec 64) → SepProp) (F Q : SepProp),
    (∀ xs : List (BitVec 64), xs.length = n → args = xs.map (Val.int .w64) → (k xs ∗ F) ⊢ Q) →
    (matchGprList n args k ∗ F) ⊢ Q
  | 0, [], _, _, _, h => h [] rfl rfl
  | n + 1, .int .w64 v :: rest, k, F, Q, h =>
      matchGprList_elim n rest (fun vs => k (v :: vs)) F Q fun vs hlen hEq => by
        subst hEq; exact h (v :: vs) (by simp [hlen]) rfl
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
      pure_sepConj_elim_left False.elim

private theorem reaches_pull_pure_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ (⌜φ⌝ ∗ R)) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ R)) (Reaches.pure_left h)

private theorem reaches_getrandom_bytes_post {onExit : ProcessOutcome → Prop} {pc0 buf buflen : BitVec 64}
    {rb : MachineRegs} {preR : SepProp} (hx1 : rb.x1 = buflen)
    (hStep : Reaches onExit pc0 (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ (regsOwn rb ∗ preR))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
        ∃ₛ bs : List (BitVec 8), ⌜bs.length = buflen.toNat⌝ ∗
          regsOwn { rb with x0 := buflen, x1 := buflen } ∗ ptsTo buf .full bs)) :
    Reaches onExit pc0 (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR)
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := buflen } ∗
        ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes) := by
  refine Reaches.conseq (by sep_perm) (fun _ => ?_) hStep
  refine sepConj_mono_right _ (sepExists_elim fun bs => pure_sepConj_elim_left fun hbs => ?_)
  rw [hx1]
  exact sepConj_mono_right _ (Entails.trans (pure_sepConj_intro_left hbs (Entails.refl _))
    (sepExists_intro (fun bytes : List (BitVec 8) => ⌜bytes.length = buflen.toNat⌝ ∗ ptsTo buf .full bytes) bs))

private theorem syscall_cp_c_getrandom_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    [SepNoTpidr preSys] [SepNoTpidr postSys]
    (hSvcStep : ∀ (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 → rb.x8 = SYS_GETRANDOM → rb.x0 = buf → rb.x1 = buflen →
      rb.x2 = flags.zeroExtend 64 → rb.x3 = 0#64 → rb.x4 = 0#64 → rb.x5 = 0#64 →
      Reaches onExit pc0 (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preSys)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := rawRet } ∗ postSys)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) := by
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 7 1
      (sccpGetrandomPreFn buf buflen flags preSys) (sccpGetrandomPostFn rawRet postSys)
  haveI : ∀ xs, SepNoTpidr (sccpGetrandomPreFn buf buflen flags preSys xs) := by
    intro xs; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals dsimp [sccpGetrandomPreFn]; infer_instance
  haveI : ∀ xs rs, SepNoTpidr (sccpGetrandomPostFn rawRet postSys xs rs) := by
    intro xs rs; rcases rs with _ | ⟨_, _ | _⟩
    all_goals dsimp [sccpGetrandomPostFn]; infer_instance
  let envCtx : Arm64EnvCtx := (Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 1 1 svcV4
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) envCtx cc7_1 0 .sysv syscall_cp_c_l2 := by
    refine syscall_cp_c_lower_l2 pl (CodeAtomLoaded syscall_cp_cAtom pl) envCtx (Entails.refl _) ?_
    intro spec hCall pc0 rb tp0 hAlign
    rcases hCall with ⟨_, _, rfl⟩ | hOld
    · dsimp only [svcV4, mkV4GprSpec, sccpGetrandomPreFn, sccpGetrandomPostFn]
      refine Reaches.mono_pre (Entails.trans (sepConj_elim_right (CodeAtomLoaded syscall_cp_cAtom pl) _)
        (by sep_perm :
          (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            (⌜rb.x8 = SYS_GETRANDOM ∧ rb.x0 = buf ∧ rb.x1 = buflen ∧
              rb.x2 = flags.zeroExtend 64 ∧ rb.x3 = 0#64 ∧ rb.x4 = 0#64 ∧ rb.x5 = 0#64⌝ ∗ preSys)) ⊢
          (⌜rb.x8 = SYS_GETRANDOM ∧ rb.x0 = buf ∧ rb.x1 = buflen ∧
              rb.x2 = flags.zeroExtend 64 ∧ rb.x3 = 0#64 ∧ rb.x4 = 0#64 ∧ rb.x5 = 0#64⌝ ∗
            ((codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preSys) ∗
              tpidrOwn .discarded tp0)))) ?_
      refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5⟩ => ?_
      refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
        (Reaches.frame (R := tpidrOwn .discarded tp0) (hSvcStep pc0 rb hAlign hx8 hx0 hx1 hx2 hx3 hx4 hx5))
      refine Entails.trans (by sep_perm :
        ((⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := rawRet } ∗ postSys) ∗ tpidrOwn .discarded tp0) ⊢
        (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗ (regsOwn { rb with x0 := rawRet } ∗ postSys))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ rawRet)))
      exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
    · cases hOld
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr (spec := svcV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hAbi
    · intro rb; simp only [V4CallSpec.toAbiSpec, svcV4, mkV4GprSpec, readCallConvArgs, cc7_1,
        aapcs64CallConv, sccpGetrandomSpec]; exact Entails.refl _
    · intro _ _; simp only [V4CallSpec.toAbiSpec, svcV4, mkV4GprSpec, readCallConvArgs,
        readCallConvRets, cc7_1, aapcs64CallConv, sccpGetrandomSpec]; exact Entails.refl _
  · intro tp args ab
    refine matchGprList_elim 7 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hLen
    dsimp only [allocaRes, syscall_cp_c_l2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    prog_enter; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [a0, a1, a2, a3, a4, a5, a6]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
      (F := emp) (Entails.of_eq (sepConj_emp _).symm) ?_
    intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_; prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [allocaResAux, svcV4, mkV4GprSpec, matchGprList, List.map]
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (by sep_perm)

private theorem syscall_cp_of_cp_c_getrandom_core {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false) (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hCpC : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys)) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) := by
  let ctx := CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [syscall_cpAtom, List.mem_singleton] at hr; subst hr; exact hven
  have hCpCSym : AbiCallOk onExit (pl.symAddr "__syscall_cp_c") ctx
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) :=
    AbiCallOk.of_sym_eq hsym_c (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hCpC)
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
    refine syscallCp_lowerSound onExit pl ctx envCtx (sepConj_elim_left _ _) hVen ?_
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
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpGetrandomPreFn buf buflen flags preSys) (postFn := sccpGetrandomPostFn rawRet postSys)
    (xs := [x0, x1, x2, x3, x4, x5, x6]) (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) (by rfl) rfl (Entails.of_eq (sepConj_emp _).symm) ?_
  intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  dsimp only [matchGprList]; exact Entails.refl _

private theorem getrandom_full_codeAtom_core {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (atom : CodeAtom) (buf buflen : BitVec 64) (flags : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven28 : pl.veneerAt atom.id 0x28 = none) (hven30 : pl.veneerAt atom.id 0x30 = none)
    (hCpAtom : AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys)) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomRawSpec 0 buf buflen flags preSys rawRet postSys) := by
  let ctx := CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  have hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpGetrandomSpec 0 buf buflen flags preSys rawRet postSys) :=
    AbiCallOk.of_sym_eq hsym_cp (AbiCallOk.mono_ctx (Entails.trans (by dsimp only [ctx]; sep_perm :
      ctx ⊢ (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) ∗
        (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_retAtom pl)) (sepConj_elim_left _ _)) hCpAtom)
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (Entails.trans (by dsimp only [ctx]; sep_perm :
      ctx ⊢ CodeAtomLoaded syscall_retAtom pl ∗
        (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl))
      (sepConj_elim_left _ _)) (syscall_ret_sym_fast_ok hsym_ret)
  exact getrandom_raw_codeAtom_ok pl idMap atom ctx 0 buf buflen flags preSys rawRet postSys
    hMatch (sepConj_elim_left _ _) hven28 hven30 hcp hret

public section

/-- End-to-end ProofLib V5 proof of `syscall_cp_cAtom` for `SYS_getrandom` (`278`, uninit). -/
theorem syscall_cp_c_getrandom_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf buflen : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpGetrandomUninitSpec buf buflen flags) := by
  refine syscall_cp_c_getrandom_core pl buf buflen flags _ buflen _ fun pc0 rb hAlign hx8 hx0 hx1 hx2 _ _ _ => ?_
  refine reaches_pull_pure_r fun ⟨hmask, hexcl, hpos, hcount⟩ => ?_
  have htr : rb.x2.truncate 32 = flags := by rw [hx2]; simp
  have hStep := Reaches.step_sys_getrandom_uninit (onExit := onExit) (pc := pc0) (rb := rb) hAlign hx8
    (by rw [htr]; exact hmask) (by rw [htr]; exact hexcl) (by rw [hx1]; exact hcount) (by rw [hx1]; exact hpos)
  rw [hx0, hx1] at hStep; exact reaches_getrandom_bytes_post hx1 hStep

/-- End-to-end ProofLib V5 proof of `syscall_cp_cAtom` for `SYS_getrandom` (`278`, init). -/
theorem syscall_cp_c_getrandom_init_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpGetrandomInitSpec buf buflen flags oldBs) := by
  refine syscall_cp_c_getrandom_core pl buf buflen flags _ buflen _ fun pc0 rb hAlign hx8 hx0 hx1 hx2 _ _ _ => ?_
  refine reaches_pull_pure_r fun ⟨hmask, hexcl, hpos, hcount, hlen⟩ => ?_
  have htr : rb.x2.truncate 32 = flags := by rw [hx2]; simp
  have hStep := Reaches.step_sys_getrandom (onExit := onExit) (pc := pc0) (rb := rb) (oldBytes := oldBs)
    hAlign hx8 (by rw [htr]; exact hmask) (by rw [htr]; exact hexcl)
    (by rw [hx1]; exact hcount) (by rw [hx1]; exact hlen) (by rw [hx1]; exact hpos)
  rw [hx0, hx1] at hStep; exact reaches_getrandom_bytes_post hx1 hStep

/-- End-to-end ProofLib V5 proof of `syscall_cp_cAtom` for `SYS_getrandom` (`278`, count = 0). -/
theorem syscall_cp_c_getrandom_zero_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpGetrandomZeroSpec buf flags) := by
  refine syscall_cp_c_getrandom_core pl buf 0#64 flags _ 0#64 emp fun pc0 rb hAlign hx8 hx0 hx1 hx2 _ _ _ => ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _).symm))) ?_
  refine reaches_pull_pure_r fun ⟨hmask, hexcl, hva⟩ => ?_
  have htr : rb.x2.truncate 32 = flags := by rw [hx2]; simp
  have hStep := Reaches.step_sys_getrandom_zero (onExit := onExit) (pc := pc0) (rb := rb)
    hAlign hx8 (by rw [htr]; exact hmask) (by rw [htr]; exact hexcl) hx1 (by rw [hx0]; exact hva)
  exact Reaches.conseq (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _)))
    (fun _ => sepConj_mono_right _ (Entails.of_eq (sepConj_emp _).symm)) hStep

/-- End-to-end ProofLib V5 (`MidProg`) proof of `syscall_cpAtom` for `SYS_getrandom` (uninit). -/
theorem syscall_cp_getrandom_uninit_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf buflen : BitVec 64) (flags : BitVec 32)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false) (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomUninitSpec buf buflen flags) :=
  syscall_cp_of_cp_c_getrandom_core pl buf buflen flags _ buflen _ hsym_c hndef hven
    (syscall_cp_c_getrandom_uninit_atom_ok pl buf buflen flags)

/-- End-to-end ProofLib V5 (`MidProg`) proof of `syscall_cpAtom` for `SYS_getrandom` (init). -/
theorem syscall_cp_getrandom_init_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false) (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomInitSpec buf buflen flags oldBs) :=
  syscall_cp_of_cp_c_getrandom_core pl buf buflen flags _ buflen _ hsym_c hndef hven
    (syscall_cp_c_getrandom_init_atom_ok pl buf buflen flags oldBs)

/-- End-to-end ProofLib V5 (`MidProg`) proof of `syscall_cpAtom` for `SYS_getrandom` (count = 0). -/
theorem syscall_cp_getrandom_zero_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (buf : BitVec 64) (flags : BitVec 32)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false) (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpGetrandomZeroSpec buf flags) :=
  syscall_cp_of_cp_c_getrandom_core pl buf 0#64 flags _ 0#64 emp hsym_c hndef hven
    (syscall_cp_c_getrandom_zero_atom_ok pl buf flags)

section GetrandomEndToEnd
variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (idMap : AtomId → AtomId) (atom : CodeAtom)
  (buf buflen : BitVec 64) (flags : BitVec 32) (oldBs : List (BitVec 8))
  (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
  (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
  (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
  (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
  (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
  (hven28 : pl.veneerAt atom.id 0x28 = none) (hven30 : pl.veneerAt atom.id 0x30 = none)

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- End-to-end ProofLib V5 proof of `getrandom(buf, buflen, flags)` into an uninitialized buffer. -/
theorem getrandom_uninit_codeAtom_ok
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomUninitSpec buf buflen flags) := by
  refine AbiCallOk.conseq (Nat.le_refl 48) ?_ ?_
    (getrandom_full_codeAtom_core pl idMap atom buf buflen flags _ buflen _ hMatch hsym_cp hsym_ret
      hven28 hven30 (syscall_cp_getrandom_uninit_atom_ok pl buf buflen flags hsym_cp_c hndef_cp_c hven_cp_c))
  · intro rb; dsimp only [getrandomUninitSpec, getrandomRawSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hcount⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hcount⟩ ?_
    exact pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hcount⟩ (Entails.refl _)
  · intro _ _; exact Entails.refl _

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandom` into an uninitialized buffer. -/
theorem getrandom_uninit_codeAtom_sym_ok
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "getrandom")
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomUninitSpec buf buflen flags) :=
  AbiCallOk.of_sym_eq hsym (getrandom_uninit_codeAtom_ok pl idMap atom buf buflen flags
    hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 hMatch)

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- End-to-end ProofLib V5 proof of `getrandom(buf, buflen, flags)` overwriting an initialized buffer. -/
theorem getrandom_codeAtom_ok
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomSpec buf buflen flags oldBs) := by
  refine AbiCallOk.conseq (Nat.le_refl 48) ?_ ?_
    (getrandom_full_codeAtom_core pl idMap atom buf buflen flags _ buflen _ hMatch hsym_cp hsym_ret
      hven28 hven30 (syscall_cp_getrandom_init_atom_ok pl buf buflen flags oldBs hsym_cp_c hndef_cp_c hven_cp_c))
  · intro rb; dsimp only [getrandomSpec, getrandomRawSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hpos, hcount, hlen⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, bv64_lt_syscallErrThreshold_of_le_maxRw hcount⟩ ?_
    exact pure_sepConj_intro_left ⟨hmask, hexcl, hpos, hcount, hlen⟩ (Entails.refl _)
  · intro _ _; exact Entails.refl _

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandom` overwriting an initialized buffer. -/
theorem getrandom_codeAtom_sym_ok
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "getrandom")
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomSpec buf buflen flags oldBs) :=
  AbiCallOk.of_sym_eq hsym (getrandom_codeAtom_ok pl idMap atom buf buflen flags oldBs
    hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 hMatch)

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- End-to-end ProofLib V5 proof of `getrandom(buf, 0, flags)` (`buf.toNat ≤ USER_VA_LIMIT`). -/
theorem getrandom_zero_codeAtom_ok
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomZeroSpec buf flags) := by
  refine AbiCallOk.conseq (Nat.le_refl 48) ?_ ?_
    (getrandom_full_codeAtom_core pl idMap atom buf 0#64 flags _ 0#64 emp hMatch hsym_cp hsym_ret
      hven28 hven30 (syscall_cp_getrandom_zero_atom_ok pl buf flags hsym_cp_c hndef_cp_c hven_cp_c))
  · intro rb; dsimp only [getrandomZeroSpec, getrandomRawSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmask, hexcl, hva⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, by decide⟩ ?_
    exact Entails.trans (pure_sepConj_intro_left ⟨hmask, hexcl, hva⟩ (Entails.refl _))
      (Entails.of_eq (sepConj_emp _))
  · intro _ _; dsimp only [getrandomZeroSpec, getrandomRawSpec]; exact Entails.of_eq (sepConj_emp _)

include hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 in
/-- Symbol-addressed end-to-end ProofLib V5 proof of `getrandom(buf, 0, flags)`. -/
theorem getrandom_zero_codeAtom_sym_ok
    (hsym : pl.symAddr "getrandom" = pl.atomAddr atom.id)
    (hMatch : matchesCodeAtomTemplate idMap getrandomCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "getrandom")
      (CodeAtomLoaded atom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
       CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (getrandomZeroSpec buf flags) :=
  AbiCallOk.of_sym_eq hsym (getrandom_zero_codeAtom_ok pl idMap atom buf flags
    hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven28 hven30 hMatch)

end GetrandomEndToEnd

end

end VerifiedLibraries.MuslRust.Extra
