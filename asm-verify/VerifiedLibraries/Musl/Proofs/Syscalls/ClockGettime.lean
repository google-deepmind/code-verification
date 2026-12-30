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
import VerifiedLibraries.Musl.Generated.SyscallsVdsosymV4

/-!
# Verification of `__vdsosym`, `cgt_init`, & `clock_gettime` (`VerifiedLibraries.Musl.Proofs.Syscalls.ClockGettime`)

Placement-generic proofs for stock Zig 0.17.1 / musl 1.2.5 vDSO and `clock_gettime` wrappers:
1. `__vdsosym` (`vdsosymCanonAtom`, `716` B / `179` insns): ProofLib V5 Tier 0 (`MidProg`) over
   `Generated.SyscallsVdsosymV4` returning `0#64` when `auxv` has no non-null `AT_SYSINFO_EHDR`.
2. `cgt_init` (`cgtInitCanonAtom`, `128` B / `32` insns): LL/SC CAS loop (`ldaxr`/`stlxr` over
   `exclFuel`) clearing `*vdso_func` from `cgtInitAddr` to `0#64` and returning `-ENOSYS`.
3. `clock_gettime` / `__clock_gettime` (`clockGettimeCanonAtom`, `180` B / `45` insns): direct
   `SYS_clock_gettime` (`113`), general vDSO/indirect dispatch, and turnkey `VdsoFuncInv` bundles.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.SyscallsVdsosymV4

/-! ## 1. Shared Helpers -/

private theorem abiCallOk_init_of_uninit_cgt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {stack n : Nat} {P : MachineRegs → Prop} {bufAddr : MachineRegs → BitVec 64}
    {oldBytes : List (BitVec 8)} {preR : MachineRegs → SepProp}
    {post : MachineRegs → MachineRegs → SepProp}
    (hUninit : AbiCallOk onExit entry ctx
      { stackNeed := stack
        pre := fun rb => ⌜P rb⌝ ∗ preR rb ∗ ptsToUninit (bufAddr rb) n
        post := post }) :
    AbiCallOk onExit entry ctx
      { stackNeed := stack
        pre := fun rb => ⌜P rb ∧ oldBytes.length = n⌝ ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes
        post := post } := by
  rw [AbiCallOk.def_iff] at hUninit ⊢
  intro rb cap hsp hcap
  dsimp only at hUninit ⊢
  refine Reaches.mono_pre
    (P' := ⌜P rb ∧ oldBytes.length = n⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb ∗ ptsTo (bufAddr rb) .full oldBytes))
    (by sep_perm) (Reaches.pure_left fun ⟨hP, hLen⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ptsTo (bufAddr rb) .full oldBytes ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb))
    (by sep_perm)
    (Reaches.uninit_of_bupd_head (spatial_ptsTo_bupd_uninit_0 Entails.rfl hLen rfl) rfl rfl ?_)
  exact Reaches.mono_pre
    (Entails.trans (pure_sepConj_intro_left hP Entails.rfl) (by sep_perm))
    (hUninit rb cap hsp hcap)

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      simp only [encodeAuxvPairs, List.length_append, leBytes64_len, ih, List.length_cons]
      omega

private theorem ptsTo_encodeAuxvPairs_nil (ptr : BitVec 64) (dq : Dfrac) :
    ptsTo ptr dq (encodeAuxvPairs []) =
      (ptsToU64 ptr dq 0#64 ∗ ptsToU64 (ptr + 8#64) dq 0#64) := by
  unfold encodeAuxvPairs ptsToU64
  rw [ptsTo_append (by simp), leBytes64_len]

private theorem ptsTo_encodeAuxvPairs_cons (ptr : BitVec 64) (dq : Dfrac)
    (k v : BitVec 64) (rest : List (BitVec 64 × BitVec 64))
    (hbnd : ptr.toNat + ((k, v) :: rest).length * 16 + 16 ≤ 2 ^ 64) :
    ptsTo ptr dq (encodeAuxvPairs ((k, v) :: rest)) =
      (ptsToU64 ptr dq k ∗ ptsToU64 (ptr + 8#64) dq v ∗
        ptsTo (ptr + 16#64) dq (encodeAuxvPairs rest)) := by
  have h1 : (leBytes64 k).length + (leBytes64 v ++ encodeAuxvPairs rest).length ≤ 2 ^ 64 := by
    simp only [List.length_append, leBytes64_len, encodeAuxvPairs_length, List.length_cons] at hbnd ⊢
    omega
  have h2 : (leBytes64 v).length + (encodeAuxvPairs rest).length ≤ 2 ^ 64 := by
    simp only [leBytes64_len, encodeAuxvPairs_length, List.length_cons] at hbnd ⊢
    omega
  have hdef : encodeAuxvPairs ((k, v) :: rest) = leBytes64 k ++ (leBytes64 v ++ encodeAuxvPairs rest) := by
    simp [encodeAuxvPairs, List.append_assoc]
  unfold ptsToU64
  rw [hdef, ptsTo_append h1, leBytes64_len, ptsTo_append h2, leBytes64_len, BitVec.add_assoc,
      show (8#64 + 8#64 : BitVec 64) = 16#64 by decide]

private def SimdD8To15Eq (s0 s1 : SimdRegs) : Prop :=
  s1.v8.truncate 64 = s0.v8.truncate 64 ∧
  s1.v9.truncate 64 = s0.v9.truncate 64 ∧
  s1.v10.truncate 64 = s0.v10.truncate 64 ∧
  s1.v11.truncate 64 = s0.v11.truncate 64 ∧
  s1.v12.truncate 64 = s0.v12.truncate 64 ∧
  s1.v13.truncate 64 = s0.v13.truncate 64 ∧
  s1.v14.truncate 64 = s0.v14.truncate 64 ∧
  s1.v15.truncate 64 = s0.v15.truncate 64

private theorem reaches_mono_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P1 P2 : SepProp} {Q : BitVec 64 → SepProp}
    (h : P1 ⊢ P2) (hR : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P2) Q) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1) Q :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) h)) hR

private theorem reaches_mono_fuel_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {k : Nat} {P1 P2 : SepProp} {Q : BitVec 64 → SepProp}
    (h : P1 ⊢ P2) (hR : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P2 ∗ exclFuel k) Q) :
    Reaches onExit pc (exclFuel k ∗ (ctx ∗ regsOwn rb ∗ P1)) Q := by
  refine Reaches.mono_pre ?_ hR
  exact Entails.trans (by sep_perm)
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) (sepConj_mono_left (exclFuel k) h)))

private theorem reaches_or_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P1 P2 R : SepProp} {Q : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc (P1 ∗ R) Q) (h2 : Reaches onExit pc (P2 ∗ R) Q) :
    Reaches onExit pc ((P1 ∨ₛ P2) ∗ R) Q := by
  have hEx : (P1 ∨ₛ P2) ∗ R ⊢ ∃ₛ b : Bool, (if b then P1 else P2) ∗ R := by
    rw [sepOr_sepConj_left]
    exact sepOr_elim (sepExists_intro (fun b : Bool => (if b then P1 else P2) ∗ R) true)
      (sepExists_intro (fun b : Bool => (if b then P1 else P2) ∗ R) false)
  refine Reaches.mono_pre hEx (Reaches.exists_left fun b => ?_)
  cases b
  · exact h2
  · exact h1

/-! ## 2. `__vdsosym` Proof (`vdsosymCanonAtom`, ProofLib V5 Tier 0 `MidProg`) -/

section Vdsosym

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]

public section

/-- ProofLib V5 Tier 0 (`MidProg`) proof of `__vdsosym(ver, name)` returning `0#64` when `auxv`
    contains no non-null `AT_SYSINFO_EHDR` (`0x21`) entry. -/
theorem vdsosym_absent_atom_ok
    (hCode : ctx ⊢ CodeAtomLoaded vdsosymCanonAtom pl)
    (hVen1bc : pl.veneerAt vdsosymCanonAtom.id 0x1bc = none)
    (hVen23c : pl.veneerAt vdsosymCanonAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64) :
    AbiCallOk onExit (pl.atomAddr vdsosymCanonAtom.id) ctx vdsosymAbsentSpec := by
  have hVen : ctx ⊢ AtomVeneersLoaded vdsosymCanonAtom pl := by
    refine Entails.trans (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (sepConj_elim_right _ _))
      (atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    change r ∈ [
      { offset := 0x20, kind := .adrpHi21, target := .sym "__libc" false, addend := 8 },
      { offset := 0x24, kind := .ldst64Lo12, target := .sym "__libc" false, addend := 8 },
      { offset := 0x1bc, kind := .call26, target := .sym "strcmp" false, addend := 0 },
      { offset := 0x23c, kind := .call26, target := .sym "strcmp" false, addend := 0 }
    ] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · cases hkind <;> simp_all
    · cases hkind <;> simp_all
    · exact hVen1bc
    · exact hVen23c
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__libc"
    | 1 => pl.symAddr "strcmp"
    | _ => pl.atomAddr vdsosymCanonAtom.id
  let stackOf : SymId → Nat
    | 100 => 128
    | _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr syscallsVdsosym_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr syscallsVdsosym_ccTable stackOf
  let P : MidProg := MidProg.add MidProg.empty 100 { fn := syscallsVdsosym_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx hSymEq _ _ hEnv => ?_
    refine (syscallsVdsosym_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0) hCode hVen
      (by intro d hd; exact Nat.le_refl _)
      (by intro desc calleeCc sig spec hMem hLk hSig hCall
          simp only [syscallsVdsosym_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          have hFn := hEnv 1 1 calleeCc sig spec hLk hSig hCall
          change ctx ⊢ FnSpecAt onExit (pl.symAddr "strcmp") (V4CallSpec.toCallSpec sig spec) at hFn
          exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩)
      (hDataRefs := by
        intro desc hMem
        simp only [syscallsVdsosym_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSymEq]
        rfl)).forget
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 100) (ccId := 0) (nArgs := 2) (nRets := 1)
    (abiSpec := vdsosymAbsentSpec) hLinked rfl (Nat.le_refl 128)
    (fun xs => match xs with | [_, _] => emp | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals, vdsosymAbsentSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, vdsosymAbsentSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨ver, _ | ⟨name, _ | _⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_mono_left emp hauxv) ?_
  unfold AuxvPairsCtx
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine pure_sepConj_elim_left fun ⟨hnz, _, _, _, hbnd⟩ => ?_
  prog_inline; intro ab _
  cases pairs with
  | nil =>
      rw [ptsTo_encodeAuxvPairs_nil]
      prog_steps
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [matchGprList]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right (midAllocaRes _ syscallsVdsosym_l2.allocas ab) (pure_intro rfl))
  | cons p rest =>
      rcases p with ⟨k, v⟩
      rw [ptsTo_encodeAuxvPairs_cons auxvPtr .discarded k v rest
            (by simp only [List.length_cons] at hbnd; omega)]
      prog_steps_block
      prog_branch_false by exact beq_false_of_ne (hnz (k, v) (List.mem_cons_self ..))
      have hLoop :
          ∀ (rest' : List (BitVec 64 × BitVec 64)) (cur k' v' : BitVec 64),
            (k' = 0x21#64 → v' = 0#64) →
            (∀ q ∈ rest', q.1 ≠ 0#64) →
            (∀ q ∈ rest', q.1 = 0x21#64 → q.2 = 0#64) →
            cur.toNat + (rest'.length + 2) * 16 ≤ 2 ^ 64 →
            (ptsToU64 (cur + 8#64) .discarded v' ∗
                ptsTo (cur + 16#64) .discarded (encodeAuxvPairs rest') ∗
                midAllocaRes arm64V4Arch.logic syscallsVdsosym_l2.allocas ab) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased P ext { } fun o _ => onExit o) .erased
                ext { } syscallsVdsosym_l2 ab
                (fun rets =>
                  |==>
                    (midAllocaRes arm64V4Arch.logic syscallsVdsosym_l2.allocas ab ∗
                      matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝))
                (fun rets =>
                  |==>
                    (midAllocaRes arm64V4Arch.logic syscallsVdsosym_l2.allocas ab ∗
                      matchGprList 1 rets fun rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝))
                (fun o _ => onExit o) 1
                [Val.int .w64 ver, Val.int .w64 name, Val.int .w64 (cur + 8#64),
                  Val.int .w64 k', Val.int .w64 (ab 0 + 32#64)] := by
        intro rest'
        induction rest' with
        | nil =>
            intro cur k' v' hkv _ _ _
            by_cases hk21 : k' = 0x21#64
            · subst hk21
              have hv0 : v' = 0#64 := hkv rfl
              subst hv0
              prog_steps
              refine Entails.trans ?_ (bupd_intro _)
              dsimp only [matchGprList]
              exact Entails.trans (by sep_perm)
                (sepConj_mono_right (midAllocaRes _ syscallsVdsosym_l2.allocas ab) (pure_intro rfl))
            · rw [ptsTo_encodeAuxvPairs_nil]
              prog_steps_block
              prog_branch_false by exact beq_false_of_ne hk21
              have haddr : cur + 8#64 + 16#64 + 18446744073709551608#64 = cur + 16#64 := by bv_solve
              prog_steps
              refine Entails.trans ?_ (bupd_intro _)
              dsimp only [matchGprList]
              exact Entails.trans (by sep_perm)
                (sepConj_mono_right (midAllocaRes _ syscallsVdsosym_l2.allocas ab) (pure_intro rfl))
        | cons q tl ih =>
            intro cur k' v' hkv htl_nz htl_no hcur_bnd
            rcases q with ⟨k2, v2⟩
            by_cases hk21 : k' = 0x21#64
            · subst hk21
              have hv0 : v' = 0#64 := hkv rfl
              subst hv0
              prog_steps
              refine Entails.trans ?_ (bupd_intro _)
              dsimp only [matchGprList]
              exact Entails.trans (by sep_perm)
                (sepConj_mono_right (midAllocaRes _ syscallsVdsosym_l2.allocas ab) (pure_intro rfl))
            · have hnext_bnd : (cur + 16#64).toNat + ((k2, v2) :: tl).length * 16 + 16 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                simp only [List.length_cons] at hcur_bnd ⊢
                omega
              rw [ptsTo_encodeAuxvPairs_cons (cur + 16#64) .discarded k2 v2 tl hnext_bnd]
              prog_steps_block
              prog_branch_false by exact beq_false_of_ne hk21
              have haddr : cur + 8#64 + 16#64 + 18446744073709551608#64 = cur + 16#64 := by bv_solve
              prog_steps_block
              prog_branch_true by
                have hk2_nz : k2 ≠ 0#64 := htl_nz (k2, v2) (List.mem_cons_self ..)
                simp [hk2_nz]
              have hcur2 : cur + 24#64 = (cur + 16#64) + 8#64 := by bv_solve
              have hStep := ih (cur + 16#64) k2 v2
                (htl_no (k2, v2) (List.mem_cons_self ..))
                (fun p hp => htl_nz p (List.mem_cons_of_mem _ hp))
                (fun p hp => htl_no p (List.mem_cons_of_mem _ hp))
                (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    simp only [List.length_cons] at hcur_bnd ⊢; omega)
              rw [← hcur2] at hStep
              refine Entails.trans ?_ hStep
              exact Entails.trans (by sep_perm)
                (sepConj_elim_right (ptsToU64 (cur + 8#64) .discarded v' ∗ ptsToU64 (cur + 16#64) .discarded k2) _)
      refine Entails.trans ?_
        (hLoop rest auxvPtr k v
          (hnoEhdr (k, v) (List.mem_cons_self ..))
          (fun p hp => hnz p (List.mem_cons_of_mem _ hp))
          (fun p hp => hnoEhdr p (List.mem_cons_of_mem _ hp))
          (by simp only [List.length_cons] at hbnd; omega))
      exact Entails.trans (by sep_perm)
        (sepConj_elim_right (ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗ ptsToU64 auxvPtr .discarded k) _)

theorem vdsosym_absent_sym_ok {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr vdsosymCanonAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded vdsosymCanonAtom pl)
    (hVen1bc : pl.veneerAt vdsosymCanonAtom.id 0x1bc = none)
    (hVen23c : pl.veneerAt vdsosymCanonAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64) :
    AbiCallOk onExit (pl.symAddr sym) ctx vdsosymAbsentSpec :=
  AbiCallOk.of_sym_eq hsym
    (vdsosym_absent_atom_ok pl ctx hCode hVen1bc hVen23c auxvPtr pairs hauxv hnoEhdr)

theorem vdsosym_absent_codeAtom_ok {atom : CodeAtom}
    (hMatch : matchesVdsosym atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1bc : pl.veneerAt atom.id 0x1bc = none)
    (hVen23c : pl.veneerAt atom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx vdsosymAbsentSpec :=
  vdsosym_absent_atom_ok (remapAtomPlacement (fun _ => atom.id) pl) ctx
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    hVen1bc hVen23c auxvPtr pairs hauxv hnoEhdr

theorem vdsosym_absent_codeAtom_sym_ok {sym : String} {atom : CodeAtom}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesVdsosym atom = true := by decide)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen1bc : pl.veneerAt atom.id 0x1bc = none)
    (hVen23c : pl.veneerAt atom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64) :
    AbiCallOk onExit (pl.symAddr sym) ctx vdsosymAbsentSpec :=
  AbiCallOk.of_sym_eq hsym
    (vdsosym_absent_codeAtom_ok pl ctx hMatch hCode hVen1bc hVen23c auxvPtr pairs hauxv hnoEhdr)

end

end Vdsosym

/-! ## 3. `cgt_init` Proof (`cgtInitCanonAtom`, LL/SC CAS Loop) -/

section CgtInit

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]

/-- LL/SC CAS loop at `+0x3c..+0x4c` in `cgtInitCanonAtom`: atomically clears `*vdso_func`
    from `cgtInitCanonId` to `0#64`, bounded by `exclFuel k`. -/
private theorem cgt_init_cas_loop_ok
    (hcode : ctx ⊢ CodeAtomLoaded cgtInitCanonAtom pl)
    (hvdso_mod : (pl.atomAddr vdsoFuncCanonId).toNat % 8 = 0)
    (sp0 : BitVec 64) (rbSave : MachineRegs) (Q : BitVec 64 → SepProp) (Rsave : SepProp)
    (hAt50 : ∀ (rb : MachineRegs) (k' : Nat),
      rb.x2 = 0#64 → rb.sp = sp0 → SimdD8To15Eq rbSave.simd rb.simd →
      rb.x21 = rbSave.x21 → rb.x22 = rbSave.x22 → rb.x23 = rbSave.x23 → rb.x24 = rbSave.x24 →
      rb.x25 = rbSave.x25 → rb.x26 = rbSave.x26 → rb.x27 = rbSave.x27 → rb.x28 = rbSave.x28 →
      Reaches onExit (pl.atomAddr cgtInitCanonAtom.id + 0x50#64)
        (ctx ∗ regsOwn rb ∗ Rsave ∗
          ptsToU64 (pl.atomAddr vdsoFuncCanonId) .full 0#64 ∗ exclFuel k') Q) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x2 = 0#64 →
      rb.x8 = pl.atomAddr vdsoFuncCanonId →
      rb.x9 = pl.atomAddr cgtInitCanonAtom.id →
      rb.sp = sp0 →
      SimdD8To15Eq rbSave.simd rb.simd →
      rb.x21 = rbSave.x21 → rb.x22 = rbSave.x22 → rb.x23 = rbSave.x23 → rb.x24 = rbSave.x24 →
      rb.x25 = rbSave.x25 → rb.x26 = rbSave.x26 → rb.x27 = rbSave.x27 → rb.x28 = rbSave.x28 →
      Reaches onExit (pl.atomAddr cgtInitCanonAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb ∗
          (Rsave ∗ ptsToU64 (pl.atomAddr vdsoFuncCanonId) .full (pl.atomAddr cgtInitCanonAtom.id)) ∗
          exclFuel k) Q := by
  have hword48 : ctx ⊢ CodeWordAt cgtInitCanonAtom.id pl 0x48 0xc80afd02#32 := by
    have hw := codeAtomLoaded_word_noReloc (atom := cgtInitCanonAtom) (pl := pl) (off := 0x48)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    have hweq : word32OfBytesLE cgtInitCanonAtom.bytes 0x48 = 0xc80afd02#32 := by decide +kernel
    rw [hweq] at hw
    exact Entails.trans hcode hw
  intro k
  induction k with
  | zero =>
      intro rb hx2 hx8 hx9 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28
      have hal8 : Arm64.MemWidth.X64.isAligned rb.x8 = true := by
        simp only [Arm64.MemWidth.isAligned, hx8, beq_iff_eq]; bv_solve
      sym_steps
      sym_branch hne
      · exfalso; simp [hx9] at hne
      · let rb1 : MachineRegs :=
          { rb with
            x10 := pl.atomAddr cgtInitCanonAtom.id
            pstate := subPState (pl.atomAddr cgtInitCanonAtom.id) rb.x9 }
        refine Reaches.mono_pre ?_
          (step_word_stxr (ctx := ctx) (R := Rsave) (atomId := cgtInitCanonAtom.id) (pl := pl)
            (off := 0x48) (w0 := 0xc80afd02#32) (sz := .X64) (rel := true)
            (rs := .gpr 10#5) (rn := .gpr 8#5) (rt := .gpr 2#5)
            (rb := rb1) (ea := pl.atomAddr vdsoFuncCanonId)
            (oldBs := leBytes64 (pl.atomAddr cgtInitCanonAtom.id)) (newBs := leBytes64 0#64) (k := 0)
            hword48 (by decide)
            (by simp only [checkAtomicAligned, checkRegSPAlignedPure, MachineRegs.readReg64,
                  MachineRegs.readGpr, rb1]; exact hal8)
            (by simp only [MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx8]; rfl)
            (leBytes64_len _)
            (by simp only [evalStxrBytes, MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx2]; rfl)
            ?_ (fun h => (Nat.not_lt_zero 0 h).elim))
        · dsimp only [rb1]; rw [hx8]; unfold ptsToU64; sep_perm
        · rw [show pl.atomAddr cgtInitCanonAtom.id + BitVec.ofNat 64 0x48 + 4#64 =
                pl.atomAddr cgtInitCanonAtom.id + 0x4c#64 by bv_solve]
          sym_steps
          refine reaches_mono_ctx_regs ?_
            (hAt50 _ 0 hx2 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28)
          unfold ptsToU64; sep_perm
  | succ k' ih =>
      intro rb hx2 hx8 hx9 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28
      have hal8 : Arm64.MemWidth.X64.isAligned rb.x8 = true := by
        simp only [Arm64.MemWidth.isAligned, hx8, beq_iff_eq]; bv_solve
      sym_steps
      sym_branch hne
      · exfalso; simp [hx9] at hne
      · let rb1 : MachineRegs :=
          { rb with
            x10 := pl.atomAddr cgtInitCanonAtom.id
            pstate := subPState (pl.atomAddr cgtInitCanonAtom.id) rb.x9 }
        refine Reaches.mono_pre ?_
          (step_word_stxr (ctx := ctx) (R := Rsave) (atomId := cgtInitCanonAtom.id) (pl := pl)
            (off := 0x48) (w0 := 0xc80afd02#32) (sz := .X64) (rel := true)
            (rs := .gpr 10#5) (rn := .gpr 8#5) (rt := .gpr 2#5)
            (rb := rb1) (ea := pl.atomAddr vdsoFuncCanonId)
            (oldBs := leBytes64 (pl.atomAddr cgtInitCanonAtom.id)) (newBs := leBytes64 0#64)
            (k := k' + 1)
            hword48 (by decide)
            (by simp only [checkAtomicAligned, checkRegSPAlignedPure, MachineRegs.readReg64,
                  MachineRegs.readGpr, rb1]; exact hal8)
            (by simp only [MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx8]; rfl)
            (leBytes64_len _)
            (by simp only [evalStxrBytes, MachineRegs.readReg64, MachineRegs.readGpr, rb1, hx2]; rfl)
            ?_ ?_)
        · dsimp only [rb1]; rw [hx8]; unfold ptsToU64; sep_perm
        · rw [show pl.atomAddr cgtInitCanonAtom.id + BitVec.ofNat 64 0x48 + 4#64 =
                pl.atomAddr cgtInitCanonAtom.id + 0x4c#64 by bv_solve]
          sym_steps
          refine reaches_mono_ctx_regs ?_
            (hAt50 _ (k' + 1) hx2 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28)
          unfold ptsToU64; sep_perm
        · intro _
          rw [show pl.atomAddr cgtInitCanonAtom.id + BitVec.ofNat 64 0x48 + 4#64 =
                pl.atomAddr cgtInitCanonAtom.id + 0x4c#64 by bv_solve]
          sym_branch hcbnz
          refine reaches_mono_ctx_regs ?_
            (ih _ hx2 hx8 hx9 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28)
          unfold ptsToU64; sep_perm

public section

/-- Placement-generic proof of `cgtInitCanonAtom` when `__vdsosym` returns `0#64`. -/
theorem cgt_init_no_vdso_atom_ok
    (hcode : ctx ⊢ CodeAtomLoaded cgtInitCanonAtom pl)
    (hven24 : pl.veneerAt cgtInitCanonAtom.id 0x24 = none)
    (hvdso_al : (pl.atomAddr vdsoFuncCanonId).toNat % 8 = 0)
    (hvdsosym : AbiCallOk onExit (pl.symAddr "__vdsosym") ctx vdsosymAbsentSpec) :
    AbiCallOk onExit (pl.atomAddr cgtInitCanonAtom.id) ctx
      (cgtInitNoVdsoSpec (pl.atomAddr vdsoFuncCanonId) (pl.atomAddr cgtInitCanonAtom.id)) := by
  sym_open_inv
  sym_stack_alloc 32
  sym_steps
  sym_call hvdsosym
  sym_open_inv as ⟨hret0⟩
  sym_step; sym_step; sym_step
  let Rsave : BitVec 64 → SepProp := fun sp =>
    StackBelow sp 128 ∗
    ptsTo sp .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (sp + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let Q : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 160 ∗
            ⌜rb'.x0.truncate 32 = (-38#32)⌝ ∗
              ptsToU64 (pl.atomAddr vdsoFuncCanonId) .full 0#64
  refine Reaches.intro_exclFuel fun k => ?_
  refine reaches_mono_fuel_ctx_regs ?_
    (cgt_init_cas_loop_ok pl ctx hcode hvdso_al (rb0.sp - 32#64) rb0 Q (Rsave (rb0.sp - 32#64))
      (fun rb k' hx2 hsp_eq hsimd_eq h21 h22 h23 h24 h25 h26 h27 h28 => by
        rcases hsimd_eq with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
        have hsp_rb : rb.sp.toNat % 16 = 0 := by rw [hsp_eq]; bv_solve
        have hsp_al : rb.spAligned = true := by
          simp only [MachineRegs.spAligned, hsp_eq, beq_iff_eq]; bv_solve
        rw [← hsp_eq]
        dsimp only [Rsave]
        sym_branch hcbz
        · sym_steps
          rw [hsp_eq, show rb0.sp - 32#64 + 32#64 = rb0.sp by bv_solve]
          dsimp only [Q]
          sym_stack_free
          sym_pack_post
        · exfalso; simp [hx2] at hcbz)
      k _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · dsimp only [Rsave]; sep_perm
  · exact hret0
  · rfl
  · rfl
  · rfl
  · exact ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem cgt_init_no_vdso_sym_ok {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr cgtInitCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cgtInitCanonAtom pl)
    (hven24 : pl.veneerAt cgtInitCanonAtom.id 0x24 = none)
    (hvdso_al : (pl.atomAddr vdsoFuncCanonId).toNat % 8 = 0)
    (hvdsosym : AbiCallOk onExit (pl.symAddr "__vdsosym") ctx vdsosymAbsentSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cgtInitNoVdsoSpec (pl.atomAddr vdsoFuncCanonId) (pl.atomAddr cgtInitCanonAtom.id)) :=
  AbiCallOk.of_sym_eq hsym (cgt_init_no_vdso_atom_ok pl ctx hcode hven24 hvdso_al hvdsosym)

theorem cgt_init_no_vdso_codeAtom_ok {atom : CodeAtom}
    (vdsoFuncId verStrId nameStrId : AtomId)
    (hMatch : matchesCgtInit vdsoFuncId verStrId nameStrId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven24 : pl.veneerAt atom.id 0x24 = none)
    (hvdso_al : (pl.atomAddr vdsoFuncId).toNat % 8 = 0)
    (hvdsosym : AbiCallOk onExit (pl.symAddr "__vdsosym") ctx vdsosymAbsentSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (cgtInitNoVdsoSpec (pl.atomAddr vdsoFuncId) (pl.atomAddr atom.id)) := by
  have hcode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  exact cgt_init_no_vdso_atom_ok
    (remapAtomPlacement (clockGettimeIdMap clockGettimeCanonId atom.id vdsoFuncId verStrId nameStrId) pl)
    ctx hcode' hven24 hvdso_al hvdsosym

theorem cgt_init_no_vdso_codeAtom_sym_ok {sym : String} {atom : CodeAtom}
    (vdsoFuncId verStrId nameStrId : AtomId)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesCgtInit vdsoFuncId verStrId nameStrId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven24 : pl.veneerAt atom.id 0x24 = none)
    (hvdso_al : (pl.atomAddr vdsoFuncId).toNat % 8 = 0)
    (hvdsosym : AbiCallOk onExit (pl.symAddr "__vdsosym") ctx vdsosymAbsentSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (cgtInitNoVdsoSpec (pl.atomAddr vdsoFuncId) (pl.atomAddr atom.id)) :=
  AbiCallOk.of_sym_eq hsym
    (cgt_init_no_vdso_codeAtom_ok pl ctx vdsoFuncId verStrId nameStrId hMatch hcode hven24 hvdso_al hvdsosym)

end

end CgtInit

/-! ## 4. `clock_gettime` Proofs (`clockGettimeCanonAtom` + Turnkey `VdsoFuncInv` Bundle) -/

section ClockGettime

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]

omit [SepPersistent ctx] in
private theorem cgt_svc_word
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl) :
    ctx ⊢ codeAt (pl.atomAddr clockGettimeCanonAtom.id + 0x58#64) (leBytes32 svc0InstrWord) := by
  have h1 := codeAtomLoaded_word_noReloc (atom := clockGettimeCanonAtom) (pl := pl) (off := 0x58)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  rw [show word32OfBytesLE clockGettimeCanonAtom.bytes 0x58 = svc0InstrWord by decide +kernel] at h1
  exact Entails.trans (Entails.trans hcode h1) (sepConj_elim_right _ _)

omit [SepPersistent ctx] in
private theorem with_cgt_align58 {R : SepProp} {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hcont : (pl.atomAddr clockGettimeCanonAtom.id + 0x58#64).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  apply Reaches.assert_pure
    (Entails.trans (sepConj_elim_left ctx R)
      (Entails.trans hcode (codeAtomLoaded_bounds clockGettimeCanonAtom pl)))
  intro hb
  have hal4 : (pl.atomAddr clockGettimeCanonAtom.id).toNat % 4 = 0 := hb.2.1
  exact hcont (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem sxtw_trunc32_eq (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)).getLsbD i = true := by
    have : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
    rw [this, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi, show i < 64 by omega]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, hmask, Bool.and_true, Bool.not_true, Bool.and_false,
    Bool.or_false]

private theorem mov_w_trunc32_eq (x : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 x)))).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- Shared `+0x4c` direct `SYS_clock_gettime` continuation (uninit 16B `timespec`). -/
private theorem cgt_at4c_uninit_ok
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (rb0 : MachineRegs) (remStack : Nat) (extraRes : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 32 ≤ rb0.sp.toNat)
    (rb : MachineRegs) (hx19 : rb.x19 = rb0.x1) (hclk : (rb.x20.truncate 32).toNat ≤ 7)
    (hsp_eq : rb.sp = rb0.sp - 32#64) (hsimd : SimdD8To15Eq rb0.simd rb.simd)
    (hx21 : rb.x21 = rb0.x21) (hx22 : rb.x22 = rb0.x22) (hx23 : rb.x23 = rb0.x23)
    (hx24 : rb.x24 = rb0.x24) (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hx27 : rb.x27 = rb0.x27) (hx28 : rb.x28 = rb0.x28) :
    Reaches onExit (pl.atomAddr clockGettimeCanonAtom.id + 0x4c#64)
      (ctx ∗ regsOwn rb ∗
        (StackBelow (rb0.sp - 32#64) remStack ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        ptsToUninit rb0.x1 16 ∗ extraRes)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (32 + remStack) ∗
                extraRes ∗ ⌜rb'.x0 = 0#64⌝ ∗
                  ∃ₛ ts : Timespec, ptsTo rb0.x1 .full (encodeTimespec ts)) := by
  rcases hsimd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  have hsp_rb : rb.sp.toNat % 16 = 0 := by rw [hsp_eq]; bv_solve
  have hsp_al : rb.spAligned = true := by
    simp only [MachineRegs.spAligned, hsp_eq, beq_iff_eq]; bv_solve
  refine with_cgt_align58 pl ctx hcode fun hpc_al => ?_
  sym_steps
  let x0Svc : BitVec 64 :=
    rb.x20 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if rb.x20.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)
  have hclk' : (x0Svc.truncate 32).toNat ≤ 7 := by
    rw [sxtw_trunc32_eq rb.x20]; exact hclk
  let rbSvc : MachineRegs := { rb with x0 := x0Svc, x1 := rb0.x1, x8 := SYS_CLOCK_GETTIME }
  refine Reaches.mono_pre ?_
    (Reaches.step_sys_clock_gettime_uninit_in_ctx (onExit := onExit)
      (pc := pl.atomAddr clockGettimeCanonAtom.id + 0x58#64) (ctx := ctx) (rb := rbSvc)
      (R := (StackBelow (rb0.sp - 32#64) remStack ∗
              ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
            extraRes)
      (cgt_svc_word pl ctx hcode) hpc_al rfl hclk' fun ts => ?_)
  · dsimp only [rbSvc, x0Svc]
    rw [hx19, show BitVec.zeroExtend 64 (BitVec.truncate 32 113#64) = SYS_CLOCK_GETTIME from rfl]
    sep_perm
  · rw [show pl.atomAddr clockGettimeCanonAtom.id + 0x58#64 + 4#64 =
          pl.atomAddr clockGettimeCanonAtom.id + 0x5c#64 by bv_solve]
    rw [← hsp_eq]
    sym_steps
    sym_call hret
    sym_open_inv as ⟨hsr0⟩
    sym_steps
    rw [hsp_eq, show rb0.sp - 32#64 + 32#64 = rb0.sp by bv_solve]
    sym_stack_free
    have hd8 := hcs.d8_eq.trans hv8
    have hd9 := hcs.d9_eq.trans hv9
    have hd10 := hcs.d10_eq.trans hv10
    have hd11 := hcs.d11_eq.trans hv11
    have hd12 := hcs.d12_eq.trans hv12
    have hd13 := hcs.d13_eq.trans hv13
    have hd14 := hcs.d14_eq.trans hv14
    have hd15 := hcs.d15_eq.trans hv15
    sym_pack_post [ts]
    · rw [hsr0]; decide

public section

/-- Direct-syscall proof of `clockGettimeCanonAtom` (`*vdsoAddr = 0#64`, uninit `timespec`). -/
theorem clock_gettime_uninit_atom_ok (dqVdso : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx
      (clockGettimeUninitSpec (pl.atomAddr vdsoFuncCanonId) dqVdso) := by
  sym_open_inv as ⟨hclk⟩
  sym_stack_alloc 32
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine reaches_mono_ctx_regs ?_
    (cgt_at4c_uninit_ok pl ctx hcode hven70 hret rb0 0
      (ptsToU64 (pl.atomAddr vdsoFuncCanonId) dqVdso 0#64) hsp (by omega) _ rfl ?_ rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl)
  · sep_perm
  · rw [mov_w_trunc32_eq]; exact hclk

theorem clock_gettime_uninit_sym_ok {sym : String} (dqVdso : Dfrac)
    (hsym : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeUninitSpec (pl.atomAddr vdsoFuncCanonId) dqVdso) :=
  AbiCallOk.of_sym_eq hsym (clock_gettime_uninit_atom_ok pl ctx dqVdso hcode hven70 hret)

theorem clock_gettime_uninit_codeAtom_ok {atom : CodeAtom} (vdsoFuncId : AtomId) (dqVdso : Dfrac)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (clockGettimeUninitSpec (pl.atomAddr vdsoFuncId) dqVdso) :=
  clock_gettime_uninit_atom_ok
    (remapAtomPlacement (clockGettimeIdMap atom.id cgtInitCanonId vdsoFuncId cgtInitVerStrCanonId cgtInitNameStrCanonId) pl)
    ctx dqVdso (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven70 hret

theorem clock_gettime_uninit_codeAtom_sym_ok {sym : String} {atom : CodeAtom} (vdsoFuncId : AtomId)
    (dqVdso : Dfrac)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeUninitSpec (pl.atomAddr vdsoFuncId) dqVdso) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_uninit_codeAtom_ok pl ctx vdsoFuncId dqVdso hMatch hcode hven70 hret)

theorem clock_gettime_atom_ok (dqVdso : Dfrac) (oldBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx
      (clockGettimeSpec (pl.atomAddr vdsoFuncCanonId) dqVdso oldBytes) :=
  abiCallOk_init_of_uninit_cgt (clock_gettime_uninit_atom_ok pl ctx dqVdso hcode hven70 hret)

theorem clock_gettime_sym_ok {sym : String} (dqVdso : Dfrac) (oldBytes : List (BitVec 8))
    (hsym : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeSpec (pl.atomAddr vdsoFuncCanonId) dqVdso oldBytes) :=
  AbiCallOk.of_sym_eq hsym (clock_gettime_atom_ok pl ctx dqVdso oldBytes hcode hven70 hret)

theorem clock_gettime_codeAtom_ok {atom : CodeAtom} (vdsoFuncId : AtomId) (dqVdso : Dfrac)
    (oldBytes : List (BitVec 8))
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (clockGettimeSpec (pl.atomAddr vdsoFuncId) dqVdso oldBytes) :=
  abiCallOk_init_of_uninit_cgt
    (clock_gettime_uninit_codeAtom_ok pl ctx vdsoFuncId dqVdso hMatch hcode hven70 hret)

theorem clock_gettime_codeAtom_sym_ok {sym : String} {atom : CodeAtom} (vdsoFuncId : AtomId)
    (dqVdso : Dfrac) (oldBytes : List (BitVec 8))
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeSpec (pl.atomAddr vdsoFuncId) dqVdso oldBytes) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_codeAtom_ok pl ctx vdsoFuncId dqVdso oldBytes hMatch hcode hven70 hret)

/-- General indirect/vDSO proof of `clockGettimeCanonAtom` (`*vdsoAddr = vdsoFn ≠ 0#64`, uninit). -/
theorem clock_gettime_vdso_uninit_atom_ok (vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx
      (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) := by
  sym_open_inv as ⟨hclk, hne⟩
  sym_stack_alloc 32
  sym_steps
  sym_branch hcbz
  · exfalso; exact hne (beq_iff_eq.mp hcbz)
  · sym_steps
    have hclk_vdso :
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))))).toNat ≤ 7 := by
      have h1 :
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0))) = rb0.x0.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [h1]
      have h2 :
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (rb0.x0.truncate 32))) = rb0.x0.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [h2]; exact hclk
    sym_call hvdso
    refine Reaches.mono_pre (by sep_perm)
      (reaches_or_left
        (P1 := ⌜rb_ret.x0 = 0#64⌝ ∗ ∃ₛ ts : Timespec, ptsTo rb0.x1 .full (encodeTimespec ts))
        (P2 := ⌜rb_ret.x0.truncate 32 = (-38#32)⌝ ∗ ptsToUninit rb0.x1 16) ?_ ?_)
    · sym_open_inv as ⟨ts, hr0⟩
      sym_steps
      sym_branch hcbz0
      · sym_steps
        sym_stack_free
        sym_pack_post [ts]
        · rw [hr0]; decide
      · exfalso
        have : (BitVec.truncate 32 rb_ret.x0 == 0#32) = true := by rw [hr0]; rfl
        exact Bool.false_ne_true (hcbz0.symm.trans this)
    · sym_open_inv as ⟨hr38⟩
      sym_steps
      sym_branch hcbz0
      · exfalso
        rw [show (BitVec.truncate 32 rb_ret.x0 == 0#32) = false by rw [hr38]; rfl] at hcbz0
        exact Bool.false_ne_true hcbz0
      · sym_steps
        sym_branch hne16
        · refine reaches_mono_ctx_regs ?_
            (cgt_at4c_uninit_ok pl ctx hcode hven70 hret rb0 vdsoStack vdsoPost hsp (by omega) _ rfl ?_ rfl
              ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
              rfl rfl rfl rfl rfl rfl rfl rfl)
          · rw [show 32 + vdsoStack - 32 = vdsoStack by omega]; sep_perm
          · rw [mov_w_trunc32_eq]; exact hclk
        · exfalso
          simp only [hr38] at hne16
          simp at hne16

theorem clock_gettime_vdso_uninit_sym_ok {sym : String} (vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_vdso_uninit_atom_ok pl ctx vdsoFn dqVdso vdsoPre vdsoPost vdsoStack hcode hven70 hret hvdso)

theorem clock_gettime_vdso_uninit_codeAtom_ok {atom : CodeAtom} (vdsoFuncId : AtomId)
    (vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (vdsoStack : Nat)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) :=
  clock_gettime_vdso_uninit_atom_ok
    (remapAtomPlacement (clockGettimeIdMap atom.id cgtInitCanonId vdsoFuncId cgtInitVerStrCanonId cgtInitNameStrCanonId) pl)
    ctx vdsoFn dqVdso vdsoPre vdsoPost vdsoStack
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven70 hret hvdso

theorem clock_gettime_vdso_uninit_codeAtom_sym_ok {sym : String} {atom : CodeAtom}
    (vdsoFuncId : AtomId) (vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp)
    (vdsoStack : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_vdso_uninit_codeAtom_ok pl ctx vdsoFuncId vdsoFn dqVdso vdsoPre vdsoPost vdsoStack
      hMatch hcode hven70 hret hvdso)

theorem clock_gettime_vdso_atom_ok (vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx
      (clockGettimeVdsoSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) := by
  have hUn := clock_gettime_vdso_uninit_atom_ok pl ctx vdsoFn dqVdso vdsoPre vdsoPost vdsoStack hcode hven70 hret hvdso
  have hUn' : AbiCallOk onExit (pl.atomAddr clockGettimeCanonAtom.id) ctx
      { stackNeed := 32 + vdsoStack
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ vdsoFn ≠ 0#64⌝ ∗
          (ptsToU64 (pl.atomAddr vdsoFuncCanonId) dqVdso vdsoFn ∗ vdsoPre) ∗
          ptsToUninit rb.x1 16
        post := (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack).post } :=
    AbiCallOk.conseq
      (spec := clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)
      (spec' := { stackNeed := 32 + vdsoStack
                  pre := fun rb =>
                    ⌜(rb.x0.truncate 32).toNat ≤ 7 ∧ vdsoFn ≠ 0#64⌝ ∗
                    (ptsToU64 (pl.atomAddr vdsoFuncCanonId) dqVdso vdsoFn ∗ vdsoPre) ∗
                    ptsToUninit rb.x1 16
                  post := (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack).post })
      (Nat.le_refl _) (fun _ => by dsimp only [clockGettimeVdsoUninitSpec]; sep_perm)
      (fun _ _ => Entails.refl _) hUn
  have hInit := abiCallOk_init_of_uninit_cgt (oldBytes := oldBytes) hUn'
  refine AbiCallOk.conseq
    (spec := { stackNeed := 32 + vdsoStack
               pre := fun rb =>
                 ⌜((rb.x0.truncate 32).toNat ≤ 7 ∧ vdsoFn ≠ 0#64) ∧ oldBytes.length = 16⌝ ∗
                 (ptsToU64 (pl.atomAddr vdsoFuncCanonId) dqVdso vdsoFn ∗ vdsoPre) ∗
                 ptsTo rb.x1 .full oldBytes
               post := (clockGettimeVdsoUninitSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack).post })
    (spec' := clockGettimeVdsoSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack)
    (Nat.le_refl _) (fun rb => ?_)
    (fun _ _ => by dsimp only [clockGettimeVdsoSpec, clockGettimeVdsoUninitSpec]; exact Entails.refl _) hInit
  dsimp only [clockGettimeVdsoSpec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
    pure_sepConj_intro_left ⟨⟨h1, h3⟩, h2⟩ (by sep_perm)

theorem clock_gettime_vdso_sym_ok {sym : String} (vdsoFn : BitVec 64) (dqVdso : Dfrac)
    (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8)) (vdsoStack : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeVdsoSpec (pl.atomAddr vdsoFuncCanonId) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_vdso_atom_ok pl ctx vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack hcode hven70 hret hvdso)

theorem clock_gettime_vdso_codeAtom_ok {atom : CodeAtom} (vdsoFuncId : AtomId)
    (vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp) (oldBytes : List (BitVec 8))
    (vdsoStack : Nat)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (clockGettimeVdsoSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) :=
  clock_gettime_vdso_atom_ok
    (remapAtomPlacement (clockGettimeIdMap atom.id cgtInitCanonId vdsoFuncId cgtInitVerStrCanonId cgtInitNameStrCanonId) pl)
    ctx vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack
    (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)) hven70 hret hvdso

theorem clock_gettime_vdso_codeAtom_sym_ok {sym : String} {atom : CodeAtom}
    (vdsoFuncId : AtomId) (vdsoFn : BitVec 64) (dqVdso : Dfrac) (vdsoPre vdsoPost : SepProp)
    (oldBytes : List (BitVec 8)) (vdsoStack : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hMatch : matchesClockGettime vdsoFuncId atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven70 : pl.veneerAt atom.id 0x70 = none)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hvdso : AbiCallOk onExit vdsoFn ctx
      (vdsoClockGettimeUninitCalleeSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost vdsoStack)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeVdsoSpec (pl.atomAddr vdsoFuncId) vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack) :=
  AbiCallOk.of_sym_eq hsym
    (clock_gettime_vdso_codeAtom_ok pl ctx vdsoFuncId vdsoFn dqVdso vdsoPre vdsoPost oldBytes vdsoStack
      hMatch hcode hven70 hret hvdso)

/-- Shared combiner for turnkey `VdsoFuncInv` bundles from verified `clock_gettime` and `cgt_init`
    contracts. -/
private theorem clock_gettime_vdso_bundle_uninit_of_parts {sym : String}
    (vdsoAddr cgtInitAddr : BitVec 64)
    (hinit_ne : cgtInitAddr ≠ 0#64)
    (hinitRaw : AbiCallOk onExit cgtInitAddr ctx (cgtInitNoVdsoSpec vdsoAddr cgtInitAddr))
    (hdirect : AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeUninitSpec vdsoAddr .full))
    (hvdsocall : AbiCallOk onExit cgtInitAddr ctx
        (vdsoClockGettimeUninitCalleeSpec vdsoAddr cgtInitAddr .full emp (ptsToU64 vdsoAddr .full 0#64) 160) →
      AbiCallOk onExit (pl.symAddr sym) ctx
        (clockGettimeVdsoUninitSpec vdsoAddr cgtInitAddr .full emp (ptsToU64 vdsoAddr .full 0#64) 160)) :
    AbiCallOk onExit (pl.symAddr sym) ctx (clockGettimeBundleUninitSpec vdsoAddr cgtInitAddr) := by
  have hinitCallee : AbiCallOk onExit cgtInitAddr ctx
      (vdsoClockGettimeUninitCalleeSpec vdsoAddr cgtInitAddr .full emp (ptsToU64 vdsoAddr .full 0#64) 160) := by
    rw [AbiCallOk.def_iff] at hinitRaw ⊢
    intro rb cap hsp hcap
    dsimp only [vdsoClockGettimeUninitCalleeSpec]
    refine Reaches.mono_pre
      (P' := ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗
        (ptsToUninit rb.x1 16 ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToU64 vdsoAddr .full cgtInitAddr)))
      (by sep_perm) (Reaches.pure_left fun _ => ?_)
    refine Reaches.conseq (by dsimp only [cgtInitNoVdsoSpec]; sep_perm) (fun pc' => ?_)
      (Reaches.frame (R := ptsToUninit rb.x1 16) (hinitRaw rb cap hsp hcap))
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right (⌜pc' = rb.x30⌝) ?_)
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
    dsimp only [cgtInitNoVdsoSpec]
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right (ptsToU64 vdsoAddr .full 0#64) ?_))))
    exact Entails.trans (by sep_perm) (sepOr_intro_right _ _)
  have hvdso := hvdsocall hinitCallee
  rw [AbiCallOk.def_iff] at hdirect hvdso ⊢
  intro rb cap hsp hcap
  dsimp only [clockGettimeBundleUninitSpec, VdsoFuncInv]
  refine Reaches.mono_pre
    (P' := ⌜(rb.x0.truncate 32).toNat ≤ 7⌝ ∗
      ((∃ₛ v : BitVec 64, ⌜v = cgtInitAddr ∨ v = 0#64⌝ ∗ ptsToU64 vdsoAddr .full v) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit rb.x1 16)))
    (by sep_perm) (Reaches.pure_left fun hclk => ?_)
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun v => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hv => ?_
  rcases hv with rfl | rfl
  · refine Reaches.conseq ?_ (fun pc' => ?_) (hvdso rb cap hsp hcap)
    · dsimp only [clockGettimeVdsoUninitSpec]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) (sepConj_mono_right (StackBelow rb.sp cap)
          (pure_sepConj_intro_left ⟨hclk, hinit_ne⟩ (by sep_perm)))))
    · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [clockGettimeVdsoUninitSpec]
      exact sepConj_mono_left _ (vdsoFuncInv_of_zero _ _)
  · refine Reaches.conseq ?_ (fun pc' => ?_)
      (hdirect rb cap hsp (by dsimp only [clockGettimeBundleUninitSpec, clockGettimeUninitSpec] at hcap ⊢; omega))
    · dsimp only [clockGettimeUninitSpec]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) (sepConj_mono_right (StackBelow rb.sp cap)
          (pure_sepConj_intro_left hclk (by sep_perm)))))
    · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [clockGettimeUninitSpec]
      exact sepConj_mono_left _ (vdsoFuncInv_of_zero _ _)

/-- Turnkey bundle composing `clock_gettime`, `cgt_init`, `__vdsosym`, and `__syscall_ret` over
    `VdsoFuncInv` (uninit `timespec`, `stackNeed = 192`). -/
theorem clock_gettime_vdso_bundle_uninit_sym_ok {sym : String}
    (hsym_cgt : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode_cgt : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven_cgt70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded cgtInitCanonAtom pl)
    (hven_init24 : pl.veneerAt cgtInitCanonAtom.id 0x24 = none)
    (hinit_ne : pl.atomAddr cgtInitCanonAtom.id ≠ 0#64)
    (hvdso_al : (pl.atomAddr vdsoFuncCanonId).toNat % 8 = 0)
    (hsym_vdso : pl.symAddr "__vdsosym" = pl.atomAddr vdsosymCanonAtom.id)
    (hcode_vdso : ctx ⊢ CodeAtomLoaded vdsosymCanonAtom pl)
    (hven_vdso1bc : pl.veneerAt vdsosymCanonAtom.id 0x1bc = none)
    (hven_vdso23c : pl.veneerAt vdsosymCanonAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeBundleUninitSpec (pl.atomAddr vdsoFuncCanonId) (pl.atomAddr cgtInitCanonAtom.id)) :=
  clock_gettime_vdso_bundle_uninit_of_parts pl ctx
    (pl.atomAddr vdsoFuncCanonId) (pl.atomAddr cgtInitCanonAtom.id) hinit_ne
    (cgt_init_no_vdso_atom_ok pl ctx hcode_init hven_init24 hvdso_al
      (vdsosym_absent_sym_ok pl ctx hsym_vdso hcode_vdso hven_vdso1bc hven_vdso23c auxvPtr pairs hauxv hnoEhdr))
    (clock_gettime_uninit_sym_ok pl ctx .full hsym_cgt hcode_cgt hven_cgt70 hret)
    (fun h => clock_gettime_vdso_uninit_sym_ok pl ctx (pl.atomAddr cgtInitCanonAtom.id) .full
      emp (ptsToU64 (pl.atomAddr vdsoFuncCanonId) .full 0#64) 160 hsym_cgt hcode_cgt hven_cgt70 hret h)

/-- Turnkey bundle composing `clock_gettime`, `cgt_init`, `__vdsosym`, and `__syscall_ret` over
    `VdsoFuncInv` (initialized 16B `timespec`, `stackNeed = 192`). -/
theorem clock_gettime_vdso_bundle_sym_ok {sym : String} (oldBytes : List (BitVec 8))
    (hsym_cgt : pl.symAddr sym = pl.atomAddr clockGettimeCanonAtom.id)
    (hcode_cgt : ctx ⊢ CodeAtomLoaded clockGettimeCanonAtom pl)
    (hven_cgt70 : pl.veneerAt clockGettimeCanonAtom.id 0x70 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded cgtInitCanonAtom pl)
    (hven_init24 : pl.veneerAt cgtInitCanonAtom.id 0x24 = none)
    (hinit_ne : pl.atomAddr cgtInitCanonAtom.id ≠ 0#64)
    (hvdso_al : (pl.atomAddr vdsoFuncCanonId).toNat % 8 = 0)
    (hsym_vdso : pl.symAddr "__vdsosym" = pl.atomAddr vdsosymCanonAtom.id)
    (hcode_vdso : ctx ⊢ CodeAtomLoaded vdsosymCanonAtom pl)
    (hven_vdso1bc : pl.veneerAt vdsosymCanonAtom.id 0x1bc = none)
    (hven_vdso23c : pl.veneerAt vdsosymCanonAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeBundleSpec (pl.atomAddr vdsoFuncCanonId) (pl.atomAddr cgtInitCanonAtom.id) oldBytes) :=
  abiCallOk_init_of_uninit_cgt
    (clock_gettime_vdso_bundle_uninit_sym_ok pl ctx hsym_cgt hcode_cgt hven_cgt70 hcode_init hven_init24
      hinit_ne hvdso_al hsym_vdso hcode_vdso hven_vdso1bc hven_vdso23c auxvPtr pairs hauxv hnoEhdr hret)

/-- Template-transported turnkey bundle for any matching `clock_gettime`, `cgt_init`, and
    `__vdsosym` atoms (uninit `timespec`, `stackNeed = 192`). -/
theorem clock_gettime_vdso_bundle_uninit_codeAtom_sym_ok {sym : String}
    {cgtAtom cgtInitAtom vdsoAtom : CodeAtom} (vdsoFuncId verStrId nameStrId : AtomId)
    (hsym_cgt : pl.symAddr sym = pl.atomAddr cgtAtom.id)
    (hMatch_cgt : matchesClockGettime vdsoFuncId cgtAtom = true := by decide)
    (hcode_cgt : ctx ⊢ CodeAtomLoaded cgtAtom pl)
    (hven_cgt70 : pl.veneerAt cgtAtom.id 0x70 = none)
    (hMatch_init : matchesCgtInit vdsoFuncId verStrId nameStrId cgtInitAtom = true := by decide)
    (hcode_init : ctx ⊢ CodeAtomLoaded cgtInitAtom pl)
    (hven_init24 : pl.veneerAt cgtInitAtom.id 0x24 = none)
    (hinit_ne : pl.atomAddr cgtInitAtom.id ≠ 0#64)
    (hvdso_al : (pl.atomAddr vdsoFuncId).toNat % 8 = 0)
    (hsym_vdso : pl.symAddr "__vdsosym" = pl.atomAddr vdsoAtom.id)
    (hMatch_vdso : matchesVdsosym vdsoAtom = true := by decide)
    (hcode_vdso : ctx ⊢ CodeAtomLoaded vdsoAtom pl)
    (hven_vdso1bc : pl.veneerAt vdsoAtom.id 0x1bc = none)
    (hven_vdso23c : pl.veneerAt vdsoAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeBundleUninitSpec (pl.atomAddr vdsoFuncId) (pl.atomAddr cgtInitAtom.id)) :=
  clock_gettime_vdso_bundle_uninit_of_parts pl ctx
    (pl.atomAddr vdsoFuncId) (pl.atomAddr cgtInitAtom.id) hinit_ne
    (cgt_init_no_vdso_codeAtom_ok pl ctx vdsoFuncId verStrId nameStrId hMatch_init hcode_init hven_init24 hvdso_al
      (vdsosym_absent_codeAtom_sym_ok pl ctx hsym_vdso hMatch_vdso hcode_vdso hven_vdso1bc hven_vdso23c
        auxvPtr pairs hauxv hnoEhdr))
    (clock_gettime_uninit_codeAtom_sym_ok pl ctx vdsoFuncId .full hsym_cgt hMatch_cgt hcode_cgt hven_cgt70 hret)
    (fun h => clock_gettime_vdso_uninit_codeAtom_sym_ok pl ctx vdsoFuncId (pl.atomAddr cgtInitAtom.id) .full
      emp (ptsToU64 (pl.atomAddr vdsoFuncId) .full 0#64) 160 hsym_cgt hMatch_cgt hcode_cgt hven_cgt70 hret h)

/-- Template-transported turnkey bundle for any matching `clock_gettime`, `cgt_init`, and
    `__vdsosym` atoms (initialized 16B `timespec`, `stackNeed = 192`). -/
theorem clock_gettime_vdso_bundle_codeAtom_sym_ok {sym : String}
    {cgtAtom cgtInitAtom vdsoAtom : CodeAtom} (vdsoFuncId verStrId nameStrId : AtomId)
    (oldBytes : List (BitVec 8))
    (hsym_cgt : pl.symAddr sym = pl.atomAddr cgtAtom.id)
    (hMatch_cgt : matchesClockGettime vdsoFuncId cgtAtom = true := by decide)
    (hcode_cgt : ctx ⊢ CodeAtomLoaded cgtAtom pl)
    (hven_cgt70 : pl.veneerAt cgtAtom.id 0x70 = none)
    (hMatch_init : matchesCgtInit vdsoFuncId verStrId nameStrId cgtInitAtom = true := by decide)
    (hcode_init : ctx ⊢ CodeAtomLoaded cgtInitAtom pl)
    (hven_init24 : pl.veneerAt cgtInitAtom.id 0x24 = none)
    (hinit_ne : pl.atomAddr cgtInitAtom.id ≠ 0#64)
    (hvdso_al : (pl.atomAddr vdsoFuncId).toNat % 8 = 0)
    (hsym_vdso : pl.symAddr "__vdsosym" = pl.atomAddr vdsoAtom.id)
    (hMatch_vdso : matchesVdsosym vdsoAtom = true := by decide)
    (hcode_vdso : ctx ⊢ CodeAtomLoaded vdsoAtom pl)
    (hven_vdso1bc : pl.veneerAt vdsoAtom.id 0x1bc = none)
    (hven_vdso23c : pl.veneerAt vdsoAtom.id 0x23c = none)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (hauxv : ctx ⊢ AuxvPairsCtx (pl.symAddr "__libc") auxvPtr pairs)
    (hnoEhdr : ∀ p ∈ pairs, p.1 = 0x21#64 → p.2 = 0#64)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (clockGettimeBundleSpec (pl.atomAddr vdsoFuncId) (pl.atomAddr cgtInitAtom.id) oldBytes) :=
  abiCallOk_init_of_uninit_cgt
    (clock_gettime_vdso_bundle_uninit_codeAtom_sym_ok pl ctx vdsoFuncId verStrId nameStrId
      hsym_cgt hMatch_cgt hcode_cgt hven_cgt70 hMatch_init hcode_init hven_init24 hinit_ne hvdso_al
      hsym_vdso hMatch_vdso hcode_vdso hven_vdso1bc hven_vdso23c auxvPtr pairs hauxv hnoEhdr hret)

end

end ClockGettime

end VerifiedLibraries.Musl.Syscalls
