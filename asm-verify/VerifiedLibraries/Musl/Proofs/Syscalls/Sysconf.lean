/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Syscalls.Atoms
public import VerifiedLibraries.Musl.Proofs.Syscalls.Defs

import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics

/-!
# Verification of `sysconf(_SC_PAGESIZE = 30)` (`VerifiedLibraries.Musl.Proofs.Syscalls.Sysconf`)

Placement-generic symbolic-execution proof for stock Zig 0.17.1 / musl 1.2.5 `sysconf`
(`sysconfCanonAtom`, `508` B / `127` insns, with `.rodata` tables `sysconfValuesCanon` and
`sysconfJtCanon`) on `_SC_PAGESIZE` (`30`), reading `libc.page_size` at `__libc + 48` under any
fraction `dq : Dfrac`. Uses direct `sym_*` stepping because `sysconf` dispatches via a `.rodata`
jump table (`br x10`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

/-! ## 1. Read-Only Table Slice & Jump-Table Helpers -/

private theorem sysconfValues_noRelocs : sysconfValuesCanon.relocs = [] := rfl
private theorem sysconfValues_len : sysconfValuesCanon.bytes.length = sysconfValuesCanon.size := by
  decide +kernel
private theorem sysconfJt_noRelocs : sysconfJtCanon.relocs = [] := rfl
private theorem sysconfJt_len : sysconfJtCanon.bytes.length = sysconfJtCanon.size := by
  decide +kernel

private theorem ptsTo_discarded_slice {base : BitVec 64} {bs : List (BitVec 8)}
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .discarded bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .discarded (Pure.readSlice bs off len) := by
  have hsplit : bs = bs.take off ++ Pure.readSlice bs off len ++ bs.drop (off + len) := by
    unfold Pure.readSlice
    have h1 : bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) = bs := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact h1.symm
  have hlen_t : (bs.take off).length = off := by simp; omega
  have hlen_m : (Pure.readSlice bs off len).length = len := by simp [Pure.readSlice]; omega
  have heq : ptsTo base .discarded bs =
      (ptsTo base .discarded (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) .discarded (Pure.readSlice bs off len) ∗
        ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) .discarded (bs.drop (off + len))) := by
    calc ptsTo base .discarded bs
        = ptsTo base .discarded (bs.take off ++ (Pure.readSlice bs off len ++ bs.drop (off + len))) := by
            rw [← List.append_assoc, ← hsplit]
      _ = (ptsTo base .discarded (bs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 off) .discarded (Pure.readSlice bs off len ++ bs.drop (off + len))) := by
            rw [ptsTo_append (by simp [hlen_t, hlen_m]; omega), hlen_t]
      _ = _ := by
            rw [ptsTo_append (by simp [hlen_m]; omega), hlen_m]
  rw [heq]
  sep_frame

private theorem reaches_expose_ctx {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx P R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (h : ctx ⊢ P)
    (hcont : Reaches onExit pc (ctx ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine Reaches.conseq (P' := ctx ∗ P ∗ R) ?_ (fun _ => Entails.refl _) hcont
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (Entails.refl R)) ?_
  refine Entails.trans (by sep_perm : ((ctx ∗ ctx) ∗ R) ⊢ (ctx ∗ ctx ∗ R)) ?_
  exact sepConj_mono (Entails.refl ctx) (sepConj_mono h (Entails.refl R))

private theorem atom_add_step (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem readSlice_pair64_0 (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    rw [show (16 : Nat) = (leBytes64 a ++ leBytes64 b).length by simp [Pure.leBytes64_length]]
    exact Pure.readSlice_full _
  rw [h]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = word64OfBytesLE (leBytes64 a) 0 := by
    simp [word64OfBytesLE, word32OfBytesLE, leBytes64]
  rw [heq]; exact Pure.word64OfBytesLE_leBytes64 a

private theorem readSlice_pair64_8 (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    rw [show (16 : Nat) = (leBytes64 a ++ leBytes64 b).length by simp [Pure.leBytes64_length]]
    exact Pure.readSlice_full _
  rw [h]
  have heq : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = word64OfBytesLE (leBytes64 b) 0 := by
    simp [word64OfBytesLE, word32OfBytesLE, leBytes64]
  rw [heq]; exact Pure.word64OfBytesLE_leBytes64 b

private theorem sysconf_jt_12 :
    BitVec.signExtend 64 (word32OfBytesLE (Pure.readSlice sysconfJtCanon.bytes 12 4) 0) =
    0x128#64 := by
  decide +kernel

/-! ## 2. `sysconf(_SC_PAGESIZE = 30)` Machine Proofs -/

public section

/-- Placement-generic proof of `sysconfCanonAtom` for `_SC_PAGESIZE` (`30`). -/
theorem sysconf_pagesize_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded sysconfCanonAtom pl)
    (hvals : ctx ⊢ RODataAtomLoaded sysconfValuesCanon pl)
    (hjt : ctx ⊢ RODataAtomLoaded sysconfJtCanon pl)
    (dq : Dfrac) (pageSize : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr sysconfCanonAtom.id) ctx
      (sysconfPageSizeSpec (pl.symAddr "__libc") dq pageSize) := by
  sym_open_inv as ⟨hx0, hpg_al, hpg_bnd⟩
  have hro_vals : ctx ⊢ ptsTo (pl.atomAddr sysconfValuesCanon.id) .discarded sysconfValuesCanon.bytes :=
    Entails.trans hvals (roDataAtomLoaded_noRelocs sysconfValues_noRelocs sysconfValues_len)
  have hro_val30 : ctx ⊢
      ptsTo (pl.atomAddr sysconfValuesCanon.id +
        BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) <<< 1) .discarded
        (Pure.readSlice sysconfValuesCanon.bytes 60 2) := by
    have hoff : BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x0) <<< 1 = BitVec.ofNat 64 60 := by
      rw [hx0]; decide
    rw [hoff]
    exact Entails.trans hro_vals (ptsTo_discarded_slice 60 2 (by decide +kernel) (by decide +kernel))
  have hro_jt : ctx ⊢ ptsTo (pl.atomAddr sysconfJtCanon.id) .discarded sysconfJtCanon.bytes :=
    Entails.trans hjt (roDataAtomLoaded_noRelocs sysconfJt_noRelocs sysconfJt_len)
  apply reaches_expose_ctx hro_val30
  apply reaches_expose_ctx hro_jt
  sym_stack_alloc 544
  sym_steps
  sym_branch hbr1
  · exfalso; simp only [hx0] at hbr1; revert hbr1; decide
  · sym_steps
    sym_branch hbr2
    · exfalso; simp only [hx0] at hbr2; revert hbr2; decide
    · sym_steps
      sym_branch hbr3
      · sym_steps
        rw [sysconf_jt_12, atom_add_step]
        sym_steps
        simp only [readSlice_pair64_0, readSlice_pair64_8]
        sym_stack_free
        sym_ret
      · exfalso; simp only [hx0] at hbr3; revert hbr3; decide

/-- Symbol-addressed proof of `sysconfCanonAtom` for `_SC_PAGESIZE` (`30`). -/
theorem sysconf_pagesize_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "sysconf" = pl.atomAddr sysconfCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded sysconfCanonAtom pl)
    (hvals : ctx ⊢ RODataAtomLoaded sysconfValuesCanon pl)
    (hjt : ctx ⊢ RODataAtomLoaded sysconfJtCanon pl)
    (dq : Dfrac) (pageSize : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "sysconf") ctx
      (sysconfPageSizeSpec (pl.symAddr "__libc") dq pageSize) :=
  AbiCallOk.of_sym_eq hsym (sysconf_pagesize_atom_ok hcode hvals hjt dq pageSize)

/-- Template-transported proof of `sysconf(_SC_PAGESIZE = 30)` for arbitrary caller `CodeAtom` and
    `.rodata` table atoms matching `sysconfCanonAtom`, `sysconfValuesCanon`, and `sysconfJtCanon`. -/
theorem sysconf_pagesize_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {valuesAtom jtAtom : ObjDataAtom}
    {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesSysconf valuesAtom.id jtAtom.id atom = true := by decide)
    (hMatchVals : matchesSysconfValues valuesAtom = true := by decide)
    (hMatchJt : matchesSysconfJt jtAtom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hvals : ctx ⊢ RODataAtomLoaded valuesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded jtAtom pl)
    (dq : Dfrac) (pageSize : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (sysconfPageSizeSpec (pl.symAddr "__libc") dq pageSize) := by
  let idMap := sysconfIdMap atom.id valuesAtom.id jtAtom.id
  have hAddr : (remapAtomPlacement idMap pl).atomAddr sysconfCanonAtom.id = pl.atomAddr atom.id := rfl
  have hCode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hValsMatch : matchesRODataAtomTemplate idMap sysconfValuesCanon valuesAtom = true := by
    unfold matchesSysconfValues at hMatchVals
    unfold matchesRODataAtomTemplate at hMatchVals ⊢
    exact hMatchVals
  have hJtMatch : matchesRODataAtomTemplate idMap sysconfJtCanon jtAtom = true := by
    unfold matchesSysconfJt at hMatchJt
    unfold matchesRODataAtomTemplate at hMatchJt ⊢
    exact hMatchJt
  have hVals' := Entails.trans hvals (roDataAtomLoaded_of_matchesRODataAtomTemplate hValsMatch)
  have hJt' := Entails.trans hjt (roDataAtomLoaded_of_matchesRODataAtomTemplate hJtMatch)
  rw [← hAddr]
  exact sysconf_pagesize_atom_ok hCode' hVals' hJt' dq pageSize

/-- Symbol-addressed template-transported proof of `sysconf(_SC_PAGESIZE = 30)`. -/
theorem sysconf_pagesize_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {valuesAtom jtAtom : ObjDataAtom}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "sysconf" = pl.atomAddr atom.id)
    (hMatch : matchesSysconf valuesAtom.id jtAtom.id atom = true := by decide)
    (hMatchVals : matchesSysconfValues valuesAtom = true := by decide)
    (hMatchJt : matchesSysconfJt jtAtom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hvals : ctx ⊢ RODataAtomLoaded valuesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded jtAtom pl)
    (dq : Dfrac) (pageSize : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "sysconf") ctx
      (sysconfPageSizeSpec (pl.symAddr "__libc") dq pageSize) :=
  AbiCallOk.of_sym_eq hsym
    (sysconf_pagesize_codeAtom_ok hMatch hMatchVals hMatchJt hcode hvals hjt dq pageSize)

end

end VerifiedLibraries.Musl.Syscalls
