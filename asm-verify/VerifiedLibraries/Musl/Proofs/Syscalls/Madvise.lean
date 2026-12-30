/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Syscalls.Atoms
public import VerifiedLibraries.Musl.Proofs.Syscalls.Defs

import ProofLib.Arm64.Process.MmapFixed
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics

/-!
# Verification of `madvise` (`VerifiedLibraries.Musl.Proofs.Syscalls.Madvise`)

Placement-generic symbolic-execution proofs for stock Zig 0.17.1 `madvise` (`madviseCanonAtom`,
`68` B / `17` insns, `1` reloc to `__errno_location`, raw `SVC #0` for `SYS_madvise = 233`):
- `madvise_invalid_{atom,sym,codeAtom,codeAtom_sym}_ok` (`madviseInvalidSpec`, `stackNeed = 32`)
- `madvise_wipeonfork_{atom,sym,codeAtom,codeAtom_sym}_ok` (`madviseWipeOnForkSpec`, `stackNeed = 0`)
- `madvise_noop_{atom,sym,codeAtom,codeAtom_sym}_ok` (`madviseNoopSpec`, `stackNeed = 0`)
- `madvise_zero_{atom,sym,codeAtom,codeAtom_sym}_ok` (`madviseZeroSpec`, `stackNeed = 0`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Syscalls

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

/-! ## 1. `SVC #0` & Alignment Helpers -/

private theorem madvise_svc_word {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl) :
    ctx ⊢ codeAt (pl.atomAddr madviseCanonAtom.id + 8#64) (leBytes32 svc0InstrWord) := by
  have h1 := codeAtomLoaded_word_noReloc (atom := madviseCanonAtom) (pl := pl) (off := 8)
    (by decide) (by decide) (by decide) (by decide)
  rw [show word32OfBytesLE madviseCanonAtom.bytes 8 = svc0InstrWord by decide] at h1
  exact Entails.trans (Entails.trans hcode h1) (sepConj_elim_right _ _)

private theorem with_madvise_align8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (hcont : (pl.atomAddr madviseCanonAtom.id + 8#64).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  apply Reaches.assert_pure
    (Entails.trans (sepConj_elim_left ctx R)
      (Entails.trans hcode (codeAtomLoaded_bounds madviseCanonAtom pl)))
  intro hb
  have hal4 : (pl.atomAddr madviseCanonAtom.id).toNat % 4 = 0 := hb.2.1
  exact hcont (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem madvise_pc_step (base : BitVec 64) :
    (base + 8#64) + 4#64 = base + 12#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem madvise_mov_w2_trunc32 (x2 : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x2)))).truncate 32 = x2.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem madvise_mov_w2_eq (x2 : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 x2))) =
    (x2.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32 <;> simp [hi, h32]

private theorem madvise_template_remap {pl : LinkPlacement} {atom : CodeAtom}
    (_hMatch : matchesMadvise atom = true) :
    (remapAtomPlacement (fun _ => atom.id) pl).atomAddr madviseCanonAtom.id = pl.atomAddr atom.id ∧
    (remapAtomPlacement (fun _ => atom.id) pl).veneerAt madviseCanonAtom.id 0x24 =
      pl.veneerAt atom.id 0x24 :=
  ⟨rfl, rfl⟩

/-! ## 2. `madvise` Machine Proofs -/

public section

/-- Placement-generic proof of `madviseCanonAtom` for invalid advice (`madviseInvalidSpec`). -/
theorem madvise_invalid_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (hven : pl.veneerAt madviseCanonAtom.id 0x24 = none)
    (herr : ∀ tp, AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr madviseCanonAtom.id) ctx madviseInvalidSpec := by
  sym_open_inv as ⟨hinv⟩
  sym_steps
  apply with_madvise_align8 hcode; intro hal
  have hsvc := madvise_svc_word hcode
  apply Reaches.step_sys_madvise_invalid_advice_in_ctx hsvc hal rfl
  · rw [madvise_mov_w2_trunc32]; exact hinv
  · rw [madvise_pc_step]
    sym_steps
    sym_stack_alloc 32
    sym_steps
    sym_open_inv [ErrnoOwn] as ⟨tp, _⟩
    have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢ CodeAtomLoaded madviseCanonAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herr tp)
    sym_open_inv as ⟨_⟩
    sym_steps
    sym_stack_free
    sym_pack_post [tp, (BitVec.truncate 32 0#64 - BitVec.truncate 32 (-EINVAL))]

/-- Symbol-addressed proof of `madviseCanonAtom` for invalid advice. -/
theorem madvise_invalid_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr madviseCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (hven : pl.veneerAt madviseCanonAtom.id 0x24 = none)
    (herr : ∀ tp, AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx madviseInvalidSpec :=
  AbiCallOk.of_sym_eq hsym (madvise_invalid_atom_ok hcode hven herr)

/-- Template-transported proof of `madvise` for invalid advice on any matching `CodeAtom`. -/
theorem madvise_invalid_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x24 = none)
    (herr : ∀ tp, AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx madviseInvalidSpec := by
  have ⟨hAddr, hVenEq⟩ := madvise_template_remap (pl := pl) hMatch
  have hCode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  rw [← hAddr]
  exact madvise_invalid_atom_ok hCode' (by rw [hVenEq]; exact hven) herr

/-- Symbol-addressed template-transported proof of `madvise` for invalid advice. -/
theorem madvise_invalid_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr atom.id)
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x24 = none)
    (herr : ∀ tp, AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx madviseInvalidSpec :=
  AbiCallOk.of_sym_eq hsym (madvise_invalid_codeAtom_ok hMatch hcode hven herr)

/-- Placement-generic proof of `madviseCanonAtom` for `MADV_WIPEONFORK` (`18`) over any
    `MunmapRegion P addr (Arm64.pageAlignUp len) refund`. -/
theorem madvise_wipeonfork_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (len : Nat) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.atomAddr madviseCanonAtom.id) ctx
      (madviseWipeOnForkSpec addr len P) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hpg, hpos, hlt, hlim⟩
  sym_steps
  apply with_madvise_align8 hcode; intro hal
  have hsvc := madvise_svc_word hcode
  have hlen_eq : rb0.x1.toNat = len := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  sym_frame_keep [P, anonRange addr] as Rframe
  have hanon_rw : anonRange addr (Arm64.pageAlignUp len) =
      anonRange rb0.x0 (Arm64.pageAlignUp rb0.x1.toNat) := by rw [hx0, hlen_eq]
  rw [hanon_rw]
  refine Reaches.conseq
    (show _ ⊢ _ from
      (fun (A B C D E : SepProp) => (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (A ∗ C ∗ D ∗ B ∗ E)))
      _ _ _ _ _)
    (fun _ => Entails.refl _) ?_
  apply Reaches.step_sys_madvise_wipeonfork_in_ctx hsvc hal rfl
    (by dsimp only; rw [madvise_mov_w2_eq, hx2]; decide)
    (by dsimp only; rw [hx0]; exact hpg)
    (by dsimp only; rw [hlen_eq]; exact hpos)
    (by dsimp only; rw [hx0, hlen_eq]; exact hlim)
    (by dsimp only; rw [hx0, hlen_eq]; exact hreg)
  rw [hx0, hlen_eq, madvise_pc_step]
  dsimp only [Rframe]
  norm_regs
  sym_steps
  sym_ret

/-- Symbol-addressed proof of `madviseCanonAtom` for `MADV_WIPEONFORK`. -/
theorem madvise_wipeonfork_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr madviseCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (len : Nat) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseWipeOnForkSpec addr len P) :=
  AbiCallOk.of_sym_eq hsym (madvise_wipeonfork_atom_ok hcode addr len P refund hreg)

/-- Template-transported proof of `madvise` for `MADV_WIPEONFORK`. -/
theorem madvise_wipeonfork_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (len : Nat) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (madviseWipeOnForkSpec addr len P) := by
  have ⟨hAddr, _⟩ := madvise_template_remap (pl := pl) hMatch
  have hCode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  rw [← hAddr]
  exact madvise_wipeonfork_atom_ok hCode' addr len P refund hreg

/-- Symbol-addressed template-transported proof of `madvise` for `MADV_WIPEONFORK`. -/
theorem madvise_wipeonfork_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr atom.id)
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (len : Nat) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseWipeOnForkSpec addr len P) :=
  AbiCallOk.of_sym_eq hsym (madvise_wipeonfork_codeAtom_ok hMatch hcode addr len P refund hreg)

/-- Placement-generic proof of `madviseCanonAtom` for noop hints (`madviseNoopSpec`) over any
    `MunmapRegion P addr (Arm64.pageAlignUp len) refund`. -/
theorem madvise_noop_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (len : Nat) (advice : BitVec 32) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.atomAddr madviseCanonAtom.id) ctx
      (madviseNoopSpec addr len advice P) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hnoop, hpg, hpos, hlt, hlim⟩
  sym_steps
  apply with_madvise_align8 hcode; intro hal
  have hsvc := madvise_svc_word hcode
  have hlen_eq : rb0.x1.toNat = len := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  sym_frame_keep [P, anonRange addr] as Rframe
  have hanon_rw : anonRange addr (Arm64.pageAlignUp len) =
      anonRange rb0.x0 (Arm64.pageAlignUp rb0.x1.toNat) := by rw [hx0, hlen_eq]
  rw [hanon_rw]
  refine Reaches.conseq
    (show _ ⊢ _ from
      (fun (A B C D E : SepProp) => (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (A ∗ C ∗ D ∗ B ∗ E)))
      _ _ _ _ _)
    (fun _ => Entails.refl _) ?_
  apply Reaches.step_sys_madvise_noop_in_ctx hsvc hal rfl
    (by dsimp only; rw [madvise_mov_w2_eq, hx2]; exact hnoop)
    (by dsimp only; rw [hx0]; exact hpg)
    (by dsimp only; rw [hlen_eq]; exact hpos)
    (by dsimp only; rw [hx0, hlen_eq]; exact hlim)
    (by dsimp only; rw [hx0, hlen_eq]; exact hreg)
  rw [hx0, hlen_eq, madvise_pc_step]
  dsimp only [Rframe]
  norm_regs
  sym_steps
  sym_ret

/-- Symbol-addressed proof of `madviseCanonAtom` for noop hints. -/
theorem madvise_noop_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr madviseCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (len : Nat) (advice : BitVec 32) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseNoopSpec addr len advice P) :=
  AbiCallOk.of_sym_eq hsym (madvise_noop_atom_ok hcode addr len advice P refund hreg)

/-- Template-transported proof of `madvise` for noop hints. -/
theorem madvise_noop_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (len : Nat) (advice : BitVec 32) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (madviseNoopSpec addr len advice P) := by
  have ⟨hAddr, _⟩ := madvise_template_remap (pl := pl) hMatch
  have hCode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  rw [← hAddr]
  exact madvise_noop_atom_ok hCode' addr len advice P refund hreg

/-- Symbol-addressed template-transported proof of `madvise` for noop hints. -/
theorem madvise_noop_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr atom.id)
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (len : Nat) (advice : BitVec 32) (P : SepProp) (refund : Nat)
    (hreg : MunmapRegion P addr (Arm64.pageAlignUp len) refund) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseNoopSpec addr len advice P) :=
  AbiCallOk.of_sym_eq hsym (madvise_noop_codeAtom_ok hMatch hcode addr len advice P refund hreg)

/-- Placement-generic proof of `madviseCanonAtom` for zero length (`madviseZeroSpec`). -/
theorem madvise_zero_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (advice : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr madviseCanonAtom.id) ctx (madviseZeroSpec addr advice) := by
  sym_open_inv as ⟨hx0, hx1, hx2, hadv, hpg, hlim⟩
  sym_steps
  apply with_madvise_align8 hcode; intro hal
  have hsvc := madvise_svc_word hcode
  apply Reaches.step_sys_madvise_zero_in_ctx (onExit := onExit) hsvc hal rfl
    (by dsimp only; rw [madvise_mov_w2_eq, hx2]; exact hadv)
    (by dsimp only; rw [hx0]; exact hpg)
    (by dsimp only; exact hx1)
    (by dsimp only; rw [hx0]; exact hlim)
  rw [madvise_pc_step]
  norm_regs
  sym_steps
  sym_ret

/-- Symbol-addressed proof of `madviseCanonAtom` for zero length. -/
theorem madvise_zero_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr madviseCanonAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded madviseCanonAtom pl)
    (addr : BitVec 64) (advice : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseZeroSpec addr advice) :=
  AbiCallOk.of_sym_eq hsym (madvise_zero_atom_ok hcode addr advice)

/-- Template-transported proof of `madvise` for zero length. -/
theorem madvise_zero_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (advice : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (madviseZeroSpec addr advice) := by
  have ⟨hAddr, _⟩ := madvise_template_remap (pl := pl) hMatch
  have hCode' := Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  rw [← hAddr]
  exact madvise_zero_atom_ok hCode' addr advice

/-- Symbol-addressed template-transported proof of `madvise` for zero length. -/
theorem madvise_zero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "madvise" = pl.atomAddr atom.id)
    (hMatch : matchesMadvise atom = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (addr : BitVec 64) (advice : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "madvise") ctx (madviseZeroSpec addr advice) :=
  AbiCallOk.of_sym_eq hsym (madvise_zero_codeAtom_ok hMatch hcode addr advice)

end

end VerifiedLibraries.Musl.Syscalls
