/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.MemScan
public import VerifiedLibraries.Musl.Proofs.MemScanAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.MemCmp
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrlenV4
import VerifiedLibraries.Musl.Generated.StrnlenV4
import VerifiedLibraries.Musl.Generated.MemchrV4

/-!
# ProofLib V5 Byte-Comparison & Scan Proofs (`VerifiedLibraries.Musl.Proofs.MemScan`)

Canonical zero-relocation ProofLib V5 Tier 1 (`BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig/musl linear-scan routines (`stackNeed = 16`, `0` relocations) backed by out-of-source generated
`NoTpidr` certificates (`Generated/{StrlenV4,StrnlenV4,MemchrV4}`), together with `MemCmp`:
1. `strlen` (`strlenSpec`, `strlenPaddedSpec`)
2. `strnlen` (`strnlenSpec`)
3. `memchr` (`memchrSpec`)
4. Re-exported from `MemCmp`: `bcmp` (`bcmpSpec`, `bcmpSameBufSpec`) and `memcmp`
   (`memcmpSpec`, `memcmpSelfSpec`, `memcmpSameBufSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrlenV4
open VerifiedLibraries.Musl.Generated.StrnlenV4
open VerifiedLibraries.Musl.Generated.MemchrV4

/-! ## 1. Shared Bitvector & Atom Helpers -/

private theorem bv64_sub_one_of_pos {r : Nat} (hpos : 1 ≤ r) :
    BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  have hr : r = (r - 1) + 1 := by omega
  conv => lhs; lhs; rw [hr, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_add_ofNat_one (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 idx + 1#64 = base + BitVec.ofNat 64 (idx + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem trunc32_and_255_zext64_trunc32 (c64 : BitVec 64) :
    ((c64.truncate 32 &&& 255#32).zeroExtend 64).truncate 32 = (c64.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (255#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) := by decide
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, h255]
  have hmod : (BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = 2 ^ 8 - 1 := by decide
  rw [hmod, Nat.and_two_pow_sub_one_eq_mod]
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  omega

private theorem matches_strlenAtomOf (id : AtomId) :
    matchesNoRelocAtom strlenCanonAtom (strlenAtomOf id) = true := by
  simp [matchesNoRelocAtom, strlenCanonAtom, strlenAtomOf]

private theorem matches_strnlenAtomOf (id : AtomId) :
    matchesNoRelocAtom strnlenCanonAtom (strnlenAtomOf id) = true := by
  simp [matchesNoRelocAtom, strnlenCanonAtom, strnlenAtomOf]

private theorem matches_memchrAtomOf (id : AtomId) :
    matchesNoRelocAtom memchrCanonAtom (memchrAtomOf id) = true := by
  simp [matchesNoRelocAtom, memchrCanonAtom, memchrAtomOf]

/-! ## 2. `strlen` (`stackNeed = 16`) -/

public section

/-- Exact NUL-terminated `strlen(ptr)` contract (`stackNeed := 16`). -/
@[expose] def strlenSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8])

#derive_abi_frames strlenSpec

/-- Padded `strlen(ptr)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`. -/
@[expose] def strlenPaddedSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strlenPaddedSpec

end

private theorem strlen_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs pad buf : List (BitVec 8))
    (hbuf : buf = bs ++ [0#8] ++ pad) (hnn : 0#8 ∉ bs)
    (hbnd : ptr.toNat + buf.length ≤ 2 ^ 64) :
    BufReaches (promoteFn strlen_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 bs.length)] nrs) ∧
        m' = [.init ptr dq buf])
      0 [.int .w64 ptr] (initRegs Mem2RegPlan.empty) [.init ptr dq buf] := by
  let pfn := promoteFn strlen_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 bs.length)] nrs) ∧
    m' = [.init ptr dq buf]
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [hbuf]; omega
  have hLoop : ∀ (rem idx : Nat),
      idx + rem = bs.length →
      BufReaches pfn symAddr ab 0#64 Stop 1
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx)] [] [.init ptr dq buf] := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have heq : idx = bs.length := by omega
      subst heq
      have hltBuf : bs.length < buf.length := by omega
      have hget : buf[bs.length]'hltBuf = 0#8 := by
        simp only [hbuf, List.append_assoc]
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      buf_enter; buf_pure
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq buf bs.length (by omega) hltBuf
      rw [hget]
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · buf_enter; buf_pure
        exact ⟨⟨[], rfl⟩, rfl⟩
    | succ rem' ih =>
      intro idx hsum
      have hlt : idx < bs.length := by omega
      have hltBuf : idx < buf.length := by omega
      have hget : buf[idx]'hltBuf = bs[idx]'hlt := by
        simp only [hbuf, List.append_assoc]
        rw [List.getElem_append_left hlt]
      have hnz : bs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
      buf_enter; buf_pure
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq buf idx (by omega) hltBuf
      rw [hget]
      buf_pure
      buf_branch
      · rw [ofNat64_add idx 1]
        exact ih (idx + 1) (by omega)
      · rename_i hF
        exfalso
        exact hnz ((zext32_eq_iff _ 0#8).mp (by simpa using hF))
  buf_enter; buf_pure
  exact hLoop bs.length 0 (Nat.zero_add _)

private theorem strlen_of_buf (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs pad buf : List (BitVec 8))
    (extra : Prop) (hbuf : buf = bs ++ [0#8] ++ pad)
    (hExtra : extra → ptr.toNat + buf.length ≤ 2 ^ 64)
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      { stackNeed := 16
        pre := fun rb => ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ extra⌝ ∗ ptsTo ptr dq buf
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq buf } := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strlen_ccTable
  have hLower := strlen_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 1) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0] => ⌜x0 = ptr ∧ 0#8 ∉ bs ∧ extra⌝ ∗ ptsTo ptr dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hnn, hex⟩ => ?_
    subst x0
    let m : BufMem := [.init ptr dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 bs.length)])
      (strlen_bufReaches envCtx.symAddr ab ptr dq bs pad buf hbuf hnn (hExtra hex))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strlen` (`0` relocations, `NoTpidr`). -/
theorem strlen_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strlenSpec ptr dq bs) :=
  strlen_of_buf onExit atom pl ptr dq bs [] (bs ++ [0#8]) (ptr.toNat + bs.length + 1 ≤ 2 ^ 64)
    (by simp) (by simp; omega) hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strlen` over `strlenAtomOf id`. -/
theorem strlen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strlenAtomOf id) pl) (strlenSpec ptr dq bs) :=
  strlen_codeAtom_ok onExit (strlenAtomOf id) pl ptr dq bs (matches_strlenAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strlen` over any matching `CodeAtom`. -/
theorem strlen_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strlen" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strlen_codeAtom_ok onExit atom pl ptr dq bs hMatch)

/-- Symbol-address ProofLib V5 proof for `strlen` over `strlenAtomOf id`. -/
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strlen" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strlenAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenSpec ptr dq bs) :=
  strlen_codeAtom_sym_ok hsym hcode ptr dq bs (matches_strlenAtomOf id)

/-- Padded `strlen` proof over any matching `CodeAtom` via single-cell `BufReaches`. -/
theorem strlen_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strlenPaddedSpec ptr dq bs pad) :=
  strlen_of_buf onExit atom pl ptr dq bs pad (bs ++ [0#8] ++ pad)
    (ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64) rfl (by simp; omega) hMatch

/-- Padded `strlen` proof over `strlenAtomOf id`. -/
theorem strlen_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strlenAtomOf id) pl) (strlenPaddedSpec ptr dq bs pad) :=
  strlen_padded_codeAtom_ok onExit (strlenAtomOf id) pl ptr dq bs pad (matches_strlenAtomOf id)

end

/-! ## 3. `strnlen` (`stackNeed = 16`) -/

public section

/-- Bounded `strnlen(ptr, maxlen)` contract (`stackNeed := 16`). -/
@[expose] def strnlenSpec (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = maxlen ∧ 0#8 ∉ xs ∧
      ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
      (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
    ptsTo ptr dq (xs ++ rest)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 xs.length⌝ ∗
    ptsTo ptr dq (xs ++ rest)

#derive_abi_frames strnlenSpec

end

private theorem strnlen_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8))
    (hnn : 0#8 ∉ xs) (hbnd : ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64)
    (hcases : maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail)) :
    BufReaches (promoteFn strnlen_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 xs.length)] nrs) ∧
        m' = [.init ptr dq (xs ++ rest)])
      0 [.int .w64 ptr, .int .w64 maxlen] (initRegs Mem2RegPlan.empty)
      [.init ptr dq (xs ++ rest)] := by
  let pfn := promoteFn strnlen_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 xs.length)] nrs) ∧
    m' = [.init ptr dq (xs ++ rest)]
  have hLoop : ∀ (rem idx : Nat),
      idx + rem = xs.length → idx < maxlen.toNat →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 (BitVec.ofNat 64 idx), .int .w64 maxlen, .int .w64 ptr]
        [] [.init ptr dq (xs ++ rest)] := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum hidx_lt
      have heq : idx = xs.length := by omega
      subst heq
      rcases hcases with hEq | ⟨_, tail, hrest⟩
      · omega
      · have hltBuf : xs.length < (xs ++ rest).length := by simp [hrest]
        have hget : (xs ++ rest)[xs.length]'hltBuf = 0#8 := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp [hrest]
        buf_enter; buf_pure
        buf_load 0
        · exact BufCell.read_init_w8 ptr dq (xs ++ rest) xs.length (by omega) hltBuf
        rw [hget]
        buf_pure
        buf_branch
        · buf_enter; buf_pure
          exact ⟨⟨[], rfl⟩, rfl⟩
        · rename_i hF; simp at hF
    | succ rem' ih =>
      intro idx hsum hidx_lt
      have hlt : idx < xs.length := by omega
      have hltBuf : idx < (xs ++ rest).length := by simp; omega
      have hnz : xs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
      have hget : (xs ++ rest)[idx]'hltBuf = xs[idx]'hlt := List.getElem_append_left hlt
      buf_enter; buf_pure
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq (xs ++ rest) idx (by omega) hltBuf
      rw [hget]
      buf_pure
      buf_branch
      · rename_i hZ
        exfalso
        exact hnz ((zext32_eq_iff _ 0#8).mp (by simpa using hZ))
      · buf_enter; buf_pure
        buf_branch
        · rename_i hNeM
          rw [ofNat64_add idx 1]
          have hlt64 : idx + 1 < 2 ^ 64 := by have := maxlen.isLt; omega
          have hidx1_lt : idx + 1 < maxlen.toNat := Classical.byContradiction fun hge => by
            have hEqM : maxlen.toNat = idx + 1 := by omega
            have hmEq : maxlen = BitVec.ofNat 64 (idx + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [hEqM, Nat.mod_eq_of_lt hlt64]
            rw [ofNat64_add idx 1, hmEq] at hNeM
            simp at hNeM
          exact ih (idx + 1) (by omega) hidx1_lt
        · rename_i hEqM
          rw [ofNat64_add idx 1] at hEqM
          have hlt64 : idx + 1 < 2 ^ 64 := by have := maxlen.isLt; omega
          have hmEq : maxlen = BitVec.ofNat 64 (idx + 1) := by simpa using hEqM
          have hEqNat : maxlen.toNat = idx + 1 := by
            rw [hmEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
          have hlen_eq : xs.length = idx + 1 := by rcases hcases with h1 | ⟨h1, _⟩ <;> omega
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          rw [hmEq, ← hlen_eq]
  buf_enter; buf_pure
  buf_branch
  · rename_i hz
    have hm0 : maxlen = 0#64 := by simpa using hz
    have hxs0 : xs.length = 0 := by rcases hcases with h1 | ⟨h1, _⟩ <;> simp [hm0] at h1 <;> omega
    buf_enter; buf_pure
    buf_enter; buf_pure
    exact ⟨⟨[], by simp [hxs0]⟩, rfl⟩
  · rename_i hnz
    have hm_pos : 0 < maxlen.toNat := by
      rcases Nat.eq_zero_or_pos maxlen.toNat with h0 | hp
      · exfalso
        have hm0 : maxlen = 0#64 := BitVec.eq_of_toNat_eq (y := 0#64) h0
        simp [hm0] at hnz
      · exact hp
    buf_enter; buf_pure
    exact hLoop xs.length 0 (Nat.zero_add _) hm_pos

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strnlen` (`0` relocations, `NoTpidr`). -/
theorem strnlen_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strnlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strnlenSpec ptr maxlen dq xs rest) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strnlen_ccTable
  have hLower := strnlen_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xsA => match xsA with
      | [x0, x1] =>
        ⌜x0 = ptr ∧ x1 = maxlen ∧ 0#8 ∉ xs ∧
          ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
          (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
        ptsTo ptr dq (xs ++ rest)
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 xs.length⌝ ∗ ptsTo ptr dq (xs ++ rest)
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xsA ab hLen
  match xsA, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, hcases⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init ptr dq (xs ++ rest)]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 xs.length)])
      (strnlen_bufReaches envCtx.symAddr ab ptr maxlen dq xs rest hnn hbnd hcases)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strnlen` over `strnlenAtomOf id`. -/
theorem strnlen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strnlenAtomOf id) pl) (strnlenSpec ptr maxlen dq xs rest) :=
  strnlen_codeAtom_ok onExit (strnlenAtomOf id) pl ptr maxlen dq xs rest (matches_strnlenAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strnlen` over any matching `CodeAtom`. -/
theorem strnlen_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strnlen" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strnlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strnlen") ctx (strnlenSpec ptr maxlen dq xs rest) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strnlen_codeAtom_ok onExit atom pl ptr maxlen dq xs rest hMatch)

/-- Symbol-address ProofLib V5 proof for `strnlen` over `strnlenAtomOf id`. -/
theorem strnlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strnlen" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strnlenAtomOf id) pl)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strnlen") ctx (strnlenSpec ptr maxlen dq xs rest) :=
  strnlen_codeAtom_sym_ok hsym hcode ptr maxlen dq xs rest (matches_strnlenAtomOf id)

end

/-! ## 4. `memchr` (`stackNeed = 16`) -/

public section

/-- `memchr(ptr, c, n)` contract returning `memchrPtr ptr c bs` (`stackNeed := 16`). -/
@[expose] def memchrSpec (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = c ∧ rb.x2.toNat = bs.length ∧
      ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun _ rb' =>
    ⌜rb'.x0 = memchrPtr ptr c bs⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memchrSpec

end

private theorem memchr_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr x1 x2 : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8))
    (hc : x1.truncate 8 = c) (hn : x2.toNat = bs.length) :
    BufReaches (promoteFn memchr_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (memchrPtr ptr c bs)] nrs) ∧
        m' = [.init ptr dq bs])
      0 [.int .w64 ptr, .int .w64 x1, .int .w64 x2] (initRegs Mem2RegPlan.empty)
      [.init ptr dq bs] := by
  let pfn := promoteFn memchr_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (memchrPtr ptr c bs)] nrs) ∧
    m' = [.init ptr dq bs]
  have hlen_lt : bs.length < 2 ^ 64 := by rw [← hn]; exact x2.isLt
  let cMask : BitVec 64 := (x1.truncate 32 &&& 255#32).zeroExtend 64
  have hcMask : cMask.truncate 32 = c.zeroExtend 32 := by
    dsimp only [cMask]; rw [trunc32_and_255_zext64_trunc32, hc]
  have hLoop : ∀ (r idx : Nat),
      1 ≤ r → idx + r = bs.length →
      (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ c) →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 (ptr + BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 r), .int .w64 cMask]
        [] [.init ptr dq bs] := by
    intro r
    induction r with
    | zero => intro _ hpos; omega
    | succ r' ih =>
      intro idx _ hsum hmiss
      have hlt : idx < bs.length := by omega
      buf_enter
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq bs idx (by omega) hlt
      buf_pure
      buf_branch
      · -- hit: `bs[idx] = c`
        rename_i hHit32
        rw [hcMask] at hHit32
        have hHit : bs[idx]'hlt = c := (zext32_eq_iff _ _).mp (by simpa using hHit32)
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        rw [← memchrPtr_of_hit hlt (fun j hj => hmiss j (by omega) hj) hHit]
      · -- miss: `bs[idx] ≠ c`
        rename_i hMiss32
        rw [hcMask] at hMiss32
        have hMiss : bs[idx]'hlt ≠ c := fun h => by simp [h] at hMiss32
        have hmiss' : ∀ j (hj : j < bs.length), j < idx + 1 → bs[j]'hj ≠ c := fun j hj hjlt' => by
          by_cases hjlt : j < idx
          · exact hmiss j hj hjlt
          · have hjeq : j = idx := by omega
            subst hjeq; exact hMiss
        buf_enter; buf_pure
        buf_branch
        · -- `r' + 1 ≠ 1` → continue
          rename_i hNe1
          have hrPos : 1 ≤ r' := by
            rcases Nat.eq_zero_or_pos r' with rfl | hp
            · simp at hNe1
            · exact hp
          rw [bv64_add_ofNat_one, bv64_sub_one_of_pos (by omega)]
          exact ih (idx + 1) hrPos (by omega) hmiss'
        · -- `r' + 1 = 1` → exhausted, return `0`
          rename_i hEq1
          have hr0 : r' = 0 := by
            have hBv : BitVec.ofNat 64 (r' + 1) = 1#64 := by simpa using hEq1
            have ht := congrArg BitVec.toNat hBv
            simp [Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at ht; omega
          have hall : ∀ j (hj : j < bs.length), bs[j]'hj ≠ c := fun j hj => hmiss' j hj (by omega)
          buf_enter; buf_pure
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          rw [← memchrPtr_of_miss (ptr := ptr) hall]
  buf_enter; buf_pure
  buf_branch
  · -- `x2 = 0`
    rename_i hz
    have h0 : x2 = 0#64 := by simpa using hz
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [← hn, h0]; rfl)
    buf_enter; buf_pure
    exact ⟨⟨[], by simp [hnil, memchrPtr, memchrIdx]⟩, rfl⟩
  · -- `x2 ≠ 0`
    rename_i hnz
    have hpos : 1 ≤ bs.length := by
      rcases Nat.eq_zero_or_pos bs.length with h0 | hp
      · exfalso
        have hx0 : x2 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn, h0])
        simp [hx0] at hnz
      · exact hp
    have hx2_eq : x2 = BitVec.ofNat 64 bs.length := by
      apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
    buf_enter; buf_pure
    have hStart := hLoop bs.length 0 hpos (Nat.zero_add _) (fun _ _ h => nomatch h)
    rw [BitVec.add_zero] at hStart
    rw [hx2_eq]
    exact hStart

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `memchr` (`0` relocations, `NoTpidr`). -/
theorem memchr_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memchrSpec ptr c dq bs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memchr_ccTable
  have hLower := memchr_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = c ∧ x2.toNat = bs.length ∧
          ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = memchrPtr ptr c bs⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hc, hn, _, _⟩ => ?_
    subst x0
    let m : BufMem := [.init ptr dq bs]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (memchrPtr ptr c bs)])
      (memchr_bufReaches envCtx.symAddr ab ptr x1 x2 c dq bs hc hn)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `memchr` over `memchrAtomOf id`. -/
theorem memchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memchrAtomOf id) pl) (memchrSpec ptr c dq bs) :=
  memchr_codeAtom_ok onExit (memchrAtomOf id) pl ptr c dq bs (matches_memchrAtomOf id)

/-- Symbol-address ProofLib V5 proof for `memchr` over any matching `CodeAtom`. -/
theorem memchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr c dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memchr_codeAtom_ok onExit atom pl ptr c dq bs hMatch)

/-- Symbol-address ProofLib V5 proof for `memchr` over `memchrAtomOf id`. -/
theorem memchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "memchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (memchrAtomOf id) pl)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr c dq bs) :=
  memchr_codeAtom_sym_ok hsym hcode ptr c dq bs (matches_memchrAtomOf id)

end

end VerifiedLibraries.Musl
