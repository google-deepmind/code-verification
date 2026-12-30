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
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.BcmpV4
import VerifiedLibraries.Musl.Generated.MemcmpV4

/-!
# ProofLib V5 Byte-Comparison Proofs (`VerifiedLibraries.Musl.Proofs.MemCmp`)

Canonical zero-relocation ProofLib V5 Tier 1 (`BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig/musl `bcmp` and `memcmp` (`stackNeed = 16`, `0` relocations) backed by out-of-source generated
`NoTpidr` certificates (`Generated/{BcmpV4,MemcmpV4}`):
1. `bcmp` (`bcmpSpec`, `bcmpSameBufSpec`)
2. `memcmp` (`memcmpSpec`, `memcmpSelfSpec`, `memcmpSameBufSpec`)

Re-exported by `VerifiedLibraries.Musl.Proofs.MemScan` and `VerifiedLibraries.Musl`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.BcmpV4 VerifiedLibraries.Musl.Generated.MemcmpV4

/-! ## 1. Shared Buffer-Read & Bitvector Helpers -/

private theorem bv64_sub_one_of_pos {r : Nat} (hpos : 1 ≤ r) :
    BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  have hr : r = (r - 1) + 1 := by omega
  conv => lhs; lhs; rw [hr, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_add_ofNat_one (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 idx + 1#64 = base + BitVec.ofNat 64 (idx + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem take_succ_eq_of_getElem_eq {bs1 bs2 : List (BitVec 8)} {idx : Nat}
    (h1 : idx < bs1.length) (h2 : idx < bs2.length)
    (hpre : bs1.take idx = bs2.take idx) (heq : bs1[idx]'h1 = bs2[idx]'h2) :
    bs1.take (idx + 1) = bs2.take (idx + 1) := by
  rw [List.take_add_one, List.take_add_one, hpre,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, heq]

private theorem eq_of_take_eq_len {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) (hpre : bs1.take bs1.length = bs2.take bs1.length) :
    bs1 = bs2 := by
  rw [List.take_length, hlen, List.take_length] at hpre; exact hpre

private theorem bufCell_read_extract_w8 {base : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {off len : Nat} (hbound : buf.length ≤ 2 ^ 64) (hlen : off + len ≤ buf.length) :
    ∀ i (hi : i < len),
      (BufCell.init base dq buf).read ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) .w8 =
        some (.int .w8 ((buf.extract off (off + len))[i]'(by simp; omega))) := by
  intro i hi
  have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr, BufCell.read_init_w8 base dq buf (off + i) hbound (by omega)]
  congr 2
  simp [List.extract_eq_take_drop]

private theorem matches_bcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom bcmpCanonAtom (bcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, bcmpCanonAtom, bcmpAtomOf]

private theorem matches_memcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom memcmpCanonAtom (memcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, memcmpCanonAtom, memcmpAtomOf]

/-! ## 2. `bcmp` (`stackNeed = 16`) -/

public section

/-- Disjoint `bcmp(p1, p2, n)` contract (`stackNeed := 16`, arbitrary fractions `dq1 dq2`). -/
@[expose] def bcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) = decide (bs1 = bs2)⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames bcmpSpec

/-- Same-buffer `bcmp(base + off1, base + off2, len)` over a single `ptsTo base dq buf`
    (permits overlapping or identical subslices for any `dq : Dfrac`, including `.full`). -/
@[expose] def bcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧
      rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = len ∧
      off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) =
      decide (buf.extract off1 (off1 + len) = buf.extract off2 (off2 + len))⌝ ∗
    ptsTo base dq buf

#derive_abi_frames bcmpSameBufSpec

end

/-- Unified ProofLib V5 `BufReaches` proof for `bcmp_l2` over any two slices in `m : BufMem`
    (covering both disjoint two-buffer and arbitrary overlapping same-buffer calls). -/
private theorem bcmp_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p1 p2 n64 : BitVec 64) (sl1 sl2 : List (BitVec 8)) (len : Nat)
    (m : BufMem) (cell1 cell2 : Nat) (c1 c2 : BufCell)
    (hGet1 : m[cell1]? = some c1) (hGet2 : m[cell2]? = some c2)
    (hn : n64.toNat = len) (hsl1 : sl1.length = len) (hsl2 : sl2.length = len)
    (hRead1 : ∀ i (hi : i < len),
      c1.read (p1 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl1[i]'(by omega))))
    (hRead2 : ∀ i (hi : i < len),
      c2.read (p2 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl2[i]'(by omega)))) :
    BufReaches (promoteFn bcmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (if sl1 = sl2 then 0#64 else 1#64)] nrs) ∧ m' = m)
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  let pfn := promoteFn bcmp_l2 Mem2RegPlan.empty
  let ret : BitVec 64 := if sl1 = sl2 then 0#64 else 1#64
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 ret] nrs) ∧ m' = m
  have hlen_lt : len < 2 ^ 64 := by rw [← hn]; exact n64.isLt
  have hLoop : ∀ (r idx : Nat),
      1 ≤ r → idx + r = len → sl1.take idx = sl2.take idx →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 (p1 + BitVec.ofNat 64 idx),
         .int .w64 (p2 + BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 r)]
        [] m := by
    intro r
    induction r with
    | zero => intro _ hpos; omega
    | succ r' ih =>
      intro idx _ hsum hpre
      have hi : idx < len := by omega
      have hslt1 : idx < sl1.length := by omega
      have hslt2 : idx < sl2.length := by omega
      buf_enter; buf_pure
      buf_load cell1
      · exact hGet1
      · exact hRead1 idx hi
      buf_pure
      buf_load cell2
      · exact hGet2
      · exact hRead2 idx hi
      buf_pure
      buf_branch
      · -- `sl1[idx] ≠ sl2[idx]`
        rename_i hNe32
        have hNeByte : sl1[idx]'hslt1 ≠ sl2[idx]'hslt2 := fun h => by simp [h] at hNe32
        have hNeList : sl1 ≠ sl2 := fun h => hNeByte (by
          have := congrArg (fun l => l[idx]?) h
          rw [List.getElem?_eq_getElem hslt1, List.getElem?_eq_getElem hslt2] at this
          injection this)
        buf_enter; buf_pure
        exact ⟨⟨[], by simp [ret, hNeList]⟩, rfl⟩
      · -- `sl1[idx] = sl2[idx]`
        rename_i hEq32
        have hEqByte : sl1[idx]'hslt1 = sl2[idx]'hslt2 :=
          (zext32_eq_iff _ _).mp (by simpa using hEq32)
        have htake' : sl1.take (idx + 1) = sl2.take (idx + 1) :=
          take_succ_eq_of_getElem_eq hslt1 hslt2 hpre hEqByte
        buf_enter; buf_pure
        buf_branch
        · -- `r' + 1 ≠ 1` → continue
          rename_i hNe1
          have hrPos : 1 ≤ r' := by
            rcases Nat.eq_zero_or_pos r' with rfl | hp
            · simp at hNe1
            · exact hp
          rw [bv64_add_ofNat_one, bv64_add_ofNat_one, bv64_sub_one_of_pos (by omega)]
          exact ih (idx + 1) hrPos (by omega) htake'
        · -- `r' + 1 = 1` → done, all equal
          rename_i hEq1
          have hr0 : r' = 0 := by
            have hBv : BitVec.ofNat 64 (r' + 1) = 1#64 := by simpa using hEq1
            have ht := congrArg BitVec.toNat hBv
            simp [Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at ht; omega
          have hEqList : sl1 = sl2 := eq_of_take_eq_len (by omega)
            (by simpa [hsl1, show idx + 1 = len by omega] using htake')
          buf_enter; buf_pure
          exact ⟨⟨[], by simp [ret, hEqList]⟩, rfl⟩
  buf_enter; buf_pure
  buf_branch
  · -- `n64 = 0`
    rename_i hz
    have hn0 : len = 0 := by
      have h0 : n64 = 0#64 := by simpa using hz
      rw [← hn, h0]; rfl
    have h1 : sl1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : sl2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    buf_enter; buf_pure
    exact ⟨⟨[], by simp [h1, h2]⟩, rfl⟩
  · -- `n64 ≠ 0`
    rename_i hnz
    have hpos : 1 ≤ len := by
      rcases Nat.eq_zero_or_pos len with h0 | hp
      · exfalso
        have h0bv : n64 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn, h0])
        simp [h0bv] at hnz
      · exact hp
    have hx2_eq : n64 = BitVec.ofNat 64 len := by
      apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
    buf_enter; buf_pure
    rw [hx2_eq, ← BitVec.add_zero p1, ← BitVec.add_zero p2]
    exact hLoop len 0 hpos (Nat.zero_add _) rfl

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `bcmp` (`0` relocations, `NoTpidr`). -/
theorem bcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) bcmp_ccTable
  have hLower := bcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let mem : SepProp := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜(r0.truncate 32 == 0#32) = decide (bs1 = bs2)⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hlen, hb1, hb2⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init p1 dq1 bs1, .init p2 dq2 bs2]
    let ret : BitVec 64 := if bs1 = bs2 then 0#64 else 1#64
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp) (rets := [.int .w64 ret])
      (bcmp_bufReaches envCtx.symAddr ab p1 p2 x2 bs1 bs2 bs1.length m 0 1 _ _ rfl rfl
        hn rfl hlen.symm
        (fun i hi => BufCell.read_init_w8 p1 dq1 bs1 i (by omega) hi)
        (fun i hi => BufCell.read_init_w8 p2 dq2 bs2 i (by omega) (by omega)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          refine Entails.trans (by sep_perm) (pure_sepConj_intro_left ?_ (Entails.refl _))
          by_cases h : bs1 = bs2 <;> simp [ret, h])

/-- `AtomId`-parametric ProofLib V5 proof for `bcmp` over `bcmpAtomOf id`. -/
theorem bcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (bcmpAtomOf id) pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_codeAtom_ok onExit (bcmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 (matches_bcmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `bcmp` over any matching `CodeAtom`. -/
theorem bcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "bcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (bcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 hMatch)

/-- Symbol-address ProofLib V5 proof for `bcmp` over `bcmpAtomOf id`. -/
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "bcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (bcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 (matches_bcmpAtomOf id)

/-- Same-buffer `bcmp` proof over any matching `CodeAtom` via single-cell `BufReaches`
    (handles arbitrary overlap without manual fraction splitting). -/
theorem bcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat)
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (bcmpSameBufSpec base dq buf off1 off2 len) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) bcmp_ccTable
  have hLower := bcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let sl1 := buf.extract off1 (off1 + len)
  let sl2 := buf.extract off2 (off2 + len)
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = base + BitVec.ofNat 64 off1 ∧ x1 = base + BitVec.ofNat 64 off2 ∧
          x2.toNat = len ∧ off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜(r0.truncate 32 == 0#32) = decide (sl1 = sl2)⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, ho1, ho2, hbnd⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init base dq buf]
    let ret : BitVec 64 := if sl1 = sl2 then 0#64 else 1#64
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp) (rets := [.int .w64 ret])
      (bcmp_bufReaches envCtx.symAddr ab (base + BitVec.ofNat 64 off1) (base + BitVec.ofNat 64 off2)
        x2 sl1 sl2 len m 0 0 _ _ rfl rfl hn (by simp [sl1]; omega) (by simp [sl2]; omega)
        (bufCell_read_extract_w8 (by omega) ho1)
        (bufCell_read_extract_w8 (by omega) ho2))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          refine Entails.trans (by sep_perm) (pure_sepConj_intro_left ?_ (Entails.refl _))
          by_cases h : sl1 = sl2 <;> simp [ret, h])

/-- Same-buffer `bcmp` proof over `bcmpAtomOf id`. -/
theorem bcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) (off1 off2 len : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (bcmpAtomOf id) pl) (bcmpSameBufSpec base dq buf off1 off2 len) :=
  bcmp_same_buf_codeAtom_ok onExit (bcmpAtomOf id) pl base dq buf off1 off2 len (matches_bcmpAtomOf id)

end

/-! ## 3. `memcmp` (`stackNeed = 16`) -/

public section

/-- Disjoint `memcmp(p1, p2, n)` contract returning exact signed `pureMemcmpVal bs1 bs2`. -/
@[expose] def memcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames memcmpSpec

/-- Self-aliased `memcmp(p, p, bs.length)` contract (`p1 = p2`, single `ptsTo` ownership). -/
@[expose] def memcmpSelfSpec (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p ∧ rb.x1 = p ∧ rb.x2.toNat = bs.length ∧ p.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo p dq bs
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsTo p dq bs

#derive_abi_frames memcmpSelfSpec

/-- Same-buffer `memcmp(base + off1, base + off2, len)` over a single `ptsTo base dq buf`
    (permits overlapping or identical subslices for any `dq : Dfrac`, including `.full`). -/
@[expose] def memcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧
      rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = len ∧
      off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 =
      pureMemcmpVal (buf.extract off1 (off1 + len)) (buf.extract off2 (off2 + len))⌝ ∗
    ptsTo base dq buf

#derive_abi_frames memcmpSameBufSpec

end

/-- Unified ProofLib V5 `BufReaches` proof for `memcmp_l2` over any two slices in `m : BufMem`
    (covering disjoint buffers, same-buffer overlapping subslices, and self-aliased buffers). -/
private theorem memcmp_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p1 p2 n64 : BitVec 64) (sl1 sl2 : List (BitVec 8)) (len : Nat)
    (m : BufMem) (cell1 cell2 : Nat) (c1 c2 : BufCell)
    (hGet1 : m[cell1]? = some c1) (hGet2 : m[cell2]? = some c2)
    (hn : n64.toNat = len) (hsl1 : sl1.length = len) (hsl2 : sl2.length = len)
    (hRead1 : ∀ i (hi : i < len),
      c1.read (p1 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl1[i]'(by omega))))
    (hRead2 : ∀ i (hi : i < len),
      c2.read (p2 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl2[i]'(by omega)))) :
    BufReaches (promoteFn memcmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((pureMemcmpVal sl1 sl2).zeroExtend 64)] nrs) ∧ m' = m)
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  let pfn := promoteFn memcmp_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 ((pureMemcmpVal sl1 sl2).zeroExtend 64)] nrs) ∧ m' = m
  have hlen_lt : len < 2 ^ 64 := by rw [← hn]; exact n64.isLt
  have hLoop : ∀ (r idx : Nat),
      1 ≤ r → idx + r = len → sl1.take idx = sl2.take idx →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 (p1 + BitVec.ofNat 64 idx),
         .int .w64 (p2 + BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 r)]
        [] m := by
    intro r
    induction r with
    | zero => intro _ hpos; omega
    | succ r' ih =>
      intro idx _ hsum hpre
      have hi : idx < len := by omega
      have hslt1 : idx < sl1.length := by omega
      have hslt2 : idx < sl2.length := by omega
      buf_enter; buf_pure
      buf_load cell1
      · exact hGet1
      · exact hRead1 idx hi
      buf_pure
      buf_load cell2
      · exact hGet2
      · exact hRead2 idx hi
      buf_pure
      buf_branch
      · -- `sl1[idx] ≠ sl2[idx]`
        rename_i hNe32
        have hNeByte : sl1[idx]'hslt1 ≠ sl2[idx]'hslt2 := fun h => by simp [h] at hNe32
        have hVal := pureMemcmpVal_of_prefix_diff sl1 sl2 idx hslt1 hslt2 hpre hNeByte
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        rw [hVal]
      · -- `sl1[idx] = sl2[idx]`
        rename_i hEq32
        have hEqByte : sl1[idx]'hslt1 = sl2[idx]'hslt2 :=
          (zext32_eq_iff _ _).mp (by simpa using hEq32)
        have htake' : sl1.take (idx + 1) = sl2.take (idx + 1) :=
          take_succ_eq_of_getElem_eq hslt1 hslt2 hpre hEqByte
        buf_enter; buf_pure
        buf_branch
        · -- `r' + 1 ≠ 1` → continue
          rename_i hNe1
          have hrPos : 1 ≤ r' := by
            rcases Nat.eq_zero_or_pos r' with rfl | hp
            · simp at hNe1
            · exact hp
          rw [bv64_add_ofNat_one, bv64_add_ofNat_one, bv64_sub_one_of_pos (by omega)]
          exact ih (idx + 1) hrPos (by omega) htake'
        · -- `r' + 1 = 1` → done, all equal
          rename_i hEq1
          have hr0 : r' = 0 := by
            have hBv : BitVec.ofNat 64 (r' + 1) = 1#64 := by simpa using hEq1
            have ht := congrArg BitVec.toNat hBv
            simp [Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at ht; omega
          have hEqList : sl1 = sl2 := eq_of_take_eq_len (by omega)
            (by simpa [hsl1, show idx + 1 = len by omega] using htake')
          buf_enter; buf_pure
          buf_enter; buf_pure
          exact ⟨⟨[], by simp [hEqList, pureMemcmpVal_self]⟩, rfl⟩
  buf_enter; buf_pure
  buf_branch
  · -- `n64 = 0`
    rename_i hz
    have hn0 : len = 0 := by
      have h0 : n64 = 0#64 := by simpa using hz
      rw [← hn, h0]; rfl
    have h1 : sl1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : sl2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    buf_enter; buf_pure
    exact ⟨⟨[], by simp [h1, h2, pureMemcmpVal]⟩, rfl⟩
  · -- `n64 ≠ 0`
    rename_i hnz
    have hpos : 1 ≤ len := by
      rcases Nat.eq_zero_or_pos len with h0 | hp
      · exfalso
        have h0bv : n64 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn, h0])
        simp [h0bv] at hnz
      · exact hp
    have hx2_eq : n64 = BitVec.ofNat 64 len := by
      apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
    buf_enter; buf_pure
    rw [hx2_eq, ← BitVec.add_zero p1, ← BitVec.add_zero p2]
    exact hLoop len 0 hpos (Nat.zero_add _) rfl

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `memcmp` (`0` relocations, `NoTpidr`). -/
theorem memcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcmp_ccTable
  have hLower := memcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let mem : SepProp := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0.truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hlen, hb1, hb2⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init p1 dq1 bs1, .init p2 dq2 bs2]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureMemcmpVal bs1 bs2).zeroExtend 64)])
      (memcmp_bufReaches envCtx.symAddr ab p1 p2 x2 bs1 bs2 bs1.length m 0 1 _ _ rfl rfl
        hn rfl hlen.symm
        (fun i hi => BufCell.read_init_w8 p1 dq1 bs1 i (by omega) hi)
        (fun i hi => BufCell.read_init_w8 p2 dq2 bs2 i (by omega) (by omega)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          refine Entails.trans (by sep_perm) (pure_sepConj_intro_left ?_ (Entails.refl _))
          simp)

/-- `AtomId`-parametric ProofLib V5 proof for `memcmp` over `memcmpAtomOf id`. -/
theorem memcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_codeAtom_ok onExit (memcmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 (matches_memcmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `memcmp` over any matching `CodeAtom`. -/
theorem memcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 hMatch)

/-- Symbol-address ProofLib V5 proof for `memcmp` over `memcmpAtomOf id`. -/
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "memcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (memcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 (matches_memcmpAtomOf id)

/-- Same-buffer `memcmp` proof over any matching `CodeAtom` via single-cell `BufReaches`
    (handles arbitrary overlap without manual fraction splitting). -/
theorem memcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat)
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSameBufSpec base dq buf off1 off2 len) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcmp_ccTable
  have hLower := memcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let sl1 := buf.extract off1 (off1 + len)
  let sl2 := buf.extract off2 (off2 + len)
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = base + BitVec.ofNat 64 off1 ∧ x1 = base + BitVec.ofNat 64 off2 ∧
          x2.toNat = len ∧ off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0.truncate 32 = pureMemcmpVal sl1 sl2⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, ho1, ho2, hbnd⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureMemcmpVal sl1 sl2).zeroExtend 64)])
      (memcmp_bufReaches envCtx.symAddr ab (base + BitVec.ofNat 64 off1) (base + BitVec.ofNat 64 off2)
        x2 sl1 sl2 len m 0 0 _ _ rfl rfl hn (by simp [sl1]; omega) (by simp [sl2]; omega)
        (bufCell_read_extract_w8 (by omega) ho1)
        (bufCell_read_extract_w8 (by omega) ho2))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          refine Entails.trans (by sep_perm) (pure_sepConj_intro_left ?_ (Entails.refl _))
          simp)

/-- Same-buffer `memcmp` proof over `memcmpAtomOf id`. -/
theorem memcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) (off1 off2 len : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSameBufSpec base dq buf off1 off2 len) :=
  memcmp_same_buf_codeAtom_ok onExit (memcmpAtomOf id) pl base dq buf off1 off2 len (matches_memcmpAtomOf id)

/-- Self-aliased `memcmp` proof over any matching `CodeAtom`. -/
theorem memcmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSelfSpec p dq bs) := by
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_) (fun _ rb' => ?_)
    (memcmp_same_buf_codeAtom_ok onExit atom pl p dq bs 0 0 bs.length hMatch)
  · dsimp only [memcmpSelfSpec, memcmpSameBufSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨by simpa using h1, by simpa using h2, h3, Nat.zero_add _ ▸ Nat.le_refl _,
       Nat.zero_add _ ▸ Nat.le_refl _, h4⟩ (Entails.refl _)
  · dsimp only [memcmpSelfSpec, memcmpSameBufSpec]
    rw [pureMemcmpVal_self]; exact Entails.refl _

/-- Self-aliased `memcmp` proof over `memcmpAtomOf id`. -/
theorem memcmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSelfSpec p dq bs) :=
  memcmp_self_codeAtom_ok onExit (memcmpAtomOf id) pl p dq bs (matches_memcmpAtomOf id)

end

end VerifiedLibraries.Musl
