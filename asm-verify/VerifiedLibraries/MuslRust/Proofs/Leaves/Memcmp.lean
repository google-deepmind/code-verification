/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.MemcmpDecomp
import VerifiedLibraries.MuslRust.Generated.BcmpDecomp

/-!
# `memcmp` & `bcmp` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Memcmp`)

Verifies the `musl` byte-comparison code atoms in `MuslRustAtoms` on ProofLib V5 Tier 0
(`MidProg`):
- `memcmpAtom` (`52` B, `13` insns):
  - Exact byte-difference exports (`memcmpCallSpec` / `memcmpSpec`, returning
    `VerifiedLibraries.Musl.Pure.pureMemcmpVal bs1 bs2`): `memcmp_exact_fnSpecAt`,
    `memcmp_exact_sym_fnSpecAt`, `memcmp_exact_atom_ok`, `memcmp_exact_sym_ok`.
  - Backwards-compatible `bcmpSpec` (`w0 = 0 ↔ bs1 = bs2`) exports derived from
    `memcmp_exact_atom_ok`: `memcmp_atom_ok`, `@[fn_spec "memcmp"] memcmp_sym_ok`.
- `bcmpAtom` (`4` B, `1` insn `b memcmp` tail-call): `bcmp_atom_ok`, `@[fn_spec "bcmp"] bcmp_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.MuslRust.Generated.MemcmpDecomp
open VerifiedLibraries.MuslRust.Generated.BcmpDecomp

private def memcmpProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := memcmp_l2, cc := 0 }

private def memcmpExt (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr memcmpAtom.id) memcmp_ccTable

private abbrev memcmpArch (pl : LinkPlacement) (onExit : ProcessOutcome → Prop) : V4Arch SepProp :=
  progArch arm64V4Arch .erased memcmpProg (memcmpExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev memcmpCtx (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := memcmpProg
    ext := memcmpExt pl
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := memcmp_l2
    ab := ab
    post := post }

private theorem u8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega),
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
  exact BitVec.eq_of_toNat_eq ht

private theorem sub1_add_succ_eq (base idx : BitVec 64) :
    (base - 1#64) + (idx + 1#64) = base + idx := by
  rw [BitVec.add_comm idx 1#64, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem trunc32_zext64_u32 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem take_succ_eq_of_getElem {bs1 bs2 : List (BitVec 8)} {idx : Nat}
    (h1 : idx < bs1.length) (h2 : idx < bs2.length)
    (hpref : bs1.take idx = bs2.take idx) (hElem : bs1[idx] = bs2[idx]) :
    bs1.take (idx + 1) = bs2.take (idx + 1) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      hpref, hElem]

private theorem memcmp_loop_v5 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) (hlenLt : bs1.length < 2 ^ 64)
    (hPost : ∀ rv : BitVec 64, rv.truncate 32 = pureMemcmpVal bs1 bs2 →
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢ post [.int .w64 rv]) :
    ∀ (rem idx : Nat), idx + rem = bs1.length → bs1.take idx = bs2.take idx →
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
        (memcmpCtx pl onExit ab post).wpBlk 1
          [.int .w64 p1, .int .w64 (p2 - 1#64),
           .int .w64 (BitVec.ofNat 64 bs1.length), .int .w64 (BitVec.ofNat 64 idx)] := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum hpref
    have hidxEq : idx = bs1.length := by omega
    have hbsEq : bs1 = bs2 := by
      have h1 : bs1.take bs1.length = bs1 := List.take_length
      have h2 : bs2.take bs1.length = bs2 := by rw [hlen]; exact List.take_length
      rw [hidxEq, h1, h2] at hpref
      exact hpref
    subst hidxEq
    prog_steps_block
    simp only [beq_self_eq_true, ite_true]
    prog_steps_block
    prog_steps_block
    refine hPost 0#64 ?_
    rw [hbsEq, pureMemcmpVal_self]
    rfl
  | succ k ih =>
    intro idx hsum hpref
    have hidxLt1 : idx < bs1.length := by omega
    have hidxLt2 : idx < bs2.length := by omega
    have hne : BitVec.ofNat 64 idx ≠ BitVec.ofNat 64 bs1.length := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at ht
      omega
    have hBeqFalse : (BitVec.ofNat 64 idx == BitVec.ofNat 64 bs1.length) = false :=
      beq_eq_false_iff_ne.mpr hne
    prog_steps_block
    simp only [hBeqFalse, Bool.false_eq_true, ite_false]
    prog_steps_block
    refine Entails.trans (by sep_perm :
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ⊢ ptsTo p2 dq2 bs2 ∗ ptsTo p1 dq1 bs1) ?_
    refine wpOps_load_slice_u8_erased (A := memcmpArch pl onExit)
      (base := p2) (dq := dq2) (bs := bs2) (off := idx)
      (by simp [envGet, Val.as64, sub1_add_succ_eq]) hidxLt2 ?_
    refine Entails.trans (by sep_perm :
      ptsTo p2 dq2 bs2 ∗ ptsTo p1 dq1 bs1 ⊢ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ?_
    prog_steps_block
    by_cases hbEq : bs1[idx]'hidxLt1 = bs2[idx]'hidxLt2
    · have hCmpTrue : ((bs1[idx]'hidxLt1).zeroExtend 32 == (bs2[idx]'hidxLt2).zeroExtend 32) = true := by
        rw [hbEq, beq_self_eq_true]
      simp only [hCmpTrue, ite_true]
      have hStep : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hNext := ih (idx + 1) (by omega) (take_succ_eq_of_getElem hidxLt1 hidxLt2 hpref hbEq)
      rw [← hStep] at hNext
      exact hNext
    · have hCmpFalse : ((bs1[idx]'hidxLt1).zeroExtend 32 == (bs2[idx]'hidxLt2).zeroExtend 32) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        exact hbEq (u8_eq_of_zext32_eq hEq)
      simp only [hCmpFalse, Bool.false_eq_true, ite_false]
      prog_steps_block
      prog_steps_block
      refine hPost _ ?_
      rw [trunc32_zext64_u32, trunc32_zext64_u8, trunc32_zext64_u8]
      exact (pureMemcmpVal_of_prefix_diff bs1 bs2 idx hidxLt1 hidxLt2 hpref hbEq).symm

private def bcmpSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcmp"
  | _ => pl.atomAddr bcmpAtom.id

private def bcmpProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := bcmp_l2, cc := 0 }

private def bcmpCallSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    CallSpec :=
  .fn3 (stackNeed := 0)
    (pre := fun a0 a1 n =>
      ⌜a0 = p1 ∧ a1 = p2 ∧ n.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (post := fun _ _ _ ret0 =>
      ⌜ret0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)

public section

/-- `memcmpAtom` satisfies `memcmpCallSpec dq1 dq2 bs1 bs2` (`FnSpecAt`, ProofLib V5 Tier 0). -/
theorem memcmp_exact_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr memcmpAtom.id)
      (memcmpCallSpec dq1 dq2 bs1 bs2) := by
  have hLookup0 : memcmp_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hCcEq : memcmp_cc = aapcs64CallConv 3 1 0 0 false := by decide
  have hSnEq : memcmp_hints.frameSize + memcmp_hints.maxCalleeStack = 0 := by decide
  have hVen : ctx ⊢ AtomVeneersLoaded memcmpAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := memcmpExt pl) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 0)
    (fn := memcmp_l2) (spec := memcmpCallSpec dq1 dq2 bs1 bs2)
    (arm64ExtSound_empty _ _ _) hLookup0 rfl (Nat.le_refl 0)
    (fun envCtx _ _ _ _ => by
      have hLo := memcmp_lowerSound onExit pl ctx envCtx hcode hVen
      simpa [memcmpExt, Arm64EnvCtx.empty, hCcEq, hSnEq] using hLo) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, memcmpCallSpec, CallSpec.fn3]
  refine matchGprList_elim3 (Q := fun a =>
    wpProgCall arm64V4Arch .erased memcmpProg (memcmpExt pl) { tlsBase := 0#64 }
      (fun o _ => onExit o) 0 0 a
      (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets fun rs =>
        ⌜(CallSpec.a64 (rs.map AbiVal.gpr) 0).truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗
        ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 0) dq1 bs1 ∗
        ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1) dq2 bs2))
    fun p1 p2 len => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun ⟨hlen1, hlen2, _, _⟩ => ?_
  have hlen : bs1.length = bs2.length := by omega
  have hlenLt : bs1.length < 2 ^ 64 := by have := len.isLt; omega
  have hlenBv : len = BitVec.ofNat 64 bs1.length := by
    rw [hlen1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  prog_inline
  intro ab _
  prog_steps_block
  have hLoop := memcmp_loop_v5 (pl := pl) (onExit := onExit) (ab := ab)
    (post := fun rets => matchGprList 1 rets fun rs =>
      ⌜(match CallSpec.listGetD (List.map AbiVal.gpr rs) 0 (AbiVal.gpr 0#64) with
            | AbiVal.gpr v => v
            | AbiVal.simd v => BitVec.truncate 64 v).truncate 32 =
            pureMemcmpVal bs1 bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    p1 p2 dq1 dq2 bs1 bs2 hlen hlenLt
    (fun rv hRv => by
      dsimp only [matchGprList, CallSpec.listGetD, List.map]
      exact pure_sepConj_intro_left hRv (Entails.refl _))
    bs1.length 0 (Nat.zero_add _) rfl
  rw [← hlenBv] at hLoop
  exact hLoop

/-- `pl.symAddr "memcmp"` satisfies `memcmpCallSpec dq1 dq2 bs1 bs2` (`FnSpecAt`). -/
theorem memcmp_exact_sym_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcmp")
      (memcmpCallSpec dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact memcmp_exact_fnSpecAt hcode dq1 dq2 bs1 bs2

/-- `memcmpAtom` satisfies exact `memcmpSpec p1 p2 dq1 dq2 bs1 bs2` (`AbiCallOk`). -/
theorem memcmp_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx
      (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  have hCall : AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx
      (memcmpCallSpec dq1 dq2 bs1 bs2).toAbiSpec :=
    abiCallOk_of_fnSpecAt_exact (spec := memcmpCallSpec dq1 dq2 bs1 bs2)
      (nArgs := 3) (nRets := 1) (sn := 0) rfl (memcmp_exact_fnSpecAt hcode dq1 dq2 bs1 bs2)
  rw [AbiCallOk.def_iff] at hCall ⊢
  intro rb cap hsp hcap
  dsimp only [memcmpSpec]
  refine Reaches.conseq (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)) ⊢
      ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hlen, hb1, hb2⟩ => ?_
  refine Reaches.conseq ?_ ?_ (hCall rb cap hsp hcap)
  · change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜bs1.length = rb.x2.toNat ∧ bs2.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 dq1 bs1 ∗ ptsTo rb.x1 dq2 bs2))
    rw [hx0, hx1]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hx2.symm, by omega, by omega, by omega⟩ (Entails.refl _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    change (⌜rb'.x0.truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗
        ptsTo rb.x0 dq1 bs1 ∗ ptsTo rb.x1 dq2 bs2) ⊢
      (⌜rb'.x0.truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    rw [hx0, hx1]
    exact Entails.refl _

/-- `pl.symAddr "memcmp"` satisfies exact `memcmpSpec p1 p2 dq1 dq2 bs1 bs2` (`AbiCallOk`). -/
theorem memcmp_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx
      (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact memcmp_exact_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `memcmpAtom` satisfies `bcmpSpec p1 p2 dq1 dq2 bs1 bs2`. -/
theorem memcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  have hExact := memcmp_exact_atom_ok (onExit := onExit) hcode p1 p2 dq1 dq2 bs1 bs2
  rw [AbiCallOk.def_iff] at hExact ⊢
  intro rb cap hsp hcap
  dsimp only [bcmpSpec]
  refine Reaches.conseq (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)) ⊢
      ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hPre => ?_
  refine Reaches.conseq ?_ ?_ (hExact rb cap hsp hcap)
  · dsimp only [memcmpSpec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left hPre (Entails.refl _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [memcmpSpec]
    refine pure_sepConj_elim_left fun hVal => ?_
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    rw [hVal]
    exact pureMemcmpVal_eq_zero_iff hPre.2.2.2.1

@[fn_spec "memcmp"]
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact memcmp_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `bcmpAtom` (1-instruction `b memcmp` tail-call) satisfies `bcmpSpec` given `memcmp`. -/
theorem bcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hven : pl.veneerAt bcmpAtom.id 0 = none)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : AbiCallOk onExit (pl.symAddr "memcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :
    AbiCallOk onExit (pl.atomAddr bcmpAtom.id) ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded bcmpAtom pl := by
    refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
    refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
    have h0 : r.offset = 0 := by revert r hr; decide
    rw [h0]; exact hven
  have hLookup0 : bcmp_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : bcmp_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hCcEq : bcmp_cc = aapcs64CallConv 3 1 0 0 false := by decide
  have hSnEq : bcmp_hints.frameSize + bcmp_hints.maxCalleeStack = 0 := by decide
  let cs := bcmpCallSpec p1 p2 dq1 dq2 bs1 bs2
  have hMemcmpFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcmp") cs := by
    refine fnSpecAt_of_abiCallOk_conseq (spec := cs) (Nat.le_refl 0) ?_ ?_ hmemcmp
    · intro rb
      change (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
        (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
      exact Entails.refl _
    · intro _ rb' _
      change (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
        (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
          ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
      exact Entails.refl _
  let memcmpV4 := V4CallSpec.ofCallSpecExact 1 3 1 cs
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty (bcmpSymAddr pl) bcmp_ccTable) 0 1 memcmpV4
  let stackOf : SymId → Nat := fun _ => 0
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec (arm64ExtSound_empty (bcmpSymAddr pl) bcmp_ccTable stackOf)
      hLookup1 rfl (Nat.le_refl 0) hMemcmpFn
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv bcmp_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := bcmp_lowerSound onExit pl ctx envCtx hbcmp hVenLoaded (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [bcmp_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero, ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
        bcmpSymAddr] using hSpec)
    simpa [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, bcmpSymAddr,
      stackOf, hCcEq, hSnEq] using hLo
  have hFn : ctx ⊢ FnSpecAt onExit (pl.atomAddr bcmpAtom.id) cs :=
    fnSpecAt_of_callSpec_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf)
      (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 0)
      (fn := bcmp_l2) (spec := cs) hExt hLookup0 rfl (Nat.le_refl 0) hLower (by
        intro args
        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, cs, bcmpCallSpec, CallSpec.fn3]
        refine matchGprList_elim3 (Q := fun a =>
          wpProgCall arm64V4Arch .erased bcmpProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o) 1 0 a
            (fun rets => matchGprList 3 a fun _ => matchGprList 1 rets fun rs =>
              ⌜(CallSpec.a64 (rs.map AbiVal.gpr) 0).truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
              ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2))
          fun a0 a1 len => ?_
        dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
        prog_inline
        intro ab _
        prog_steps_block
        refine wpProgTerm_tailCall_ext_gpr1 (F := emp)
          (xs := [a0, a1, len]) rfl (Or.inl ⟨rfl, rfl, rfl⟩) ?_ rfl ?_ ?_
        · simp [envGetList, envGet]
        · dsimp only [cs, bcmpCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map]
          sep_perm
        · intro r0
          dsimp only [cs, bcmpCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map, matchGprList]
          exact sepConj_elim_left _ _)
  refine abiCallOk_of_fnSpecAt_c (nArgs := 3) (nRets := 1) (sn := 0)
    (spec := cs) (abiSpec := bcmpSpec p1 p2 dq1 dq2 bs1 bs2) rfl (Nat.le_refl 0) ?_ ?_ hFn
  · intro rb
    change (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      (⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    exact Entails.refl _
  · intro _ rb'
    change (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      (⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    exact Entails.refl _

@[fn_spec "bcmp"]
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym_bcmp : pl.symAddr "bcmp" = pl.atomAddr bcmpAtom.id)
    (hsym_memcmp : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id)
    (hven : pl.veneerAt bcmpAtom.id 0 = none)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym_bcmp]
  exact bcmp_atom_ok hven hbcmp (memcmp_sym_ok hsym_memcmp hmemcmp p1 p2 dq1 dq2 bs1 bs2)

end -- public section

end VerifiedLibraries.MuslRust
