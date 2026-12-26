/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.IntscanDecomp
import VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntHelpers

set_option autoImplicit false

/-!
# ProofLib V5 Verification of Musl `__intscan`

Verifies musl's `__intscan(FILE *f, unsigned base, int pok, unsigned long long lim)`
(`intscanAtom`, 96-byte stack frame, 0 allocas, 0 syscalls, 0 `MRS`) directly against
`IntscanDecomp.intscan_l2` using Tier 0 `MidProg` (`ProofLib.Arm64.V5`) and the shared loop/exit
lemmas in `ScanIntHelpers.lean`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Generated.IntscanDecomp
open VerifiedLibraries.MuslRust.ScanIntV5

namespace VerifiedLibraries.MuslRust

public section

/-- Base address of musl's `__intscan` code atom. -/
@[expose] def intscanAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr intscanAtom.id

/-- Persistent code + rodata context for `__intscan`. -/
@[expose] def scanIntCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded intscanAtom pl ∗
  RODataAtomLoaded tableAtom pl ∗
  RODataAtomLoaded intscan_rodata_s4Atom pl

instance instSepPersistentScanIntCodeCtx (pl : LinkPlacement) :
    SepPersistent (scanIntCodeCtx pl) := by
  unfold scanIntCodeCtx; infer_instance

/-- Placement obligations for `__intscan` (no veneers on internal `bl` sites). -/
@[expose] def ScanIntPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__intscan" = pl.atomAddr intscanAtom.id ∧
  pl.veneerAt intscanAtom.id 56 = none ∧
  pl.veneerAt intscanAtom.id 512 = none ∧
  pl.veneerAt intscanAtom.id 628 = none ∧
  pl.veneerAt intscanAtom.id 632 = none ∧
  pl.veneerAt intscanAtom.id 1344 = none ∧
  pl.veneerAt intscanAtom.id 1480 = none ∧
  pl.veneerAt intscanAtom.id 1516 = none

/-- `AbiSpec` for musl's `__intscan(f, base, pok, lim)` over a NUL-terminated buffer `bs`
    at `rpos` with `shlim.msb = false`, `shend` disjoint from `rpos .. rpos + bs.length - 1`,
    parametric over `__shlim(f, 0)` on the `didResetShlim = true` path. -/
@[expose] def intscanSpec (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (tp : BitVec 64) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp) : AbiSpec where
  stackNeed := 0x60 + shStk
  pre rb :=
    ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = pok ∧
      rb.x3 = lim ∧ shlim.msb = false ∧
      0#8 ∈ bs ∧ rpos.toNat + bs.length ≤ 2 ^ 64 ∧
      (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
    ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
    ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh
  post _ rb' :=
    let res := intscanPure bs base pok lim
    ⌜rb'.x0 = res.retVal⌝ ∗
    (if res.didResetShlim then QSh
     else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno))

/-- Existential interface bundle for musl's `__intscan`. -/
structure ScanIntIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  intscan_ok : ∀ {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
      (tp : BitVec 64)
      (f rpos shend shlim lim : BitVec 64)
      (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
      (bs : List (BitVec 8)) (oldErrno : BitVec 32)
      (shStk : Nat) (PSh QSh : SepProp),
    AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp) →
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (pl.symAddr "__intscan") (Ctx ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh)

end

/-! ## 1. Pure Bitvector & `intscanPure` Dispatch Helpers -/

private theorem b5_notSpace_iff (b : BitVec 8) :
    (((if (BitVec.zeroExtend 32 b != 32#32) = true then (4#32).ule (BitVec.zeroExtend 32 b - 9#32) else false) &&
        !if (BitVec.zeroExtend 32 b != 32#32) = true then BitVec.zeroExtend 32 b - 9#32 == 4#32 else false)) =
      !isAsciiSpaceByte b := by
  revert b; decide

private theorem b6_not_sign_iff (b : BitVec 8) :
    (((BitVec.zeroExtend 32 b - 43#32) &&& 4294967293#32) != 0#32) = true ↔
      (b ≠ 0x2b#8 ∧ b ≠ 0x2d#8) := by
  revert b; decide

private theorem b7_neg_mask (b : BitVec 8) :
    BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 b != 45#32) = true then 0#32 else 4294967295#32) =
      if (b == 0x2d#8) = true then 0xffffffff#64 else 0#64 := by
  revert b; decide

private theorem b15_isX_iff (b : BitVec 8) :
    (((BitVec.zeroExtend 32 b ||| 32#32) == 120#32) = true) ↔ ((b ||| 0x20#8) = 0x78#8) := by
  revert b; decide

private theorem b9_base_and_mask_zero (base : BitVec 32)
    (hOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36)) :
    ((base &&& 4294967279#32) == 0#32) = true ↔ (base.toNat = 0 ∨ base.toNat = 16) := by
  have hb : base = BitVec.ofNat 32 base.toNat := by bv_omega
  have hCheck : ∀ n : Nat, (n = 0 ∨ (2 ≤ n ∧ n ≤ 36)) →
      (((BitVec.ofNat 32 n &&& 4294967279#32) == 0#32) = true ↔ (n = 0 ∨ n = 16)) := by
    intro n hn
    match n with
    | 0 => decide
    | 16 => decide
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
    | 30 | 31 | 32 | 33 | 34 | 35 | 36 => decide
    | 1 | _ + 37 => omega
  have h := hCheck base.toNat hOk
  rwa [← hb] at h

private theorem b9_prefix_iff (b : BitVec 8) (base : BitVec 32)
    (hOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36)) :
    ((if BitVec.zeroExtend 32 b == 48#32 then (base &&& 4294967279#32) == 0#32 else false) = true) ↔
      (b = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16)) := by
  have h48 : (BitVec.zeroExtend 32 b == 48#32) = true ↔ b = 0x30#8 := by revert b; decide
  by_cases hb : (BitVec.zeroExtend 32 b == 48#32) = true
  · rw [hb]; simp only [↓reduceIte, h48.mp hb, true_and]
    exact b9_base_and_mask_zero base hOk
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
    intro h0; exact absurd (h48.mpr h0) hb

private theorem b0_bad_base_iff (base : BitVec 32) :
    ((if base.ule 36#32 = true then base == 1#32 else true) = true) ↔
      (base.toNat > 36 ∨ base.toNat = 1) := by
  by_cases hLe : base.toNat ≤ 36
  · have hUle : base.ule 36#32 = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    simp only [hUle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro h1; subst h1; right; decide
    · rintro (hGt | h1)
      · omega
      · apply BitVec.eq_of_toNat_eq; simpa using h1
  · have hUle : base.ule 36#32 = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    simp only [hUle, Bool.false_eq_true, ↓reduceIte, true_iff]; omega

private theorem zext64_u32_eq_ofNat (x : BitVec 32) :
    BitVec.zeroExtend 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

private theorem bv64_sext_zext32_add_one (a : BitVec 64) (b : BitVec 8) :
    a + BitVec.signExtend 64 (BitVec.zeroExtend 32 b) + 1#64 = a + BitVec.ofNat 64 (b.toNat + 1) := by
  have hs : BitVec.signExtend 64 (BitVec.zeroExtend 32 b) = BitVec.ofNat 64 b.toNat := by
    revert b; decide
  rw [hs]; bv_omega

private theorem b31_pow2_eq (base : Nat) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 base) - 1#32) &&& BitVec.truncate 32 (BitVec.ofNat 64 base)) =
      (BitVec.ofNat 32 base - 1#32) &&& BitVec.ofNat 32 base := by
  have ht : BitVec.truncate 32 (BitVec.ofNat 64 base) = BitVec.ofNat 32 base := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [ht]

/-! ## 2. Entry, Whitespace, Sign, Prefix, & Dispatch WP Proofs (`B0..B36`) -/

/-- Invalid-digit path from `B33` (`+0258..+029c`): `shunget(f)` -> `__shlim(f, 0)` -> `errno = EINVAL` -> `B96 [0]`. -/
private theorem wp_invalid_33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    (hshlim : shlim.msb = false) (idx : Nat)
    (hRet : 0#64 = res.retVal) (hErr : 22#32 = res.errnoOpt.getD oldErrno)
    (hReset : res.didResetShlim = true) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        33 [.int .w64 f] := by
  unfold scanState intscanBlkCtx
  prog_steps_block
  rw [shlim_msb_ne_zero_false shlim hshlim]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
  rw [val_encodeLE_w64, hSub]
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (xs := [f, 0#64])
    (F := ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ scanRodataPts pl)
    (by decide) (by dsimp only [intscanExt]; exact Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [shlimV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢
        (emp ∗
         ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
         ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
         ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
        (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
         ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ scanRodataPts pl)) ?_
    exact sepConj_mono
      (sepConj_mono (pure_intro ⟨rfl, rfl⟩)
        (sepConj_mono (sepExists_intro (fun k => ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 k))) idx) (Entails.refl _)))
      (Entails.refl _)
  · prog_ext_call! => errPtr
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hErrPtr => ?_; subst hErrPtr
    prog_steps 5; prog_term; prog_term
    rw [val_encodeLE_w32]
    dsimp only [Bridges.matchGprList, intscanPostBody]
    simp only [hReset, ↓reduceIte, ← hRet, ← hErr]
    refine Entails.trans (by sep_frame : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro trivial) (Entails.refl _))

/-- Valid-base dispatch at `B30` (`+0224..+0254`): routes `base = 10`, power-of-2, or general base. -/
private theorem wp_enter_base_30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : Nat} {neg : Bool}
    (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum base 0 false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum base 0 false (bs.drop idx)).1
              (intscanAccum base 0 false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        30 [.int .w64 (BitVec.zeroExtend 64 bs[idx]), .int .w64 f,
            .int .w64 (BitVec.ofNat 64 base), .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  wp_erased_split
  · -- `base = 10`: B36 -> B12 -> B38 (`wp_base10_32`)
    intro hEq10
    have h10 : base = 10 := by
      have heq : BitVec.truncate 32 (BitVec.ofNat 64 base) = 10#32 := beq_iff_eq.mp hEq10
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] at this
      exact this
    subst h10
    prog_steps_block
    prog_steps_block
    refine Entails.trans ?_ (wp_base10_32 (neg := neg) hshlim hNoShend hReset idx 0 (by omega) hlt hZero hRet hPos hErr)
    unfold scanState scanRodataPts; sep_perm
  · -- `base ≠ 10`: B31 loads `table[bs[idx] + 1]`, branches on `(base - 1) & base == 0`
    intro _
    prog_steps_block
    simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_u8_add_one]
    have hTblLen : bs[idx].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
    prog_steps 3
    simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show intscanDigitVal bs[idx] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[idx]; omega)]
    wp_erased_split
    · -- Power-of-2 base -> B49 (`wp_pow2_49`)
      intro hPowCond
      have hPowBv : (BitVec.ofNat 32 base - 1#32) &&& BitVec.ofNat 32 base = 0#32 := by
        rw [← b31_pow2_eq base]; exact beq_iff_eq.mp hPowCond
      have hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32 := by
        have h := pow2_base_cases (BitVec.ofNat 32 base) (by simp; omega) (by simp; omega) hPowBv
        simpa [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] using h
      refine Entails.trans ?_ (wp_pow2_49 (neg := neg) hPow hshlim hNoShend hReset idx hlt hZero hRet hPos hErr)
      unfold scanState scanRodataPts; sep_perm
    · -- General base -> B32 -> B67 (`wp_general_32`)
      intro _
      prog_steps_block
      refine Entails.trans ?_ (wp_general_32 (neg := neg) hBaseLo hBaseHi hshlim hNoShend hReset idx 0 (by omega) hlt hZero hRet hPos hErr)
      unfold scanState scanRodataPts; sep_perm

/-- Octal (`base = 0`, leading `'0'` not followed by `'x'`/`'X'`) entry at `B17` (`+0140`). -/
private theorem wp_enter_oct_17 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64} {neg : Bool}
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hReset : res.didResetShlim = false)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRet : (intscanFinish (intscanAccum 8 0 false (bs.drop idx)).1
              (intscanAccum 8 0 false (bs.drop idx)).2.1 neg lim).1 = res.retVal)
    (hPos : idx + (intscanAccum 8 0 false (bs.drop idx)).2.2 = res.consumed)
    (hErr : (intscanFinish (intscanAccum 8 0 false (bs.drop idx)).1
              (intscanAccum 8 0 false (bs.drop idx)).2.1 neg lim).2.getD oldErrno = res.errnoOpt.getD oldErrno) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        17 [.int .w64 (BitVec.zeroExtend 64 bs[idx]), .int .w64 f,
            .int .w64 lim, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_u8_add_one]
  have hTblLen : bs[idx].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
  prog_steps 3
  simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show intscanDigitVal bs[idx] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[idx]; omega)]
  refine Entails.trans ?_ (wp_pow2_370 (base := 8) (neg := neg)
    (Or.inr (Or.inr (Or.inl rfl))) hshlim hNoShend hReset idx hlt hZero hRet hPos hErr)
  unfold scanState scanRodataPts; sep_perm

/-- Hex-prefix (`"0x"` / `"0X"`) entry at `B19` (`+016c..+0204`). -/
private theorem wp_enter_hex_19 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {pok : BitVec 32} {neg : Bool}
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (idx : Nat) (hlt2 : idx + 2 < bs.length) (hZero2 : 0#8 ∈ bs.drop (idx + 2))
    (hRes : res =
      if intscanDigitVal bs[idx + 2] ≤ 15 then
        let (v, o, cnt) := intscanAccum 16 0 false (bs.drop (idx + 2))
        let (rv, eo) := intscanFinish v o neg lim
        { retVal := rv, consumed := idx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
      else if pok ≠ 0#32 then
        { retVal := 0#64, consumed := idx + 1, errnoOpt := none, didResetShlim := false }
      else
        { retVal := 0#64, consumed := idx + 2, errnoOpt := none, didResetShlim := true }) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 2) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        19 [.int .w64 f, .int .w64 (BitVec.zeroExtend 64 pok),
            .int .w64 lim, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  have hNeShend : rpos + BitVec.ofNat 64 (idx + 2) ≠ shend := hNoShend (idx + 2) hlt2
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_pure_n 4; prog_store; prog_steps 18
  simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_zext32_add_one]
  have hTblLen : bs[idx + 2].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
  prog_steps 6
  have hAdd1 : rpos + BitVec.ofNat 64 (idx + 2) + 1#64 = rpos + BitVec.ofNat 64 (idx + 3) := by bv_omega
  simp only [val_encodeLE_w64, hAdd1, tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show intscanDigitVal bs[idx + 2] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[idx + 2]; omega)]
  wp_erased_split
  · -- `15 < d` (not a hex digit): B23 -> B24 -> B25 (`pok ≠ 0`) or B26 -> B27 (`pok = 0`)
    intro hGt15
    have hd255 : intscanDigitVal bs[idx + 2] ≤ 255 := intscanDigitVal_le_255 bs[idx + 2]
    have hNotHex : ¬ intscanDigitVal bs[idx + 2] ≤ 15 := by
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx + 2] < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx + 2] < 2 ^ 32), decide_eq_true_eq] at hGt15
      omega
    simp only [hNotHex, ↓reduceIte] at hRes
    prog_steps_block
    rw [shlim_msb_ne_zero_false shlim hshlim]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    wp_erased_split
    · -- `pok = 0`: B26 (unget 1 -> `idx + 2`) -> B27 (`__shlim(f, 0)`) -> B96 [0]
      intro hPok0
      have hP0 : pok = 0#32 := beq_iff_eq.mp hPok0
      simp only [hP0, ne_eq, not_true_eq_false, ↓reduceIte] at hRes
      prog_steps_block
      have hSub1 : rpos + BitVec.ofNat 64 (idx + 3) - 1#64 = rpos + BitVec.ofNat 64 (idx + 2) := by bv_omega
      rw [val_encodeLE_w64, hSub1]
      prog_steps_block
      refine wpProgOps_call_ext_gpr0 (xs := [f, 0#64])
        (F := ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
          ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
          ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes)
        (by decide) (by dsimp only [intscanExt]; exact Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [shlimV4Spec]
        refine Entails.trans (by sep_perm : _ ⊢
            (emp ∗
             ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 2))) ∗
             ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
             ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
            (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
             ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
             ptsTo (pl.atomAddr tableAtomId) .discarded tableAtom.bytes ∗
             ptsTo (pl.atomAddr intscan_rodata_s4AtomId) .discarded intscan_rodata_s4Atom.bytes)) ?_
        exact sepConj_mono
          (sepConj_mono (pure_intro ⟨rfl, rfl⟩)
            (sepConj_mono (sepExists_intro (fun k => ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 k))) (idx + 2)) (Entails.refl _)))
          (Entails.refl _)
      · prog_steps 1; prog_term
        refine Entails.trans ?_ (wp_ret_96_reset (res := res) (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
        sep_frame
    · -- `pok ≠ 0`: B25 (unget 2 -> `idx + 1`) -> B96 [0]
      intro hPokNe0
      have hPNe : pok ≠ 0#32 := beq_eq_false_iff_ne.mp hPokNe0
      have hRes' : res = { retVal := 0#64, consumed := idx + 1, errnoOpt := none, didResetShlim := false } := by
        rw [hRes]; simp [hPNe]
      prog_steps_block
      have hSub2 : rpos + BitVec.ofNat 64 (idx + 3) - 2#64 = rpos + BitVec.ofNat 64 (idx + 1) := by bv_omega
      rw [val_encodeLE_w64, hSub2]
      refine Entails.trans ?_ (wp_ret_96_normal (res := res) (pos := idx + 1) (curErrno := oldErrno)
        (by rw [hRes']) (by rw [hRes']) (by rw [hRes']; rfl) (by rw [hRes']))
      unfold scanState scanRodataPts; sep_perm
  · -- `d ≤ 15`: B21 -> B50 (`wp_pow2_370` with `base = 16`)
    intro hLe15
    have hd255 : intscanDigitVal bs[idx + 2] ≤ 255 := intscanDigitVal_le_255 bs[idx + 2]
    have hHex : intscanDigitVal bs[idx + 2] ≤ 15 := by
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx + 2] < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx + 2] < 2 ^ 32), decide_eq_false_iff_not] at hLe15
      omega
    simp only [hHex, ↓reduceIte] at hRes
    prog_steps_block
    refine Entails.trans ?_ (wp_pow2_370 (res := res) (lim := lim) (base := 16) (neg := neg)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hshlim hNoShend (by rw [hRes]) (idx + 2) hlt2 hZero2
      (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
    unfold scanState scanRodataPts; sep_perm

/-- Non-prefix digit check and base dispatch at `B10` (`+00d8..+0100`, `+0218..+0224`). -/
private theorem wp_dispatch_10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base : BitVec 32} {neg : Bool}
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRes : res =
      let effBase := if base.toNat = 0 then 10 else base.toNat
      if intscanDigitVal bs[idx] < effBase then
        let (v, o, cnt) := intscanAccum effBase 0 false (bs.drop idx)
        let (rv, eo) := intscanFinish v o neg lim
        { retVal := rv, consumed := idx + cnt, errnoOpt := eo, didResetShlim := false }
      else
        { retVal := 0#64, consumed := idx, errnoOpt := some 22#32, didResetShlim := true }) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        10 [.int .w64 (BitVec.zeroExtend 64 bs[idx]), .int .w64 f,
            .int .w64 (BitVec.zeroExtend 64 base), .int .w64 lim,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [progArch_intscanExt_symAddr, intscanSymAddr, bv64_sext_u8_add_one]
  have hTblLen : bs[idx].toNat + 1 < tableAtom.bytes.length := by rw [tableAtom_bytes_len]; omega
  prog_steps 4
  simp only [tableAtom_getElem, bv64_zext_u8_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show intscanDigitVal bs[idx] < 2 ^ 8 by have := intscanDigitVal_le_255 bs[idx]; omega)]
  wp_erased_split
  · -- `base ≠ 0`: B28 checks `base ≤ d`
    intro hBaseNe0
    have hBNe : base.toNat ≠ 0 := by
      intro hz; have h0 : base = 0#32 := by apply BitVec.eq_of_toNat_eq; simpa using hz
      simp [h0] at hBaseNe0
    have ⟨hLo, hHi⟩ : 2 ≤ base.toNat ∧ base.toNat ≤ 36 := by omega
    simp only [hBNe, ↓reduceIte] at hRes
    prog_steps_block
    have hd255 : intscanDigitVal bs[idx] ≤ 255 := intscanDigitVal_le_255 bs[idx]
    wp_erased_split
    · -- invalid digit (`base ≤ d`): B33 (`wp_invalid_33`)
      intro hBadDig
      have hNotDig : ¬ intscanDigitVal bs[idx] < base.toNat := by
        simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 32), decide_eq_true_eq] at hBadDig
        omega
      simp only [hNotDig, ↓reduceIte] at hRes
      refine Entails.trans ?_ (wp_invalid_33 (res := res) hshlim idx (by rw [hRes]) (by rw [hRes]; rfl) (by rw [hRes]))
      unfold scanState scanRodataPts; sep_perm
    · -- valid digit (`d < base`): B29 -> B30 (`wp_enter_base_30`)
      intro hGoodDig
      have hDig : intscanDigitVal bs[idx] < base.toNat := by
        simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 32), decide_eq_false_iff_not] at hGoodDig
        omega
      simp only [hDig, ↓reduceIte] at hRes
      prog_steps_block
      rw [zext64_u32_eq_ofNat base, ← bv64_zext_u8_eq_ofNat bs[idx]]
      refine Entails.trans ?_ (wp_enter_base_30 (res := res) (lim := lim) (base := base.toNat) (neg := neg) hLo hHi hshlim hNoShend
        (by rw [hRes]) idx hlt hZero (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
      unfold scanState scanRodataPts; sep_perm
  · -- `base = 0` (`effBase = 10`): B11 checks `9 < d`
    intro hBaseEq0
    have hB0 : base.toNat = 0 := by
      have heq : base = 0#32 := by simpa [bne] using hBaseEq0
      subst heq; rfl
    simp only [hB0, ↓reduceIte] at hRes
    prog_steps_block
    have hd255 : intscanDigitVal bs[idx] ≤ 255 := intscanDigitVal_le_255 bs[idx]
    wp_erased_split
    · -- `9 < d`: B33 (`wp_invalid_33`)
      intro hGt9
      have hNotDig : ¬ intscanDigitVal bs[idx] < 10 := by
        simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 32), decide_eq_true_eq] at hGt9
        omega
      simp only [hNotDig, ↓reduceIte] at hRes
      refine Entails.trans ?_ (wp_invalid_33 (res := res) hshlim idx (by rw [hRes]) (by rw [hRes]; rfl) (by rw [hRes]))
      unfold scanState scanRodataPts; sep_perm
    · -- `d < 10`: B12 -> B38 (`wp_base10_32`)
      intro hLe9
      have hDig : intscanDigitVal bs[idx] < 10 := by
        simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 32), decide_eq_false_iff_not] at hLe9
        omega
      simp only [hDig, ↓reduceIte] at hRes
      prog_steps_block
      rw [← bv64_zext_u8_eq_ofNat bs[idx]]
      refine Entails.trans ?_ (wp_base10_32 (res := res) (lim := lim) (neg := neg) hshlim hNoShend (by rw [hRes]) idx 0 (by omega)
        hlt hZero (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
      unfold scanState scanRodataPts; sep_perm

/-- Pure specification of `__intscan` after whitespace and optional sign have been consumed. -/
private def intscanAfterSign (base pok : BitVec 32) (lim : BitVec 64) (neg : Bool)
    (cIdx : Nat) : List (BitVec 8) → IntscanResult
  | [] => { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
  | c0 :: rest1 =>
    if c0 = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
      match rest1 with
      | [] =>
        let effBase := if base.toNat = 0 then 8 else 16
        let (v, o, cnt) := intscanAccum effBase 0 false []
        let (rv, eo) := intscanFinish v o neg lim
        { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
      | c1 :: rest2 =>
        if (c1 ||| 0x20#8) = 0x78#8 then
          match rest2 with
          | [] =>
            if pok ≠ 0#32 then
              { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
            else
              { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
          | c2 :: rest3 =>
            if intscanDigitVal c2 ≤ 15 then
              let (v, o, cnt) := intscanAccum 16 0 false (c2 :: rest3)
              let (rv, eo) := intscanFinish v o neg lim
              { retVal := rv, consumed := cIdx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
            else if pok ≠ 0#32 then
              { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
            else
              { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
        else
          let effBase := if base.toNat = 0 then 8 else 16
          let (v, o, cnt) := intscanAccum effBase 0 false (c1 :: rest2)
          let (rv, eo) := intscanFinish v o neg lim
          { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
    else
      let effBase := if base.toNat = 0 then 10 else base.toNat
      if intscanDigitVal c0 < effBase then
        let (v, o, cnt) := intscanAccum effBase 0 false (c0 :: rest1)
        let (rv, eo) := intscanFinish v o neg lim
        { retVal := rv, consumed := cIdx + cnt, errnoOpt := eo, didResetShlim := false }
      else
        { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }

/-- Post-sign prefix check (`"0"` / `"0x"` / `"0X"`) at `B9` (`+00c8..+0140`). -/
private theorem wp_after_sign_9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {res : IntscanResult} {ab : AllocaId → BitVec 64}
    {base pok : BitVec 32} {neg : Bool}
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hRes : res = intscanAfterSign base pok lim neg idx (bs.drop idx)) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (idx + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh res ab).wpBlk
        9 [.int .w64 (BitVec.zeroExtend 64 bs[idx]), .int .w64 f,
           .int .w64 (BitVec.zeroExtend 64 pok), .int .w64 (BitVec.zeroExtend 64 base),
           .int .w64 lim, .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  rw [List.drop_eq_getElem_cons hlt] at hRes
  dsimp only [intscanAfterSign] at hRes
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [trunc32_zext64_u8]
  wp_erased_split
  · -- Leading `'0'` with `base ∈ {0, 16}`: B14 -> B15
    intro hPrefCond
    have hPref := (b9_prefix_iff bs[idx] base hBaseOk).mp hPrefCond
    have hNe0 : bs[idx] ≠ 0#8 := by rw [hPref.1]; decide
    have hZ1 : 0#8 ∈ bs.drop (idx + 1) := mem_zero_drop_succ bs idx hlt hNe0 hZero
    have hlt1 : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZ1
    have hNeShend : rpos + BitVec.ofNat 64 (idx + 1) ≠ shend := hNoShend (idx + 1) hlt1
    simp only [hPref, and_self, ↓reduceIte, List.drop_eq_getElem_cons hlt1] at hRes
    prog_steps_block
    simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_store; prog_steps 15
    have hAdd1 : rpos + BitVec.ofNat 64 (idx + 1) + 1#64 = rpos + BitVec.ofNat 64 (idx + 2) := by bv_omega
    simp only [val_encodeLE_w64, hAdd1]
    wp_erased_split
    · -- `'x'` or `'X'` -> B19 (`wp_enter_hex_19`)
      intro hIsXCond
      have hIsX := (b15_isX_iff bs[idx + 1]).mp hIsXCond
      have hNe01 : bs[idx + 1] ≠ 0#8 := by intro h0; rw [h0] at hIsX; cases hIsX
      have hZ2 : 0#8 ∈ bs.drop (idx + 2) := mem_zero_drop_succ bs (idx + 1) hlt1 hNe01 hZ1
      have hlt2 : idx + 2 < bs.length := mem_zero_drop_lt bs (idx + 2) hZ2
      simp only [hIsX, ↓reduceIte, List.drop_eq_getElem_cons hlt2] at hRes
      rw [← List.drop_eq_getElem_cons hlt2] at hRes
      refine Entails.trans ?_ (wp_enter_hex_19 (pok := pok) (neg := neg) hshlim hNoShend idx hlt2 hZ2 hRes)
      unfold scanState scanRodataPts; sep_perm
    · -- Not `'x'`/`'X'`: B16 checks `base ≠ 0` (16 vs octal 8)
      intro hNotXCond
      have hNotX : ¬ (bs[idx + 1] ||| 0x20#8) = 0x78#8 := fun h => by
        rw [(b15_isX_iff bs[idx + 1]).mpr h] at hNotXCond; cases hNotXCond
      simp only [hNotX, ↓reduceIte] at hRes
      rw [← List.drop_eq_getElem_cons hlt1] at hRes
      prog_steps_block
      wp_erased_split
      · -- `base ≠ 0`, so `base.toNat = 16` -> B30 (`wp_enter_base_30`)
        intro hBNe0
        have hB16 : base.toNat = 16 := by
          rcases hPref.2 with h0 | h16
          · have : base = 0#32 := by apply BitVec.eq_of_toNat_eq; simpa using h0
            simp [this] at hBNe0
          · exact h16
        have h16Ne0 : (16 : Nat) ≠ 0 := by omega
        simp only [hB16, h16Ne0, ↓reduceIte] at hRes
        rw [zext64_u32_eq_ofNat base, hB16]
        refine Entails.trans ?_ (wp_enter_base_30 (res := res) (lim := lim) (base := 16) (neg := neg) (by omega) (by omega)
          hshlim hNoShend (by rw [hRes]) (idx + 1) hlt1 hZ1
          (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
        unfold scanState scanRodataPts; sep_perm
      · -- `base = 0`, octal -> B17 (`wp_enter_oct_17`)
        intro hBEq0
        have hB0 : base.toNat = 0 := by
          have heq : base = 0#32 := by simpa [bne] using hBEq0
          subst heq; rfl
        simp only [hB0, ↓reduceIte] at hRes
        refine Entails.trans ?_ (wp_enter_oct_17 (res := res) (lim := lim) (neg := neg) hshlim hNoShend (by rw [hRes])
          (idx + 1) hlt1 hZ1 (by rw [hRes]) (by rw [hRes]) (by rw [hRes]))
        unfold scanState scanRodataPts; sep_perm
  · -- Not prefix -> B10 (`wp_dispatch_10`)
    intro hNoPrefCond
    have hNoPref : ¬ (bs[idx] = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16)) := fun h => by
      rw [(b9_prefix_iff bs[idx] base hBaseOk).mpr h] at hNoPrefCond; cases hNoPrefCond
    simp only [hNoPref, ↓reduceIte] at hRes
    rw [← List.drop_eq_getElem_cons hlt] at hRes
    refine Entails.trans ?_ (wp_dispatch_10 (base := base) (neg := neg) hBaseOk hshlim hNoShend idx hlt hZero hRes)
    unfold scanState scanRodataPts; sep_perm

/-- Optional `'+'` / `'-'` sign handling at `B6` (`+0094..+00c8`). -/
private theorem wp_sign_6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {ab : AllocaId → BitVec 64} {base pok : BitVec 32}
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (sp : Nat) (hSp : sp = countSpaces bs)
    (hlt : sp < bs.length) (hZero : 0#8 ∈ bs.drop sp) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh (sp + 1) ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh
        (intscanPure bs base pok lim) ab).wpBlk
        6 [.int .w64 (BitVec.zeroExtend 64 bs[sp]), .int .w64 f,
           .int .w64 (BitVec.zeroExtend 64 pok), .int .w64 (BitVec.zeroExtend 64 base),
           .int .w64 lim] := by
  have hNotBad : ¬ (base.toNat > 36 ∨ base.toNat = 1) := by omega
  have hPure : intscanPure bs base pok lim =
      if bs[sp] = 0x2b#8 ∨ bs[sp] = 0x2d#8 then
        intscanAfterSign base pok lim (bs[sp] == 0x2d#8) (sp + 1) (bs.drop (sp + 1))
      else
        intscanAfterSign base pok lim false sp (bs.drop sp) := by
    unfold intscanPure
    simp only [hNotBad, ↓reduceIte, ← hSp]
    by_cases hS : bs[sp] = 0x2b#8 ∨ bs[sp] = 0x2d#8
    · rw [List.drop_eq_getElem_cons hlt]; simp only [hS, ↓reduceIte]; rfl
    · conv => lhs; rw [List.drop_eq_getElem_cons hlt]
      simp only [hS, ↓reduceIte]
      rw [List.drop_eq_getElem_cons hlt]; rfl
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [trunc32_zext64_u8]
  wp_erased_split
  · -- Not `'+'` or `'-'`: B9 (`neg = false`, `idx = sp`)
    intro hNotSignCond
    have ⟨hNeP, hNeM⟩ := (b6_not_sign_iff bs[sp]).mp hNotSignCond
    have hNotS : ¬ (bs[sp] = 0x2b#8 ∨ bs[sp] = 0x2d#8) := fun h => h.elim hNeP hNeM
    simp only [hNotS, ↓reduceIte] at hPure
    refine Entails.trans ?_ (wp_after_sign_9 (base := base) (pok := pok) (neg := false)
      hBaseOk hshlim hNoShend sp hlt hZero hPure)
    unfold scanState scanRodataPts; sep_perm
  · -- `'+'` or `'-'`: B7 -> B8 -> B9 (`neg = (bs[sp] == '-')`, `idx = sp + 1`)
    intro hIsSignCond
    have hSign : bs[sp] = 0x2b#8 ∨ bs[sp] = 0x2d#8 := by
      by_cases hC : bs[sp] = 0x2b#8 ∨ bs[sp] = 0x2d#8
      · exact hC
      · exfalso
        have hT := (b6_not_sign_iff bs[sp]).mpr ⟨fun h => hC (Or.inl h), fun h => hC (Or.inr h)⟩
        rw [hT] at hIsSignCond; cases hIsSignCond
    have hNe0 : bs[sp] ≠ 0#8 := by rcases hSign with h | h <;> (rw [h]; decide)
    have hZ1 : 0#8 ∈ bs.drop (sp + 1) := mem_zero_drop_succ bs sp hlt hNe0 hZero
    have hlt1 : sp + 1 < bs.length := mem_zero_drop_lt bs (sp + 1) hZ1
    have hNeShend : rpos + BitVec.ofNat 64 (sp + 1) ≠ shend := hNoShend (sp + 1) hlt1
    simp only [hSign, ↓reduceIte] at hPure
    prog_steps_block
    simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_store; prog_steps 3
    have hAdd1 : rpos + BitVec.ofNat 64 (sp + 1) + 1#64 = rpos + BitVec.ofNat 64 (sp + 2) := by bv_omega
    simp only [val_encodeLE_w64, hAdd1, trunc32_zext64_u8, b7_neg_mask]
    refine Entails.trans ?_ (wp_after_sign_9 (base := base) (pok := pok) (neg := (bs[sp] == 0x2d#8))
      hBaseOk hshlim hNoShend (sp + 1) hlt1 hZ1 hPure)
    unfold scanState scanRodataPts; sep_perm

/-- Leading ASCII whitespace loop at `B4` (`+006c..+0094`). -/
private theorem wp_ws_loop_4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {ab : AllocaId → BitVec 64} {base pok : BitVec 32}
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hZero : 0#8 ∈ bs) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh 0 ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh
        (intscanPure bs base pok lim) ab).wpBlk
        4 [.int .w64 shend, .int .w64 f, .int .w64 (BitVec.zeroExtend 64 pok),
           .int .w64 (BitVec.zeroExtend 64 base), .int .w64 lim] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (i : Nat),
      ⌜fuel = bs.length - i ∧ 0#8 ∈ bs.drop i ∧ i + countSpaces (bs.drop i) = countSpaces bs ∧
        args = [.int .w64 shend, .int .w64 f, .int .w64 (BitVec.zeroExtend 64 pok),
                .int .w64 (BitVec.zeroExtend 64 base), .int .w64 lim]⌝ ∗
      scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh i
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) intscanCfg (fun o _ => onExit o))
    (lm := .erased) (envCtx := intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh)
    (cfg := intscanCfg) (fn := intscan_l2) (ab := ab)
    (post := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh
      (intscanPure bs base pok lim) ab).post)
    (tailPost := (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh
      (intscanPure bs base pok lim) ab).tailPost)
    (onExit := fun o _ => onExit o) (loopBlk := 4) (inv := inv) (by
      intro fuel args ih
      dsimp only [inv]
      refine sepExists_elim fun i =>
        pure_sepConj_elim_left fun ⟨hFuel, hZi, hCnt, hArgs⟩ => ?_
      subst hArgs
      have hi : i < bs.length := mem_zero_drop_lt bs i hZi
      have hNeShend : rpos + BitVec.ofNat 64 i ≠ shend := hNoShend i hi
      unfold scanState scanRodataPts
      prog_steps_block
      simp only [beq_eq_false_iff_ne.mpr hNeShend, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 2; prog_store; prog_steps 3
      have hAdd1 : rpos + BitVec.ofNat 64 i + 1#64 = rpos + BitVec.ofNat 64 (i + 1) := by bv_omega
      simp only [val_encodeLE_w64, hAdd1, b5_notSpace_iff]
      wp_erased_split
      · -- Non-whitespace byte: enter B6 (`wp_sign_6`)
        intro hNotSpCond
        have hNotSp : isAsciiSpaceByte bs[i] = false := by
          simpa [Bool.not_eq_true'] using hNotSpCond
        rw [List.drop_eq_getElem_cons hi, countSpaces, hNotSp] at hCnt
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hCnt
        refine Entails.trans ?_ (wp_sign_6 (base := base) (pok := pok) hBaseOk hshlim hNoShend i hCnt hi hZi)
        unfold scanState scanRodataPts; sep_perm
      · -- Whitespace byte: continue loop at `i + 1`
        intro hSpCond
        have hSpByte : isAsciiSpaceByte bs[i] = true := by
          simpa [Bool.not_eq_false'] using hSpCond
        have hNe0 : bs[i] ≠ 0#8 := by
          intro h0; rw [h0, isAsciiSpaceByte_zero] at hSpByte; cases hSpByte
        have hZ1 : 0#8 ∈ bs.drop (i + 1) := mem_zero_drop_succ bs i hi hNe0 hZi
        rw [List.drop_eq_getElem_cons hi, countSpaces, hSpByte] at hCnt
        simp only [↓reduceIte] at hCnt
        refine Entails.trans ?_ (ih (bs.length - (i + 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
        refine pure_sepConj_intro_left ⟨rfl, hZ1, by omega, rfl⟩ ?_
        unfold scanState scanRodataPts; sep_perm)
  refine Entails.trans ?_ (hLoop bs.length _)
  dsimp only [inv]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  exact pure_sepConj_intro_left ⟨by omega, by simpa using hZero, by simp, rfl⟩ (Entails.refl _)

/-- Entry block `B0` (`+0000..+0048`) for `__intscan`. -/
private theorem wp_intscan_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {tp f x1 x2 rpos shend shlim lim : BitVec 64} {dqBuf dqShend dqShlim : Dfrac}
    {bs : List (BitVec 8)} {oldErrno : BitVec 32} {PSh QSh : SepProp}
    {ab : AllocaId → BitVec 64} {base pok : BitVec 32}
    (hx1 : BitVec.truncate 32 x1 = base) (hx2 : BitVec.truncate 32 x2 = pok)
    (hshlim : shlim.msb = false) (hZero : 0#8 ∈ bs)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend) :
    scanState pl f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh 0 ⊢
      (intscanBlkCtx onExit pl tp f rpos shend shlim dqBuf dqShend dqShlim bs oldErrno PSh QSh
        (intscanPure bs base pok lim) ab).wpBlk
        0 [.int .w64 f, .int .w64 x1, .int .w64 x2, .int .w64 lim] := by
  unfold scanState scanRodataPts intscanBlkCtx
  prog_steps_block
  simp only [hx1]
  wp_erased_split
  · -- Invalid base (`base > 36 ∨ base = 1`): B2 -> `___errno_location` -> store 22 -> B96 [0]
    intro hBadCond
    have hBad := (b0_bad_base_iff base).mp hBadCond
    have hPure : intscanPure bs base pok lim =
        { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false } := by
      unfold intscanPure; simp only [hBad, ↓reduceIte]
    prog_steps_block
    prog_ext_call! => errPtr
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hErrPtr => ?_; subst hErrPtr
    prog_steps 5; prog_term; prog_term
    rw [val_encodeLE_w32]
    dsimp only [Bridges.matchGprList, intscanPostBody]
    rw [hPure]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    have hRpos0 : rpos + BitVec.ofNat 64 0 = rpos := by bv_omega
    rw [hRpos0]
    refine Entails.trans (by sep_frame : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro trivial) (Entails.refl _))
  · -- Valid base (`base = 0 ∨ 2 ≤ base ≤ 36`): B1 -> B4 (`wp_ws_loop_4`)
    intro hOkCond
    have hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36) := by
      have hNotBad : ¬ (base.toNat > 36 ∨ base.toNat = 1) := fun h => by
        rw [(b0_bad_base_iff base).mpr h] at hOkCond; cases hOkCond
      omega
    prog_steps_block
    simp only [hx1, hx2]
    refine Entails.trans ?_ (wp_ws_loop_4 (base := base) (pok := pok) hBaseOk hshlim hNoShend hZero)
    unfold scanState scanRodataPts
    have hRpos0 : rpos + BitVec.ofNat 64 0 = rpos := by bv_omega
    rw [hRpos0]; sep_perm

/-! ## 3. Machine-Level Linking (`Arm64ProgLinked`) & Public `AbiCallOk` Export -/

private theorem intscan_no_tls : fnUsesTlsBase intscan_l1 = false := by decide +kernel

private theorem intscan_live_call_offsets :
    intscanAtom.relocs.all (fun r =>
      if (r.kind == .call26 || r.kind == .jump26) &&
         intscan_hints.blocks.any (fun b =>
           !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
        r.offset == 56 || r.offset == 512 || r.offset == 628 || r.offset == 632 ||
        r.offset == 1344 || r.offset == 1480 || r.offset == 1516
      else true) = true := by
  decide +kernel

private theorem intscan_liveVeneers (pl : LinkPlacement) (hPl : ScanIntPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded intscanAtom intscan_hints pl := by
  have ⟨_, hv56, hv512, hv628, hv632, hv1344, hv1480, hv1516⟩ := hPl
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hAll := List.all_eq_true.mp intscan_live_call_offsets r hMem
  have hKindB : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hLiveB : intscan_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    obtain ⟨b, hbMem, hbDead, hLo, hHi⟩ := hLive
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hLo, hHi]⟩
  simp only [hKindB, hLiveB, Bool.and_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  rcases hAll with (((((h | h) | h) | h) | h) | h) | h <;> rw [h] <;> assumption

/-- Lift the `idx`-indexed `__shlim` `AbiCallOk` family to one existential-`idx` `AbiCallOk`. -/
private theorem shlim_ex_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {f rpos shend shlim : BitVec 64} {dqShend dqShlim : Dfrac} {shStk : Nat} {PSh QSh : SepProp}
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__shlim") ctx
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          (∃ₛ idx : Nat, ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hSp hCap
  let P : Nat → SepProp := fun idx => ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx))
  let R : SepProp :=
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh
  refine Reaches.mono_pre (P' := sepExists P ∗ R) (by dsimp only [P, R]; sep_perm) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun idx => ?_
  have hI := (AbiCallOk.def_iff.mp (hShlim idx)) rb cap hSp hCap
  exact Reaches.mono_pre (by dsimp only [P, R]; sep_perm) hI

private theorem intscan_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__intscan") (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh) := by
  let ctx : SepProp := scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh
  haveI hPersCtx : SepPersistent ctx := by dsimp only [ctx]; infer_instance
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 0 else if s == 2 then shStk else 0x60 + shStk
  have hCc0 : intscan_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  have hCc1 : intscan_ccTable.lookup 1 = some (aapcs64CallConv 0 1 0 0 false) := by decide
  have hCc2 : intscan_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hErrnoCtx : AbiCallOk onExit (intscanSymAddr pl 0) ctx (errnoLocationSpec tp) :=
    AbiCallOk.mono_ctx (by dsimp only [ctx]; sep_frame) hErrno
  have hShlimCtx : AbiCallOk onExit (intscanSymAddr pl 2) ctx
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          (∃ₛ idx : Nat, ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh } :=
    shlim_ex_abiCallOk fun idx => AbiCallOk.mono_ctx (by dsimp only [ctx]; sep_frame) (hShlim idx)
  have hExt1 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty (intscanSymAddr pl) intscan_ccTable).withCall 0 1 (errnoV4Spec tp))
      stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty (intscanSymAddr pl) intscan_ccTable stackOf)
      hCc1 (Nat.le_refl _)
      (fun _ => Entails.refl _)
      (fun _ rb' => by simp only [errnoLocationSpec, aapcs64GprVals]; sep_perm)
      hErrnoCtx
  have hExt : Arm64ExtSound onExit ctx
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 hCc2 (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals]; exact Entails.refl _)
      (fun _ _ => Entails.refl _)
      hShlimCtx
  have hLinked : Arm64ProgLinked onExit ctx intscanProg
      (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh) stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) hCc0 ?_
    intro envCtx hSymAddr _ _ hEnvCalls
    have hCode : ctx ⊢ CodeAtomLoaded intscanAtom pl := by
      dsimp only [ctx]; unfold scanIntCodeCtx; sep_perm
    have hVen : ctx ⊢ AtomLiveVeneersLoaded intscanAtom intscan_hints pl :=
      Entails.trans (by sep_frame : ctx ⊢ emp) (intscan_liveVeneers pl hPl)
    have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit intscanAtom pl ctx intscan_ccTable intscan_cc intscan_hints intscan_l1 envCtx
      shStk (fun d => stackOf d.sym) rfl (fun _ h => h) intscan_no_tls hCode hVen intscan_atom_ok
      (by intro d hd; simp only [intscan_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> simp [stackOf])
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [intscan_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSp := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, BitVec.add_zero, intscanExt,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, intscanSymAddr] using hSp
        · refine ⟨rfl, ?_⟩
          have hSp := hEnvCalls 2 2 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, BitVec.add_zero, intscanExt,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, intscanSymAddr] using hSp)
      (hDataRefs := by
        intro desc hMem
        simp only [intscan_hints, List.mem_singleton] at hMem
        subst hMem
        rw [hSymAddr]
        simp [intscanExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          intscanSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero])
      (hSyms := by
        intro desc hMem
        simp only [intscan_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;>
          (rw [hSymAddr]; simp [intscanExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall,
            Arm64EnvCtx.empty, intscanSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]))
    have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := intscan_l2) (fnLo := intscan_l1)
      (hPers := hPersCtx) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPersCtx intscan_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLo1
    have hCcEq : intscan_cc = aapcs64CallConv 4 1 0 0 false := by decide
    have hSnEq : intscan_hints.frameSize + shStk = stackOf 4 := by simp [intscan_hints, stackOf]
    have hEntryEq : pl.atomAddr intscanAtom.id =
        (intscanExt pl tp f rpos shend shlim dqShend dqShlim PSh QSh).symAddr 4 := rfl
    intro tp0 rb0 cap0 post0 tailPost0 hsp0 hcap0
    rw [← hSnEq] at hcap0
    rw [← hEntryEq, ← hCcEq]
    obtain ⟨ab, _, hReach⟩ := hLo2 tp0 rb0 cap0 post0 tailPost0 hsp0 hcap0
    exact ⟨ab, trivial, hReach⟩
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [a0, a1, a2, a3] =>
      ⌜a0 = f ∧ BitVec.truncate 32 a1 = base ∧ BitVec.truncate 32 a2 = pok ∧
        a3 = lim ∧ shlim.msb = false ∧
        0#8 ∈ bs ∧ rpos.toNat + bs.length ≤ 2 ^ 64 ∧
        (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      ptsTo rpos dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh
    | _ => ⌜False⌝
  have hAbi := abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 4) (nRets := 1)
    (tp := 0#64)
    (abiSpec := intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim bs tp oldErrno shStk PSh QSh)
    hLinked hCc0 (Nat.le_refl _) preFn
    (fun _ rs => intscanPostBody f rpos shend shlim dqBuf dqShend dqShlim bs tp oldErrno PSh QSh
      (intscanPure bs base pok lim) rs)
    (fun rb => by dsimp only [intscanSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun _ rb' => by dsimp only [intscanSpec, intscanPostBody, aapcs64GprVals]; exact Entails.refl _)
    (by
      intro xs hLen
      match xs with
      | [a0, a1, a2, a3] =>
        dsimp only [preFn]
        refine Entails.trans (by sep_perm : _ ⊢
            ⌜a0 = f ∧ BitVec.truncate 32 a1 = base ∧ BitVec.truncate 32 a2 = pok ∧
              a3 = lim ∧ shlim.msb = false ∧
              0#8 ∈ bs ∧ rpos.toNat + bs.length ≤ 2 ^ 64 ∧
              (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, ha3, hshlim, hZero, _, hNoShend⟩ => ?_
        subst ha0 ha3
        prog_inline
        intro ab _
        have hRo : ctx ⊢ scanRodataPts pl := by
          dsimp only [ctx]; unfold scanIntCodeCtx
          exact Entails.trans (by sep_perm : _ ⊢
              RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl)
            (rodata_to_scanRodataPts pl)
        have hRpos0 : rpos = rpos + BitVec.ofNat 64 0 := by bv_omega
        have hW := wp_intscan_0 (onExit := onExit) (pl := pl) (tp := tp) (f := a0)
          (x1 := a1) (x2 := a2) (rpos := rpos) (shend := shend) (shlim := shlim) (lim := a3)
          (dqBuf := dqBuf) (dqShend := dqShend) (dqShlim := dqShlim) (bs := bs) (oldErrno := oldErrno)
          (PSh := PSh) (QSh := QSh) (ab := ab) (base := base) (pok := pok) ha1 ha2 hshlim hZero hNoShend
        unfold intscanBlkCtx MidBlockCtx.wpBlk intscanCfg at hW
        unfold wpFnTerm
        dsimp only [List.map]
        change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
        refine Entails.trans ?_ hW
        unfold scanState
        rw [← hRpos0]
        refine Entails.trans (sepConj_mono hRo (Entails.refl _)) (by sep_perm)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hLen)
  simpa [intscanExt, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
    intscanSymAddr, hPl.1] using hAbi

public section

/-- Construct the verified `ScanIntIface` for musl's `__intscan`. -/
def mkScanIntIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanIntPlacement pl) : ScanIntIface onExit pl where
  Ctx := scanIntCodeCtx pl
  intscan_ok tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim bs oldErrno shStk PSh QSh
      hErrno hShlim :=
    intscan_abi_ok onExit pl hPl tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim bs
      oldErrno shStk PSh QSh hErrno hShlim

theorem mkScanIntIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanIntPlacement pl) :
    (mkScanIntIface onExit pl hPl).Ctx = scanIntCodeCtx pl := by rfl

/-- Registered `@[fn_spec "__intscan"]` theorem for musl's `__intscan`. -/
@[fn_spec "__intscan"]
theorem intscan_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__intscan") (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh) :=
  intscan_abi_ok onExit pl hPl tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim
    bs oldErrno shStk PSh QSh hErrno hShlim

end

end VerifiedLibraries.MuslRust
