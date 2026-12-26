/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Pure.Intscan
public import VerifiedLibraries.Musl.Proofs.Intscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Intscan.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.IntscanIntscanV4
import VerifiedLibraries.Musl.Proofs.Intscan.IntscanEnv
import VerifiedLibraries.Musl.Proofs.Intscan.IntscanLoops

/-!
# End-to-End Machine-Code Verification of Musl `__intscan` (`VerifiedLibraries.Musl.Proofs.Intscan.Intscan`)

ProofLib V5 (`MidProg`) machine-code verification of stock Zig 0.17.1 / musl 1.2.5
`__intscan(FILE *f, unsigned base, int pok, unsigned long long lim)` (`393` AArch64 instructions,
`100` basic blocks, `96`-byte stack frame, `0` local allocas, `31` relocations to `__shgetc`,
`__shlim`, `___errno_location`, `.rodata.table`, and `.rodata..L.str`).

Composes:
- Shared environment, `.rodata` tables, and epilogue/drain proofs (`IntscanEnv.lean`, `B79..B99`),
- Three digit-accumulation fast-path loops (`IntscanLoops.lean`, `B30..B78`),
- Entry base validation, whitespace skip, sign, and `0`/`0x` prefix handling (`B0..B29`),
and exports placement-transported `intscan_of_callees_codeAtom_ok` and `intscan_of_callees_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Floatscan

public section

/-! ## 1. Public Stack Need & Canonical `AbiSpec` -/

/-- Exact stack requirement of `__intscan` (`96` B frame + `calleeStack`, default `96` B). -/
@[expose] def intscanStackNeed (calleeStack : Nat := 0) : Nat :=
  96 + calleeStack

/-- Canonical AAPCS64 contract for musl `__intscan(FILE *f, unsigned base, int pok,
    unsigned long long lim)` over an in-memory NUL-terminated string `FILE`. -/
@[expose] def intscanSpec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (stackNeed : Nat := intscanStackNeed) (dq : Dfrac := .discarded) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = fPtr ∧ rb.x1.truncate 32 = base ∧
      rb.x2.truncate 32 = pok ∧ rb.x3 = lim⌝ ∗
    Floatscan.shStringFile fPtr bufPtr bs pos shcnt dq ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno
  post _ rb' :=
    let res := intscanPure (bs.drop pos) base pok lim
    let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
    let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
    ⌜rb'.x0 = res.retVal⌝ ∗
    Floatscan.shStringFile fPtr bufPtr bs (pos + res.consumed) shcnt' dq ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)

#derive_abi_frames intscanSpec

end

section V5Proof

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.IntscanIntscanV4

/-! ## 2. Pure Drop-Shift & Prefix Bridge Helpers -/

private theorem intscanSkipSpacesAux_shift :
    ∀ (l : List (BitVec 8)) (a b : Nat),
      intscanSkipSpacesAux (a + b) l = a + intscanSkipSpacesAux b l
  | [], _, _ => rfl
  | x :: rest, a, b => by
    simp only [intscanSkipSpacesAux]
    split
    · have h := intscanSkipSpacesAux_shift rest a (b + 1)
      simpa [Nat.add_assoc] using h
    · rfl

private theorem intscanSkipSpaces_drop (bs : List (BitVec 8)) (pos : Nat) :
    pos + intscanSkipSpaces (bs.drop pos) 0 = intscanSkipSpaces bs pos := by
  unfold intscanSkipSpaces
  rw [List.drop_zero, ← intscanSkipSpacesAux_shift (bs.drop pos) pos 0, Nat.add_zero]

private theorem intscanAccumAux_shift (base : Nat) :
    ∀ (l : List (BitVec 8)) (acc : BitVec 64) (ovf : Bool) (a b : Nat),
      let r1 := intscanAccumAux base acc ovf (a + b) l
      let r2 := intscanAccumAux base acc ovf b l
      r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = a + r2.2.2
  | [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | x :: rest, acc, ovf, a, b => by
    simp only [intscanAccumAux]
    split
    · split
      · have h := intscanAccumAux_shift base rest
          (BitVec.ofNat 64 (acc.toNat * base + intscanDigitVal x)) false a (b + 1)
        simpa [Nat.add_assoc] using h
      · have h := intscanAccumAux_shift base rest acc true a (b + 1)
        simpa [Nat.add_assoc] using h
    · exact ⟨rfl, rfl, rfl⟩

private theorem intscanAccum_drop (bs : List (BitVec 8)) (pos k base : Nat)
    (acc : BitVec 64) (ovf : Bool) :
    let r1 := intscanAccum bs (pos + k) base acc ovf
    let r2 := intscanAccum (bs.drop pos) k base acc ovf
    r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = pos + r2.2.2 := by
  unfold intscanAccum
  rw [List.drop_drop]
  exact intscanAccumAux_shift base (bs.drop (pos + k)) acc ovf pos k

private theorem intscanResPost_of_runAccum (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos k base : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (neg : Bool) (lim : BitVec 64) (dq : Dfrac) :
    let r := intscanAccum bs (pos + k) base 0#64 false
    let fin := intscanFinish neg r.1 r.2.1 lim
    intscanRetPost symAddr fPtr bufPtr tp bs fin.1 r.2.2 shcnt (fin.2.getD oldErrno) dq =
      intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
        (intscanRunAccum (bs.drop pos) k base neg lim) dq := by
  have h := intscanAccum_drop bs pos k base 0#64 false
  dsimp only [intscanResPost, intscanRunAccum] at h ⊢
  rw [h.1, h.2.1, h.2.2]
  rfl

private theorem isSpace_lt5_ne_zero (b : BitVec 8)
    (h : (b.zeroExtend 32 - 0x09#32).ult 5#32 = true) : b ≠ 0#8 := by
  intro h0; subst h0; revert h; decide

private theorem isSpace_of_lt5 (b : BitVec 8)
    (h : (b.zeroExtend 32 - 0x09#32).ult 5#32 = true) : intscanIsSpace b = true := by
  revert b h; decide

private theorem isSpace_of_not_lt5_eq20 (b : BitVec 8) (heq : b = 0x20#8) :
    intscanIsSpace b = true := by
  subst heq; decide

private theorem not_isSpace_of_neither (b : BitVec 8)
    (h1 : (b.zeroExtend 32 - 0x09#32).ult 5#32 = false) (h2 : b ≠ 0x20#8) :
    intscanIsSpace b = false := by
  revert b h1 h2; decide

private theorem hex_x_cond_iff (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) == 0x58#32) = ((b ||| 0x20#8) == 0x78#8) := by
  revert b; decide

private theorem hex_x_ne_zero (b : BitVec 8) (h : (b ||| 0x20#8) = 0x78#8) : b ≠ 0#8 := by
  intro h0; subst h0; revert h; decide

private theorem bv8_zext32_eq_iff (b c : BitVec 8) :
    (b.zeroExtend 32 == c.zeroExtend 32) = (b == c) := by
  revert b c; decide

/-! ## 3. Entry, Whitespace Skip, Sign, & `0`/`0x` Prefix Proofs (`B0..B29`) -/

/-- `B27` (`0x1c0`): set `errno = EINVAL (22)` and return `0`. -/
private theorem wp_b27 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt' : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} :
    intscanState symAddr fPtr bufPtr tp bs endPos shcnt' oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs 0#64 endPos shcnt' 22#32 dq) 27 [] := by
  unfold intscanState
  prog_steps_block
  prog_ext_call! => errPtr
  refine Entails.trans (by sep_perm : _ ⊢ ⌜errPtr = tp - 0xa4#64⌝ ∗ _)
    (pure_sepConj_elim_left fun hErr => by
      subst hErr
      prog_steps_block
      rw [ptsTo_encodeLE_w32_eq]
      exact Entails.trans (by unfold intscanState; sep_perm) wp_b99)

/-- `B24` (`0x1a0`): `shunget` (`rpos -= 1`), `__shlim(f, 0)`, `errno = EINVAL (22)`, return `0`. -/
private theorem wp_b24 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {endPos : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} :
    intscanState symAddr fPtr bufPtr tp bs (endPos + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanRetPost symAddr fPtr bufPtr tp bs 0#64 endPos
          (bufPtr - (bufPtr + BitVec.ofNat 64 endPos)) 22#32 dq)
        24 [.int .w64 fPtr] := by
  unfold intscanState shFileMem
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  prog_steps_block
  have hPre :
      (ptsToU64 (fPtr + 0x08#64) .full (bufPtr + BitVec.ofNat 64 endPos) ∗
       (ptsToU64 (fPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (fPtr + 0x58#64) .full bufPtr ∗
        ptsToU64 (fPtr + 0xb8#64) .full 0xffffffffffffffff#64 ∗
        ptsToU64 (fPtr + 0xc0#64) .full 0#64 ∗
        ptsToU64 (fPtr + 0xc8#64) .full shcnt) ∗
       ptsTo bufPtr dq bs ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       intscanRodataMem symAddr) ⊢
      |==> (shFilePreShlim fPtr (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64 bufPtr ∗
       (ptsTo bufPtr dq bs ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        intscanRodataMem symAddr)) :=
    Entails.trans
      (by unfold shFileMem; sep_perm :
        _ ⊢ shFileMem fPtr (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
            (ptsTo bufPtr dq bs ∗
             tpidrOwn .discarded tp ∗
             ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
             intscanRodataMem symAddr))
      (Entails.trans (sepConj_mono (shFileMem_to_preShlim ..) (Entails.refl _)) (bupd_frame_r _ _))
  refine Entails.trans hPre ?_
  prog_ext_call! (intscanEnvCtx_calls_shlim symAddr fPtr tp
    (bufPtr + BitVec.ofNat 64 endPos) 0xffffffffffffffff#64 bufPtr) => _
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  simp only [wpOps, wpTerm, envGetList]
  refine Entails.trans ?_ (wp_b27 (oldErrno := oldErrno))
  unfold intscanState shFileMem; sep_perm

/-- `B20` (`0x154`): bad `"0x"` prefix followed by non-hex byte (`rpos = cIdx + 3`), matching
    `intscanBadHexPrefix`. -/
private theorem wp_b20 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {ab : AllocaId → BitVec 64}
    {pos k : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (pok64 : BitVec 64) :
    let res := intscanBadHexPrefix k (pok64.truncate 32)
    intscanState symAddr fPtr bufPtr tp bs (pos + k + 1 + 1 + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno res dq)
        20 [.int .w64 fPtr, .int .w64 pok64] := by
  dsimp only
  unfold intscanState shFileMem
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  by_cases hPok : pok64.truncate 32 = 0#32
  · have hEq : (pok64.truncate 32 == 0#32) = true := beq_iff_eq.mpr hPok
    prog_branch_true
    dsimp only [intscanResPost, intscanBadHexPrefix]
    simp only [hPok, ne_eq, not_true_eq_false, ↓reduceIte, Option.getD_none]
    have hPos : pos + k + 1 + 1 = pos + (k + 2) := by omega
    rw [hPos]
    refine Entails.trans ?_ (wp_b97 (shcnt := shcnt))
    unfold intscanState shFileMem; sep_perm
  · have hEq : (pok64.truncate 32 == 0#32) = false := beq_eq_false_iff_ne.mpr hPok
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_two]
    dsimp only [intscanResPost, intscanBadHexPrefix]
    simp only [hPok, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, Option.getD_none]
    have hPos : pos + k + 1 = pos + (k + 1) := by omega
    rw [hPos]
    refine Entails.trans ?_ wp_b99
    unfold intscanState shFileMem; sep_perm

/-- `B23` (`0x17c`): non-`0x` digit-table check (`effBase = if base == 0 then 10 else base`)
    leading to `B30` (valid digit) or `B24` (`EINVAL` + `__shlim(f, 0)`). -/
private theorem wp_b23 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : BitVec 32) (hBaseOk : ¬ (base.toNat > 36 ∨ base.toNat = 1))
    (neg : Bool) (lim : BitVec 64) (k : Nat) (hIdx : pos + k < bs.length) :
    let effBase := if base.toNat = 0 then 10 else base.toNat
    let res : IntscanResult :=
      if intscanDigitVal bs[pos + k] < effBase then
        intscanRunAccum (bs.drop pos) k effBase neg lim
      else { retVal := 0#64, consumed := k, errnoOpt := some 22#32, didResetShlim := true }
    intscanState symAddr fPtr bufPtr tp bs (pos + k + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno res dq)
        23 [.int .w64 (bs[pos + k].zeroExtend 64), .int .w64 lim,
            .int .w64 (base.zeroExtend 64), .int .w64 fPtr,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  have hEffLo : 2 ≤ (if base.toNat = 0 then 10 else base.toNat) := by split <;> omega
  have hEffHi : (if base.toNat = 0 then 10 else base.toNat) ≤ 36 := by split <;> omega
  have hEff32 :
      (if (base == 0#32) = true then 10#32 else base) =
      BitVec.ofNat 32 (if base.toNat = 0 then 10 else base.toNat) := by
    by_cases hb0 : base.toNat = 0
    · have hb : base = 0#32 := BitVec.eq_of_toNat_eq hb0
      simp [hb]
    · have hb : base ≠ 0#32 := fun h => hb0 (by rw [h]; rfl)
      simp only [hb0, ↓reduceIte, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true]
      exact BitVec.eq_of_toNat_eq (by simp)
  have hEff64 :
      (if (base == 0#32) = true then 10#32 else base).zeroExtend 64 =
      BitVec.ofNat 64 (if base.toNat = 0 then 10 else base.toNat) := by
    rw [hEff32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : (if base.toNat = 0 then 10 else base.toNat) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (if base.toNat = 0 then 10 else base.toNat) < 2 ^ 64)]
  unfold intscanState intscanRodataMem
  prog_steps_block
  rw [progArch_symAddr_intscan, show symAddr 1 = symAddr symTable from rfl,
      trunc32_zext64_bv8, table_addr_eq_direct]
  have hTLen : bs[pos + k].toNat + 1 < intscanTableCanonAtom.bytes.length := by
    rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
  prog_steps_block
  rw [table_getElem, hEff32]
  by_cases hd : intscanDigitVal bs[pos + k] < (if base.toNat = 0 then 10 else base.toNat)
  · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[pos + k])).zeroExtend 32)
        (BitVec.ofNat 32 (if base.toNat = 0 then 10 else base.toNat)) = true := by
      rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (if base.toNat = 0 then 10 else base.toNat) < 2 ^ 32)]
      exact decide_eq_true hd
    prog_branch_true
    simp only [hd, ↓reduceIte]
    rw [← hEff32, hEff64, ← intscanResPost_of_runAccum]
    exact Entails.trans (by unfold intscanState intscanRodataMem; sep_perm)
      (wp_b30 hValid _ hEffLo hEffHi neg lim (pos + k) hIdx)
  · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[pos + k])).zeroExtend 32)
        (BitVec.ofNat 32 (if base.toNat = 0 then 10 else base.toNat)) = false := by
      rw [u32_lt_iff_digitVal, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (if base.toNat = 0 then 10 else base.toNat) < 2 ^ 32)]
      exact decide_eq_false hd
    prog_branch_false
    simp only [hd, ↓reduceIte]
    dsimp only [intscanResPost]
    simp only [↓reduceIte, Option.getD_some]
    refine Entails.trans ?_ (wp_b24 (shcnt := shcnt) (oldErrno := oldErrno))
    unfold intscanState intscanRodataMem; sep_perm

/-- `B15` (`0xf0`): leading `'0'` / `"0x"` prefix handler when `base = 0 ∨ base = 16`, matching
    `intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim`. -/
private theorem wp_b15 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : BitVec 32) (hBase016 : base.toNat = 0 ∨ base.toNat = 16)
    (neg : Bool) (pok64 lim : BitVec 64) (k : Nat) (hIdx : pos + k < bs.length) :
    let res := intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim
    intscanState symAddr fPtr bufPtr tp bs (pos + k + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno res dq)
        15 [.int .w64 (bs[pos + k].zeroExtend 64), .int .w64 lim,
            .int .w64 (base.zeroExtend 64), .int .w64 fPtr, .int .w64 pok64,
            .int .w64 (if neg then 0xffffffff#64 else 0#64)] := by
  dsimp only
  have hBaseOk : ¬ (base.toNat > 36 ∨ base.toNat = 1) := by omega
  have hkDrop : k < (bs.drop pos).length := by simp; omega
  have hGet0 : (bs.drop pos)[k]'hkDrop = bs[pos + k] := List.getElem_drop
  prog_steps_block
  rw [trunc32_zext64_bv8]
  by_cases hZero : bs[pos + k] = 0x30#8
  · have hNe30 : (bs[pos + k].zeroExtend 32 != 0x30#32) = false := by simp [hZero]
    prog_branch_false
    have hIdx1 : pos + k + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hIdx (by rw [hZero]; decide)
    have hkDrop1 : k + 1 < (bs.drop pos).length := by simp; omega
    have hGet1 : (bs.drop pos)[k + 1]'hkDrop1 = bs[pos + k + 1] := List.getElem_drop
    have hNe1 : bufPtr + BitVec.ofNat 64 (pos + k + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    unfold intscanState shFileMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hX : (bs[pos + k + 1] ||| 0x20#8) = 0x78#8
    · have hXCond : ((bs[pos + k + 1].zeroExtend 32 &&& 0xffffffdf#32) != 0x58#32) = false := by
        have h := hex_x_cond_iff bs[pos + k + 1]
        rw [hX, beq_self_eq_true] at h
        rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp h
      prog_branch_false
      have hIdx2 : pos + k + 1 + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hIdx1 (hex_x_ne_zero _ hX)
      have hkDrop2 : k + 2 < (bs.drop pos).length := by simp; omega
      have hGet2 : (bs.drop pos)[k + 2]'hkDrop2 = bs[pos + k + 1 + 1] := List.getElem_drop
      have hNe2 : bufPtr + BitVec.ofNat 64 (pos + k + 1 + 1) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_steps_block
      prog_branch_false
      unfold intscanRodataMem
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one, progArch_symAddr_intscan,
          show symAddr 1 = symAddr symTable from rfl, table_addr_eq_direct]
      have hTLen : bs[pos + k + 1 + 1].toNat + 1 < intscanTableCanonAtom.bytes.length := by
        rw [intscanTableCanonAtom_bytes_eq, intscanTableBytes_length]; omega
      prog_steps_block
      rw [table_getElem]
      have hPure :
          intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim =
          if intscanDigitVal bs[pos + k + 1 + 1] < 16 then
            intscanRunAccum (bs.drop pos) (k + 2) 16 neg lim
          else intscanBadHexPrefix k (pok64.truncate 32) := by
        unfold intscanPureDigits
        simp only [hkDrop, ↓reduceDIte, hGet0, hZero, hBase016, and_self, ↓reduceIte,
          hkDrop1, hGet1, hX, hkDrop2, hGet2]
      rw [hPure]
      by_cases hHex : intscanDigitVal bs[pos + k + 1 + 1] < 16
      · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[pos + k + 1 + 1])).zeroExtend 32)
            16#32 = true := by
          rw [u32_lt_iff_digitVal]; exact decide_eq_true hHex
        prog_branch_true
        simp only [hHex, ↓reduceIte]
        rw [← intscanResPost_of_runAccum]
        have hPosEq : pos + k + 1 + 1 = pos + (k + 2) := by omega
        have hPosEq1 : pos + k + 1 + 1 + 1 = pos + (k + 2) + 1 := by omega
        rw [hPosEq1]
        have h49 := wp_b49 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid neg lim (pos + (k + 2)) (by omega)
        have hB : bs[pos + k + 1 + 1] = bs[pos + (k + 2)]'(by omega) := by congr 1
        rw [hB]
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm) h49
      · have hCond : BitVec.ult ((BitVec.ofNat 8 (intscanDigitVal bs[pos + k + 1 + 1])).zeroExtend 32)
            16#32 = false := by
          rw [u32_lt_iff_digitVal]; exact decide_eq_false hHex
        prog_branch_false
        simp only [hHex, ↓reduceIte]
        exact Entails.trans (by unfold intscanState shFileMem intscanRodataMem; sep_perm)
          (wp_b20 pok64)
    · have hXCond : ((bs[pos + k + 1].zeroExtend 32 &&& 0xffffffdf#32) != 0x58#32) = true := by
        have h := hex_x_cond_iff bs[pos + k + 1]
        rw [beq_eq_false_iff_ne.mpr hX] at h
        rw [bne_iff_ne]; exact beq_eq_false_iff_ne.mp h
      prog_branch_true
      prog_steps_block
      have hPure :
          intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim =
          intscanRunAccum (bs.drop pos) (k + 1) (if base.toNat = 0 then 8 else 16) neg lim := by
        unfold intscanPureDigits
        simp only [hkDrop, ↓reduceDIte, hGet0, hZero, hBase016, and_self, ↓reduceIte,
          hkDrop1, hGet1, hX]
      rw [hPure]
      rcases hBase016 with hb0 | hb16
      · have hb : base = 0#32 := BitVec.eq_of_toNat_eq hb0
        have hEq0 : (base == 0#32) = true := beq_iff_eq.mpr hb
        prog_branch_true
        simp only [hb0, ↓reduceIte]
        rw [← intscanResPost_of_runAccum]
        have h64 := wp_b64 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid neg lim (pos + (k + 1)) (by omega)
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm) h64
      · have hb : base = 16#32 := BitVec.eq_of_toNat_eq hb16
        have hEq0 : (base == 0#32) = false := by rw [hb]; rfl
        prog_branch_false
        simp only [hb16, show (16 : Nat) ≠ 0 by omega, ↓reduceIte]
        rw [← intscanResPost_of_runAccum]
        have h30 := wp_b30 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
          (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
          hValid 16 (by omega) (by omega) neg lim (pos + (k + 1)) (by omega)
        have hBase16 : base.zeroExtend 64 = BitVec.ofNat 64 16 := by rw [hb]; decide
        rw [hBase16]
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm) h30
  · have hNe30 : (bs[pos + k].zeroExtend 32 != 0x30#32) = true := by
      have h := bv8_zext32_eq_iff bs[pos + k] 0x30#8
      rw [beq_eq_false_iff_ne.mpr hZero] at h
      rw [bne_iff_ne]; exact beq_eq_false_iff_ne.mp h
    prog_branch_true
    have hPure :
        intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim =
        if intscanDigitVal bs[pos + k] < (if base.toNat = 0 then 10 else base.toNat) then
          intscanRunAccum (bs.drop pos) k (if base.toNat = 0 then 10 else base.toNat) neg lim
        else { retVal := 0#64, consumed := k, errnoOpt := some 22#32, didResetShlim := true } := by
      unfold intscanPureDigits
      simp only [hkDrop, ↓reduceDIte, hGet0, hZero, false_and, ↓reduceIte]
    rw [hPure]
    exact wp_b23 hValid base hBaseOk neg lim k hIdx

/-- `B7` (`0x84`): sign check (`'-'`, `'+'`, or none) and dispatch to `B15` (`base ∈ {0, 16}`)
    or `B23` (other valid bases). -/
private theorem wp_b7 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : BitVec 32) (hBaseOk : ¬ (base.toNat > 36 ∨ base.toNat = 1))
    (pok64 lim : BitVec 64) (spK : Nat) (hSp : pos + spK < bs.length) :
    let b0 := bs[pos + spK]
    let cK := if b0 == 0x2b#8 || b0 == 0x2d#8 then spK + 1 else spK
    let res := intscanPureDigits (bs.drop pos) cK base (b0 == 0x2d#8) (pok64.truncate 32) lim
    intscanState symAddr fPtr bufPtr tp bs (pos + spK + 1) shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno res dq)
        7 [.int .w64 (bs[pos + spK].zeroExtend 64), .int .w64 lim,
           .int .w64 (base.zeroExtend 64), .int .w64 fPtr, .int .w64 pok64] := by
  dsimp only
  have hDisp : ∀ (neg : Bool) (k : Nat) (hk : pos + k < bs.length),
      (intscanState symAddr fPtr bufPtr tp bs (pos + k + 1) shcnt oldErrno dq ⊢
        if (base == 16#32) = true ∨ (base == 0#32) = true then
          IntscanWpBlk onExit symAddr fPtr tp ab
            (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
              (intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim) dq)
            15 [.int .w64 (bs[pos + k].zeroExtend 64), .int .w64 lim,
                .int .w64 (base.zeroExtend 64), .int .w64 fPtr, .int .w64 pok64,
                .int .w64 (if neg then 0xffffffff#64 else 0#64)]
        else
          IntscanWpBlk onExit symAddr fPtr tp ab
            (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
              (intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim) dq)
            23 [.int .w64 (bs[pos + k].zeroExtend 64), .int .w64 lim,
                .int .w64 (base.zeroExtend 64), .int .w64 fPtr,
                .int .w64 (if neg then 0xffffffff#64 else 0#64)]) := by
    intro neg k hk
    by_cases h016 : base.toNat = 0 ∨ base.toNat = 16
    · have hCond : (base == 16#32) = true ∨ (base == 0#32) = true := by
        rcases h016 with h0 | h16
        · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h0))
        · exact Or.inl (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h16))
      simp only [hCond, ↓reduceIte]
      exact wp_b15 hValid base h016 neg pok64 lim k hk
    · have hNot0 : base ≠ 0#32 := fun h => h016 (Or.inl (by rw [h]; rfl))
      have hNot16 : base ≠ 16#32 := fun h => h016 (Or.inr (by rw [h]; rfl))
      have hCond : ¬ ((base == 16#32) = true ∨ (base == 0#32) = true) := by
        simp [hNot0, hNot16]
      simp only [hCond, ↓reduceIte]
      have hkDrop : k < (bs.drop pos).length := by simp; omega
      have hGet : (bs.drop pos)[k]'hkDrop = bs[pos + k] := List.getElem_drop
      have hPure :
          intscanPureDigits (bs.drop pos) k base neg (pok64.truncate 32) lim =
          if intscanDigitVal bs[pos + k] < (if base.toNat = 0 then 10 else base.toNat) then
            intscanRunAccum (bs.drop pos) k (if base.toNat = 0 then 10 else base.toNat) neg lim
          else { retVal := 0#64, consumed := k, errnoOpt := some 22#32, didResetShlim := true } := by
        unfold intscanPureDigits
        simp only [hkDrop, ↓reduceDIte, hGet, h016, and_false, ↓reduceIte]
      rw [hPure]
      exact wp_b23 hValid base hBaseOk neg lim k hk
  prog_steps_block
  rw [trunc32_zext64_bv8]
  by_cases hMinus : bs[pos + spK] = 0x2d#8
  · have hEqM : (bs[pos + spK].zeroExtend 32 == 0x2d#32) = true := by simp [hMinus]
    prog_branch_true
    have hNext : pos + spK + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hSp (by rw [hMinus]; decide)
    have hNe : bufPtr + BitVec.ofNat 64 (pos + spK + 1) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    unfold intscanState shFileMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    simp only [hMinus, beq_self_eq_true, Bool.or_true, ↓reduceIte, trunc32_zext64_bv8]
    have hCsetm : (if ((0x2d#8 : BitVec 8).zeroExtend 32 != 0x2d#32) = true
        then (0#32 : BitVec 32) else 0xffffffff#32).zeroExtend 64 = 0xffffffff#64 := rfl
    by_cases h016 : base.toNat = 0 ∨ base.toNat = 16
    · have hCond : base = 16#32 ∨ base = 0#32 := by
        rcases h016 with h0 | h16
        · exact Or.inr (BitVec.eq_of_toNat_eq h0)
        · exact Or.inl (BitVec.eq_of_toNat_eq h16)
      prog_branch_true
      rw [hCsetm]
      refine Entails.trans ?_ (wp_b15 hValid base h016 true pok64 lim (spK + 1) (by omega))
      unfold intscanState shFileMem; sep_perm
    · have hNot0 : base ≠ 0#32 := fun h => h016 (Or.inl (by rw [h]; rfl))
      have hNot16 : base ≠ 16#32 := fun h => h016 (Or.inr (by rw [h]; rfl))
      prog_branch_false
      prog_steps_block
      rw [hCsetm]
      have hD := hDisp true (spK + 1) (by omega)
      simp only [beq_eq_false_iff_ne.mpr hNot16, beq_eq_false_iff_ne.mpr hNot0, or_self,
        Bool.false_eq_true, ↓reduceIte] at hD
      refine Entails.trans ?_ hD
      unfold intscanState shFileMem; sep_perm
  · have hEqM : (bs[pos + spK].zeroExtend 32 == 0x2d#32) = false := by
      have h := bv8_zext32_eq_iff bs[pos + spK] 0x2d#8
      rw [beq_eq_false_iff_ne.mpr hMinus] at h; exact h
    prog_branch_false
    prog_steps_block
    rw [trunc32_zext64_bv8]
    by_cases hPlus : bs[pos + spK] = 0x2b#8
    · have hNeP : (bs[pos + spK].zeroExtend 32 != 0x2b#32) = false := by simp [hPlus]
      prog_branch_false
      have hNext : pos + spK + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hSp (by rw [hPlus]; decide)
      have hNe : bufPtr + BitVec.ofNat 64 (pos + spK + 1) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      unfold intscanState shFileMem
      prog_steps_block
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
      simp only [hPlus, beq_self_eq_true, Bool.true_or, show ((0x2b#8 : BitVec 8) == 0x2d#8) = false from rfl,
        ↓reduceIte, trunc32_zext64_bv8]
      have hCsetm : (if ((0x2b#8 : BitVec 8).zeroExtend 32 != 0x2d#32) = true
          then (0#32 : BitVec 32) else 0xffffffff#32).zeroExtend 64 = 0#64 := rfl
      by_cases h016 : base.toNat = 0 ∨ base.toNat = 16
      · have hCond : base = 16#32 ∨ base = 0#32 := by
          rcases h016 with h0 | h16
          · exact Or.inr (BitVec.eq_of_toNat_eq h0)
          · exact Or.inl (BitVec.eq_of_toNat_eq h16)
        prog_branch_true
        rw [hCsetm]
        refine Entails.trans ?_ (wp_b15 hValid base h016 false pok64 lim (spK + 1) (by omega))
        unfold intscanState shFileMem; sep_perm
      · have hNot0 : base ≠ 0#32 := fun h => h016 (Or.inl (by rw [h]; rfl))
        have hNot16 : base ≠ 16#32 := fun h => h016 (Or.inr (by rw [h]; rfl))
        prog_branch_false
        prog_steps_block
        rw [hCsetm]
        have hD := hDisp false (spK + 1) (by omega)
        simp only [beq_eq_false_iff_ne.mpr hNot16, beq_eq_false_iff_ne.mpr hNot0, or_self,
          Bool.false_eq_true, ↓reduceIte] at hD
        refine Entails.trans ?_ hD
        unfold intscanState shFileMem; sep_perm
    · have hNeP : (bs[pos + spK].zeroExtend 32 != 0x2b#32) = true := by
        have h := bv8_zext32_eq_iff bs[pos + spK] 0x2b#8
        rw [beq_eq_false_iff_ne.mpr hPlus] at h
        rw [bne_iff_ne]; exact beq_eq_false_iff_ne.mp h
      prog_branch_true
      prog_steps_block
      have hSign : (bs[pos + spK] == 0x2b#8 || bs[pos + spK] == 0x2d#8) = false := by
        simp [hPlus, hMinus]
      have hNeg : (bs[pos + spK] == 0x2d#8) = false := beq_eq_false_iff_ne.mpr hMinus
      rw [hSign, hNeg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h016 : base.toNat = 0 ∨ base.toNat = 16
      · have hCond : base = 16#32 ∨ base = 0#32 := by
          rcases h016 with h0 | h16
          · exact Or.inr (BitVec.eq_of_toNat_eq h0)
          · exact Or.inl (BitVec.eq_of_toNat_eq h16)
        prog_branch_true
        exact wp_b15 hValid base h016 false pok64 lim spK hSp
      · have hNot0 : base ≠ 0#32 := fun h => h016 (Or.inl (by rw [h]; rfl))
        have hNot16 : base ≠ 16#32 := fun h => h016 (Or.inr (by rw [h]; rfl))
        prog_branch_false
        prog_steps_block
        have hD := hDisp false spK hSp
        simp only [beq_eq_false_iff_ne.mpr hNot16, beq_eq_false_iff_ne.mpr hNot0, or_self,
          Bool.false_eq_true, ↓reduceIte] at hD
        exact hD

/-- `B4` (`0x54`): whitespace-skipping loop matching `intscanSkipSpaces`. -/
private theorem wp_b4 {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (base : BitVec 32) (hBaseOk : ¬ (base.toNat > 36 ∨ base.toNat = 1))
    (pok64 lim : BitVec 64) :
    ∀ (rem k : Nat), bs.length - (pos + k) = rem → (hk : pos + k < bs.length) →
      intscanState symAddr fPtr bufPtr tp bs (pos + k) shcnt oldErrno dq ⊢
        IntscanWpBlk onExit symAddr fPtr tp ab
          (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
            (let sp := intscanSkipSpaces (bs.drop pos) k
             if hsp : sp < (bs.drop pos).length then
               let b0 := (bs.drop pos)[sp]
               let cIdx := if b0 == 0x2b#8 || b0 == 0x2d#8 then sp + 1 else sp
               intscanPureDigits (bs.drop pos) cIdx base (b0 == 0x2d#8) (pok64.truncate 32) lim
             else { retVal := 0#64, consumed := sp, errnoOpt := some 22#32, didResetShlim := true }) dq)
          4 [.int .w64 lim, .int .w64 (base.zeroExtend 64), .int .w64 fPtr, .int .w64 pok64] := by
  intro rem
  induction rem with
  | zero => intro k hrem hk; omega
  | succ rem ih =>
    intro k hrem hk
    have hkDrop : k < (bs.drop pos).length := by simp; omega
    have hGet : (bs.drop pos)[k]'hkDrop = bs[pos + k] := List.getElem_drop
    have hNe : bufPtr + BitVec.ofNat 64 (pos + k) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    unfold intscanState shFileMem
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hLt5 : (bs[pos + k].zeroExtend 32 - 0x09#32).ult 5#32 = true
    · prog_branch_true
      have hSp : intscanIsSpace (bs.drop pos)[k] = true := by
        rw [hGet]; exact isSpace_of_lt5 _ hLt5
      rw [intscanSkipSpaces_step_space (bs.drop pos) k hkDrop hSp]
      have hNext : pos + (k + 1) < bs.length := by
        have := next_lt_of_ne_zero hValid.1 hk (isSpace_lt5_ne_zero _ hLt5); omega
      have hPosEq : pos + k + 1 = pos + (k + 1) := by omega
      rw [hPosEq]
      exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
        (ih (k + 1) (by omega) hNext)
    · have hLt5F : (bs[pos + k].zeroExtend 32 - 0x09#32).ult 5#32 = false :=
        Bool.eq_false_iff.mpr hLt5
      prog_branch_false
      prog_steps_block
      rw [trunc32_zext64_bv8]
      by_cases h20 : bs[pos + k] = 0x20#8
      · have hEq20 : (bs[pos + k].zeroExtend 32 == 0x20#32) = true := by simp [h20]
        prog_branch_true
        have hSp : intscanIsSpace (bs.drop pos)[k] = true := by
          rw [hGet]; exact isSpace_of_not_lt5_eq20 _ h20
        rw [intscanSkipSpaces_step_space (bs.drop pos) k hkDrop hSp]
        have hNext : pos + (k + 1) < bs.length := by
          have := next_lt_of_ne_zero hValid.1 hk (by rw [h20]; decide); omega
        have hPosEq : pos + k + 1 = pos + (k + 1) := by omega
        rw [hPosEq]
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
          (ih (k + 1) (by omega) hNext)
      · have hEq20 : (bs[pos + k].zeroExtend 32 == 0x20#32) = false := by
          have h := bv8_zext32_eq_iff bs[pos + k] 0x20#8
          rw [beq_eq_false_iff_ne.mpr h20] at h; exact h
        prog_branch_false
        have hNotSp : intscanIsSpace (bs.drop pos)[k] = false := by
          rw [hGet]; exact not_isSpace_of_neither _ hLt5F h20
        have hStop := intscanSkipSpaces_step_stop (bs.drop pos) k hkDrop hNotSp
        simp only [hStop, hkDrop, ↓reduceDIte, hGet]
        exact Entails.trans (by unfold intscanState shFileMem; sep_perm)
          (wp_b7 hValid base hBaseOk pok64 lim k hk)

/-- `B0` (`0x00`): full entry proof of `intscan_l2` matching `intscanPure (bs.drop pos)`. -/
private theorem wp_intscan_entry {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)} {pos : Nat}
    (hValid : ShStringValid bufPtr bs pos) {ab : AllocaId → BitVec 64}
    {shcnt : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac} (base64 pok64 lim : BitVec 64) :
    let res := intscanPure (bs.drop pos) (base64.truncate 32) (pok64.truncate 32) lim
    intscanState symAddr fPtr bufPtr tp bs pos shcnt oldErrno dq ⊢
      IntscanWpBlk onExit symAddr fPtr tp ab
        (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno res dq)
        0 [.int .w64 fPtr, .int .w64 base64, .int .w64 pok64, .int .w64 lim] := by
  dsimp only
  let base := base64.truncate 32
  change intscanState symAddr fPtr bufPtr tp bs pos shcnt oldErrno dq ⊢
    IntscanWpBlk onExit symAddr fPtr tp ab
      (intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
        (intscanPure (bs.drop pos) base (pok64.truncate 32) lim) dq)
      0 [.int .w64 fPtr, .int .w64 base64, .int .w64 pok64, .int .w64 lim]
  prog_steps_block
  by_cases hGt36 : 36 < base.toNat
  · have hCond : BitVec.ult 36#32 base = true := by
      rw [BitVec.ult, decide_eq_true_eq]
      have : (36#32 : BitVec 32).toNat = 36 := rfl; omega
    prog_branch_true
    have hPure : intscanPure (bs.drop pos) base (pok64.truncate 32) lim =
        { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false } := by
      unfold intscanPure; simp [hGt36]
    rw [hPure]
    dsimp only [intscanResPost]
    simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    exact wp_b27
  · have hCond : BitVec.ult 36#32 base = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]
      have : (36#32 : BitVec 32).toNat = 36 := rfl; omega
    prog_branch_false
    prog_steps_block
    by_cases hEq1 : base.toNat = 1
    · have hCond1 : (base == 1#32) = true := beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hEq1)
      prog_branch_true
      have hPure : intscanPure (bs.drop pos) base (pok64.truncate 32) lim =
          { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false } := by
        unfold intscanPure; simp [hEq1]
      rw [hPure]
      dsimp only [intscanResPost]
      simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      exact wp_b27
    · have hCond1 : (base == 1#32) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hEq1 (by rw [h]; rfl))
      prog_branch_false
      prog_steps_block
      have hBaseOk : ¬ (base.toNat > 36 ∨ base.toNat = 1) := by omega
      have hPure :
          intscanPure (bs.drop pos) base (pok64.truncate 32) lim =
          (let sp := intscanSkipSpaces (bs.drop pos) 0
           if hsp : sp < (bs.drop pos).length then
             let b0 := (bs.drop pos)[sp]
             let cIdx := if b0 == 0x2b#8 || b0 == 0x2d#8 then sp + 1 else sp
             intscanPureDigits (bs.drop pos) cIdx base (b0 == 0x2d#8) (pok64.truncate 32) lim
           else { retVal := 0#64, consumed := sp, errnoOpt := some 22#32, didResetShlim := true }) := by
        unfold intscanPure; simp only [hBaseOk, ↓reduceIte]
      rw [hPure]
      have hPos0 : pos + 0 = pos := Nat.add_zero pos
      have h4 := wp_b4 (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
        (tp := tp) (bs := bs) (ab := ab) (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq)
        hValid base hBaseOk ((pok64.truncate 32).zeroExtend 64) lim (bs.length - pos) 0
        (by omega) (by rw [hPos0]; exact hValid.2.1)
      have hPokTr : ((pok64.truncate 32).zeroExtend 64).truncate 32 = pok64.truncate 32 := by
        simp []
      rw [hPos0, hPokTr] at h4
      exact h4

/-! ## 4. Canonical Machine Linking (`intscan_canon_ok`) -/

private theorem intscan_canon_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded intscanCanonAtom pl)
    (hRo : ctx ⊢ IntscanRodataBundle.canon.loaded pl)
    (hVen : ctx ⊢ AtomVeneersLoaded intscanCanonAtom pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos rend buf) .sysv)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx
      (errnoLocationSpec tp) .sysv)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr intscanCanonAtom.id) ctx
      (intscanSpec fPtr bufPtr tp bs pos shcnt base pok lim oldErrno (dq := dq)) .sysv := by
  let symAddr := intscanCanonSymAddr pl
  let ext := intscanEnvCtx symAddr fPtr tp
  have hExt : Arm64ExtSound onExit ctx ext intscanStackOf .sysv :=
    arm64ExtSound_intscanEnvCtx hShlim hErrno
  have hLinked : Arm64ProgLinked onExit ctx intscanProg ext intscanStackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := symIntscan) (mf := { fn := intscan_l2, cc := 0 }) rfl
      (fun envCtx hSym _ _ hCalls => by
        have hLo := intscan_lowerSound onExit pl ctx envCtx hCode hVen
          (by
            intro desc calleeCc sig spec hDesc hLookup hSig hCall
            simp only [intscan_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
            have hTgt : pl.isUndefWeakTarget desc.target = false ∧
                pl.resolveTarget desc.target desc.addend = ext.symAddr desc.sym ∧
                desc.flavor = .sysv ∧ desc.stackNeed = intscanStackOf desc.sym := by
              rcases hDesc with rfl | rfl | rfl
              · exact ⟨rfl, LinkPlacement.resolveTarget_sym_zero pl "__shgetc" false, rfl, rfl⟩
              · exact ⟨rfl, LinkPlacement.resolveTarget_sym_zero pl "__shlim" false, rfl, rfl⟩
              · exact ⟨rfl, LinkPlacement.resolveTarget_sym_zero pl "___errno_location" false, rfl, rfl⟩
            rcases hTgt with ⟨hNotWeak, hRes, hFlav, hStack⟩
            rw [hRes]
            rw [hFlav, hStack] at hSig
            exact ⟨hNotWeak, hCalls desc.sym desc.ccId calleeCc sig spec hLookup hSig hCall⟩)
          (by
            intro s hs
            simp only [intscan_hints, List.mem_cons, List.not_mem_nil, or_false] at hs
            rw [hSym]
            rcases hs with rfl | rfl
            · exact (LinkPlacement.resolveTarget_atom_zero pl intscanTableCanonId).symm
            · exact (LinkPlacement.resolveTarget_atom_zero pl intscanShiftCanonId).symm)
        intro tp' rb cap post tailPost hSp hCap
        obtain ⟨ab, hR⟩ := hLo tp' rb cap post tailPost hSp hCap
        exact ⟨ab, trivial, hR⟩)
  let spec : V4CallSpec SepProp := {
    cc := 0
    pre
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
        ⌜x0 = fPtr ∧ x1.truncate 32 = base ∧ x2.truncate 32 = pok ∧ x3 = lim⌝ ∗
        shStringFile fPtr bufPtr bs pos shcnt dq ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full oldErrno
      | _ => ⌜False⌝
    post
      | _, [.int .w64 rv] =>
        let res := intscanPure (bs.drop pos) base pok lim
        let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
        let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
        ⌜rv = res.retVal⌝ ∗
        shStringFile fPtr bufPtr bs (pos + res.consumed) shcnt' dq ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)
      | _, _ => ⌜False⌝
  }
  have hAbi := abiCallOk_of_wpProgCall_ctx (spec := spec) (sym := symIntscan) (ccId := 0)
    hLinked rfl rfl (fun args => by
      dsimp only [spec]
      split
      · rename_i x0 x1 x2 x3
        dsimp only [shStringFile]
        refine Entails.trans (by sep_perm :
          (ctx ∗ (⌜x0 = fPtr ∧ x1.truncate 32 = base ∧ x2.truncate 32 = pok ∧ x3 = lim⌝ ∗
            (shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs ∗ ⌜ShStringValid bufPtr bs pos⌝) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno)) ⊢
          (⌜x0 = fPtr ∧ x1.truncate 32 = base ∧ x2.truncate 32 = pok ∧ x3 = lim⌝ ∗
           ⌜ShStringValid bufPtr bs pos⌝ ∗
           ctx ∗
           shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
             bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
           ptsTo bufPtr dq bs ∗
           tpidrOwn .discarded tp ∗
           ptsToU32 (tp - 0xa4#64) .full oldErrno)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3⟩ => ?_
        refine pure_sepConj_elim_left fun hValid => ?_
        subst x0; subst x3; rw [← hx1, ← hx2]
        have hRoMem : ctx ⊢ intscanRodataMem symAddr :=
          Entails.trans hRo (intscanRodataBundle_canon_loaded_to_mem pl)
        refine Entails.trans (sepConj_mono hRoMem (Entails.refl _)) ?_
        prog_inline
        intro ab _
        have hConsLt := intscanPure_consumed_lt_of_valid hValid (x1.truncate 32) (x2.truncate 32) lim
        have hValid' : ShStringValid bufPtr bs
            (pos + (intscanPure (bs.drop pos) (x1.truncate 32) (x2.truncate 32) lim).consumed) :=
          ⟨hValid.1, hConsLt, hValid.2.2⟩
        refine Entails.trans (by unfold intscanState; sep_perm)
          (Entails.trans (wp_intscan_entry (onExit := onExit) (symAddr := symAddr)
            (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (ab := ab)
            (shcnt := shcnt) (oldErrno := oldErrno) (dq := dq) hValid x1 x2 lim) ?_)
        have hPost : ∀ rets,
            intscanResPost symAddr fPtr bufPtr tp bs pos shcnt oldErrno
              (intscanPure (bs.drop pos) (x1.truncate 32) (x2.truncate 32) lim) dq rets ⊢
            (match ([.int .w64 fPtr, .int .w64 x1, .int .w64 x2, .int .w64 lim] : List Val), rets with
            | _, [.int .w64 rv] =>
              let res := intscanPure (bs.drop pos) (x1.truncate 32) (x2.truncate 32) lim
              let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
              let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
              ⌜rv = res.retVal⌝ ∗
              shStringFile fPtr bufPtr bs (pos + res.consumed) shcnt' dq ∗
              tpidrOwn .discarded tp ∗
              ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)
            | _, _ => ⌜False⌝) := by
          intro rets
          rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
          · exact Entails.refl _
          · cases v with
            | int w rv =>
              cases w with
              | w64 =>
                dsimp only [intscanResPost, intscanRetPost, intscanState, shStringFile]
                refine pure_sepConj_elim_left fun hrv => pure_sepConj_intro_left hrv ?_
                refine Entails.trans
                  (sepConj_mono (Entails.refl _)
                    (sepConj_mono (Entails.refl _)
                      (sepConj_mono (Entails.refl _) (sepConj_elim_left _ _)))) ?_
                refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
                  (Entails.trans (sepConj_mono (pure_intro hValid') (Entails.refl _)) (by sep_perm))
              | w8 | w16 | w32 => exact Entails.refl _
            | v128 _ | bool _ => exact Entails.refl _
          · dsimp only [intscanResPost, intscanRetPost]
            cases v with
            | int w _ => cases w <;> exact Entails.refl _
            | v128 _ | bool _ => exact Entails.refl _
        exact wpBlockTerm_mono_sep hPost hPost
      · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim))
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

end V5Proof

/-! ## 5. Placement-Transported Public Theorems -/

public section

/-- Verified `__intscan(FILE *f, unsigned base, int pok, unsigned long long lim)` over any
    template-matched `CodeAtom` and `IntscanRodataBundle`, parameterized over callee `AbiCallOk`
    contracts for `__shlim` and `___errno_location` (`__shgetc` is dead under `ShStringValid` and
    discharged internally). -/
theorem intscan_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (ro : IntscanRodataBundle)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ ro.loaded pl)
    (hVen : ∀ off, pl.veneerAt atom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (Floatscan.shlimSpec fPtr rpos rend buf) .sysv)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx
      (errnoLocationSpec tp) .sysv)
    (hMatch : matchesIntscan atom ro = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (intscanSpec fPtr bufPtr tp bs pos shcnt base pok lim oldErrno (dq := dq)) .sysv := by
  unfold matchesIntscan IntscanRodataBundle.matches at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCodeMatch, hTableM, hShiftM⟩
  let idMap := intscanIdMap atom.id ro
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded intscanCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hRo' : ctx ⊢ IntscanRodataBundle.canon.loaded pl' := by
    unfold IntscanRodataBundle.loaded IntscanRodataBundle.canon
    have hTrans : ro.loaded pl ⊢
        RODataAtomLoaded intscanTableCanonAtom pl' ∗ RODataAtomLoaded intscanShiftCanonAtom pl' := by
      unfold IntscanRodataBundle.loaded
      exact sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hTableM)
        (roDataAtomLoaded_of_matchesRODataAtomTemplate hShiftM)
    exact Entails.trans hRo hTrans
  have hIdCode : idMap intscanCanonAtom.id = atom.id := by
    change idMap intscanCanonId = atom.id
    simp [idMap, intscanIdMap]
  have hVen' : ctx ⊢ AtomVeneersLoaded intscanCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap intscanCanonAtom.id) off = none
    rw [hIdCode]
    exact hVen off
  have hCanon := intscan_canon_ok (pl := pl') hCode' hRo' hVen'
    fPtr bufPtr tp bs pos shcnt base pok lim oldErrno hShlim hErrno dq
  have hAddr : pl'.atomAddr intscanCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap intscanCanonAtom.id) = pl.atomAddr atom.id
    rw [hIdCode]
  rw [hAddr] at hCanon
  exact hCanon

/-- Symbol-addressed wrapper for `intscan_of_callees_codeAtom_ok`. -/
theorem intscan_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (ro : IntscanRodataBundle)
    (hSym : pl.symAddr "__intscan" = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ ro.loaded pl)
    (hVen : ∀ off, pl.veneerAt atom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (base pok : BitVec 32) (lim : BitVec 64) (oldErrno : BitVec 32)
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (Floatscan.shlimSpec fPtr rpos rend buf) .sysv)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx
      (errnoLocationSpec tp) .sysv)
    (hMatch : matchesIntscan atom ro = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "__intscan") ctx
      (intscanSpec fPtr bufPtr tp bs pos shcnt base pok lim oldErrno (dq := dq)) .sysv := by
  rw [hSym]
  exact intscan_of_callees_codeAtom_ok atom ro hCode hRo hVen
    fPtr bufPtr tp bs pos shcnt base pok lim oldErrno hShlim hErrno hMatch dq

end

end VerifiedLibraries.Musl.Intscan
