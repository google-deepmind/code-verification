/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Object.Types
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.Pure.StrSearch
public import VerifiedLibraries.Musl.Proofs.StrSearchAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrrchrV4
import VerifiedLibraries.Musl.Generated.StrstrV4

/-!
# ProofLib V5 `strrchr` & `strstr` Proofs (`VerifiedLibraries.Musl.Proofs.StrSearch`)

Layout-generic, arbitrary-`CodeAtom` ProofLib V5 proofs for stock Zig 0.17.1 / musl:
1. `strrchr` (`strrchrCanonAtom`, `stackNeed = 16`, `0` relocs): Tier 1 `BufReaches` + `Mem2RegPlan.empty`.
2. `strstr` (`strstrCanonAtom`, `stackNeed = 48 + findStack`, `1` reloc `CALL26 memFind` sret in `x0`,
   `16`-byte stack alloca): Tier 0 `MidProg` (`abiCallOk_of_midFn_ext` + `prog_ext_call!` + `prog_reclaim`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrrchrV4
open VerifiedLibraries.Musl.Generated.StrstrV4

/-! ## Public specifications -/

public section

/-- `strrchr(ptr, ch)` over a NUL-terminated buffer `s ++ 0#8 :: tail` (`0#8 ∉ s`). -/
@[expose] def strrchrPaddedSpec (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
      ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (s ++ 0#8 :: tail)
  post := fun rb rb' =>
    ⌜rb'.x0 = strrchrPtr ptr (rb.x1.truncate 8) s⌝ ∗
    ptsTo ptr dq (s ++ 0#8 :: tail)

/-- `strrchr(ptr, ch)` over an exact NUL-terminated buffer `s ++ [0#8]` (`0#8 ∉ s`). -/
@[expose] def strrchrSpec (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
      ptr.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = strrchrPtr ptr (rb.x1.truncate 8) s⌝ ∗
    ptsTo ptr dq (s ++ [0#8])

theorem strrchrPaddedSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    (strrchrPaddedSpec ptr dq s tail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrPaddedSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    (strrchrPaddedSpec ptr dq s tail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    (strrchrSpec ptr dq s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    (strrchrSpec ptr dq s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Atom-ID remapping for `strstr`: maps `strstrCanonAtom.id ↦ strstrId` and
`memFindCanonId ↦ findId`, leaving all other atom IDs unchanged. -/
@[expose] def strstrIdMap (strstrId findId : AtomId) (id : AtomId) : AtomId :=
  if id == strstrCanonAtom.id then strstrId
  else if id == memFindCanonId then findId
  else id

/-- Callee contract for Zig's internal `mem.find` sret helper called by `strstr`
over disjoint NUL-terminated buffers `hay ++ 0#8 :: hayTail` and `needle ++ 0#8 :: needleTail`. -/
@[expose] def memFindSretSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := findStack
  pre := fun rb =>
    ⌜rb.x1 = hayPtr ∧ rb.x2 = BitVec.ofNat 64 hay.length ∧
      rb.x3 = needlePtr ∧ rb.x4 = BitVec.ofNat 64 needle.length ∧
      hay.length < 2 ^ 64 ∧ needle.length < 2 ^ 64 ∧
      rb.x0.toNat + 16 ≤ 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 16 ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
  post := fun rb _ =>
    (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
      ⌜pad7.length = 7 ∧
        match findSubsliceIdx? needle hay with
        | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
        | none => (foundByte &&& 1#8) = 0#8⌝ ∗
      ptsTo rb.x0 .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)

/-- Callee contract for Zig's internal `mem.find` sret helper when `hay` and `needle`
live (possibly overlapping) inside a single buffer `buf` at `base`. -/
@[expose] def memFindSretSameBufSpec (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := findStack
  pre := fun rb =>
    ⌜rb.x1 = base + BitVec.ofNat 64 hayOff ∧ rb.x2 = BitVec.ofNat 64 hay.length ∧
      rb.x3 = base + BitVec.ofNat 64 needleOff ∧ rb.x4 = BitVec.ofNat 64 needle.length ∧
      hayOff + hay.length ≤ buf.length ∧ needleOff + needle.length ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length) = hay ∧
      buf.extract needleOff (needleOff + needle.length) = needle ∧
      hay.length < 2 ^ 64 ∧ needle.length < 2 ^ 64 ∧
      rb.x0.toNat + 16 ≤ 2 ^ 64 ∧ base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 16 ∗
    ptsTo base dq buf
  post := fun rb _ =>
    (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
      ⌜pad7.length = 7 ∧
        match findSubsliceIdx? needle hay with
        | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
        | none => (foundByte &&& 1#8) = 0#8⌝ ∗
      ptsTo rb.x0 .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗
    ptsTo base dq buf

/-- `strstr(hayPtr, needlePtr)` over disjoint NUL-terminated buffers with trailing bytes. -/
@[expose] def strstrPaddedSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)

/-- `strstr(hayPtr, needlePtr)` over exact disjoint NUL-terminated buffers. -/
@[expose] def strstrSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo hayPtr dqHay (hay ++ [0#8]) ∗
    ptsTo needlePtr dqNeedle (needle ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    ptsTo hayPtr dqHay (hay ++ [0#8]) ∗
    ptsTo needlePtr dqNeedle (needle ++ [0#8])

/-- `strstr(base + hayOff, base + needleOff)` over a single buffer `buf` containing both strings. -/
@[expose] def strstrSameBufSpec (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 hayOff ∧ rb.x1 = base + BitVec.ofNat 64 needleOff ∧
      0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
      buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr (base + BitVec.ofNat 64 hayOff) needle hay⌝ ∗
    ptsTo base dq buf

theorem memFindSretSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSameBufSpec_frameX16 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSameBufSpec_frameX30 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrPaddedSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrPaddedSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) :
    (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) :
    (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSameBufSpec_frameX16 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSameBufSpec_frameX30 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end

/-! ## Private helper lemmas -/

private theorem bv8_zext32_ne_zero_iff (b : BitVec 8) :
    (b.zeroExtend 32 != 0#32) = decide (b ≠ 0#8) := by
  by_cases h : b = 0#8
  · subst h; decide
  · have hne : b.zeroExtend 32 ≠ 0#32 := by
      intro heq
      apply h
      have h1 := congrArg (BitVec.truncate 8) heq
      simpa using h1
    simp [h, hne]

private theorem bv8_zext32_eq_iff (b c : BitVec 8) :
    (b.zeroExtend 32 != c.zeroExtend 32) = decide (b ≠ c) := by
  by_cases h : b = c
  · subst h; simp
  · have hne : b.zeroExtend 32 ≠ c.zeroExtend 32 := by
      intro heq
      apply h
      have h1 := congrArg (BitVec.truncate 8) heq
      simpa using h1
    simp [h, hne]

private theorem trunc32_and_ff_eq_zext (x : BitVec 64) :
    (x.truncate 32 &&& 0xff#32) = (x.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h : x.toNat % 2 ^ 32 &&& (2 ^ 8 - 1) = (x.toNat % 2 ^ 32) % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod (x.toNat % 2 ^ 32) 8
  have h255 : (255 % 2 ^ 32 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255, h]
  omega

private theorem bv_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp [Nat.mod_eq_of_lt hlt] at h1
  omega

private theorem bv_ptr_sub1_add_succ (ptr : BitVec 64) (k : Nat) :
    (ptr - 1#64) + BitVec.ofNat 64 (k + 1) = ptr + BitVec.ofNat 64 k := by
  have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h1]
  bv_omega

private theorem bv_ofNat_succ_sub1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h1]
  bv_omega

private theorem zext32_64_of_zext8_32 (c : BitVec 8) :
    (c.zeroExtend 32).zeroExtend 64 = c.zeroExtend 64 := by
  bv_omega

private theorem bv8_and1_zext32_ne_zero (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 1#32) != 0#32) = ((b &&& 1#8) == 1#8) := by
  have hMod : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
  have hAnd1 : (b &&& 1#8).toNat = b.toNat % 2 := by simp [BitVec.toNat_and]
  have hAnd32 : (b.zeroExtend 32 &&& 1#32).toNat = b.toNat % 2 := by
    have hlt : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
    simp [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  rcases hMod with h0 | h1
  · have hb8 : (b &&& 1#8) = 0#8 := BitVec.eq_of_toNat_eq (by rw [hAnd1, h0]; rfl)
    have hb32 : (b.zeroExtend 32 &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [hAnd32, h0]; rfl)
    rw [hb8, hb32]; decide
  · have hb8 : (b &&& 1#8) = 1#8 := BitVec.eq_of_toNat_eq (by rw [hAnd1, h1]; rfl)
    have hb32 : (b.zeroExtend 32 &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq (by rw [hAnd32, h1]; rfl)
    rw [hb8, hb32]; decide

/-! ## `strrchr` ProofLib V5 Tier 1 `BufReaches` proof -/

private theorem strrchr_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr ch : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8))
    (hNoNul : 0#8 ∉ s) (hLenLt : s.length + 1 < 2 ^ 64)
    (hBound : ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64) :
    let bs := s ++ 0#8 :: tail
    BufReaches (promoteFn strrchr_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (strrchrPtr ptr (ch.truncate 8) s)] nrs) ∧
        m' = [.init ptr dq bs])
      0 [.int .w64 ptr, .int .w64 ch] (initRegs Mem2RegPlan.empty) [.init ptr dq bs] := by
  intro bs
  have hbsLen : bs.length = s.length + 1 + tail.length := by simp [bs]; omega
  have hbsBound : bs.length ≤ 2 ^ 64 := by omega
  let pfn := promoteFn strrchr_l2 Mem2RegPlan.empty
  let m : BufMem := [.init ptr dq bs]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (strrchrPtr ptr (ch.truncate 8) s)] nrs) ∧ m' = m
  -- Block 5 (final return): args = [ptr, off, flag]
  have hBlk5 : ∀ (off flag : BitVec 64),
      (if flag == 0#64 then 0#64 else ptr + off) = strrchrPtr ptr (ch.truncate 8) s →
      BufReaches pfn symAddr ab 0#64 Stop 5
        [.int .w64 ptr, .int .w64 off, .int .w64 flag] [] m := by
    intro off flag hRetEq
    buf_enter; buf_pure
    refine ⟨⟨[], ?_⟩, rfl⟩
    have hEq : (if (flag == 0#64) = true then 0#64 else ptr + off) = strrchrPtr ptr (ch.truncate 8) s := by
      simpa using hRetEq
    rw [hEq]
  -- Loop 2 (Blocks 3 → 4 → 3 / 5): backward scan from `rem = s.length + 1` down to `0`
  have hLoop2 : ∀ (rem : Nat), rem ≤ s.length + 1 →
      (∀ j (hj : j < s.length), rem ≤ j → s[j]'hj ≠ ch.truncate 8) →
      (rem ≤ s.length → ch.truncate 8 ≠ 0#8) →
      BufReaches pfn symAddr ab 0#64 Stop 3
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 ((ch.truncate 8).zeroExtend 64), .int .w64 (ptr - 1#64)] [] m := by
    intro rem
    induction rem with
    | zero =>
      intro _ hPostMiss hZeroNe
      buf_enter; buf_pure; buf_branch
      · refine hBlk5 0#64 0#64 ?_
        have hcne : ch.truncate 8 ≠ 0#8 := hZeroNe (Nat.zero_le _)
        have hAllMiss : ∀ j (hj : j < s.length), s[j]'hj ≠ ch.truncate 8 :=
          fun j hj => hPostMiss j hj (Nat.zero_le _)
        simp [strrchrPtr, strrchrIdx_of_miss hcne hAllMiss]
      · rename_i hF; exact False.elim (hF rfl)
    | succ k ih =>
      intro hRemLe hPostMiss hZeroNe
      have hRemLt64 : k + 1 < 2 ^ 64 := by omega
      have hNe0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := bv_ofNat_ne_zero (by omega) hRemLt64
      have hFalse : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by simp [hNe0]
      buf_enter; buf_pure; buf_branch
      · rename_i hT; rw [hFalse] at hT; cases hT
      · have hkLtBs : k < bs.length := by omega
        buf_enter; buf_pure 1
        buf_load 0
        · rw [bv_ptr_sub1_add_succ]
          exact BufCell.read_init_w8 ptr dq bs k hbsBound hkLtBs
        buf_pure
        have hTruncC : (((ch.truncate 8).zeroExtend 64).truncate 32) = (ch.truncate 8).zeroExtend 32 := by
          bv_omega
        rw [hTruncC, bv8_zext32_eq_iff, bv_ofNat_succ_sub1]
        buf_branch
        · -- `bs[k] ≠ ch.truncate 8` → continue backward scan at `k`
          rename_i hNeCh
          have hHit : bs[k]'hkLtBs ≠ ch.truncate 8 := of_decide_eq_true hNeCh
          refine ih (by omega) ?_ ?_
          · intro j hj hle
            by_cases hjk : j = k
            · subst hjk
              have hByteS : bs[j]'hkLtBs = s[j]'hj := by simp [bs, List.getElem_append_left hj]
              rw [← hByteS]; exact hHit
            · exact hPostMiss j hj (by omega)
          · intro _
            by_cases hkEq : k = s.length
            · subst hkEq
              have hByte0 : bs[s.length]'hkLtBs = 0#8 := by simp [bs]
              rw [hByte0] at hHit
              exact Ne.symm hHit
            · exact hZeroNe (by omega)
        · -- `bs[k] = ch.truncate 8` → block 5, return `ptr + k`
          rename_i hEqCh
          have hHit : bs[k]'hkLtBs = ch.truncate 8 := Classical.byContradiction fun hne => by
            have : decide (bs[k]'hkLtBs ≠ ch.truncate 8) = true := decide_eq_true hne
            exact hEqCh this
          refine hBlk5 (BitVec.ofNat 64 k) (BitVec.ofNat 64 (k + 1)) ?_
          rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hkEq : k = s.length
          · subst hkEq
            have hByte0 : bs[s.length]'hkLtBs = 0#8 := by simp [bs]
            have hc0 : ch.truncate 8 = 0#8 := hHit.symm.trans hByte0
            rw [hc0, strrchrPtr_zero]
          · have hkLt : k < s.length := by omega
            have hByteS : bs[k]'hkLtBs = s[k]'hkLt := by simp [bs, List.getElem_append_left hkLt]
            have hHitS : s[k]'hkLt = ch.truncate 8 := hByteS.symm.trans hHit
            have hIdx := strrchrIdx_of_last_hit hNoNul hkLt hHitS
              (fun j hj hgt => hPostMiss j hj (by omega))
            simp [strrchrPtr, hIdx]
  -- Loop 1 (Block 1): forward NUL scan `i = 0 .. s.length`
  have hLoop1 : ∀ (rem i : Nat), i + rem = s.length + 1 → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 1
        [.int .w64 ptr, .int .w64 ch, .int .w64 (BitVec.ofNat 64 i)] [] m := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos; omega
    | succ rem' ih =>
      intro i hsum _
      have hiLtBs : i < bs.length := by omega
      have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
      buf_enter; buf_pure 1
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq bs i hbsBound hiLtBs
      buf_pure
      rw [bv8_zext32_ne_zero_iff, hAdd1]
      buf_branch
      · -- `bs[i] ≠ 0#8` → continue forward scan at `i + 1`
        rename_i hNeZ
        have hNe0 : bs[i]'hiLtBs ≠ 0#8 := of_decide_eq_true hNeZ
        have hiLt : i < s.length := Classical.byContradiction fun hge => by
          have hiEq : i = s.length := by omega
          subst hiEq
          exact hNe0 (by simp [bs])
        exact ih (i + 1) (by omega) (by omega)
      · -- `bs[i] = 0#8` → `i = s.length` → block 2 → Loop 2
        rename_i hEqZ
        have hZero : bs[i]'hiLtBs = 0#8 := Classical.byContradiction fun hne =>
          hEqZ (decide_eq_true hne)
        have hiEq : i = s.length := Classical.byContradiction fun hne => by
          have hiLt : i < s.length := by omega
          have hByteS : bs[i]'hiLtBs = s[i]'hiLt := by simp [bs, List.getElem_append_left hiLt]
          rw [hByteS] at hZero
          exact hNoNul (hZero ▸ List.getElem_mem hiLt)
        subst hiEq
        buf_enter; buf_pure
        rw [trunc32_and_ff_eq_zext, zext32_64_of_zext8_32]
        exact hLoop2 (s.length + 1) (Nat.le_refl _) (fun _ _ hge => by omega) (fun hle => by omega)
  -- Entry Block 0 → Loop 1
  buf_enter; buf_pure
  exact hLoop1 (s.length + 1) 0 (by omega) (by omega)

private theorem strrchr_canonical_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strrchrCanonAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strrchrCanonAtom.id) ctx
      (strrchrPaddedSpec ptr dq s tail) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strrchr_ccTable
  have hLower := strrchr_lowerSound onExit pl ctx envCtx hCode
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let bs : List (BitVec 8) := s ++ 0#8 :: tail
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, _] =>
        ⌜x0 = ptr ∧ 0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
          ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, x1], [r0] => ⌜r0 = strrchrPtr ptr (x1.truncate 8) s⌝ ∗ ptsTo ptr dq bs
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hNoNul, hLenLt, hBound⟩ => ?_
    subst x0
    let m : BufMem := [.init ptr dq bs]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (strrchrPtr ptr (x1.truncate 8) s)])
      (strrchr_bufReaches envCtx.symAddr ab ptr x1 dq s tail hNoNul hLenLt hBound)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

public section

theorem strrchr_padded_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strrchrPaddedSpec ptr dq s tail) := by
  have hCode : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded strrchrCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using
    strrchr_canonical_ok onExit (constAtomAddrPlacement atom.id pl)
      (CodeAtomLoaded atom pl) hCode ptr dq s tail

theorem strrchr_padded_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (id : AtomId) (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strrchrAtomOf id) pl)
      (strrchrPaddedSpec ptr dq s tail) :=
  strrchr_padded_codeAtom_ok onExit (strrchrAtomOf id) pl ptr dq s tail
    (by simp [matchesNoRelocAtom, strrchrAtomOf, strrchrCanonAtom])

theorem strrchr_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrPaddedSpec ptr dq s tail) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_padded_codeAtom_ok onExit atom pl ptr dq s tail hMatch)

theorem strrchr_padded_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strrchrAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrPaddedSpec ptr dq s tail) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_padded_atom_ok onExit pl id ptr dq s tail)

theorem strrchr_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) (strrchrSpec ptr dq s) := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
    (strrchr_padded_codeAtom_ok onExit atom pl ptr dq s [] hMatch)
  · exact Entails.refl _
  · exact Entails.refl _

theorem strrchr_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (id : AtomId) (ptr : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strrchrAtomOf id) pl)
      (strrchrSpec ptr dq s) :=
  strrchr_codeAtom_ok onExit (strrchrAtomOf id) pl ptr dq s
    (by simp [matchesNoRelocAtom, strrchrAtomOf, strrchrCanonAtom])

theorem strrchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrSpec ptr dq s) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_codeAtom_ok onExit atom pl ptr dq s hMatch)

theorem strrchr_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strrchrAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrSpec ptr dq s) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_atom_ok onExit pl id ptr dq s)

end

/-! ## `strstr` ProofLib V5 Tier 0 `MidProg` proof -/

private theorem strstr_cc_eq : strstr_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem strstr_l2_allocas : strstr_l2.allocas = [{ size := 16, align := 16 }] := rfl

private theorem strstrIdMap_self (strstrId findId : AtomId) :
    strstrIdMap strstrId findId strstrCanonAtom.id = strstrId := by
  simp [strstrIdMap]

private theorem strstrIdMap_find (strstrId findId : AtomId) :
    strstrIdMap strstrId findId memFindCanonId = findId := by
  simp [strstrIdMap, strstrCanonAtom, memFindCanonId]

private theorem matchesCodeAtomTemplate_strstrAtomOf (id findId : AtomId) :
    matchesCodeAtomTemplate (strstrIdMap id findId) strstrCanonAtom (strstrAtomOf id findId) = true := by
  simp [matchesCodeAtomTemplate, remapReloc, remapTargetRef, remapRelocTargetsInjective,
    strstrAtomOf, strstrCanonAtom, strstrIdMap, memFindCanonId]

private theorem atomVeneersLoaded_strstr_of_none {pl : LinkPlacement} {atom : CodeAtom}
    {findId : AtomId} (hven : pl.veneerAt atom.id 0x48 = none) :
    emp ⊢ AtomVeneersLoaded strstrCanonAtom (remapAtomPlacement (strstrIdMap atom.id findId) pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hrEq : r = { offset := 72, kind := .call26, target := .atom memFindCanonId 0, addend := 0 } := by
    simpa [strstrCanonAtom] using hr
  subst hrEq
  simpa [remapAtomPlacement, strstrIdMap_self] using hven

private theorem strstr_extract_elem_of_nul {buf s : List (BitVec 8)} {off : Nat}
    (_hBnd : off + s.length + 1 ≤ buf.length)
    (hExt : buf.extract off (off + s.length + 1) = s ++ [0#8]) :
    (∀ i (hi : i < s.length), buf[off + i]'(by omega) = s[i]'hi) ∧
    buf[off + s.length]'(by omega) = 0#8 := by
  have hAt : ∀ k (hk : k < s.length + 1),
      buf[off + k]'(by omega) = (s ++ [0#8])[k]'(by simp; omega) := by
    intro k hk
    have h1 : (buf.extract off (off + s.length + 1))[k]'(by rw [hExt]; simp; omega) =
        (s ++ [0#8])[k]'(by simp; omega) := by simp [hExt]
    rw [← h1]
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
  refine ⟨fun i hi => ?_, ?_⟩
  · simpa [List.getElem_append_left hi] using hAt i (by omega)
  · simpa using hAt s.length (by omega)

private theorem strstr_extract_prefix {buf s : List (BitVec 8)} {off : Nat}
    (hExt : buf.extract off (off + s.length + 1) = s ++ [0#8]) :
    buf.extract off (off + s.length) = s := by
  have h1 := congrArg (List.take s.length) hExt
  simp only [List.extract_eq_take_drop] at h1 ⊢
  have hTakeL : (buf.drop off).take (off + s.length - off) =
      ((buf.drop off).take (off + s.length + 1 - off)).take s.length := by
    rw [List.take_take]; congr 1; omega
  rw [hTakeL, h1]; simp

private theorem drop8_sret_eq (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8))
    {h : 8 < (AsmCore.leBytes64 idxVal ++ foundByte :: pad7).length} :
    (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)[8]'h = foundByte := by
  simp [AsmCore.leBytes64]

private theorem take8_sret_eq (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)) :
    ((AsmCore.leBytes64 idxVal ++ foundByte :: pad7).drop 0).take 8 = AsmCore.leBytes64 idxVal := by
  simp [AsmCore.leBytes64]

private theorem strstr_core_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (hay needle : List (BitVec 8))
    (mem : SepProp)
    (hayBase needleBase : BitVec 64) (hayDq needleDq : Dfrac)
    (hayBuf needleBuf : List (BitVec 8)) (hayOff needleOff : Nat)
    (FHay FNeedle : SepProp)
    (hPullHay : mem = (ptsTo hayBase hayDq hayBuf ∗ FHay))
    (hPullNeedle : mem = (ptsTo needleBase needleDq needleBuf ∗ FNeedle))
    (hHayPtr : hayPtr = hayBase + BitVec.ofNat 64 hayOff)
    (hNeedlePtr : needlePtr = needleBase + BitVec.ofNat 64 needleOff)
    (hHayBnd : hayOff + hay.length + 1 ≤ hayBuf.length)
    (hNeedleBnd : needleOff + needle.length + 1 ≤ needleBuf.length)
    (hHayBytes : ∀ i (hi : i < hay.length), hayBuf[hayOff + i]'(by omega) = hay[i]'hi)
    (hHayNul : hayBuf[hayOff + hay.length]'(by omega) = 0#8)
    (hNeedleBytes : ∀ j (hj : j < needle.length), needleBuf[needleOff + j]'(by omega) = needle[j]'hj)
    (hNeedleNul : needleBuf[needleOff + needle.length]'(by omega) = 0#8)
    (hNoNulHay : 0#8 ∉ hay) (hNoNulNeedle : 0#8 ∉ needle)
    (hHayLt : hay.length + 1 < 2 ^ 64) (hNeedleLt : needle.length + 1 < 2 ^ 64)
    {findAbi : AbiSpec}
    (hFindStack : findAbi.stackNeed = findStack)
    (hFindPre : ∀ rb : MachineRegs,
      (⌜rb.x1 = hayPtr ∧ rb.x2 = BitVec.ofNat 64 hay.length ∧
        rb.x3 = needlePtr ∧ rb.x4 = BitVec.ofNat 64 needle.length ∧
        rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 16 ∗ mem) ⊢ findAbi.pre rb)
    (hFindPost : ∀ rb rb' : MachineRegs,
      findAbi.post rb rb' ⊢
        (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
          ⌜pad7.length = 7 ∧
            match findSubsliceIdx? needle hay with
            | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
            | none => (foundByte &&& 1#8) = 0#8⌝ ∗
          ptsTo rb.x0 .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗ mem)
    (hFind : AbiCallOk onExit (pl.atomAddr memFindCanonId) ctx findAbi) :
    AbiCallOk onExit (pl.atomAddr strstrCanonAtom.id) ctx
      { stackNeed := 48 + findStack
        pre := fun rb => ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr⌝ ∗ mem
        post := fun _ rb' => ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗ mem } := by
  let preFind : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [sretPtr, x1, x2, x3, x4] =>
        ⌜x1 = hayPtr ∧ x2 = BitVec.ofNat 64 hay.length ∧
          x3 = needlePtr ∧ x4 = BitVec.ofNat 64 needle.length ∧
          sretPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 16 ∗ mem
    | _ => ⌜False⌝
  let postFind : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [sretPtr, _, _, _, _], [] =>
        (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
          ⌜pad7.length = 7 ∧
            match findSubsliceIdx? needle hay with
            | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
            | none => (foundByte &&& 1#8) = 0#8⌝ ∗
          ptsTo sretPtr .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗ mem
    | _, _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] => ⌜x0 = hayPtr ∧ x1 = needlePtr⌝ ∗ mem
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] => ⌜r0 = strstrPtr hayPtr needle hay⌝ ∗ mem
    | _ => ⌜False⌝
  let findCallee : Arm64ExtCallee onExit ctx strstr_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 5 0 (pl.atomAddr memFindCanonId) preFind postFind
      (fun rb => by simpa [preFind, aapcs64GprVals] using hFindPre rb)
      (fun rb rb' => by simpa [postFind, aapcs64GprVals] using hFindPost rb rb')
      hFind
  refine abiCallOk_of_midFn_ext (ccTable := strstr_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout strstr_hints.frameSize strstr_hints.chunks)
    (hNodup := by simp [findCallee, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [findCallee, Arm64ExtCallee.ofAbiCallOk])
    1 0 2 1 strstr_l2 [findCallee] (48 + findStack) preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLower := strstr_lowerSoundWith onExit pl ctx envCtx findStack
        (fun d => Arm64ExtCallee.stackOf 1 (48 + findStack) [findCallee] d.sym) hCode hVen
        (fun d hd => by
          dsimp only [strstr_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          change findCallee.stackNeed ≤ findStack
          simp [findCallee, Arm64ExtCallee.ofAbiCallOk, hFindStack])
        (Arm64ExtCallee.lowerCallsBridge (pl := pl) (calleesDesc := strstr_hints.callees)
          hEnvCalls fun d hd => by
          dsimp only [strstr_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, Arm64ExtCallee.symAddrOf, findCallee,
            Arm64ExtCallee.ofAbiCallOk])
      have hFrame : strstr_hints.frameSize + findStack = 48 + findStack := rfl
      rw [strstr_cc_eq, hFrame] at hLower
      exact hLower)
    (fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      subst x0; subst x1
      prog_inline
      intro ab _
      rw [strstr_l2_allocas, midAllocaRes_singleton]
      change (mem ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine Entails.trans (by sep_perm :
          (mem ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ⊢
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 16 ∗ mem)) ?_
      refine pure_sepConj_elim_left fun hAbNw => ?_
      let P := Arm64ExtCallee.progOf 1 0 strstr_l2
        (FrameChunksAbLayout strstr_hints.frameSize strstr_hints.chunks)
      let ext : arm64V4Arch.EnvCtx :=
        Arm64ExtCallee.envCtxOf 1 (pl.atomAddr strstrCanonAtom.id) [findCallee]
      let retPost : List Val → SepProp := fun rets =>
        |==> (midAllocaRes arm64V4Arch.logic strstr_l2.allocas ab ∗
          matchGprList 1 rets (fun rs => match rs with
            | [r0] => ⌜r0 = strstrPtr hayPtr needle hay⌝ ∗ mem
            | _ => ⌜False⌝))
      -- Block 4: call `mem.find`, read sret `{idx, found}`, reclaim 16B alloca, return
      have hBlk4 :
          (ptsToUninit (ab 0) 16 ∗ mem) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } strstr_l2 ab retPost retPost (fun o _ => onExit o) 4
              [.int .w64 needlePtr, .int .w64 hayPtr,
               .int .w64 (BitVec.ofNat 64 hay.length),
               .int .w64 (BitVec.ofNat 64 (needle.length + 1))] := by
        prog_steps_block
        rw [bv_ofNat_succ_sub1]
        prog_ext_call! => _
        rw [sepConj_emp, sepExists_sepConj_left]
        refine sepExists_elim fun idxVal => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun foundByte => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun pad7 => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hPad7, hFindRes⟩ => ?_
        have hSretLen : (AsmCore.leBytes64 idxVal ++ foundByte :: pad7).length = 16 := by
          simp [AsmCore.leBytes64, hPad7]
        prog_pure
        refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased _ _ _ _)
          (base := ab 0) (dq := .full) (bs := AsmCore.leBytes64 idxVal ++ foundByte :: pad7)
          (off := 8) (F := mem) rfl ?_ (by omega) ?_
        · simp [envGet, Val.as64]
        · rw [drop8_sret_eq]
          prog_pure
          refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased _ _ _ _)
            (base := ab 0) (dq := .full) (bs := AsmCore.leBytes64 idxVal ++ foundByte :: pad7)
            (off := 0) (w := .w64) (F := mem) rfl ?_ (by dsimp [MemW.bytes]; omega) ?_
          · simp [envGet, Val.as64]
          · simp only [MemW.bytes, take8_sret_eq, ProofLib.V4.Tactics.val_decodeLE_w64]
            have hRetEq : (if ((foundByte.zeroExtend 32 &&& 1#32) != 0#32) = true
                then hayPtr + idxVal else 0#64) = strstrPtr hayPtr needle hay := by
              rw [bv8_and1_zext32_ne_zero]
              cases hRes : findSubsliceIdx? needle hay with
              | none => rw [hRes] at hFindRes; simp [strstrPtr, hRes, hFindRes]
              | some idx =>
                rw [hRes] at hFindRes
                rcases hFindRes with ⟨rfl, hFound1⟩
                simp [strstrPtr, hRes, hFound1]
            prog_steps_block
            have hReclaim : ptsTo (ab 0) .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) ⊢
                |==> ptsToUninit (ab 0) 16 :=
              AtomSep.IPM.ptsTo_reclaim_len (L := AtomSep.IPM.instIpmLogicAtomSep) 16 hSretLen
            refine Entails.trans (sepConj_mono hReclaim (Entails.refl _)) ?_
            refine Entails.trans (by rw [sepConj_comm]; exact bupd_frame_l _ _) ?_
            refine bupd_mono ?_
            dsimp only [retPost, matchGprList]
            rw [strstr_l2_allocas, midAllocaRes_singleton]
            change _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ _
            rw [sepConj_emp]
            refine Entails.trans (by sep_perm :
                (mem ∗ ptsToUninit (ab 0) 16) ⊢ ptsToUninit (ab 0) 16 ∗ mem) ?_
            refine sepConj_mono (pure_sepConj_intro_left hAbNw (Entails.refl _)) ?_
            refine pure_sepConj_intro_left ?_ (Entails.refl _)
            cases hCond : ((foundByte.zeroExtend 32 &&& 1#32) != 0#32) <;>
              simp [hCond] at hRetEq ⊢ <;> exact hRetEq
      -- Loop 2 (Block 3): scan `needle` for NUL
      have hLoop2 : ∀ (rem j : Nat), j + rem = needle.length + 1 → 0 < rem →
          (ptsToUninit (ab 0) 16 ∗ mem) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } strstr_l2 ab retPost retPost (fun o _ => onExit o) 3
              [.int .w64 needlePtr, .int .w64 hayPtr,
               .int .w64 (BitVec.ofNat 64 hay.length), .int .w64 (BitVec.ofNat 64 j)] := by
        intro rem
        induction rem with
        | zero => intro _ _ hpos; omega
        | succ rem' ih =>
          intro j hsum _
          have hAdd1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
          prog_enter; prog_pure
          refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased _ _ _ _)
            (base := needleBase) (dq := needleDq) (bs := needleBuf) (off := needleOff + j)
            (F := ptsToUninit (ab 0) 16 ∗ FNeedle)
            (by
              change ptsToUninit (ab 0) 16 ∗ mem =
                ptsTo needleBase needleDq needleBuf ∗ (ptsToUninit (ab 0) 16 ∗ FNeedle)
              rw [hPullNeedle, ← sepConj_assoc,
                sepConj_comm (ptsToUninit (ab 0) 16) (ptsTo needleBase needleDq needleBuf),
                sepConj_assoc]) ?_ (by omega) ?_
          · simp only [envGet, Val.as64, List.getD_cons_zero, hNeedlePtr]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          · prog_steps_block
            rw [bv8_zext32_ne_zero_iff, hAdd1]
            by_cases hjEq : j = needle.length
            · subst hjEq
              rw [hNeedleNul]
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact hBlk4
            · have hjLt : j < needle.length := by omega
              rw [hNeedleBytes j hjLt]
              have hNe0 : needle[j]'hjLt ≠ 0#8 := fun h0 => hNoNulNeedle (h0 ▸ List.getElem_mem hjLt)
              rw [decide_eq_true hNe0]; simp only [↓reduceIte]
              exact ih (j + 1) (by omega) (by omega)
      -- Loop 1 (Block 1): scan `hay` for NUL → Block 2 → Loop 2
      have hLoop1 : ∀ (rem i : Nat), i + rem = hay.length + 1 → 0 < rem →
          (ptsToUninit (ab 0) 16 ∗ mem) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } strstr_l2 ab retPost retPost (fun o _ => onExit o) 1
              [.int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 i), .int .w64 hayPtr] := by
        intro rem
        induction rem with
        | zero => intro _ _ hpos; omega
        | succ rem' ih =>
          intro i hsum _
          have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
          prog_enter; prog_pure
          refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased _ _ _ _)
            (base := hayBase) (dq := hayDq) (bs := hayBuf) (off := hayOff + i)
            (F := ptsToUninit (ab 0) 16 ∗ FHay)
            (by
              change ptsToUninit (ab 0) 16 ∗ mem =
                ptsTo hayBase hayDq hayBuf ∗ (ptsToUninit (ab 0) 16 ∗ FHay)
              rw [hPullHay, ← sepConj_assoc,
                sepConj_comm (ptsToUninit (ab 0) 16) (ptsTo hayBase hayDq hayBuf),
                sepConj_assoc]) ?_ (by omega) ?_
          · simp only [envGet, Val.as64, List.getD_cons_zero, hHayPtr]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          · prog_steps_block
            rw [bv8_zext32_ne_zero_iff, hAdd1]
            by_cases hiEq : i = hay.length
            · subst hiEq
              rw [hHayNul]
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              rw [bv_ofNat_succ_sub1]
              exact hLoop2 (needle.length + 1) 0 (by omega) (by omega)
            · have hiLt : i < hay.length := by omega
              rw [hHayBytes i hiLt]
              have hNe0 : hay[i]'hiLt ≠ 0#8 := fun h0 => hNoNulHay (h0 ▸ List.getElem_mem hiLt)
              rw [decide_eq_true hNe0]; simp only [↓reduceIte]
              exact ih (i + 1) (by omega) (by omega)
      -- Entry Block 0 → Loop 1
      prog_steps_block
      exact hLoop1 (hay.length + 1) 0 (by omega) (by omega))

public section

theorem strstr_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  by_cases hCond : 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64
  · rcases hCond with ⟨hNoNulHay, hNoNulNeedle, hHayLt, hNeedleLt, hHayBound, hNeedleBound⟩
    let idMap := strstrIdMap atom.id findId
    let pl' := remapAtomPlacement idMap pl
    have hCode' : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl' :=
      Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
    have hVen' : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl' :=
      Entails.trans (by sep_cancel) (atomVeneersLoaded_strstr_of_none hven)
    let hayBs := hay ++ 0#8 :: hayTail
    let needleBs := needle ++ 0#8 :: needleTail
    have hFind' : AbiCallOk onExit (pl'.atomAddr memFindCanonId) ctx
        (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
      simpa [pl', remapAtomPlacement, idMap, strstrIdMap_find] using hFind
    have hCore := strstr_core_ok onExit pl' ctx hCode' hVen' findStack hayPtr needlePtr hay needle
      (ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs)
      hayPtr needlePtr dqHay dqNeedle hayBs needleBs 0 0
      (ptsTo needlePtr dqNeedle needleBs) (ptsTo hayPtr dqHay hayBs)
      rfl (sepConj_comm _ _)
      (by simp) (by simp) (by simp [hayBs]) (by simp [needleBs])
      (fun i hi => by simp [hayBs, List.getElem_append_left hi])
      (by simp [hayBs])
      (fun j hj => by simp [needleBs, List.getElem_append_left hj])
      (by simp [needleBs])
      hNoNulHay hNoNulNeedle hHayLt hNeedleLt rfl
      (fun rb => by
        dsimp only [memFindSretSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hSretNw⟩ => ?_
        refine pure_sepConj_intro_left
          ⟨h1, h2, h3, h4, by omega, by omega, hSretNw, hHayBound, hNeedleBound⟩ ?_
        sep_perm)
      (fun rb rb' => by dsimp only [memFindSretSpec]; sep_perm)
      hFind'
    have hEntry : pl'.atomAddr strstrCanonAtom.id = pl.atomAddr atom.id := by
      simp [pl', remapAtomPlacement, idMap, strstrIdMap_self]
    rw [hEntry] at hCore
    exact AbiCallOk.conseq
      (spec := { stackNeed := 48 + findStack
                 pre := fun rb => ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr⌝ ∗
                   (ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs)
                 post := fun _ rb' => ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
                   (ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs) })
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [strstrPaddedSpec]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _))
      (fun _ _ => Entails.refl _) hCore
  · intro rb cap hsp hcap
    refine Reaches.conseq (hpre := ?_)
      (hpost := fun _ => Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
      (Reaches.refl onExit (pl.atomAddr atom.id) ⌜False⌝)
    dsimp only [strstrPaddedSpec]
    refine Entails.trans (Q := ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
        hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
        needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝)
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _)) ?_
    refine pure_elim fun ⟨_, _, h1, h2, h3, h4, h5, h6⟩ => ?_
    exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hCond

theorem strstr_padded_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) :=
  strstr_padded_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

theorem strstr_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  rw [hsym]
  exact strstr_padded_codeAtom_ok atom findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind hMatch

theorem strstr_padded_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  rw [hsym]
  exact strstr_padded_atom_ok id findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind

theorem strstr_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle []))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (strstr_padded_codeAtom_ok atom findId hcode hven findStack
      hayPtr needlePtr dqHay dqNeedle hay [] needle [] hFind hMatch)

theorem strstr_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle [])) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) :=
  strstr_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

theorem strstr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle []))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) := by
  rw [hsym]
  exact strstr_codeAtom_ok atom findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind hMatch

theorem strstr_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle [])) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) := by
  rw [hsym]
  exact strstr_atom_ok id findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind

theorem strstr_same_buf_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (hayOff needleOff : Nat) (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle) := by
  by_cases hCond : 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
      buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64
  · rcases hCond with ⟨hNoNulHay, hNoNulNeedle, hHayLt, hNeedleLt, hHayBnd, hNeedleBnd,
      hHayExt, hNeedleExt, hBufNw⟩
    let idMap := strstrIdMap atom.id findId
    let pl' := remapAtomPlacement idMap pl
    have hCode' : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl' :=
      Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
    have hVen' : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl' :=
      Entails.trans (by sep_cancel) (atomVeneersLoaded_strstr_of_none hven)
    have ⟨hHayBytes, hHayNul⟩ := strstr_extract_elem_of_nul hHayBnd hHayExt
    have ⟨hNeedleBytes, hNeedleNul⟩ := strstr_extract_elem_of_nul hNeedleBnd hNeedleExt
    have hHayPre : buf.extract hayOff (hayOff + hay.length) = hay := strstr_extract_prefix hHayExt
    have hNeedlePre : buf.extract needleOff (needleOff + needle.length) = needle :=
      strstr_extract_prefix hNeedleExt
    let hayPtr := base + BitVec.ofNat 64 hayOff
    let needlePtr := base + BitVec.ofNat 64 needleOff
    have hFind' : AbiCallOk onExit (pl'.atomAddr memFindCanonId) ctx
        (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle) := by
      simpa [pl', remapAtomPlacement, idMap, strstrIdMap_find] using hFind
    have hCore := strstr_core_ok onExit pl' ctx hCode' hVen' findStack hayPtr needlePtr hay needle
      (ptsTo base dq buf)
      base base dq dq buf buf hayOff needleOff emp emp
      (sepConj_emp _).symm (sepConj_emp _).symm
      rfl rfl hHayBnd hNeedleBnd
      hHayBytes hHayNul hNeedleBytes hNeedleNul
      hNoNulHay hNoNulNeedle hHayLt hNeedleLt rfl
      (fun rb => by
        dsimp only [memFindSretSameBufSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hSretNw⟩ => ?_
        refine pure_sepConj_intro_left
          ⟨h1, h2, h3, h4, by omega, by omega, hHayPre, hNeedlePre,
            by omega, by omega, hSretNw, hBufNw⟩ ?_
        sep_perm)
      (fun rb rb' => by dsimp only [memFindSretSameBufSpec]; sep_perm)
      hFind'
    have hEntry : pl'.atomAddr strstrCanonAtom.id = pl.atomAddr atom.id := by
      simp [pl', remapAtomPlacement, idMap, strstrIdMap_self]
    rw [hEntry] at hCore
    exact AbiCallOk.conseq
      (spec := { stackNeed := 48 + findStack
                 pre := fun rb => ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr⌝ ∗ ptsTo base dq buf
                 post := fun _ rb' => ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗ ptsTo base dq buf })
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [strstrSameBufSpec]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _))
      (fun _ _ => Entails.refl _) hCore
  · intro rb cap hsp hcap
    refine Reaches.conseq (hpre := ?_)
      (hpost := fun _ => Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
      (Reaches.refl onExit (pl.atomAddr atom.id) ⌜False⌝)
    dsimp only [strstrSameBufSpec]
    refine Entails.trans (Q := ⌜rb.x0 = base + BitVec.ofNat 64 hayOff ∧
        rb.x1 = base + BitVec.ofNat 64 needleOff ∧
        0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
        hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
        buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
        buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
        base.toNat + buf.length ≤ 2 ^ 64⌝)
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _)) ?_
    refine pure_elim fun ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
    exact absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hCond

theorem strstr_same_buf_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (hayOff needleOff : Nat) (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle) :=
  strstr_same_buf_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    base dq buf hayOff needleOff hay needle hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

end

end VerifiedLibraries.Musl
