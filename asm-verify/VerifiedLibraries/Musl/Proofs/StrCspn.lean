/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.StrCspn
public import VerifiedLibraries.Musl.Proofs.StrCspnAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Pure.MemScan
import VerifiedLibraries.Musl.Generated.StrcspnV4

/-!
# ProofLib V5 `strcspn` Proofs (`VerifiedLibraries.Musl.Proofs.StrCspn`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `strcspn` (`33` insns, `stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4/V5 certificate (`Generated/StrcspnV4`):
- `strcspnStackNeed`
- `strcspnPaddedSpec`, `strcspnSpec`, `strcspnSameBufSpec`
- `strcspn_padded_{codeAtom,atom,codeAtom_sym,sym}_ok`
- `strcspn_{codeAtom,atom,codeAtom_sym,sym}_ok`
- `strcspn_same_buf_{codeAtom,atom,codeAtom_sym,sym}_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrcspnV4

/-! ## 1. Specifications -/

public section

/-- Stack frame requirement in bytes for stock Zig 0.17.1 / musl `strcspn`. -/
@[expose] def strcspnStackNeed : Nat := 16

/-- Disjoint/possibly-aliased `strcspn(s, reject)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `tS`, `tR` (`stackNeed := 16`, arbitrary fractions `dqS`, `dqR`). -/
@[expose] def strcspnPaddedSpec (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (bs tS rej tR : List (BitVec 8)) : AbiSpec where
  stackNeed := strcspnStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = rPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ rej ∧
      sPtr.toNat + (bs ++ 0#8 :: tS).length ≤ 2 ^ 64 ∧
      rPtr.toNat + (rej ++ 0#8 :: tR).length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dqS (bs ++ 0#8 :: tS) ∗ ptsTo rPtr dqR (rej ++ 0#8 :: tR)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strcspnLen bs rej)⌝ ∗
    ptsTo sPtr dqS (bs ++ 0#8 :: tS) ∗ ptsTo rPtr dqR (rej ++ 0#8 :: tR)

#derive_abi_frames strcspnPaddedSpec

/-- Disjoint/possibly-aliased `strcspn(s, reject)` contract over exact NUL-terminated C strings. -/
@[expose] def strcspnSpec (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (bs rej : List (BitVec 8)) : AbiSpec where
  stackNeed := strcspnStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = rPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ rej ∧
      sPtr.toNat + (bs ++ [0#8]).length ≤ 2 ^ 64 ∧
      rPtr.toNat + (rej ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dqS (bs ++ [0#8]) ∗ ptsTo rPtr dqR (rej ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strcspnLen bs rej)⌝ ∗
    ptsTo sPtr dqS (bs ++ [0#8]) ∗ ptsTo rPtr dqR (rej ++ [0#8])

#derive_abi_frames strcspnSpec

/-- Same-buffer `strcspn(base + offS, base + offR)` over a single `ptsTo base dq buf`
    (permits overlapping or identical substrings for any `dq : Dfrac`, including `.full`). -/
@[expose] def strcspnSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offR : Nat) (bs rej : List (BitVec 8)) : AbiSpec where
  stackNeed := strcspnStackNeed
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 offS ∧ rb.x1 = base + BitVec.ofNat 64 offR ∧
      0#8 ∉ bs ∧ 0#8 ∉ rej ∧
      offS + bs.length + 1 ≤ buf.length ∧ offR + rej.length + 1 ≤ buf.length ∧
      buf.extract offS (offS + bs.length + 1) = bs ++ [0#8] ∧
      buf.extract offR (offR + rej.length + 1) = rej ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strcspnLen bs rej)⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strcspnSameBufSpec

end

/-! ## 2. Pure `BufReaches` Machine Proof (Parameterized Over Two Readable Cells) -/

private theorem matches_strcspnAtomOf (id : AtomId) :
    matchesNoRelocAtom strcspnCanonAtom (strcspnAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcspnAtomOf, strcspnCanonAtom]

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

private theorem ofNat64_eq_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using ht

private theorem bufCell_read_padded_w8 {ptr : BitVec 64} {dq : Dfrac} {s t : List (BitVec 8)}
    (hbound : (s ++ 0#8 :: t).length ≤ 2 ^ 64) :
    ∀ i (hi : i < (s ++ [0#8]).length),
      (BufCell.init ptr dq (s ++ 0#8 :: t)).read (ptr + BitVec.ofNat 64 i) .w8 =
        some (.int .w8 ((s ++ [0#8])[i]'hi)) := by
  intro i hi
  have hi' : i < (s ++ 0#8 :: t).length := by simp at *; omega
  rw [BufCell.read_init_w8 ptr dq (s ++ 0#8 :: t) i hbound hi']
  congr 2
  by_cases hlt : i < s.length
  · simp [List.getElem_append_left hlt]
  · have hEq : i = s.length := by simp at hi; omega
    subst hEq; simp

private theorem one_sub_ofNat64_sub_one (idx : Nat) :
    1#64 - BitVec.ofNat 64 idx - 1#64 = 1#64 - BitVec.ofNat 64 (idx + 1) := by
  rw [show BitVec.ofNat 64 (idx + 1) = BitVec.ofNat 64 idx + 1#64 from (ofNat64_add idx 1).symm]
  bv_omega

private theorem ptr_add_ofNat64_add_one (ptr : BitVec 64) (idx : Nat) :
    ptr + BitVec.ofNat 64 idx + 1#64 = ptr + BitVec.ofNat 64 (idx + 1) := by
  rw [BitVec.add_assoc, ofNat64_add]

private theorem bufCell_read_extract_w8 {base : BitVec 64} {dq : Dfrac} {buf s : List (BitVec 8)}
    {off : Nat} (hbound : buf.length ≤ 2 ^ 64) (hlen : off + s.length + 1 ≤ buf.length)
    (hext : buf.extract off (off + s.length + 1) = s ++ [0#8]) :
    ∀ i (hi : i < (s ++ [0#8]).length),
      (BufCell.init base dq buf).read ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) .w8 =
        some (.int .w8 ((s ++ [0#8])[i]'hi)) := by
  intro i hi
  have hi_len : i < s.length + 1 := by simpa using hi
  have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ofNat64_add]
  rw [haddr, BufCell.read_init_w8 base dq buf (off + i) hbound (by omega)]
  congr 2
  have hget : (buf.extract off (off + s.length + 1))[i]'(by rw [hext]; exact hi) =
      (s ++ [0#8])[i]'hi := by simp [hext]
  rw [← hget]
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]

private theorem strcspn_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (sPtr rPtr : BitVec 64) (bs rej : List (BitVec 8))
    (m : BufMem) (cellS cellR : Nat) (cS cR : BufCell)
    (hGetS : m[cellS]? = some cS) (hGetR : m[cellR]? = some cR)
    (hnnS : 0#8 ∉ bs) (hnnR : 0#8 ∉ rej)
    (hlenS : bs.length < 2 ^ 64) (hlenR : rej.length < 2 ^ 64)
    (hReadS : ∀ i (hi : i < (bs ++ [0#8]).length),
      cS.read (sPtr + BitVec.ofNat 64 i) .w8 = some (.int .w8 ((bs ++ [0#8])[i]'hi)))
    (hReadR : ∀ j (hj : j < (rej ++ [0#8]).length),
      cR.read (rPtr + BitVec.ofNat 64 j) .w8 = some (.int .w8 ((rej ++ [0#8])[j]'hj))) :
    BufReaches (promoteFn strcspn_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (strcspnLen bs rej))] nrs) ∧ m' = m)
      0 [.int .w64 sPtr, .int .w64 rPtr] (initRegs Mem2RegPlan.empty) m := by
  let pfn := promoteFn strcspn_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop :=
    fun out m' => (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (strcspnLen bs rej))] nrs) ∧ m' = m
  -- Inner loop (block 8): scan `rej[idxR .. rej.length - 1]` for `bs[idxS]`.
  have hInner :
      ∀ (idxS : Nat) (hIdxS : idxS < bs.length)
        (hMissS : ∀ k (_ : k < idxS), bs[k]'(by omega) ∉ rej)
        (hNextOuter :
          ∀ (remS' : Nat),
            (idxS + 1) + remS' = bs.length → 0 < remS' →
            (∀ k (_ : k < idxS + 1), bs[k]'(Nat.lt_of_lt_of_le ‹_› hIdxS) ∉ rej) →
            BufReaches pfn symAddr ab 0#64 Stop 7
              [.int .w64 sPtr, .int .w64 rPtr, .int .w64 (BitVec.ofNat 64 bs.length),
               .int .w64 (BitVec.ofNat 64 (idxS + 1)), .int .w64 (BitVec.ofNat 64 rej.length)]
              [] m)
        (remR idxR : Nat) (hsum : idxR + remR = rej.length) (_hpos : 0 < remR),
        (∀ j (_ : j < idxR), rej[j]'(by omega) ≠ bs[idxS]'hIdxS) →
        BufReaches pfn symAddr ab 0#64 Stop 8
          [.int .w64 sPtr, .int .w64 rPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 idxS), .int .w64 (BitVec.ofNat 64 rej.length),
           .int .w64 ((bs[idxS]'hIdxS).zeroExtend 64), .int .w64 (BitVec.ofNat 64 idxR)]
          [] m := by
    intro idxS hIdxS hMissS hNextOuter remR
    induction remR with
    | zero => intro _ _ hpos; omega
    | succ remR' ihR =>
      intro idxR hsum _ hmissR
      have hltR : idxR < rej.length := by omega
      buf_enter
      buf_pure 1
      buf_load cellR
      · exact hGetR
      · have h := hReadR idxR (by simp; omega)
        rw [List.getElem_append_left hltR] at h
        exact h
      buf_pure
      buf_branch
      · -- Matched `bs[idxS] = rej[idxR]` → hit! return `idxS`
        rename_i hEq
        have hbEq : bs[idxS]'hIdxS = rej[idxR]'hltR := by
          rw [trunc32_zext64_bv8, beq_iff_eq] at hEq
          exact (zext32_eq_iff _ _).mp hEq
        have hMem : bs[idxS]'hIdxS ∈ rej := by
          rw [hbEq]; exact List.getElem_mem hltR
        have hSpan : strcspnLen bs rej = idxS :=
          strcspnLen_of_prefix_hit hIdxS hMissS hMem
        buf_enter; buf_pure
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [hSpan]
      · -- Mismatched `bs[idxS] ≠ rej[idxR]` → advance `idxR`
        rename_i hNe
        have hbNe : rej[idxR]'hltR ≠ bs[idxS]'hIdxS := fun heq => by
          rw [trunc32_zext64_bv8, heq] at hNe
          simp at hNe
        have hmissR' : ∀ j (_ : j < idxR + 1), rej[j]'(by omega) ≠ bs[idxS]'hIdxS := by
          intro j hj
          by_cases hlt : j < idxR
          · exact hmissR j hlt
          · have hjEq : j = idxR := by omega
            subst hjEq; exact hbNe
        buf_enter
        buf_pure
        buf_branch
        · -- `idxR + 1 ≠ rej.length` → continue inner loop
          rename_i hNeR
          have hRemPos : 0 < remR' := Classical.byContradiction fun h0 => by
            have hEqR : idxR + 1 = rej.length := by omega
            rw [ofNat64_add idxR 1, hEqR] at hNeR
            simp at hNeR
          rw [ofNat64_add idxR 1]
          exact ihR (idxR + 1) (by omega) hRemPos hmissR'
        · -- `idxR + 1 = rej.length` → `bs[idxS] ∉ rej`, advance outer index `idxS`
          rename_i hAtR
          rw [ofNat64_add idxR 1] at hAtR
          have hEqBV : BitVec.ofNat 64 rej.length = BitVec.ofNat 64 (idxR + 1) := by
            simpa using hAtR
          have hEqR : rej.length = idxR + 1 := ofNat64_eq_of_lt hlenR (by omega) hEqBV
          have hNotMem : bs[idxS]'hIdxS ∉ rej := by
            intro hm
            rcases List.getElem_of_mem hm with ⟨j, hj, hEq⟩
            exact hmissR' j (by omega) hEq
          have hMissS' : ∀ k (_ : k < idxS + 1), bs[k]'(by omega) ∉ rej := by
            intro k hk
            by_cases hlt : k < idxS
            · exact hMissS k hlt
            · have hkEq : k = idxS := by omega
              subst hkEq; exact hNotMem
          buf_enter
          buf_pure
          buf_branch
          · -- `idxS + 1 ≠ bs.length` → continue outer loop at block 7
            rename_i hNeEnd
            have hltNext : idxS + 1 < bs.length := Classical.byContradiction fun hge => by
              have hEqEnd : idxS + 1 = bs.length := by omega
              rw [ofNat64_add idxS 1, hEqEnd] at hNeEnd
              simp at hNeEnd
            rw [ofNat64_add idxS 1]
            exact hNextOuter (bs.length - (idxS + 1)) (by omega) (by omega) hMissS'
          · -- `idxS + 1 = bs.length` → no reject byte found, return `bs.length`
            rename_i hAtEnd
            rw [ofNat64_add idxS 1] at hAtEnd
            have hEqBV : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (idxS + 1) := by
              simpa using hAtEnd
            have hEqEnd : bs.length = idxS + 1 := ofNat64_eq_of_lt hlenS (by omega) hEqBV
            have hNone : strcspnLen bs rej = bs.length :=
              strcspnLen_of_none fun k hk => hMissS' k (by omega)
            buf_enter; buf_br
            buf_enter; buf_pure
            refine ⟨⟨[], ?_⟩, rfl⟩
            simp [hNone]
  -- Outer loop (block 7): requires `0 < rej.length`.
  have hOuter :
      0 < rej.length →
      ∀ (remS idxS : Nat) (hsum : idxS + remS = bs.length) (_hpos : 0 < remS),
        (∀ k (_ : k < idxS), bs[k]'(by omega) ∉ rej) →
        BufReaches pfn symAddr ab 0#64 Stop 7
          [.int .w64 sPtr, .int .w64 rPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 idxS), .int .w64 (BitVec.ofNat 64 rej.length)]
          [] m := by
    intro hRejPos remS
    induction remS with
    | zero => intro _ _ hpos; omega
    | succ remS' ihS =>
      intro idxS hsum _ hMissS
      have hIdxS : idxS < bs.length := by omega
      buf_enter
      buf_pure 1
      buf_load cellS
      · exact hGetS
      · have h := hReadS idxS (by simp; omega)
        rw [List.getElem_append_left hIdxS] at h
        exact h
      buf_pure
      exact hInner idxS hIdxS hMissS
        (fun remS'' hsum'' hpos'' hMissS'' =>
          ihS (idxS + 1) (by omega) (by omega) hMissS'')
        rej.length 0 (by omega) hRejPos (fun _ hj => by omega)
  -- Block 4 (check `bs.length == 0`, then `rej.length == 0`, then enter outer loop).
  have hAfterLens :
      BufReaches pfn symAddr ab 0#64 Stop 4
        [.int .w64 sPtr, .int .w64 rPtr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (0#64 - BitVec.ofNat 64 bs.length), .int .w64 (0#64 - BitVec.ofNat 64 rej.length)]
        [] m := by
    buf_enter
    buf_pure
    by_cases hBs0 : bs.length = 0
    · have hBsNil : bs = [] := List.eq_nil_of_length_eq_zero hBs0
      subst hBsNil
      buf_branch
      · buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [strcspnLen_nil_left]
      · rename_i hF; simp at hF
    · have hBsPos : 0 < bs.length := Nat.pos_of_ne_zero hBs0
      buf_branch
      · rename_i hT
        have hEq0 : bs.length = 0 := ofNat64_eq_of_lt hlenS (by omega) (by simpa using hT)
        exact absurd hEq0 hBs0
      · buf_enter
        buf_pure
        by_cases hRej0 : rej.length = 0
        · have hRejNil : rej = [] := List.eq_nil_of_length_eq_zero hRej0
          subst hRejNil
          buf_branch
          · buf_enter; buf_pure
            refine ⟨⟨[], ?_⟩, rfl⟩
            simp [strcspnLen_nil_right]
          · rename_i hF; simp at hF
        · have hRejPos : 0 < rej.length := Nat.pos_of_ne_zero hRej0
          buf_branch
          · rename_i hT
            have hEq0 : rej.length = 0 := ofNat64_eq_of_lt hlenR (by omega) (by simpa using hT)
            exact absurd hEq0 hRej0
          · buf_enter
            buf_pure
            have hNegNeg : 0#64 - (0#64 - BitVec.ofNat 64 rej.length) =
                BitVec.ofNat 64 rej.length := by bv_omega
            rw [hNegNeg]
            exact hOuter hRejPos bs.length 0 (by omega) hBsPos (fun _ hk => by omega)
  -- Loop 2 (block 3): `strlen` of `rej`.
  have hLoopR :
      ∀ (remR idxR : Nat),
        idxR + remR = rej.length →
        BufReaches pfn symAddr ab 0#64 Stop 3
          [.int .w64 sPtr, .int .w64 rPtr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (0#64 - BitVec.ofNat 64 bs.length),
           .int .w64 (1#64 - BitVec.ofNat 64 idxR), .int .w64 (rPtr + BitVec.ofNat 64 idxR)]
          [] m := by
    intro remR
    induction remR with
    | zero =>
      intro idxR hsum
      have hEq : idxR = rej.length := by omega
      subst hEq
      buf_enter
      buf_pure 2
      buf_load cellR
      · exact hGetR
      · have h := hReadR rej.length (by simp)
        rw [List.getElem_append_right (Nat.le_refl _)] at h
        simpa using h
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · have hSub : 1#64 - BitVec.ofNat 64 rej.length - 1#64 = 0#64 - BitVec.ofNat 64 rej.length := by
          bv_omega
        rw [hSub]
        exact hAfterLens
    | succ remR' ihR =>
      intro idxR hsum
      have hltR : idxR < rej.length := by omega
      have hnz : rej[idxR]'hltR ≠ 0#8 := fun h => hnnR (h ▸ List.getElem_mem hltR)
      buf_enter
      buf_pure 2
      buf_load cellR
      · exact hGetR
      · have h := hReadR idxR (by simp; omega)
        rw [List.getElem_append_left hltR] at h
        exact h
      buf_pure
      buf_branch
      · rw [one_sub_ofNat64_sub_one, ptr_add_ofNat64_add_one]
        exact ihR (idxR + 1) (by omega)
      · rename_i hF
        have h32 : (rej[idxR]'hltR).zeroExtend 32 = 0#32 := by
          simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] using hF
        exact absurd ((zext32_eq_iff _ 0#8).mp h32) hnz
  -- Loop 1 (block 1): `strlen` of `bs`.
  have hLoopS :
      ∀ (remS idxS : Nat),
        idxS + remS = bs.length →
        BufReaches pfn symAddr ab 0#64 Stop 1
          [.int .w64 sPtr, .int .w64 rPtr,
           .int .w64 (sPtr + BitVec.ofNat 64 idxS), .int .w64 (1#64 - BitVec.ofNat 64 idxS)]
          [] m := by
    intro remS
    induction remS with
    | zero =>
      intro idxS hsum
      have hEq : idxS = bs.length := by omega
      subst hEq
      buf_enter
      buf_pure 2
      buf_load cellS
      · exact hGetS
      · have h := hReadS bs.length (by simp)
        rw [List.getElem_append_right (Nat.le_refl _)] at h
        simpa using h
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · buf_enter
        buf_pure
        have hSub : 1#64 - BitVec.ofNat 64 bs.length - 1#64 = 0#64 - BitVec.ofNat 64 bs.length := by
          bv_omega
        have hNeg : 0#64 - (0#64 - BitVec.ofNat 64 bs.length) =
            BitVec.ofNat 64 bs.length := by bv_omega
        rw [hSub, hNeg]
        simpa [BitVec.add_zero] using hLoopR rej.length 0 (by omega)
    | succ remS' ihS =>
      intro idxS hsum
      have hltS : idxS < bs.length := by omega
      have hnz : bs[idxS]'hltS ≠ 0#8 := fun h => hnnS (h ▸ List.getElem_mem hltS)
      buf_enter
      buf_pure 2
      buf_load cellS
      · exact hGetS
      · have h := hReadS idxS (by simp; omega)
        rw [List.getElem_append_left hltS] at h
        exact h
      buf_pure
      buf_branch
      · rw [one_sub_ofNat64_sub_one, ptr_add_ofNat64_add_one]
        exact ihS (idxS + 1) (by omega)
      · rename_i hF
        have h32 : (bs[idxS]'hltS).zeroExtend 32 = 0#32 := by
          simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] using hF
        exact absurd ((zext32_eq_iff _ 0#8).mp h32) hnz
  -- Entry block 0.
  buf_enter
  buf_pure
  simpa [BitVec.add_zero] using hLoopS bs.length 0 (by omega)

/-! ## 3. Exported Placement-Generic Transport Theorems -/

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcspn` over padded NUL-terminated buffers. -/
theorem strcspn_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (bs tS rej tR : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcspnPaddedSpec sPtr rPtr dqS dqR bs tS rej tR) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcspn_ccTable
  have hLower := strcspn_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let bufS := bs ++ 0#8 :: tS
  let bufR := rej ++ 0#8 :: tR
  let mem : SepProp := ptsTo sPtr dqS bufS ∗ ptsTo rPtr dqR bufR
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sPtr ∧ x1 = rPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ rej ∧
          sPtr.toNat + bufS.length ≤ 2 ^ 64 ∧ rPtr.toNat + bufR.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (strcspnLen bs rej)⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnnS, hnnR, hbS, hbR⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init sPtr dqS bufS, .init rPtr dqR bufR]
    have hlenS : bs.length < 2 ^ 64 := by simp [bufS] at hbS; omega
    have hlenR : rej.length < 2 ^ 64 := by simp [bufR] at hbR; omega
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 (strcspnLen bs rej))])
      (strcspn_bufReaches envCtx.symAddr ab sPtr rPtr bs rej m 0 1 _ _ rfl rfl
        hnnS hnnR hlenS hlenR
        (bufCell_read_padded_w8 (Nat.le_trans (Nat.le_add_left _ _) hbS))
        (bufCell_read_padded_w8 (Nat.le_trans (Nat.le_add_left _ _) hbR)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil, mem]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil, mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strcspn` (padded) over `strcspnAtomOf id`. -/
theorem strcspn_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs tS rej tR : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcspnAtomOf id) pl) (strcspnPaddedSpec sPtr rPtr dqS dqR bs tS rej tR) :=
  strcspn_padded_codeAtom_ok onExit (strcspnAtomOf id) pl sPtr rPtr dqS dqR bs tS rej tR
    (matches_strcspnAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcspn` (padded) over any matching `CodeAtom`. -/
theorem strcspn_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs tS rej tR : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx
      (strcspnPaddedSpec sPtr rPtr dqS dqR bs tS rej tR) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcspn_padded_codeAtom_ok onExit atom pl sPtr rPtr dqS dqR bs tS rej tR hMatch)

/-- Symbol-address ProofLib V5 proof for `strcspn` (padded) over `strcspnAtomOf id`. -/
theorem strcspn_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcspnAtomOf id) pl)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs tS rej tR : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx
      (strcspnPaddedSpec sPtr rPtr dqS dqR bs tS rej tR) :=
  strcspn_padded_codeAtom_sym_ok hsym hcode sPtr rPtr dqS dqR bs tS rej tR
    (matches_strcspnAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcspn` over exact NUL-terminated C strings. -/
theorem strcspn_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac)
    (bs rej : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcspnSpec sPtr rPtr dqS dqR bs rej) :=
  strcspn_padded_codeAtom_ok onExit atom pl sPtr rPtr dqS dqR bs [] rej [] hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strcspn` over `strcspnAtomOf id`. -/
theorem strcspn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs rej : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcspnAtomOf id) pl) (strcspnSpec sPtr rPtr dqS dqR bs rej) :=
  strcspn_codeAtom_ok onExit (strcspnAtomOf id) pl sPtr rPtr dqS dqR bs rej
    (matches_strcspnAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcspn` over any matching `CodeAtom`. -/
theorem strcspn_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs rej : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx (strcspnSpec sPtr rPtr dqS dqR bs rej) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcspn_codeAtom_ok onExit atom pl sPtr rPtr dqS dqR bs rej hMatch)

/-- Symbol-address ProofLib V5 proof for `strcspn` over `strcspnAtomOf id`. -/
theorem strcspn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcspnAtomOf id) pl)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (bs rej : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx (strcspnSpec sPtr rPtr dqS dqR bs rej) :=
  strcspn_codeAtom_sym_ok hsym hcode sPtr rPtr dqS dqR bs rej (matches_strcspnAtomOf id)

/-- Same-buffer ProofLib V5 proof for `strcspn` over any matching `CodeAtom`
    (handles arbitrary overlap on a single `ptsTo base dq buf` without fraction splitting). -/
theorem strcspn_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offR : Nat) (bs rej : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcspnSameBufSpec base dq buf offS offR bs rej) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcspn_ccTable
  have hLower := strcspn_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let sPtr := base + BitVec.ofNat 64 offS
  let rPtr := base + BitVec.ofNat 64 offR
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sPtr ∧ x1 = rPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ rej ∧
          offS + bs.length + 1 ≤ buf.length ∧ offR + rej.length + 1 ≤ buf.length ∧
          buf.extract offS (offS + bs.length + 1) = bs ++ [0#8] ∧
          buf.extract offR (offR + rej.length + 1) = rej ++ [0#8] ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (strcspnLen bs rej)⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hnnS, hnnR, hlenS, hlenR, hextS, hextR, hbBuf⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 (strcspnLen bs rej))])
      (strcspn_bufReaches envCtx.symAddr ab sPtr rPtr bs rej m 0 0 _ _ rfl rfl
        hnnS hnnR (by omega) (by omega)
        (bufCell_read_extract_w8 (by omega) hlenS hextS)
        (bufCell_read_extract_w8 (by omega) hlenR hextR))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for same-buffer `strcspn` over `strcspnAtomOf id`. -/
theorem strcspn_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offR : Nat) (bs rej : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcspnAtomOf id) pl) (strcspnSameBufSpec base dq buf offS offR bs rej) :=
  strcspn_same_buf_codeAtom_ok onExit (strcspnAtomOf id) pl base dq buf offS offR bs rej
    (matches_strcspnAtomOf id)

/-- Symbol-address ProofLib V5 proof for same-buffer `strcspn` over any matching `CodeAtom`. -/
theorem strcspn_same_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offR : Nat) (bs rej : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx
      (strcspnSameBufSpec base dq buf offS offR bs rej) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcspn_same_buf_codeAtom_ok onExit atom pl base dq buf offS offR bs rej hMatch)

/-- Symbol-address ProofLib V5 proof for same-buffer `strcspn` over `strcspnAtomOf id`. -/
theorem strcspn_same_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcspn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcspnAtomOf id) pl)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offR : Nat) (bs rej : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx
      (strcspnSameBufSpec base dq buf offS offR bs rej) :=
  strcspn_same_buf_codeAtom_sym_ok hsym hcode base dq buf offS offR bs rej
    (matches_strcspnAtomOf id)

end

end VerifiedLibraries.Musl
