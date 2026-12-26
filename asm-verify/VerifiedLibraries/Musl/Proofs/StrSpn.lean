/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.StrSpn
public import VerifiedLibraries.Musl.Proofs.StrSpnAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Pure.MemScan
import VerifiedLibraries.Musl.Generated.StrspnV4

/-!
# ProofLib V5 `strspn` Proofs (`VerifiedLibraries.Musl.Proofs.StrSpn`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `strspn` (`34` insns, `stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4/V5 certificate (`Generated/StrspnV4`):
- `strspnPaddedSpec`, `strspnSpec`, `strspnSameBufSpec`
- `strspn_padded_{codeAtom,atom,codeAtom_sym,sym}_ok`
- `strspn_{codeAtom,atom,codeAtom_sym,sym}_ok`
- `strspn_same_buf_{codeAtom,atom}_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrspnV4

/-! ## 1. Specifications -/

public section

/-- Disjoint/possibly-aliased `strspn(s, accept)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `tS`, `tA` (`stackNeed := 16`, arbitrary fractions `dqS`, `dqA`). -/
@[expose] def strspnPaddedSpec (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac)
    (bs tS acc tA : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = aPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ acc ∧
      sPtr.toNat + (bs ++ 0#8 :: tS).length ≤ 2 ^ 64 ∧
      aPtr.toNat + (acc ++ 0#8 :: tA).length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dqS (bs ++ 0#8 :: tS) ∗ ptsTo aPtr dqA (acc ++ 0#8 :: tA)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strspnLen bs acc)⌝ ∗
    ptsTo sPtr dqS (bs ++ 0#8 :: tS) ∗ ptsTo aPtr dqA (acc ++ 0#8 :: tA)

#derive_abi_frames strspnPaddedSpec

/-- Disjoint/possibly-aliased `strspn(s, accept)` contract over exact NUL-terminated C strings. -/
@[expose] def strspnSpec (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac)
    (bs acc : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = aPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ acc ∧
      sPtr.toNat + (bs ++ [0#8]).length ≤ 2 ^ 64 ∧
      aPtr.toNat + (acc ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dqS (bs ++ [0#8]) ∗ ptsTo aPtr dqA (acc ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strspnLen bs acc)⌝ ∗
    ptsTo sPtr dqS (bs ++ [0#8]) ∗ ptsTo aPtr dqA (acc ++ [0#8])

#derive_abi_frames strspnSpec

/-- Same-buffer `strspn(base + offS, base + offA)` over a single `ptsTo base dq buf`
    (permits overlapping or identical substrings for any `dq : Dfrac`, including `.full`). -/
@[expose] def strspnSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offA : Nat) (bs acc : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 offS ∧ rb.x1 = base + BitVec.ofNat 64 offA ∧
      0#8 ∉ bs ∧ 0#8 ∉ acc ∧
      offS + bs.length + 1 ≤ buf.length ∧ offA + acc.length + 1 ≤ buf.length ∧
      buf.extract offS (offS + bs.length + 1) = bs ++ [0#8] ∧
      buf.extract offA (offA + acc.length + 1) = acc ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (strspnLen bs acc)⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strspnSameBufSpec

end

/-! ## 2. Pure `BufReaches` Machine Proof (Parameterized Over Two Readable Cells) -/

private theorem matches_strspnAtomOf (id : AtomId) :
    matchesNoRelocAtom strspnCanonAtom (strspnAtomOf id) = true := by
  simp [matchesNoRelocAtom, strspnAtomOf, strspnCanonAtom]

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

private theorem ofNat64_eq_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using ht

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

private theorem strspn_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (sPtr aPtr : BitVec 64) (bs acc : List (BitVec 8))
    (m : BufMem) (cellS cellA : Nat) (cS cA : BufCell)
    (hGetS : m[cellS]? = some cS) (hGetA : m[cellA]? = some cA)
    (hnnS : 0#8 ∉ bs) (hnnA : 0#8 ∉ acc)
    (hlenS : bs.length < 2 ^ 64) (hlenA : acc.length < 2 ^ 64)
    (hReadS : ∀ i (hi : i < (bs ++ [0#8]).length),
      cS.read (sPtr + BitVec.ofNat 64 i) .w8 = some (.int .w8 ((bs ++ [0#8])[i]'hi)))
    (hReadA : ∀ j (hj : j < (acc ++ [0#8]).length),
      cA.read (aPtr + BitVec.ofNat 64 j) .w8 = some (.int .w8 ((acc ++ [0#8])[j]'hj))) :
    BufReaches (promoteFn strspn_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (strspnLen bs acc))] nrs) ∧ m' = m)
      0 [.int .w64 sPtr, .int .w64 aPtr] (initRegs Mem2RegPlan.empty) m := by
  let pfn := promoteFn strspn_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop :=
    fun out m' => (∃ nrs, out = .ret [.int .w64 (BitVec.ofNat 64 (strspnLen bs acc))] nrs) ∧ m' = m
  -- Inner loop (block 8): scan `acc[idxA .. acc.length - 1]` for `bs[idxS]`.
  have hInner :
      ∀ (idxS : Nat) (hIdxS : idxS < bs.length)
        (hHitS : ∀ k (_ : k < idxS), bs[k]'(by omega) ∈ acc)
        (hNextOuter :
          ∀ (remS' : Nat),
            (idxS + 1) + remS' = bs.length → 0 < remS' →
            (∀ k (_ : k < idxS + 1), bs[k]'(Nat.lt_of_lt_of_le ‹_› hIdxS) ∈ acc) →
            BufReaches pfn symAddr ab 0#64 Stop 7
              [.int .w64 sPtr, .int .w64 aPtr, .int .w64 (BitVec.ofNat 64 (idxS + 1)),
               .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 acc.length)]
              [] m)
        (remA idxA : Nat) (hsum : idxA + remA = acc.length) (_hpos : 0 < remA),
        (∀ j (_ : j < idxA), acc[j]'(by omega) ≠ bs[idxS]'hIdxS) →
        BufReaches pfn symAddr ab 0#64 Stop 8
          [.int .w64 sPtr, .int .w64 aPtr, .int .w64 (BitVec.ofNat 64 idxS),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 acc.length),
           .int .w64 ((bs[idxS]'hIdxS).zeroExtend 64), .int .w64 (BitVec.ofNat 64 idxA)]
          [] m := by
    intro idxS hIdxS hHitS hNextOuter remA
    induction remA with
    | zero => intro _ _ hpos; omega
    | succ remA' ihA =>
      intro idxA hsum _ hmissA
      have hltA : idxA < acc.length := by omega
      buf_enter
      buf_pure 1
      buf_load cellA
      · exact hGetA
      · have h := hReadA idxA (by simp; omega)
        rw [List.getElem_append_left hltA] at h
        exact h
      buf_pure
      buf_branch
      · -- Matched `bs[idxS] = acc[idxA]` → block 11
        rename_i hEq
        have hbEq : bs[idxS]'hIdxS = acc[idxA]'hltA := by
          rw [trunc32_zext64_bv8, beq_iff_eq] at hEq
          exact (zext32_eq_iff _ _).mp hEq
        have hHitS' : ∀ k (_ : k < idxS + 1), bs[k]'(by omega) ∈ acc := by
          intro k hk
          by_cases hlt : k < idxS
          · exact hHitS k hlt
          · have hkEq : k = idxS := by omega
            subst hkEq
            rw [hbEq]
            exact List.getElem_mem hltA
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
          exact hNextOuter (bs.length - (idxS + 1)) (by omega) (by omega) hHitS'
        · -- `idxS + 1 = bs.length` → block 12 → block 13, return `bs.length`
          rename_i hAtEnd
          rw [ofNat64_add idxS 1] at hAtEnd
          have hEqBV : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (idxS + 1) := by
            simpa using hAtEnd
          have hEqEnd : bs.length = idxS + 1 := ofNat64_eq_of_lt hlenS (by omega) hEqBV
          have hAll : strspnLen bs acc = bs.length :=
            strspnLen_of_all fun k hk => hHitS' k (by omega)
          buf_enter; buf_pure
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          simp [hAll]
      · -- Mismatched `bs[idxS] ≠ acc[idxA]` → block 9
        rename_i hNe
        have hbNe : acc[idxA]'hltA ≠ bs[idxS]'hIdxS := fun heq => by
          rw [trunc32_zext64_bv8, heq] at hNe
          simp at hNe
        have hmissA' : ∀ j (_ : j < idxA + 1), acc[j]'(by omega) ≠ bs[idxS]'hIdxS := by
          intro j hj
          by_cases hlt : j < idxA
          · exact hmissA j hlt
          · have hjEq : j = idxA := by omega
            subst hjEq; exact hbNe
        buf_enter
        buf_pure
        buf_branch
        · -- `idxA + 1 ≠ acc.length` → continue inner loop
          rename_i hNeA
          have hRemPos : 0 < remA' := Classical.byContradiction fun h0 => by
            have hEqA : idxA + 1 = acc.length := by omega
            rw [ofNat64_add idxA 1, hEqA] at hNeA
            simp at hNeA
          rw [ofNat64_add idxA 1]
          exact ihA (idxA + 1) (by omega) hRemPos hmissA'
        · -- `idxA + 1 = acc.length` → miss! block 10 → block 13, return `idxS`
          rename_i hAtA
          rw [ofNat64_add idxA 1] at hAtA
          have hEqBV : BitVec.ofNat 64 acc.length = BitVec.ofNat 64 (idxA + 1) := by
            simpa using hAtA
          have hEqA : acc.length = idxA + 1 := ofNat64_eq_of_lt hlenA (by omega) hEqBV
          have hNotMem : bs[idxS]'hIdxS ∉ acc := by
            intro hm
            rcases List.getElem_of_mem hm with ⟨j, hj, hEq⟩
            exact hmissA' j (by omega) hEq
          have hSpan : strspnLen bs acc = idxS :=
            strspnLen_of_prefix_miss hIdxS hHitS hNotMem
          buf_enter; buf_br
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          simp [hSpan]
  -- Outer loop (block 7): requires `0 < acc.length`.
  have hOuter :
      0 < acc.length →
      ∀ (remS idxS : Nat) (hsum : idxS + remS = bs.length) (_hpos : 0 < remS),
        (∀ k (_ : k < idxS), bs[k]'(by omega) ∈ acc) →
        BufReaches pfn symAddr ab 0#64 Stop 7
          [.int .w64 sPtr, .int .w64 aPtr, .int .w64 (BitVec.ofNat 64 idxS),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 acc.length)]
          [] m := by
    intro hAccPos remS
    induction remS with
    | zero => intro _ _ hpos; omega
    | succ remS' ihS =>
      intro idxS hsum _ hHitS
      have hIdxS : idxS < bs.length := by omega
      buf_enter
      buf_pure 1
      buf_load cellS
      · exact hGetS
      · have h := hReadS idxS (by simp; omega)
        rw [List.getElem_append_left hIdxS] at h
        exact h
      buf_pure
      exact hInner idxS hIdxS hHitS
        (fun remS'' hsum'' hpos'' hHitS'' =>
          ihS (idxS + 1) (by omega) (by omega) hHitS'')
        acc.length 0 (by omega) hAccPos (fun _ hj => by omega)
  -- Block 4 (check `bs.length == 0`, then `acc.length == 0`, then enter outer loop).
  have hAfterLens :
      BufReaches pfn symAddr ab 0#64 Stop 4
        [.int .w64 sPtr, .int .w64 aPtr, .int .w64 (0#64 - BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (0#64 - BitVec.ofNat 64 acc.length)]
        [] m := by
    buf_enter
    buf_pure
    by_cases hBs0 : bs.length = 0
    · have hBsNil : bs = [] := List.eq_nil_of_length_eq_zero hBs0
      subst hBsNil
      buf_branch
      · buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [strspnLen_nil_left]
      · rename_i hF; simp at hF
    · have hBsPos : 0 < bs.length := Nat.pos_of_ne_zero hBs0
      buf_branch
      · rename_i hT
        have hEq0 : bs.length = 0 := ofNat64_eq_of_lt hlenS (by omega) (by simpa using hT)
        exact absurd hEq0 hBs0
      · buf_enter
        buf_pure
        by_cases hAcc0 : acc.length = 0
        · have hAccNil : acc = [] := List.eq_nil_of_length_eq_zero hAcc0
          subst hAccNil
          buf_branch
          · buf_enter; buf_pure
            refine ⟨⟨[], ?_⟩, rfl⟩
            simp [strspnLen_nil_right]
          · rename_i hF; simp at hF
        · have hAccPos : 0 < acc.length := Nat.pos_of_ne_zero hAcc0
          buf_branch
          · rename_i hT
            have hEq0 : acc.length = 0 := ofNat64_eq_of_lt hlenA (by omega) (by simpa using hT)
            exact absurd hEq0 hAcc0
          · buf_enter
            buf_pure
            have hNegNeg : 0#64 - (0#64 - BitVec.ofNat 64 acc.length) =
                BitVec.ofNat 64 acc.length := by bv_omega
            rw [hNegNeg]
            exact hOuter hAccPos bs.length 0 (by omega) hBsPos (fun _ hk => by omega)
  -- Loop 2 (block 3): `strlen` of `acc`.
  have hLoopA :
      ∀ (remA idxA : Nat),
        idxA + remA = acc.length →
        BufReaches pfn symAddr ab 0#64 Stop 3
          [.int .w64 sPtr, .int .w64 aPtr, .int .w64 (0#64 - BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (1#64 - BitVec.ofNat 64 idxA), .int .w64 (aPtr + BitVec.ofNat 64 idxA)]
          [] m := by
    intro remA
    induction remA with
    | zero =>
      intro idxA hsum
      have hEq : idxA = acc.length := by omega
      subst hEq
      buf_enter
      buf_pure 2
      buf_load cellA
      · exact hGetA
      · have h := hReadA acc.length (by simp)
        rw [List.getElem_append_right (Nat.le_refl _)] at h
        simpa using h
      buf_pure
      buf_branch
      · rename_i hT; simp at hT
      · have hSub : 1#64 - BitVec.ofNat 64 acc.length - 1#64 = 0#64 - BitVec.ofNat 64 acc.length := by
          bv_omega
        rw [hSub]
        exact hAfterLens
    | succ remA' ihA =>
      intro idxA hsum
      have hltA : idxA < acc.length := by omega
      have hnz : acc[idxA]'hltA ≠ 0#8 := fun h => hnnA (h ▸ List.getElem_mem hltA)
      buf_enter
      buf_pure 2
      buf_load cellA
      · exact hGetA
      · have h := hReadA idxA (by simp; omega)
        rw [List.getElem_append_left hltA] at h
        exact h
      buf_pure
      buf_branch
      · have hSub : 1#64 - BitVec.ofNat 64 idxA - 1#64 = 1#64 - BitVec.ofNat 64 (idxA + 1) := by
          rw [show BitVec.ofNat 64 (idxA + 1) = BitVec.ofNat 64 idxA + 1#64 from (ofNat64_add idxA 1).symm]
          bv_omega
        have hAdd : aPtr + BitVec.ofNat 64 idxA + 1#64 = aPtr + BitVec.ofNat 64 (idxA + 1) := by
          rw [BitVec.add_assoc, ofNat64_add]
        rw [hSub, hAdd]
        exact ihA (idxA + 1) (by omega)
      · rename_i hF
        have h32 : (acc[idxA]'hltA).zeroExtend 32 = 0#32 := by
          simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] using hF
        exact absurd ((zext32_eq_iff _ 0#8).mp h32) hnz
  -- Loop 1 (block 1): `strlen` of `bs`.
  have hLoopS :
      ∀ (remS idxS : Nat),
        idxS + remS = bs.length →
        BufReaches pfn symAddr ab 0#64 Stop 1
          [.int .w64 sPtr, .int .w64 aPtr,
           .int .w64 (1#64 - BitVec.ofNat 64 idxS), .int .w64 (sPtr + BitVec.ofNat 64 idxS)]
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
        simpa [BitVec.add_zero] using hLoopA acc.length 0 (by omega)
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
      · have hSub : 1#64 - BitVec.ofNat 64 idxS - 1#64 = 1#64 - BitVec.ofNat 64 (idxS + 1) := by
          rw [show BitVec.ofNat 64 (idxS + 1) = BitVec.ofNat 64 idxS + 1#64 from (ofNat64_add idxS 1).symm]
          bv_omega
        have hAdd : sPtr + BitVec.ofNat 64 idxS + 1#64 = sPtr + BitVec.ofNat 64 (idxS + 1) := by
          rw [BitVec.add_assoc, ofNat64_add]
        rw [hSub, hAdd]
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

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strspn` over padded NUL-terminated buffers. -/
theorem strspn_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac)
    (bs tS acc tA : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strspnPaddedSpec sPtr aPtr dqS dqA bs tS acc tA) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strspn_ccTable
  have hLower := strspn_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let bufS := bs ++ 0#8 :: tS
  let bufA := acc ++ 0#8 :: tA
  let mem : SepProp := ptsTo sPtr dqS bufS ∗ ptsTo aPtr dqA bufA
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sPtr ∧ x1 = aPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ acc ∧
          sPtr.toNat + bufS.length ≤ 2 ^ 64 ∧ aPtr.toNat + bufA.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (strspnLen bs acc)⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnnS, hnnA, hbS, hbA⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init sPtr dqS bufS, .init aPtr dqA bufA]
    have hlenS : bs.length < 2 ^ 64 := by simp [bufS] at hbS; omega
    have hlenA : acc.length < 2 ^ 64 := by simp [bufA] at hbA; omega
    have hReadS : ∀ i (hi : i < (bs ++ [0#8]).length),
        (BufCell.init sPtr dqS bufS).read (sPtr + BitVec.ofNat 64 i) .w8 =
          some (.int .w8 ((bs ++ [0#8])[i]'hi)) := by
      intro i hi
      have hi' : i < bufS.length := by simp [bufS] at *; omega
      rw [BufCell.read_init_w8 sPtr dqS bufS i (by omega) hi']
      congr 2
      by_cases hlt : i < bs.length
      · simp [bufS, List.getElem_append_left hlt]
      · have hEq : i = bs.length := by simp at hi; omega
        subst hEq; simp [bufS]
    have hReadA : ∀ j (hj : j < (acc ++ [0#8]).length),
        (BufCell.init aPtr dqA bufA).read (aPtr + BitVec.ofNat 64 j) .w8 =
          some (.int .w8 ((acc ++ [0#8])[j]'hj)) := by
      intro j hj
      have hj' : j < bufA.length := by simp [bufA] at *; omega
      rw [BufCell.read_init_w8 aPtr dqA bufA j (by omega) hj']
      congr 2
      by_cases hlt : j < acc.length
      · simp [bufA, List.getElem_append_left hlt]
      · have hEq : j = acc.length := by simp at hj; omega
        subst hEq; simp [bufA]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 (strspnLen bs acc))])
      (strspn_bufReaches envCtx.symAddr ab sPtr aPtr bs acc m 0 1 _ _ rfl rfl
        hnnS hnnA hlenS hlenA hReadS hReadA)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil, mem]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil, mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strspn` (padded) over `strspnAtomOf id`. -/
theorem strspn_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs tS acc tA : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strspnAtomOf id) pl) (strspnPaddedSpec sPtr aPtr dqS dqA bs tS acc tA) :=
  strspn_padded_codeAtom_ok onExit (strspnAtomOf id) pl sPtr aPtr dqS dqA bs tS acc tA
    (matches_strspnAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strspn` (padded) over any matching `CodeAtom`. -/
theorem strspn_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strspn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs tS acc tA : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strspn") ctx (strspnPaddedSpec sPtr aPtr dqS dqA bs tS acc tA) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strspn_padded_codeAtom_ok onExit atom pl sPtr aPtr dqS dqA bs tS acc tA hMatch)

/-- Symbol-address ProofLib V5 proof for `strspn` (padded) over `strspnAtomOf id`. -/
theorem strspn_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strspn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strspnAtomOf id) pl)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs tS acc tA : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strspn") ctx (strspnPaddedSpec sPtr aPtr dqS dqA bs tS acc tA) :=
  strspn_padded_codeAtom_sym_ok hsym hcode sPtr aPtr dqS dqA bs tS acc tA (matches_strspnAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strspn` over exact NUL-terminated C strings. -/
theorem strspn_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac)
    (bs acc : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strspnSpec sPtr aPtr dqS dqA bs acc) :=
  strspn_padded_codeAtom_ok onExit atom pl sPtr aPtr dqS dqA bs [] acc [] hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strspn` over `strspnAtomOf id`. -/
theorem strspn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strspnAtomOf id) pl) (strspnSpec sPtr aPtr dqS dqA bs acc) :=
  strspn_codeAtom_ok onExit (strspnAtomOf id) pl sPtr aPtr dqS dqA bs acc (matches_strspnAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strspn` over any matching `CodeAtom`. -/
theorem strspn_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strspn" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs acc : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strspn") ctx (strspnSpec sPtr aPtr dqS dqA bs acc) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strspn_codeAtom_ok onExit atom pl sPtr aPtr dqS dqA bs acc hMatch)

/-- Symbol-address ProofLib V5 proof for `strspn` over `strspnAtomOf id`. -/
theorem strspn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strspn" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strspnAtomOf id) pl)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (bs acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strspn") ctx (strspnSpec sPtr aPtr dqS dqA bs acc) :=
  strspn_codeAtom_sym_ok hsym hcode sPtr aPtr dqS dqA bs acc (matches_strspnAtomOf id)

/-- Same-buffer ProofLib V5 proof for `strspn` over any matching `CodeAtom`
    (handles arbitrary overlap on a single `ptsTo base dq buf` without fraction splitting). -/
theorem strspn_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offA : Nat) (bs acc : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strspnCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strspnSameBufSpec base dq buf offS offA bs acc) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strspn_ccTable
  have hLower := strspn_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let sPtr := base + BitVec.ofNat 64 offS
  let aPtr := base + BitVec.ofNat 64 offA
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = sPtr ∧ x1 = aPtr ∧ 0#8 ∉ bs ∧ 0#8 ∉ acc ∧
          offS + bs.length + 1 ≤ buf.length ∧ offA + acc.length + 1 ≤ buf.length ∧
          buf.extract offS (offS + bs.length + 1) = bs ++ [0#8] ∧
          buf.extract offA (offA + acc.length + 1) = acc ++ [0#8] ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 (strspnLen bs acc)⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hnnS, hnnA, hlenS, hlenA, hextS, hextA, hbBuf⟩ => ?_
    subst x0; subst x1
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (BitVec.ofNat 64 (strspnLen bs acc))])
      (strspn_bufReaches envCtx.symAddr ab sPtr aPtr bs acc m 0 0 _ _ rfl rfl
        hnnS hnnA (by omega) (by omega)
        (bufCell_read_extract_w8 (by omega) hlenS hextS)
        (bufCell_read_extract_w8 (by omega) hlenA hextA))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for same-buffer `strspn` over `strspnAtomOf id`. -/
theorem strspn_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (offS offA : Nat) (bs acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strspnAtomOf id) pl) (strspnSameBufSpec base dq buf offS offA bs acc) :=
  strspn_same_buf_codeAtom_ok onExit (strspnAtomOf id) pl base dq buf offS offA bs acc
    (matches_strspnAtomOf id)

end

end VerifiedLibraries.Musl
