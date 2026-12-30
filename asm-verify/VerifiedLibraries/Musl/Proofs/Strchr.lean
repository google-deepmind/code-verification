/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Strchr
public import VerifiedLibraries.Musl.Proofs.StrchrAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrchrV4
import VerifiedLibraries.Musl.Generated.StrchrnulV4

/-!
# ProofLib V5 `strchr` & `__strchrnul` Proofs (`VerifiedLibraries.Musl.Proofs.Strchr`)

Layout-generic, arbitrary-`CodeAtom` ProofLib V5 proofs for stock musl 1.2.5:
1. `__strchrnul` (`strchrnulCanonAtom`, 42 insns, 1 reloc `CALL26 strlen`):
   - Non-zero path (`ch ≠ 0#8`, `stackNeed := 32`, dead `strlen` veneer stripped — zero `strlen`
     or veneer hypotheses needed): Tier 1 `BufReaches` + `Mem2RegPlan.empty` over unaligned
     prologue → 8-byte SWAR loop → byte tail loop.
   - General path (all `ch : BitVec 8`, `stackNeed := 32 + strlenStack`): Tier 0 `MidProg`
     (`abiCallOk_of_midFn_ext` + `prog_ext_call!`) composing any `strlen` contract on `ch = 0#8`.
2. `strchr` (`strchrCanonAtom`, 11 insns, 1 reloc `CALL26 __strchrnul`):
   - Compositional Tier 0 `MidProg` proof (`stackNeed := 32 + calleeStack`) from any `__strchrnul`
     contract, plus end-to-end non-zero (`stackNeed := 64`) and general (`stackNeed := 64 + strlenStack`)
     proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrchrV4
open VerifiedLibraries.Musl.Generated.StrchrnulV4

/-! ## 1. Shared Bitvector, Buffer & Dead-Veneer Helpers -/

private theorem bv64_add_ofNat_add (base : BitVec 64) (idx k : Nat) :
    base + BitVec.ofNat 64 idx + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (idx + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem trunc32_and_255_eq (x1 : BitVec 64) :
    (x1.truncate 32 &&& 0xff#32) = (x1.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hff : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := by decide
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hff,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem trunc32_and_255_zext64 (x1 : BitVec 64) :
    (x1.truncate 32 &&& 0xff#32).zeroExtend 64 = (x1.truncate 8).zeroExtend 64 := by
  rw [trunc32_and_255_eq]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem zext64_byte_trunc32 (c : BitVec 8) :
    (c.zeroExtend 64).truncate 32 = c.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem trunc8_zext64_trunc32 (x1 : BitVec 64) :
    ((x1.truncate 32).zeroExtend 64).truncate 8 = x1.truncate 8 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem sxtw_zext64_byte (c : BitVec 8) :
    (c.zeroExtend 64 <<< 32).sshiftRight 32 = c.zeroExtend 64 :=
  (by decide : ∀ x : BitVec 8, (x.zeroExtend 64 <<< 32).sshiftRight 32 = x.zeroExtend 64) c

private theorem sub_zext32_eq_zero_iff (b c : BitVec 8) :
    ((b.zeroExtend 32 - c.zeroExtend 32) == 0#32) = (b == c) := by
  by_cases h : b = c
  · subst h; simp
  · have hne : b.zeroExtend 32 - c.zeroExtend 32 ≠ 0#32 := fun heq => by
      have hadd := congrArg (· + c.zeroExtend 32) heq
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd
      exact h ((zext32_eq_iff b c).mp hadd)
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem aligned_mod8_iff (base : BitVec 64) {idx : Nat}
    (hbnd : base.toNat + idx < 2 ^ 64) :
    (((base + BitVec.ofNat 64 idx) &&& 7#64) == 0#64) = true ↔ (base.toNat + idx) % 8 = 0 := by
  rw [beq_iff_eq]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := by decide
  have hAnd : ((base + BitVec.ofNat 64 idx) &&& 7#64).toNat = (base.toNat + idx) % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt hbnd, h7,
      Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨fun h => by rw [← hAnd, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [hAnd, h]; rfl)⟩

private theorem swar_mask_eq (w k : BitVec 64) :
    ((((w + muslNegOnes64) &&& ~~~w) ||| (((w ^^^ k) + muslNegOnes64) &&& ~~~(w ^^^ k))) &&&
      muslHighs64) = muslHasZero64 w ||| muslHasZero64 (w ^^^ k) := by
  unfold muslHasZero64; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]; exact Bool.and_or_distrib_right _ _ _

private theorem buf_get_nul (bs pad : List (BitVec 8)) (h : bs.length < (bs ++ [0#8] ++ pad).length) :
    (bs ++ [0#8] ++ pad)[bs.length]'h = 0#8 := by
  simp only [List.append_assoc]; rw [List.getElem_append_right (Nat.le_refl _)]; simp

private theorem buf_get_lt {bs pad : List (BitVec 8)} {idx : Nat} (hlt : idx < bs.length)
    (h : idx < (bs ++ [0#8] ++ pad).length) :
    (bs ++ [0#8] ++ pad)[idx]'h = bs[idx]'hlt := by
  simp only [List.append_assoc]; exact List.getElem_append_left hlt

private theorem miss_step {bs : List (BitVec 8)} {ch : BitVec 8} {idx : Nat} (hlt : idx < bs.length)
    (hmiss : ∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) (hne : bs[idx]'hlt ≠ ch) :
    ∀ j (hj : j < bs.length), j < idx + 1 → bs[j]'hj ≠ ch := fun j hj hlt' => by
  by_cases hji : j < idx
  · exact hmiss j hj hji
  · exact (show j = idx by omega) ▸ hne

private theorem matches_strchrAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) strchrCanonAtom (strchrAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, strchrCanonAtom, strchrAtomOf, remapReloc, remapTargetRef,
    remapRelocTargetsInjective]

private theorem matches_strchrnulAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) strchrnulCanonAtom (strchrnulAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, strchrnulCanonAtom, strchrnulAtomOf, remapReloc, remapTargetRef,
    remapRelocTargetsInjective]

/-- Auxiliary placement folding any veneer at dead offset `0x18` (`bl strlen`, unreachable when
    `ch ≠ 0#8`) into `symAddr "strlen"`, discharging `AtomVeneersLoaded` from `emp`. -/
private def stripStrchrnulVeneer (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun _ _ => none
    symAddr := fun name =>
      if name == "strlen" then (pl.veneerAt strchrnulCanonAtom.id 24).getD (pl.symAddr name)
      else pl.symAddr name }

private theorem relocSiteAt_strchrnulCanon (off : Nat) (r : RelocSite)
    (h : relocSiteAt strchrnulCanonAtom.relocs off = some r) :
    off = 24 ∧ r = { offset := 24, kind := .call26, target := .sym "strlen" false, addend := 0 } := by
  unfold relocSiteAt at h; dsimp only [strchrnulCanonAtom, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hEq; exact ⟨(by simpa using hEq : (24 : Nat) = off).symm, (Option.some.inj h).symm⟩
  · cases h

private theorem singleRelocRealizesWord_stripStrchrnulVeneer
    (pl : LinkPlacement) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite)
    (h : relocSiteAt strchrnulCanonAtom.relocs off = some r) :
    singleRelocRealizesWord strchrnulCanonAtom.id (stripStrchrnulVeneer pl) pc off w0 wElf r =
    singleRelocRealizesWord strchrnulCanonAtom.id pl pc off w0 wElf r := by
  obtain ⟨rfl, rfl⟩ := relocSiteAt_strchrnulCanon off r h
  simp [singleRelocRealizesWord, stripStrchrnulVeneer, LinkPlacement.isUndefWeakTarget,
    LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem codeAtomRealizesWords_stripStrchrnulVeneer (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords strchrnulCanonAtom (stripStrchrnulVeneer pl) base n off atomRest sliceRest =
      codeAtomRealizesWords strchrnulCanonAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, _, _ => by
    unfold codeAtomRealizesWords
    cases h : relocSiteAt strchrnulCanonAtom.relocs off with
    | none => rfl | some r => exact singleRelocRealizesWord_stripStrchrnulVeneer pl _ off _ _ r h
  | k + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    have hNone : relaxableAdrpAddAt strchrnulCanonAtom off = none ∧
        relaxableGotPairAt strchrnulCanonAtom off = none ∧
        relaxableTlsIePairAt strchrnulCanonAtom off = none := by
      unfold relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
      cases h : relocSiteAt strchrnulCanonAtom.relocs off with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some r => obtain ⟨_, rfl⟩ := relocSiteAt_strchrnulCanon off r h; exact ⟨rfl, rfl, rfl⟩
    rw [hNone.1, hNone.2.1, hNone.2.2]; dsimp only []
    have hRec := codeAtomRealizesWords_stripStrchrnulVeneer pl base (k + 1) (off + 4)
      (atomRest.drop 4) (sliceRest.drop 4)
    cases h : relocSiteAt strchrnulCanonAtom.relocs off with
    | none => dsimp only []; rw [hRec]
    | some r => dsimp only []; rw [singleRelocRealizesWord_stripStrchrnulVeneer pl _ off _ _ r h, hRec]

private theorem codeAtomLoaded_stripStrchrnulVeneer (pl : LinkPlacement) :
    CodeAtomLoaded strchrnulCanonAtom pl ⊢
      CodeAtomLoaded strchrnulCanonAtom (stripStrchrnulVeneer pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => Entails.trans ?_ (sepExists_intro _ slice)
  have hReal : codeAtomRealizesSlice strchrnulCanonAtom (stripStrchrnulVeneer pl) slice =
      codeAtomRealizesSlice strchrnulCanonAtom pl slice := by
    unfold codeAtomRealizesSlice
    change (_ && codeAtomRealizesWords strchrnulCanonAtom (stripStrchrnulVeneer pl)
      (pl.atomAddr strchrnulCanonAtom.id) (strchrnulCanonAtom.bytes.length / 4) 0
      strchrnulCanonAtom.bytes slice) = _
    rw [codeAtomRealizesWords_stripStrchrnulVeneer]; rfl
  rw [hReal]; exact Entails.refl _

/-! ## 2. Public `AbiSpec` Contracts -/

public section

/-- Parametric padded `strlen(ptr)` contract accepted by `__strchrnul` / `strchr` on `ch = 0#8`
    (definitionally equal to `strlenPaddedSpec` when `stackNeed := 16`). -/
@[expose] def strchrStrlenSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrStrlenSpec

/-- Padded `__strchrnul(ptr, ch)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`.
    `alignedTailOk ptr (bs.length + 1) pad.length` holds whenever `7 ≤ pad.length` or when the
    buffer ends on an 8-byte boundary (e.g. `pad = []` at an 8-byte aligned end). -/
@[expose] def strchrnulPaddedSpec (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
      ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
      alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = strchrnulPtr ptr ch bs⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrnulPaddedSpec

/-- Padded `strchr(ptr, ch)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`. -/
@[expose] def strchrPaddedSpec (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
      ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
      alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = strchrPtr ptr ch bs⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrPaddedSpec

end

/-! ## 3. `__strchrnul` Proofs (Non-Zero Tier 1 `BufReaches` & Zero Tier 0 `MidProg`) -/

private theorem strchrnul_nonzero_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (ptr x1 : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8))
    (hx1 : x1.truncate 8 = ch) (hch : ch ≠ 0#8) (hnn : 0#8 ∉ bs)
    (hbnd : ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64)
    (hTail : alignedTailOk ptr (bs.length + 1) pad.length) :
    let buf := bs ++ [0#8] ++ pad
    BufReaches (promoteFn strchrnul_l1 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (strchrnulPtr ptr ch bs)] nrs) ∧
        m' = [.init ptr dq buf])
      0 [.int .w64 ptr, .int .w64 x1] (initRegs Mem2RegPlan.empty) [.init ptr dq buf] := by
  intro buf
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
  have hbndBuf : buf.length ≤ 2 ^ 64 := by omega
  let pfn := promoteFn strchrnul_l1 Mem2RegPlan.empty
  let m : BufMem := [.init ptr dq buf]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (strchrnulPtr ptr ch bs)] nrs) ∧ m' = m
  -- Tail byte loop (block 11): `idx + rem = bs.length + 1`
  have hTailLoop : ∀ (rem idx : Nat), idx + rem = bs.length + 1 → 0 < rem →
      (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) →
      BufReaches pfn symAddr ab 0#64 Stop 11
        [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx)] [] m := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos _; omega
    | succ rem' ih =>
      intro idx hsum _ hmiss
      have hltBuf : idx < buf.length := by omega
      buf_enter
      buf_load 0
      · exact BufCell.read_init_w8 ptr dq buf idx hbndBuf hltBuf
      buf_pure
      rw [zext64_byte_trunc32, zext64_byte_trunc32, sub_zext32_eq_zero_iff]
      buf_branch
      · -- `buf[idx] = 0#8` → block 6, return `ptr + bs.length`
        rename_i hEq0
        have hbz : buf[idx]'hltBuf = 0#8 := (zext32_eq_iff _ 0#8).mp (by simpa using hEq0)
        have hIdxEq : idx = bs.length := Classical.byContradiction fun hne => by
          have hlt : idx < bs.length := by omega
          rw [buf_get_lt hlt hltBuf] at hbz
          exact hnn (hbz ▸ List.getElem_mem hlt)
        subst hIdxEq
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        congr 3
        unfold strchrnulPtr
        rw [strchrnulIdx_of_miss (fun j hj => hmiss j hj hj)]
      · -- `buf[idx] ≠ 0#8` → block 12: check `buf[idx] = ch`
        rename_i hNe0
        have hlt : idx < bs.length := Classical.byContradiction fun hge => by
          have hIdxEq : idx = bs.length := by omega
          subst hIdxEq
          rw [buf_get_nul bs pad hltBuf] at hNe0
          exact hNe0 rfl
        rw [buf_get_lt hlt hltBuf]
        buf_enter; buf_pure; buf_branch
        · -- `bs[idx] ≠ ch` → block 13 → loop at `idx + 1`
          rename_i hNeCh
          have hhitNe : bs[idx]'hlt ≠ ch := fun h => by simp [h] at hNeCh
          buf_enter; buf_pure
          rw [bv64_add_ofNat_add ptr idx 1]
          exact ih (idx + 1) (by omega) (by omega) (miss_step hlt hmiss hhitNe)
        · -- `bs[idx] = ch` → block 10 → block 6, return `ptr + idx`
          rename_i hHitCh
          have hhit : bs[idx]'hlt = ch := by
            have : (bs[idx]'hlt == ch) = true := Classical.byContradiction fun h => by
              have hf : (bs[idx]'hlt == ch) = false := Bool.eq_false_iff.mpr h
              simp [hf] at hHitCh
            exact beq_iff_eq.mp this
          buf_enter; buf_pure
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          congr 3
          unfold strchrnulPtr
          rw [strchrnulIdx_of_hit hlt (fun j hj => hmiss j (Nat.lt_trans hj hlt) hj) hhit]
  -- SWAR 8-byte word loop (block 8): `bs.length - idx ≤ fuel`
  have hSwarLoop : ∀ (fuel idx : Nat), idx ≤ bs.length → bs.length - idx ≤ fuel →
      (ptr.toNat + idx) % 8 = 0 →
      (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) →
      BufReaches pfn symAddr ab 0#64 Stop 8
        [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx),
         .int .w64 muslNegOnes64, .int .w64 (ch.zeroExtend 64 * muslOnes64)] [] m := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx hle hfuel hAlign hmiss
      have hIdxEq : idx = bs.length := by omega
      subst hIdxEq
      have hWordLe : bs.length + 8 ≤ buf.length := by
        rw [hlenBuf]; exact alignedTailOk_word_le hTail (by omega) hAlign
      let w64 := Arm64.word64OfBytesLE buf bs.length
      let k64 := ch.zeroExtend 64 * muslOnes64
      buf_enter
      buf_load 0
      · exact BufCell.read_init_w64 ptr dq buf bs.length hbndBuf hWordLe
      buf_pure 15
      buf_branch
      · -- SWAR mask nonzero → jump to tail loop (block 11)
        exact hTailLoop 1 bs.length (by omega) (by omega) hmiss
      · -- SWAR mask zero (impossible since byte 0 of `w64` is `0#8`)
        rename_i hMaskZ
        rw [show (9259542123273814144#64 : BitVec 64) = muslHighs64 from rfl,
            swar_mask_eq w64 k64] at hMaskZ
        have hZero : muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) = 0#64 := by
          have : (muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) == 0#64) = true :=
            Classical.byContradiction fun h => by
              have hf : (muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) == 0#64) = false :=
                Bool.eq_false_iff.mpr h
              simp [hf] at hMaskZ
          exact beq_iff_eq.mp this
        have hne0 := ((muslStrchrnulMask_eq_zero_iff w64 ch).mp hZero 0 (by omega)).1
        rw [wordByte_word64OfBytesLE hWordLe (by omega)] at hne0
        have hNul : buf[bs.length + 0]'(by simp [buf]) = 0#8 := buf_get_nul bs pad (by simp)
        exact False.elim (hne0 hNul)
    | succ fuel' ih =>
      intro idx hle hfuel hAlign hmiss
      have hWordLe : idx + 8 ≤ buf.length := by
        rw [hlenBuf]; exact alignedTailOk_word_le hTail (by omega : idx < bs.length + 1) hAlign
      let w64 := Arm64.word64OfBytesLE buf idx
      let k64 := ch.zeroExtend 64 * muslOnes64
      buf_enter
      buf_load 0
      · exact BufCell.read_init_w64 ptr dq buf idx hbndBuf hWordLe
      buf_pure 15
      buf_branch
      · -- SWAR mask nonzero → jump to tail loop (block 11)
        exact hTailLoop (bs.length + 1 - idx) idx (by omega) (by omega) hmiss
      · -- SWAR mask zero → block 9 → advance by 8
        rename_i hMaskZ
        rw [show (9259542123273814144#64 : BitVec 64) = muslHighs64 from rfl,
            swar_mask_eq w64 k64] at hMaskZ
        have hZero : muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) = 0#64 := by
          have : (muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) == 0#64) = true :=
            Classical.byContradiction fun h => by
              have hf : (muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) == 0#64) = false :=
                Bool.eq_false_iff.mpr h
              simp [hf] at hMaskZ
          exact beq_iff_eq.mp this
        have hBytes : ∀ i < 8, wordByte w64 i ≠ 0#8 ∧ wordByte w64 i ≠ ch :=
          (muslStrchrnulMask_eq_zero_iff w64 ch).mp hZero
        have hNextLe : idx + 8 ≤ bs.length := by
          by_cases hle8 : idx + 8 ≤ bs.length
          · exact hle8
          · exfalso
            have hi : bs.length - idx < 8 := by omega
            have hne0 := (hBytes (bs.length - idx) hi).1
            rw [wordByte_word64OfBytesLE hWordLe hi] at hne0
            have hEqIdx : idx + (bs.length - idx) = bs.length := by omega
            have hBufNul : buf[idx + (bs.length - idx)]'(by omega) = 0#8 := by
              simp only [hEqIdx]; exact buf_get_nul bs pad (by simp)
            exact hne0 hBufNul
        buf_enter; buf_pure
        rw [bv64_add_ofNat_add ptr idx 8]
        refine ih (idx + 8) hNextLe (by omega) (by omega) fun j hj hjlt => ?_
        by_cases hji : j < idx
        · exact hmiss j hj hji
        · have hi : j - idx < 8 := by omega
          have hnec := (hBytes (j - idx) hi).2
          rw [wordByte_word64OfBytesLE hWordLe hi] at hnec
          have hEqJ : idx + (j - idx) = j := by omega
          have hBufJ : buf[idx + (j - idx)]'(by omega) = bs[j]'hj := by
            simp only [hEqJ]; exact buf_get_lt hj (by simp; omega)
          rw [hBufJ] at hnec; exact hnec
  -- Prologue loop (block 3): scan byte-by-byte until 8-byte aligned
  have hPrologue : ∀ (rem idx : Nat), idx + rem = bs.length + 1 → 0 < rem →
      (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) →
      BufReaches pfn symAddr ab 0#64 Stop 3
        [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx)] [] m := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos _; omega
    | succ rem' ih =>
      intro idx hsum _ hmiss
      have hSumLt : ptr.toNat + idx < 2 ^ 64 := by omega
      buf_enter; buf_pure; buf_branch
      · -- Aligned → block 7 → SWAR loop (block 8)
        rename_i hAlBv
        have hAlign : (ptr.toNat + idx) % 8 = 0 := (aligned_mod8_iff ptr hSumLt).mp hAlBv
        buf_enter; buf_pure
        rw [sxtw_zext64_byte]
        exact hSwarLoop (bs.length - idx) idx (by omega) (Nat.le_refl _) hAlign hmiss
      · -- Unaligned → block 4: load byte
        have hltBuf : idx < buf.length := by omega
        buf_enter
        buf_load 0
        · exact BufCell.read_init_w8 ptr dq buf idx hbndBuf hltBuf
        buf_pure
        rw [zext64_byte_trunc32, zext64_byte_trunc32, sub_zext32_eq_zero_iff]
        buf_branch
        · -- `buf[idx] = 0#8` → block 6, return `ptr + bs.length`
          rename_i hEq0
          have hbz : buf[idx]'hltBuf = 0#8 := (zext32_eq_iff _ 0#8).mp (by simpa using hEq0)
          have hIdxEq : idx = bs.length := Classical.byContradiction fun hne => by
            have hlt : idx < bs.length := by omega
            rw [buf_get_lt hlt hltBuf] at hbz
            exact hnn (hbz ▸ List.getElem_mem hlt)
          subst hIdxEq
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          congr 3
          unfold strchrnulPtr
          rw [strchrnulIdx_of_miss (fun j hj => hmiss j hj hj)]
        · -- `buf[idx] ≠ 0#8` → block 5: check `buf[idx] = ch`
          rename_i hNe0
          have hlt : idx < bs.length := Classical.byContradiction fun hge => by
            have hIdxEq : idx = bs.length := by omega
            subst hIdxEq
            rw [buf_get_nul bs pad hltBuf] at hNe0
            exact hNe0 rfl
          rw [buf_get_lt hlt hltBuf]
          buf_enter; buf_pure; buf_branch
          · -- `bs[idx] ≠ ch` → increment `idx`, loop at block 3
            rename_i hNeCh
            have hhitNe : bs[idx]'hlt ≠ ch := fun h => by simp [h] at hNeCh
            buf_enter; buf_pure
            rw [bv64_add_ofNat_add ptr idx 1]
            exact ih (idx + 1) (by omega) (by omega) (miss_step hlt hmiss hhitNe)
          · -- `bs[idx] = ch` → block 2 → block 6, return `ptr + idx`
            rename_i hHitCh
            have hhit : bs[idx]'hlt = ch := by
              have : (bs[idx]'hlt == ch) = true := Classical.byContradiction fun h => by
                have hf : (bs[idx]'hlt == ch) = false := Bool.eq_false_iff.mpr h
                simp [hf] at hHitCh
              exact beq_iff_eq.mp this
            buf_enter; buf_pure
            refine ⟨⟨[], ?_⟩, rfl⟩
            congr 3
            unfold strchrnulPtr
            rw [strchrnulIdx_of_hit hlt (fun j hj => hmiss j (Nat.lt_trans hj hlt) hj) hhit]
  -- Entry block 0: check `(x1.truncate 32 &&& 0xff#32) ≠ 0#32`
  buf_enter; buf_pure
  have hch32 : (ch.zeroExtend 32 == 0#32) = false :=
    beq_eq_false_iff_ne.mpr (fun h => hch ((zext32_eq_iff ch 0#8).mp h))
  buf_branch
  · rw [trunc32_and_255_zext64, hx1]
    simpa [BitVec.add_zero] using hPrologue (bs.length + 1) 0 (by omega) (by omega) (fun _ _ h => nomatch h)
  · rename_i hF
    rw [trunc32_and_255_eq, hx1, hch32] at hF
    exact False.elim (hF rfl)

private theorem strchrnul_cc_eq : strchrnul_cc = aapcs64CallConv 2 1 0 0 false := by decide
private theorem strchr_cc_eq : strchr_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem strchrnul_zero_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrnulPaddedSpec ptr 0#8 dq bs pad (32 + strlenStack)) := by
  let buf := bs ++ [0#8] ++ pad
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded strchrnulCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strchrnulCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [strchrnulCanonAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hven)
  let preStrlen : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0] =>
        ⌜x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  let postStrlen : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] => ⌜r0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = 0#8 ∧ 0#8 ∉ bs ∧
          ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
          alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] => ⌜r0 = strchrnulPtr ptr 0#8 bs⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := strchrnul_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout strchrnul_hints.frameSize strchrnul_hints.chunks)
    1 0 2 1 strchrnul_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "strlen") preStrlen postStrlen
        (fun rb => by simp [preStrlen, aapcs64GprVals, strchrStrlenSpec, buf]; exact Entails.refl _)
        (fun rb rb' => by simp [postStrlen, aapcs64GprVals, strchrStrlenSpec, buf]; exact Entails.refl _)
        hstrlen ]
    (32 + strlenStack) preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals, strchrnulPaddedSpec, buf]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals, strchrnulPaddedSpec, buf]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLower := strchrnul_lowerSoundWith onExit pl' ctx envCtx strlenStack
        (fun d => Arm64ExtCallee.stackOf 1 (32 + strlenStack) _ d.sym) hCode' hVen'
        (fun d hd => by
          dsimp only [strchrnul_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge (pl := pl') (calleesDesc := strchrnul_hints.callees)
          hEnvCalls fun d hd => by
          dsimp only [strchrnul_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk])
      have hEntry : pl'.atomAddr strchrnulCanonAtom.id = pl.atomAddr atom.id := by
        simp [pl', remapAtomPlacement]
      have hFrame : strchrnul_hints.frameSize + strlenStack = 32 + strlenStack := rfl
      rw [hEntry, strchrnul_cc_eq, hFrame] at hLower
      exact hLower)
    (fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, _⟩ => ?_
      subst x0
      prog_inline
      intro ab _
      prog_steps_block
      rw [trunc32_and_255_eq, hx1]
      simp only [show ((0#8 : BitVec 8).zeroExtend 32 != 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      prog_ext_call! => r0
      dsimp only [postStrlen]
      rw [sepConj_emp]
      refine pure_sepConj_elim_left fun hr0 => ?_
      subst hr0
      prog_steps
      dsimp only [matchGprList]
      rw [← strchrnulPtr_zero_of_no_nul ptr hnn]
      exact pure_sepConj_intro_left rfl (Entails.refl _))

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8`
    (`stackNeed := 32`; dead `strlen` veneer stripped, zero `strlen` hypothesis needed). -/
theorem strchrnul_nonzero_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strchrnulPaddedSpec ptr ch dq bs pad 32) := by
  let pl' := stripStrchrnulVeneer (remapAtomPlacement (fun _ => atom.id) pl)
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strchrnul_ccTable
  have hCode' : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strchrnulCanonAtom pl' :=
    Entails.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
      (codeAtomLoaded_stripStrchrnulVeneer _)
  have hVen' : CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded strchrnulCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun _ _ _ => rfl)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit strchrnulCanonAtom pl'
    (CodeAtomLoaded atom pl) strchrnul_ccTable strchrnul_cc strchrnul_hints strchrnul_l1 envCtx
    0 (fun _ => 0) rfl (fun _ h => h) hCode' hVen' Generated.StrchrnulV4.strchrnul_atom_ok
    strchrnul_no_tpidr (fun _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ hCall => False.elim hCall)).forget
  have hEntry : pl'.atomAddr strchrnulCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', stripStrchrnulVeneer, remapAtomPlacement]
  rw [hEntry] at hLower
  let buf := bs ++ [0#8] ++ pad
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
          ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
          alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗ ptsTo ptr dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = strchrnulPtr ptr ch bs⌝ ∗ ptsTo ptr dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, hTail⟩ => ?_
    subst x0
    let m : BufMem := [.init ptr dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 (strchrnulPtr ptr ch bs)])
      (strchrnul_nonzero_bufReaches envCtx.symAddr ab ptr x1 ch dq bs pad hx1 hch hnn hbnd hTail)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchrnul_nonzero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strchrnulAtomOf id) pl)
      (strchrnulPaddedSpec ptr ch dq bs pad 32) :=
  strchrnul_nonzero_codeAtom_ok onExit (strchrnulAtomOf id) pl ptr ch dq bs pad hch
    (matches_strchrnulAtomOf id)

/-- Symbol-address ProofLib V5 proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8` over any matching atom. -/
theorem strchrnul_nonzero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__strchrnul" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulPaddedSpec ptr ch dq bs pad 32) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strchrnul_nonzero_codeAtom_ok onExit atom pl ptr ch dq bs pad hch hMatch)

/-- General arbitrary-`CodeAtom` ProofLib V5 proof for `__strchrnul(ptr, ch)` for all `ch : BitVec 8`
    (`stackNeed := 32 + strlenStack`), composing `hstrlen` when `ch = 0#8`. -/
theorem strchrnul_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) := by
  by_cases hch : ch = 0#8
  · subst hch
    exact strchrnul_zero_codeAtom_ok atom hcode hven ptr dq bs pad strlenStack (hstrlen rfl) hMatch
  · exact AbiCallOk.conseq (spec := strchrnulPaddedSpec ptr ch dq bs pad 32)
      (Nat.le_add_right 32 strlenStack) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx hcode
        (strchrnul_nonzero_codeAtom_ok onExit atom pl ptr ch dq bs pad hch hMatch))

/-- General `AtomId`-parametric ProofLib V5 proof for `__strchrnul(ptr, ch)` over `strchrnulAtomOf id`. -/
theorem strchrnul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strchrnulAtomOf id) pl) (hven : pl.veneerAt id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) :=
  strchrnul_codeAtom_ok (strchrnulAtomOf id) hcode hven ptr ch dq bs pad strlenStack hstrlen
    (matches_strchrnulAtomOf id)

/-- General symbol-address ProofLib V5 proof for `__strchrnul(ptr, ch)` over any matching `CodeAtom`. -/
theorem strchrnul_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__strchrnul" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) := by
  rw [hsym]
  exact strchrnul_codeAtom_ok atom hcode hven ptr ch dq bs pad strlenStack hstrlen hMatch

end

/-! ## 4. `strchr` Proofs (Compositional Tier 0 `MidProg` & End-to-End) -/

public section

/-- Compositional arbitrary-`CodeAtom` ProofLib V5 proof for `strchr(ptr, ch)`
    (`stackNeed := 32 + calleeStack`) from any `__strchrnul` contract. -/
theorem strchr_of_strchrnul_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (calleeStack : Nat)
    (hstrchrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      (strchrnulPaddedSpec ptr ch dq bs pad calleeStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrPaddedSpec ptr ch dq bs pad (32 + calleeStack)) := by
  let buf := bs ++ [0#8] ++ pad
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  have hCode' : ctx ⊢ CodeAtomLoaded strchrCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strchrCanonAtom pl' :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [strchrCanonAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hven)
  let preCallee : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
          ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
          alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  let postCallee : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] => ⌜r0 = strchrnulPtr ptr ch bs⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] => ⌜r0 = strchrPtr ptr ch bs⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := strchr_ccTable) (flavor := .sysv)
    (abPred := FrameChunksAbLayout strchr_hints.frameSize strchr_hints.chunks)
    1 0 2 1 strchr_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "__strchrnul") preCallee postCallee
        (fun rb => by simp [preCallee, aapcs64GprVals, strchrnulPaddedSpec, buf]; exact Entails.refl _)
        (fun rb rb' => by simp [postCallee, aapcs64GprVals, strchrnulPaddedSpec, buf]; exact Entails.refl _)
        hstrchrnul ]
    (32 + calleeStack) preCallee postFn
    (fun rb => by simp [preCallee, aapcs64GprVals, strchrPaddedSpec, buf]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals, strchrPaddedSpec, buf]; exact Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLower := strchr_lowerSoundWith onExit pl' ctx envCtx calleeStack
        (fun d => Arm64ExtCallee.stackOf 1 (32 + calleeStack) _ d.sym) hCode' hVen'
        (fun d hd => by
          dsimp only [strchr_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge (pl := pl') (calleesDesc := strchr_hints.callees)
          hEnvCalls fun d hd => by
          dsimp only [strchr_hints] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk])
      have hEntry : pl'.atomAddr strchrCanonAtom.id = pl.atomAddr atom.id := by
        simp [pl', remapAtomPlacement]
      have hFrame : strchr_hints.frameSize + calleeStack = 32 + calleeStack := rfl
      rw [hEntry, strchr_cc_eq, hFrame] at hLower
      exact hLower)
    (fun xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preCallee, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, hTail⟩ => ?_
      subst x0
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => r0
      dsimp only [postCallee]
      rw [sepConj_emp]
      refine pure_sepConj_elim_left fun hr0 => ?_
      subst hr0
      have hIdxLe : strchrnulIdx ch bs ≤ bs.length := strchrnulIdx_le ch bs
      have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
      have hIdxLtBuf : strchrnulIdx ch bs < buf.length := by omega
      have hIdxLtFull : strchrnulIdx ch bs < (bs ++ [0#8]).length := by simp; omega
      refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased _ _ _ _)
        (base := ptr) (dq := dq) (bs := buf) (off := strchrnulIdx ch bs) (F := emp)
        (sepConj_emp _).symm ?_ hIdxLtBuf ?_
      · simp [envGet, Val.as64, strchrnulPtr]
      · prog_steps
        dsimp only [matchGprList]
        rw [trunc8_zext64_trunc32, hx1]
        rw [show buf[strchrnulIdx ch bs]'hIdxLtBuf = (bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull from
          List.getElem_append_left hIdxLtFull]
        have hSpec := strchrPtr_of_strchrnul (ptr := ptr) (c := ch) hnn hIdxLtFull
        have hRes : (if ((bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull).zeroExtend 32 == ch.zeroExtend 32 then
            strchrnulPtr ptr ch bs else 0#64) = strchrPtr ptr ch bs := by
          by_cases hEq : (bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull = ch
          · simpa [hEq] using hSpec
          · have hNe32 : ((bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull).zeroExtend 32 ≠ ch.zeroExtend 32 :=
              fun h => hEq ((zext32_eq_iff _ _).mp h)
            simpa [hEq, beq_eq_false_iff_ne.mpr hNe32] using hSpec
        rw [hRes]
        exact pure_sepConj_intro_left rfl (Entails.refl _))

/-- End-to-end arbitrary-`CodeAtom` ProofLib V5 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`
    (`stackNeed := 64`, zero `strlen` hypothesis needed). -/
theorem strchr_nonzero_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (strchrAtom strchrnulAtom : CodeAtom) (pl : LinkPlacement)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr strchrAtom.id)
      (CodeAtomLoaded strchrAtom pl ∗ CodeAtomLoaded strchrnulAtom pl)
      (strchrPaddedSpec ptr ch dq bs pad 64) :=
  strchr_of_strchrnul_codeAtom_ok strchrAtom (sepConj_elim_left _ _) hven_strchr
    ptr ch dq bs pad 32
    (strchrnul_nonzero_codeAtom_sym_ok hsym_strchrnul (sepConj_elim_right _ _)
      ptr ch dq bs pad hch hMatchStrchrnul)
    hMatchStrchr

/-- End-to-end `AtomId`-parametric ProofLib V5 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchr_nonzero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (strchrId strchrnulId : AtomId)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulId)
    (hven_strchr : pl.veneerAt strchrId 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8) :
    AbiCallOk onExit (pl.atomAddr strchrId)
      (CodeAtomLoaded (strchrAtomOf strchrId) pl ∗ CodeAtomLoaded (strchrnulAtomOf strchrnulId) pl)
      (strchrPaddedSpec ptr ch dq bs pad 64) :=
  strchr_nonzero_codeAtom_ok onExit (strchrAtomOf strchrId) (strchrnulAtomOf strchrnulId) pl
    hsym_strchrnul hven_strchr ptr ch dq bs pad hch
    (matches_strchrAtomOf strchrId) (matches_strchrnulAtomOf strchrnulId)

/-- End-to-end symbol-address ProofLib V5 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchr_nonzero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {strchrAtom strchrnulAtom : CodeAtom}
    (hsym_strchr : pl.symAddr "strchr" = pl.atomAddr strchrAtom.id)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrPaddedSpec ptr ch dq bs pad 64) := by
  rw [hsym_strchr]
  exact strchr_of_strchrnul_codeAtom_ok strchrAtom hcode_strchr hven_strchr ptr ch dq bs pad 32
    (strchrnul_nonzero_codeAtom_sym_ok hsym_strchrnul hcode_strchrnul ptr ch dq bs pad hch
      hMatchStrchrnul)
    hMatchStrchr

/-- End-to-end arbitrary-`CodeAtom` ProofLib V5 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`
    (`stackNeed := 64 + strlenStack`). -/
theorem strchr_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (strchrAtom strchrnulAtom : CodeAtom)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulAtom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr strchrAtom.id) ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) :=
  AbiCallOk.conseq (spec := strchrPaddedSpec ptr ch dq bs pad (32 + (32 + strlenStack)))
    (by omega : 32 + (32 + strlenStack) ≤ 64 + strlenStack)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (strchr_of_strchrnul_codeAtom_ok strchrAtom hcode_strchr hven_strchr ptr ch dq bs pad
      (32 + strlenStack)
      (strchrnul_codeAtom_sym_ok hsym_strchrnul hcode_strchrnul hven_strchrnul ptr ch dq bs pad
        strlenStack hstrlen hMatchStrchrnul)
      hMatchStrchr)

/-- End-to-end `AtomId`-parametric ProofLib V5 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`. -/
theorem strchr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (strchrId strchrnulId : AtomId)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulId)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded (strchrAtomOf strchrId) pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded (strchrnulAtomOf strchrnulId) pl)
    (hven_strchr : pl.veneerAt strchrId 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulId 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack)) :
    AbiCallOk onExit (pl.atomAddr strchrId) ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) :=
  strchr_codeAtom_ok (strchrAtomOf strchrId) (strchrnulAtomOf strchrnulId)
    hsym_strchrnul hcode_strchr hcode_strchrnul hven_strchr hven_strchrnul
    ptr ch dq bs pad strlenStack hstrlen
    (matches_strchrAtomOf strchrId) (matches_strchrnulAtomOf strchrnulId)

/-- End-to-end symbol-address ProofLib V5 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`. -/
theorem strchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {strchrAtom strchrnulAtom : CodeAtom}
    (hsym_strchr : pl.symAddr "strchr" = pl.atomAddr strchrAtom.id)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulAtom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strchr") ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) := by
  rw [hsym_strchr]
  exact strchr_codeAtom_ok strchrAtom strchrnulAtom hsym_strchrnul hcode_strchr hcode_strchrnul
    hven_strchr hven_strchrnul ptr ch dq bs pad strlenStack hstrlen hMatchStrchr hMatchStrchrnul

end

end VerifiedLibraries.Musl
