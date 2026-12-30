/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrExtraAtoms
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrExtra
public import VerifiedLibraries.MuslRust.Proofs.Pure.StrExtra

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft
import VerifiedLibraries.MuslRust.Generated.ExtraStpcpyDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraStpncpyDecomp

/-!
# Verified `__stpcpy`, `__stpncpy`, & Combined `strcpy`/`strncpy` (`VerifiedLibraries.MuslRust.Proofs.Extra.StrCopy`)

ProofLib V5 (`MidProg`) machine-code proofs for stock Rust 1.98.1 `self-contained/libc.a`
`__stpcpy` (Mycroft SWAR word-aligned copy, 0 relocs) and `__stpncpy` (Mycroft SWAR + `memset`
zero-fill, 1 reloc), together with closed `strcpy_with_stpcpy_*` and `strncpy_with_stpncpy_*`
theorems combining `StrExtra` with `__stpcpy`/`__stpncpy`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.ExtraStpcpyDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraStpncpyDecomp

private theorem extraStpcpy_frameSize_eq : extraStpcpy_hints.frameSize = 0 := by decide
private theorem extraStpcpy_cc0 :
    extraStpcpy_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem extraStpcpy_cc_eq : extraStpcpy_cc = aapcs64CallConv 2 1 0 0 false := by decide

private theorem extraStpncpy_frameSize_eq : extraStpncpy_hints.frameSize = 32 := by decide
private theorem extraStpncpy_cc0 :
    extraStpncpy_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStpncpy_cc1 :
    extraStpncpy_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem extraStpncpy_cc_eq : extraStpncpy_cc = aapcs64CallConv 3 1 0 0 false := by decide

private theorem bv64_and7_eq_zero_iff (x : BitVec 64) :
    x &&& 7#64 = 0#64 ↔ x.toNat % 8 = 0 := by
  have hMod : (x &&& 7#64).toNat = x.toNat % 8 := by
    rw [BitVec.toNat_and]
    simpa [show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl] using
      Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  constructor
  · intro h; rw [← hMod, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hMod, h]; rfl

private theorem bv64_xor_and7_symm (a b : BitVec 64) :
    (a ^^^ b) &&& 7#64 = (b ^^^ a) &&& 7#64 := by
  rw [BitVec.xor_comm]

private theorem mycroft_add_eq (w : BitVec 64) :
    ((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64 = mycroftZeroMask w := by
  unfold mycroftZeroMask
  have h1 : w + 18374403900871474943#64 = w - 0x0101010101010101#64 := by bv_omega
  rw [h1]

private theorem bv8_zext32_ne_zero_iff (a : BitVec 8) :
    (a.zeroExtend 32 != 0#32) = true ↔ a ≠ 0#8 := by
  rw [bne_iff_ne]
  constructor
  · intro h ha; subst ha; exact h rfl
  · intro h ha; exact h (by bv_omega)

private theorem bv8_zext32_eq_zero_iff (a : BitVec 8) :
    (a.zeroExtend 32 == 0#32) = true ↔ a = 0#8 := by
  rw [beq_iff_eq]
  constructor
  · intro h; bv_omega
  · intro h; subst h; rfl

private theorem ptsTo_split_u64 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h8 : 8 ≤ bs.length) (hBound : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsToU64 addr dq (Arm64.word64OfBytesLE bs 0) ∗ ptsTo (addr + 8#64) dq (bs.drop 8)) := by
  have hTake : bs.take 8 ++ bs.drop 8 = bs := List.take_append_drop 8 bs
  have hLen8 : (bs.take 8).length = 8 := by simp [List.length_take]; omega
  have hLe : Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) = bs.take 8 := by
    simpa using (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega))
  have hApp := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp only [List.length_take, List.length_drop]; omega)
  rw [hTake, hLen8, ← hLe] at hApp
  exact hApp

/-- Canonical V5 proof for `stpcpyCanonAtom` into `ptsToUninit dst (s.length + 1)`. -/
public theorem stpcpy_uninit_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpcpyCanonAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr stpcpyCanonAtom.id) ctx (stpcpyUninitSpec dq s pad) := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr stpcpyCanonAtom.id
  let stackOf : SymId → Nat := fun _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr extraStpcpy_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr extraStpcpy_ccTable stackOf
  let mf : MidFn :=
    { fn := extraStpcpy_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStpcpy_hints.frameSize extraStpcpy_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hVen : ctx ⊢ AtomVeneersLoaded stpcpyCanonAtom pl :=
    Entails.trans (Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx) (sepConj_elim_left _ _))
      atomVeneersLoaded_of_noRelocs
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStpcpy_cc0 ?_
    intro envCtx _ _ _ _
    have hLower := extraStpcpy_lowerSoundWith onExit pl ctx envCtx hCode hVen
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr stpcpyCanonAtom.id) ctx envCtx
      (aapcs64CallConv 2 1 0 0 false) 0 .sysv
      (FrameChunksAbLayout extraStpcpy_hints.frameSize extraStpcpy_hints.chunks) extraStpcpy_l2
    have hZ : extraStpcpy_hints.frameSize + extraStpcpy_hints.maxCalleeStack = 0 := by decide
    rw [← extraStpcpy_cc_eq, ← hZ]
    exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [dst, src] =>
        ⌜stpcpySrcOk dst src s pad ∧ dst.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst (s.length + 1) ∗ ptsTo src dq (s ++ [0#8] ++ pad)
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [dst, src], [r] =>
        ⌜r = dst + BitVec.ofNat 64 s.length⌝ ∗
        ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad)
    | _, _ => ⌜False⌝
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 2) (nRets := 1) hLinked extraStpcpy_cc0 (by simp [stackOf, stpcpyUninitSpec])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals, stpcpyUninitSpec]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals, stpcpyUninitSpec]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨dst, _ | ⟨src, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hSrc, hDstB⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      have hByteTail : ∀ (r : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp),
          0#8 ∉ r →
          q1.toNat + r.length + 1 ≤ 2 ^ 64 →
          q2.toNat + r.length + 1 + pad.length ≤ 2 ^ 64 →
          q1 + BitVec.ofNat 64 r.length = dst + BitVec.ofNat 64 s.length →
          ((F ∗ ptsTo q1 .full (r ++ [0#8]) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
            (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad))) →
          (F ∗ ptsToUninit q1 (r.length + 1) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } extraStpcpy_l2 ab
            (fun rets => matchGprList 1 rets (postFn [dst, src]))
            (fun rets => matchGprList 1 rets (postFn [dst, src]))
            (fun o _ => onExit o) 9 [.int .w64 q1, .int .w64 q2] := by
        intro r
        induction r with
        | nil =>
          intro q1 q2 F _ hQ1 hQ2 hRet hRecomb
          have hSplitS : ptsTo q2 dq ([] ++ [0#8] ++ pad) =
              (ptsTo q2 dq [0#8] ∗ ptsTo (q2 + 1#64) dq pad) := by
            simpa using (ptsTo_append (addr := q2) (dq := dq) (bs1 := [0#8]) (bs2 := pad)
              (by simp at hQ2 ⊢; omega))
          rw [hSplitS]
          prog_steps_block
          simp only [List.getElem_singleton, show ((0#8 : BitVec 8).zeroExtend 32 != 0#32) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          dsimp only [matchGprList, Val.encodeLE]
          refine pure_sepConj_intro_left (by simpa using hRet) ?_
          refine Entails.trans ?_ hRecomb
          rw [hSplitS]; dsimp only [List.nil_append]; sep_perm
        | cons a xs ih =>
          intro q1 q2 F hNr hQ1 hQ2 hRet hRecomb
          have ha : a ≠ 0#8 := fun h => hNr (by simp [h])
          have haNe : (a.zeroExtend 32 != 0#32) = true := by
            rw [bne_iff_ne]; intro h
            exact ha (by have := congrArg (BitVec.truncate 8) h; bv_omega)
          have hSplitD : ptsToUninit q1 ((a :: xs).length + 1) =
              (ptsToUninit q1 1 ∗ ptsToUninit (q1 + 1#64) (xs.length + 1)) := by
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
              (ptsToUninit_split q1 1 (xs.length + 1) (by simp at hQ1 ⊢; omega))
          have hSplitS : ptsTo q2 dq ((a :: xs) ++ [0#8] ++ pad) =
              (ptsTo q2 dq [a] ∗ ptsTo (q2 + 1#64) dq (xs ++ [0#8] ++ pad)) := by
            simpa [List.cons_append] using
              (ptsTo_append (addr := q2) (dq := dq) (bs1 := [a]) (bs2 := xs ++ [0#8] ++ pad)
                (by simp at hQ2 ⊢; omega))
          rw [hSplitD, hSplitS]
          prog_steps_block
          simp only [haNe, ↓reduceIte]
          prog_steps_block
          dsimp only [Val.encodeLE]
          have hQ1' : (q1 + 1#64).toNat + xs.length + 1 ≤ 2 ^ 64 := by
            simp only [List.length_cons] at hQ1
            rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          have hQ2' : (q2 + 1#64).toNat + xs.length + 1 + pad.length ≤ 2 ^ 64 := by
            simp only [List.length_cons] at hQ2
            rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          have hRet' : (q1 + 1#64) + BitVec.ofNat 64 xs.length = dst + BitVec.ofNat 64 s.length := by
            rw [← hRet]; simp only [List.length_cons]
            rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
          have hSplitD' : ptsTo q1 .full ((a :: xs) ++ [0#8]) =
              (ptsTo q1 .full [a] ∗ ptsTo (q1 + 1#64) .full (xs ++ [0#8])) := by
            simpa [List.cons_append] using
              (ptsTo_append (addr := q1) (dq := .full) (bs1 := [a]) (bs2 := xs ++ [0#8])
                (by simp at hQ1 ⊢; omega))
          have hRecomb' : ((F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a]) ∗
              ptsTo (q1 + 1#64) .full (xs ++ [0#8]) ∗ ptsTo (q2 + 1#64) dq (xs ++ [0#8] ++ pad)) ⊢
              (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad)) := by
            refine Entails.trans ?_ hRecomb
            rw [hSplitD', hSplitS]; sep_perm
          exact Entails.trans (by sep_perm)
            (ih (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a])
              (fun h => hNr (by simp [h])) hQ1' hQ2' hRet' hRecomb')
      by_cases hAlign : (src ^^^ dst) &&& 7#64 = 0#64
      · have hB : ((src ^^^ dst) &&& 7#64 != 0#64) = false := by simp [hAlign]
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
        have hPadAligned : (7 - (src.toNat + s.length) % 8) ≤ pad.length :=
          hSrc.2.2 (by rw [bv64_xor_and7_symm]; exact hAlign)
        have hWordLoop : ∀ (n8 : Nat) (r : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp),
            r.length ≤ n8 →
            q2 &&& 7#64 = 0#64 →
            0#8 ∉ r →
            (7 - (q2.toNat + r.length) % 8) ≤ pad.length →
            q1.toNat + r.length + 1 ≤ 2 ^ 64 →
            q2.toNat + r.length + 1 + pad.length ≤ 2 ^ 64 →
            q1 + BitVec.ofNat 64 r.length = dst + BitVec.ofNat 64 s.length →
            ((F ∗ ptsTo q1 .full (r ++ [0#8]) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
              (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad))) →
            (F ∗ ptsToUninit q1 (r.length + 1) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } extraStpcpy_l2 ab
              (fun rets => matchGprList 1 rets (postFn [dst, src]))
              (fun rets => matchGprList 1 rets (postFn [dst, src]))
              (fun o _ => onExit o) 6
              [.int .w64 q1, .int .w64 q2, .int .w64 18374403900871474943#64] := by
          intro n8
          induction n8 with
          | zero =>
            intro r q1 q2 F hLen0 hMod8 hNr hPad hQ1 hQ2 hRet hRecomb
            have hrNil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hrNil
            have hModNat : q2.toNat % 8 = 0 := (bv64_and7_eq_zero_iff q2).mp hMod8
            have hPad7 : 7 ≤ pad.length := by simp [hModNat] at hPad; omega
            have hBsLen : 8 ≤ ([] ++ [0#8] ++ pad).length := by simp; omega
            let bs := ([] ++ [0#8] ++ pad : List (BitVec 8))
            let w := Arm64.word64OfBytesLE bs 0
            have hSplitS : ptsTo q2 dq bs = (ptsToU64 q2 dq w ∗ ptsTo (q2 + 8#64) dq (bs.drop 8)) :=
              ptsTo_split_u64 hBsLen (by simp [bs]; omega)
            have hMaskNe : mycroftZeroMask w ≠ 0#64 := by
              intro hZ
              have hAll := (mycroftZeroMask_eq_zero_iff w).mp hZ 0 (by omega)
              have hB0 : w.extractLsb' (8 * 0) 8 = 0#8 := by
                have := word64OfBytesLE_extract_byte (bs := bs) (off := 0) (k := 0) (by omega) (by omega)
                simpa [w, bs] using this
              exact hAll hB0
            have hCondF : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) == 0#64) = false := by
              rw [mycroft_add_eq, beq_eq_false_iff_ne]; exact hMaskNe
            rw [hSplitS]
            prog_steps_block
            simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            refine Entails.trans ?_ (hByteTail [] q1 q2 F hNr hQ1 hQ2 hRet hRecomb)
            rw [hSplitS]; sep_perm
          | succ n8 ih =>
            intro r q1 q2 F hLenLe hMod8 hNr hPad hQ1 hQ2 hRet hRecomb
            have hModNat : q2.toNat % 8 = 0 := (bv64_and7_eq_zero_iff q2).mp hMod8
            let bs := r ++ [0#8] ++ pad
            have hBsLen : 8 ≤ bs.length := by
              simp only [bs, List.length_append, List.length_singleton]
              by_cases h8 : 8 ≤ r.length
              · omega
              · have : (q2.toNat + r.length) % 8 = r.length := by omega
                omega
            let w := Arm64.word64OfBytesLE bs 0
            have hSplitS : ptsTo q2 dq bs = (ptsToU64 q2 dq w ∗ ptsTo (q2 + 8#64) dq (bs.drop 8)) :=
              ptsTo_split_u64 hBsLen (by simp only [bs, List.length_append, List.length_singleton]; omega)
            by_cases h8 : 8 ≤ r.length
            · have hMaskEq : mycroftZeroMask w = 0#64 := by
                rw [mycroftZeroMask_eq_zero_iff]
                intro i hi
                have hByte := word64OfBytesLE_extract_byte (bs := bs) (off := 0) (k := i)
                  (by omega) hi
                rw [hByte]
                have hGet : bs[0 + i]'(by omega) = r[i]'(by omega) := by
                  simp only [bs, Nat.zero_add, List.append_assoc]
                  rw [List.getElem_append_left (by omega)]
                rw [hGet]
                intro hZ
                exact hNr (hZ ▸ List.getElem_mem (by omega))
              have hCondT : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) == 0#64) = true := by
                rw [mycroft_add_eq, hMaskEq]; rfl
              have hSplitD : ptsToUninit q1 (r.length + 1) =
                  (ptsToUninit q1 8 ∗ ptsToUninit (q1 + 8#64) ((r.drop 8).length + 1)) := by
                have hEqLen : r.length + 1 = 8 + ((r.drop 8).length + 1) := by
                  simp [List.length_drop]; omega
                rw [hEqLen]
                exact ptsToUninit_split q1 8 ((r.drop 8).length + 1) (by omega)
              have hDropS : bs.drop 8 = r.drop 8 ++ [0#8] ++ pad := by
                simp only [bs, List.append_assoc]
                rw [List.drop_append_of_le_length h8]
              rw [hSplitD, hSplitS]
              prog_steps_block
              simp only [hCondT, ↓reduceIte]
              prog_steps_block
              have hMod8' : (q2 + 8#64) &&& 7#64 = 0#64 := by
                rw [bv64_and7_eq_zero_iff] at hMod8 ⊢
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hNr' : 0#8 ∉ r.drop 8 := fun h => hNr (List.mem_of_mem_drop h)
              have hQ1' : (q1 + 8#64).toNat + (r.drop 8).length + 1 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
              have hQ2' : (q2 + 8#64).toNat + (r.drop 8).length + 1 + pad.length ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
              have hPad' : (7 - ((q2 + 8#64).toNat + (r.drop 8).length) % 8) ≤ pad.length := by
                have hEq : (q2 + 8#64).toNat + (r.drop 8).length = q2.toNat + r.length := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
                rw [hEq]; exact hPad
              have hRet' : (q1 + 8#64) + BitVec.ofNat 64 (r.drop 8).length =
                  dst + BitVec.ofNat 64 s.length := by
                rw [← hRet, BitVec.add_assoc, ← BitVec.ofNat_add]
                congr 1; congr 1; simp [List.length_drop]; omega
              have hWBytes : Arm64.leBytes64 w = r.take 8 := by
                have hLe := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
                simp only [List.drop_zero] at hLe
                rw [show w = Arm64.word64OfBytesLE bs 0 from rfl, hLe]
                simp only [bs, List.append_assoc]
                exact List.take_append_of_le_length h8
              have hSplitD' : ptsTo q1 .full (r ++ [0#8]) =
                  (ptsTo q1 .full (Arm64.leBytes64 w) ∗ ptsTo (q1 + 8#64) .full (r.drop 8 ++ [0#8])) := by
                have hEqR : r.take 8 ++ (r.drop 8 ++ [0#8]) = r ++ [0#8] := by
                  rw [← List.append_assoc, List.take_append_drop]
                rw [hWBytes, ← hEqR]
                have hLenT : (r.take 8).length = 8 := by simp [List.length_take]; omega
                simpa [hLenT] using (ptsTo_append (addr := q1) (dq := .full)
                  (bs1 := r.take 8) (bs2 := r.drop 8 ++ [0#8]) (by simp [List.length_take, List.length_drop]; omega))
              have hRecomb' : ((F ∗ ptsTo q1 .full (Arm64.leBytes64 w) ∗ ptsToU64 q2 dq w) ∗
                  ptsTo (q1 + 8#64) .full (r.drop 8 ++ [0#8]) ∗
                  ptsTo (q2 + 8#64) dq (r.drop 8 ++ [0#8] ++ pad)) ⊢
                  (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad)) := by
                refine Entails.trans ?_ hRecomb
                rw [hSplitD', hSplitS, hDropS]; sep_perm
              have hEnc : Val.encodeLE MemW.w64 (Val.int W.w64 w) = Arm64.leBytes64 w := rfl
              rw [hEnc, hDropS]
              exact Entails.trans (by sep_perm)
                (ih (r.drop 8) (q1 + 8#64) (q2 + 8#64)
                  (F ∗ ptsTo q1 .full (Arm64.leBytes64 w) ∗ ptsToU64 q2 dq w)
                  (by simp [List.length_drop]; omega) hMod8' hNr' hPad' hQ1' hQ2' hRet' hRecomb')
            · have hMaskNe : mycroftZeroMask w ≠ 0#64 := by
                intro hZ
                have hAll := (mycroftZeroMask_eq_zero_iff w).mp hZ r.length (by omega)
                have hByte := word64OfBytesLE_extract_byte (bs := bs) (off := 0) (k := r.length)
                  (by omega) (by omega)
                have hGet : bs[0 + r.length]'(by omega) = 0#8 := by
                  simp only [bs, Nat.zero_add, List.append_assoc]
                  rw [List.getElem_append_right (Nat.le_refl _)]
                  simp
                rw [hByte, hGet] at hAll
                exact hAll rfl
              have hCondF : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) == 0#64) = false := by
                rw [mycroft_add_eq, beq_eq_false_iff_ne]; exact hMaskNe
              rw [hSplitS]
              prog_steps_block
              simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (hByteTail r q1 q2 F hNr hQ1 hQ2 hRet hRecomb)
              rw [hSplitS]; sep_perm
        have hAlignLoop : ∀ (r : List (BitVec 8)) (q1 q2 : BitVec 64) (F : SepProp),
            0#8 ∉ r →
            (7 - (q2.toNat + r.length) % 8) ≤ pad.length →
            q1.toNat + r.length + 1 ≤ 2 ^ 64 →
            q2.toNat + r.length + 1 + pad.length ≤ 2 ^ 64 →
            q1 + BitVec.ofNat 64 r.length = dst + BitVec.ofNat 64 s.length →
            ((F ∗ ptsTo q1 .full (r ++ [0#8]) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
              (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad))) →
            (F ∗ ptsToUninit q1 (r.length + 1) ∗ ptsTo q2 dq (r ++ [0#8] ++ pad)) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased ext { tlsBase := 0#64 } extraStpcpy_l2 ab
              (fun rets => matchGprList 1 rets (postFn [dst, src]))
              (fun rets => matchGprList 1 rets (postFn [dst, src]))
              (fun o _ => onExit o) 1 [.int .w64 q1, .int .w64 q2] := by
          intro r
          induction r with
          | nil =>
            intro q1 q2 F hNr hPad hQ1 hQ2 hRet hRecomb
            prog_steps_block
            by_cases hMod : q2 &&& 7#64 = 0#64
            · simp only [hMod, beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              exact hWordLoop 0 [] q1 q2 F (Nat.le_refl _) hMod hNr hPad hQ1 hQ2 hRet hRecomb
            · have hModF : (q2 &&& 7#64 == 0#64) = false := beq_false_of_ne hMod
              simp only [hModF, Bool.false_eq_true, ↓reduceIte]
              have hSplitS : ptsTo q2 dq ([] ++ [0#8] ++ pad) =
                  (ptsTo q2 dq [0#8] ∗ ptsTo (q2 + 1#64) dq pad) := by
                simpa using (ptsTo_append (addr := q2) (dq := dq) (bs1 := [0#8]) (bs2 := pad)
                  (by simp at hQ2 ⊢; omega))
              rw [hSplitS]
              prog_steps_block
              simp only [List.getElem_singleton,
                show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
              prog_steps_block
              dsimp only [matchGprList, Val.encodeLE]
              refine pure_sepConj_intro_left (by simpa using hRet) ?_
              refine Entails.trans ?_ hRecomb
              rw [hSplitS]; dsimp only [List.nil_append]; sep_perm
          | cons a xs ih =>
            intro q1 q2 F hNr hPad hQ1 hQ2 hRet hRecomb
            prog_steps_block
            by_cases hMod : q2 &&& 7#64 = 0#64
            · simp only [hMod, beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              exact hWordLoop (a :: xs).length (a :: xs) q1 q2 F (Nat.le_refl _) hMod hNr hPad hQ1 hQ2 hRet hRecomb
            · have hModF : (q2 &&& 7#64 == 0#64) = false := beq_false_of_ne hMod
              simp only [hModF, Bool.false_eq_true, ↓reduceIte]
              have ha : a ≠ 0#8 := fun h => hNr (by simp [h])
              have haZ : (a.zeroExtend 32 == 0#32) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact ha ((bv8_zext32_eq_zero_iff a).mp (beq_iff_eq.mpr h))
              have hSplitD : ptsToUninit q1 ((a :: xs).length + 1) =
                  (ptsToUninit q1 1 ∗ ptsToUninit (q1 + 1#64) (xs.length + 1)) := by
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
                  (ptsToUninit_split q1 1 (xs.length + 1) (by simp at hQ1 ⊢; omega))
              have hSplitS : ptsTo q2 dq ((a :: xs) ++ [0#8] ++ pad) =
                  (ptsTo q2 dq [a] ∗ ptsTo (q2 + 1#64) dq (xs ++ [0#8] ++ pad)) := by
                simpa [List.cons_append] using
                  (ptsTo_append (addr := q2) (dq := dq) (bs1 := [a]) (bs2 := xs ++ [0#8] ++ pad)
                    (by simp at hQ2 ⊢; omega))
              rw [hSplitD, hSplitS]
              prog_steps_block
              simp only [haZ, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              dsimp only [Val.encodeLE]
              have hQ1' : (q1 + 1#64).toNat + xs.length + 1 ≤ 2 ^ 64 := by
                simp only [List.length_cons] at hQ1
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hQ2' : (q2 + 1#64).toNat + xs.length + 1 + pad.length ≤ 2 ^ 64 := by
                simp only [List.length_cons] at hQ2
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hPad' : (7 - ((q2 + 1#64).toNat + xs.length) % 8) ≤ pad.length := by
                have hEq : (q2 + 1#64).toNat + xs.length = q2.toNat + (a :: xs).length := by
                  simp only [List.length_cons] at hQ2 ⊢
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                rw [hEq]; exact hPad
              have hRet' : (q1 + 1#64) + BitVec.ofNat 64 xs.length = dst + BitVec.ofNat 64 s.length := by
                rw [← hRet]; simp only [List.length_cons]
                rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
              have hSplitD' : ptsTo q1 .full ((a :: xs) ++ [0#8]) =
                  (ptsTo q1 .full [a] ∗ ptsTo (q1 + 1#64) .full (xs ++ [0#8])) := by
                simpa [List.cons_append] using
                  (ptsTo_append (addr := q1) (dq := .full) (bs1 := [a]) (bs2 := xs ++ [0#8])
                    (by simp at hQ1 ⊢; omega))
              have hRecomb' : ((F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a]) ∗
                  ptsTo (q1 + 1#64) .full (xs ++ [0#8]) ∗ ptsTo (q2 + 1#64) dq (xs ++ [0#8] ++ pad)) ⊢
                  (ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8] ++ pad)) := by
                refine Entails.trans ?_ hRecomb
                rw [hSplitD', hSplitS]; sep_perm
              exact Entails.trans (by sep_perm)
                (ih (q1 + 1#64) (q2 + 1#64) (F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a])
                  (fun h => hNr (by simp [h])) hPad' hQ1' hQ2' hRet' hRecomb')
        exact Entails.trans (by sep_perm)
          (hAlignLoop s dst src emp hSrc.1 hPadAligned hDstB hSrc.2.1 rfl (sepConj_elim_right _ _))
      · have hB : ((src ^^^ dst) &&& 7#64 != 0#64) = true := by simp [hAlign]
        simp only [hB, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (hByteTail s dst src emp hSrc.1 hDstB hSrc.2.1 rfl (sepConj_elim_right _ _)))

private theorem bv64_add_sub_cancel_1 (a b : BitVec 64) :
    (a + 1#64) + (b - 1#64) = a + b := by bv_omega

private theorem bv64_sub1_toNat {rem : BitVec 64} {k : Nat} (h : rem.toNat = k + 1) :
    (rem - 1#64).toNat = k := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem cStrncpyBufBytes_cons_ne {a : BitVec 8} {xs : List (BitVec 8)} {k : Nat}
    (ha : a ≠ 0#8) :
    cStrncpyBufBytes (a :: xs) (k + 1) = a :: cStrncpyBufBytes xs k := by
  unfold cStrncpyBufBytes
  simp only [cStrncpyCopyLen, beq_iff_eq, ha, ↓reduceIte, List.take_succ_cons,
    Nat.add_comm 1, Nat.add_sub_add_right, List.cons_append]

private theorem bv64_eq_and7_iff (x : BitVec 64) : (x = x &&& 7#64) ↔ x.toNat < 8 := by
  constructor
  · intro h
    have hNat : x.toNat = (x &&& 7#64).toNat := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at hNat
    have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod] at hNat
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
    omega

private theorem bv64_sub8_toNat {rem : BitVec 64} {k : Nat} (hRem : rem.toNat = k) (h8 : 8 ≤ k) :
    (rem - 8#64).toNat = k - 8 := by
  have := BitVec.toNat_sub_of_le (x := rem) (y := 8#64) (by simp [BitVec.le_def]; omega)
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem bv64_sub8_and7 (rem : BitVec 64) : (rem - 8#64) &&& 7#64 = rem &&& 7#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem cStrncpyBufBytes_cons_zero (xs : List (BitVec 8)) (k : Nat) :
    cStrncpyBufBytes (0#8 :: xs) (k + 1) = List.replicate (k + 1) 0#8 := by
  simp [cStrncpyBufBytes, cStrncpyCopyLen]

private theorem cStrncpyCopyLen_drop8 {r : List (BitVec 8)} {k : Nat}
    (h8 : 8 ≤ r.length) (hNoZ : ∀ i (hi : i < 8), r[i]'(by omega) ≠ 0#8) :
    cStrncpyCopyLen (k + 8) r = 8 + cStrncpyCopyLen k (r.drop 8) := by
  have hStep : ∀ (m : Nat) (l : List (BitVec 8)),
      (hm : m ≤ l.length) → (∀ i (hi : i < m), l[i]'(by omega) ≠ 0#8) →
      cStrncpyCopyLen (k + m) l = m + cStrncpyCopyLen k (l.drop m) := by
    intro m
    induction m with
    | zero => intro l _ _; simp
    | succ m ih =>
      intro l hm hnz
      rcases l with _ | ⟨b, bs⟩
      · simp at hm
      · have hb : b ≠ 0#8 := hnz 0 (by omega)
        have hEq : k + (m + 1) = (k + m) + 1 := by omega
        rw [hEq, cStrncpyCopyLen]
        simp only [beq_iff_eq, hb, ↓reduceIte, List.drop_succ_cons]
        rw [ih bs (by simp at hm; omega) (fun i hi => hnz (i + 1) (by omega))]
        omega
  exact hStep 8 r h8 hNoZ

private theorem cStrncpyBufBytes_drop8 {r : List (BitVec 8)} {k : Nat}
    (h8 : 8 ≤ r.length) (hNoZ : ∀ i (hi : i < 8), r[i]'(by omega) ≠ 0#8) :
    cStrncpyBufBytes r (k + 8) = r.take 8 ++ cStrncpyBufBytes (r.drop 8) k := by
  unfold cStrncpyBufBytes
  dsimp only []
  rw [cStrncpyCopyLen_drop8 h8 hNoZ]
  have hTake : r.take (8 + cStrncpyCopyLen k (r.drop 8)) =
      r.take 8 ++ (r.drop 8).take (cStrncpyCopyLen k (r.drop 8)) := by
    rw [List.take_add]
  rw [hTake, List.append_assoc]
  congr 1; congr 1; congr 1; omega

/-- Unified source readability condition for `__stpncpy(dst, src, n)` covering both
    exact buffers (`n ≤ srcBs.length`) and aligned-tail padded C strings (`strlenAlignedTailOk`). -/
private def stpncpyReadOk (src : BitVec 64) (k : Nat) (r : List (BitVec 8)) : Prop :=
  k ≤ r.length ∨
    ∃ s pad, r = s ++ [0#8] ++ pad ∧ 0#8 ∉ s ∧ (7 - (src.toNat + s.length) % 8) ≤ pad.length

private theorem stpncpyReadOk_pos_cons {src : BitVec 64} {k : Nat} {r : List (BitVec 8)}
    (hk : 1 ≤ k) (h : stpncpyReadOk src k r) : ∃ a xs, r = a :: xs := by
  rcases r with _ | ⟨a, xs⟩
  · rcases h with hLe | ⟨s, pad, hEq, _, _⟩
    · simp at hLe; omega
    · have := congrArg List.length hEq; simp at this
  · exact ⟨a, xs, rfl⟩

private theorem stpncpyReadOk_step1 {q2 : BitVec 64} {k : Nat} {a : BitVec 8} {xs : List (BitVec 8)}
    (ha : a ≠ 0#8) (hQ2 : q2.toNat + (a :: xs).length ≤ 2 ^ 64)
    (h : stpncpyReadOk q2 (k + 1) (a :: xs)) :
    stpncpyReadOk (q2 + 1#64) k xs := by
  rcases h with hLe | ⟨s, pad, hEq, hNs, hPad⟩
  · left; simp only [List.length_cons] at hLe; omega
  · right
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append] at hEq
      injection hEq with h0 _; exact absurd h0 ha
    | cons b s' =>
      simp only [List.cons_append] at hEq
      injection hEq with hba hxs
      refine ⟨s', pad, hxs, fun hMem => hNs (by simp [hMem]), ?_⟩
      have hLenXs : 1 ≤ xs.length := by rw [hxs]; simp; omega
      have hLen : q2.toNat + (b :: s').length = (q2 + 1#64).toNat + s'.length := by
        simp only [List.length_cons] at hQ2 ⊢
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rw [← hLen]; exact hPad

private theorem stpncpyReadOk_aligned8 {q2 : BitVec 64} {k : Nat} {r : List (BitVec 8)}
    (hMod : q2.toNat % 8 = 0) (hk : 8 ≤ k) (h : stpncpyReadOk q2 k r) :
    8 ≤ r.length := by
  rcases h with hLe | ⟨s, pad, hEq, _, hPad⟩
  · omega
  · rw [hEq]; simp only [List.length_append, List.length_singleton]
    by_cases h8 : 8 ≤ s.length
    · omega
    · have : (q2.toNat + s.length) % 8 = s.length := by omega
      omega

private theorem stpncpyReadOk_step8 {q2 : BitVec 64} {k : Nat} {r : List (BitVec 8)}
    (h8 : 8 ≤ r.length) (hNoZ : ∀ i (hi : i < 8), r[i]'(by omega) ≠ 0#8)
    (hQ2 : q2.toNat + r.length ≤ 2 ^ 64) (h : stpncpyReadOk q2 (k + 8) r) :
    stpncpyReadOk (q2 + 8#64) k (r.drop 8) := by
  rcases h with hLe | ⟨s, pad, hEq, hNs, hPad⟩
  · left; simp [List.length_drop]; omega
  · right
    have hs8 : 8 ≤ s.length := Nat.le_of_not_lt fun hLt => by
      have hGet : r[s.length]'(by rw [hEq]; simp) = 0#8 := by
        subst hEq; simp only [List.append_assoc]
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      exact hNoZ s.length hLt hGet
    have hR9 : 9 ≤ r.length := by rw [hEq]; simp; omega
    refine ⟨s.drop 8, pad, ?_, fun hMem => hNs (List.mem_of_mem_drop hMem), ?_⟩
    · rw [hEq]; simp only [List.append_assoc]; exact List.drop_append_of_le_length hs8
    · have hLen : (q2 + 8#64).toNat + (s.drop 8).length = q2.toNat + s.length := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
      rw [hLen]; exact hPad

/-- Core canonical V5 proof for `stpncpyCanonAtom` under `stpncpyReadOk`. -/
private theorem stpncpy_uninit_core_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx
      { stackNeed := 32
        pre := fun rb =>
          ⌜stpncpyReadOk rb.x1 rb.x2.toNat srcBs ∧
            rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.x0 rb.x2.toNat ∗
          ptsTo rb.x1 dq srcBs
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (cStrncpyCopyLen rb.x2.toNat srcBs)⌝ ∗
          ptsTo rb.x0 .full (cStrncpyBufBytes srcBs rb.x2.toNat) ∗
          ptsTo rb.x1 dq srcBs } := by
  let symSelf : SymId := 100
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = symSelf then pl.atomAddr stpncpyCanonAtom.id else pl.symAddr "memset"
  let stackOf : SymId → Nat := fun s =>
    if s = symSelf then 32 else 0
  let preMemset : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [d, _, len] => ⌜d.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit d len.toNat
    | _ => ⌜False⌝
  let postMemset : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [d, c, len], [r] => ptsTo d .full (List.replicate len.toNat (c.truncate 8)) ∗ ⌜r = d⌝
    | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr extraStpncpy_ccTable).withCall 0 1
      (mkV4GprSpec 1 3 1 preMemset postMemset)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := memsetUninitSpec)
      (arm64ExtSound_empty symAddr extraStpncpy_ccTable stackOf)
      extraStpncpy_cc1 (by simp [stackOf, symSelf, memsetUninitSpec])
      (fun rb => by simp [preMemset, aapcs64GprVals, memsetUninitSpec]; exact Entails.refl _)
      (fun rb rb' => by simp [postMemset, aapcs64GprVals, memsetUninitSpec]; exact Entails.refl _)
      (by simpa [Arm64EnvCtx.empty, symAddr, symSelf] using hMemset)
  let mf : MidFn :=
    { fn := extraStpncpy_l2, cc := 0,
      abPred := FrameChunksAbLayout extraStpncpy_hints.frameSize extraStpncpy_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty symSelf mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) extraStpncpy_cc0 ?_
    intro envCtx hSym _ hConv hCalls
    have hLower := extraStpncpy_lowerSoundWith onExit pl ctx envCtx
      0 (fun _ => 0) hCode hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig sp hMem hLk hSig hCall => by
        simp only [extraStpncpy_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (TargetRef.sym "memset" false) 0 = ext.symAddr 0 := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr, symSelf]
        rw [hAddr]
        exact hCalls 0 1 calleeCc sig sp hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr stpncpyCanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) (32 + 0) .sysv
      (FrameChunksAbLayout extraStpncpy_hints.frameSize extraStpncpy_hints.chunks) extraStpncpy_l2
    rw [← extraStpncpy_cc_eq, ← extraStpncpy_frameSize_eq]
    exact hLower
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [dst, src, n] =>
        ⌜stpncpyReadOk src n.toNat srcBs ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [dst, src, n], [r] =>
        ⌜r = dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs)⌝ ∗
        ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs
    | _, _ => ⌜False⌝
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := symSelf) (ccId := 0)
    (nArgs := 3) (nRets := 1) hLinked extraStpncpy_cc0 (by simp [stackOf, symSelf])
    preFn postFn
    (fun rb => by simp [preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by simp [postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      rcases xs with _ | ⟨dst, _ | ⟨src, _ | ⟨n, _ | _⟩⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [preFn, postFn, List.map]
      refine pure_sepConj_elim_left fun ⟨hRead, hDstB, hSrcB⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      have hTailMemset : ∀ (q1 rem : BitVec 64) (Pre F : SepProp),
          q1.toNat + rem.toNat ≤ 2 ^ 64 →
          q1 = dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) →
          (Pre ⊢ |==> (F ∗ ptsToUninit q1 rem.toNat)) →
          ((F ∗ ptsTo q1 .full (List.replicate rem.toNat 0#8)) ⊢
            (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs)) →
          Pre ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } extraStpncpy_l2 ab
            (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
            (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
            (fun o _ => onExit o) 18 [.int .w64 rem, .int .w64 q1] := by
        intro q1 rem Pre F hQ1B hRet hUpd hRecomb
        prog_steps_block
        refine wpProgOps_call_ext_gpr1_bupd (xs := [q1, 0#64, rem])
          (preFn := preMemset) (postFn := postMemset) (F := F)
          (by rfl) (by simp [ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCall])
          rfl rfl ?_ (fun r0 => ?_)
        · refine Entails.trans hUpd (bupd_mono ?_)
          dsimp only [preMemset]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hQ1B (Entails.refl _)))
        · dsimp only [postMemset]
          refine Entails.trans (sepConj_mono_left _ (sepConj_elim_left _ _)) ?_
          prog_steps_block
          dsimp only [matchGprList]
          refine pure_sepConj_intro_left hRet ?_
          exact Entails.trans (by sep_perm) hRecomb
      have hByteTail : ∀ (k : Nat) (r : List (BitVec 8)) (q1 q2 rem : BitVec 64) (F : SepProp),
          rem.toNat = k →
          stpncpyReadOk q2 k r →
          q1.toNat + k ≤ 2 ^ 64 →
          q2.toNat + r.length ≤ 2 ^ 64 →
          q1 + BitVec.ofNat 64 (cStrncpyCopyLen k r) = dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) →
          ((F ∗ ptsTo q1 .full (cStrncpyBufBytes r k) ∗ ptsTo q2 dq r) ⊢
            (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs)) →
          (F ∗ ptsToUninit q1 k ∗ ptsTo q2 dq r) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } extraStpncpy_l2 ab
            (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
            (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
            (fun o _ => onExit o) 2 [.int .w64 (q2 + rem), .int .w64 rem, .int .w64 q1] := by
        intro k
        induction k with
        | zero =>
          intro r q1 q2 rem F hRem _ hQ1 _ hRet hRecomb
          have hRem0 : rem = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hRem)
          subst hRem0
          prog_steps_block
          refine hTailMemset q1 0#64 _ (F ∗ ptsTo q2 dq r) (by simpa using hQ1)
            (by simpa [cStrncpyCopyLen] using hRet)
            (Entails.trans (by sep_perm) (bupd_intro _)) ?_
          refine Entails.trans ?_ hRecomb
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, cStrncpyBufBytes,
            cStrncpyCopyLen, List.take_zero, Nat.sub_zero, List.nil_append]
          sep_perm
        | succ k ih =>
          intro r q1 q2 rem F hRem hOk hQ1 hQ2 hRet hRecomb
          rcases stpncpyReadOk_pos_cons (by omega) hOk with ⟨a, xs, rfl⟩
          have hRemNe : (rem == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hRem
          have hSplitD : ptsToUninit q1 (k + 1) =
              (ptsToUninit q1 1 ∗ ptsToUninit (q1 + 1#64) k) := by
            simpa [Nat.add_comm 1 k] using (ptsToUninit_split q1 1 k (by omega))
          have hSplitS : ptsTo q2 dq (a :: xs) =
              (ptsTo q2 dq [a] ∗ ptsTo (q2 + 1#64) dq xs) := by
            simpa using (ptsTo_append (addr := q2) (dq := dq) (bs1 := [a]) (bs2 := xs)
              (by simp at hQ2 ⊢; omega))
          have hSubEq : q2 + rem + (0#64 - rem) = q2 := by
            generalize q2 = u; generalize rem = v; bv_omega
          rw [hSplitD, hSplitS]
          prog_steps_block
          simp only [hRemNe, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          dsimp only [Val.encodeLE]
          by_cases ha : a = 0#8
          · subst ha
            simp only [show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
            have hUpd : (ptsTo q1 .full [0#8] ∗ F ∗ ptsToUninit (q1 + 1#64) k ∗
                ptsTo q2 dq [0#8] ∗ ptsTo (q2 + 1#64) dq xs) ⊢
                |==> ((F ∗ ptsTo q2 dq (0#8 :: xs)) ∗ ptsToUninit q1 rem.toNat) := by
              have hM := ProofLib.V4.Tactics.bupd_reclaim_merge (L := arm64V4Arch.logic)
                (a₁ := q1) (a₂ := q1 + 1#64) (n₁ := 1) (n₂ := k) (total := rem.toNat)
                (ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) q1 [0#8])
                (ProofLib.V4.Tactics.bupd_reclaim_uninit (L := arm64V4Arch.logic) (q1 + 1#64) k)
                rfl (by omega)
              refine Entails.trans (by rw [hSplitS]; sep_perm :
                  _ ⊢ (F ∗ ptsTo q2 dq (0#8 :: xs)) ∗ (ptsTo q1 .full [0#8] ∗ ptsToUninit (q1 + 1#64) k)) ?_
              refine Entails.trans (sepConj_mono_right _ hM) (bupd_frame_l _ _)
            refine hTailMemset q1 rem _ (F ∗ ptsTo q2 dq (0#8 :: xs)) (by omega)
              (by simpa [cStrncpyCopyLen] using hRet) hUpd ?_
            refine Entails.trans ?_ hRecomb
            rw [hRem, cStrncpyBufBytes_cons_zero]
            sep_perm
          · have haZ : (a.zeroExtend 32 == 0#32) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              exact ha ((bv8_zext32_eq_zero_iff a).mp (beq_iff_eq.mpr h))
            simp only [haZ, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hRem' : (rem - 1#64).toNat = k := bv64_sub1_toNat hRem
            have hQ1' : (q1 + 1#64).toNat + k ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
            have hQ2' : (q2 + 1#64).toNat + xs.length ≤ 2 ^ 64 := by
              simp only [List.length_cons] at hQ2
              rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
            have hOk' : stpncpyReadOk (q2 + 1#64) k xs := stpncpyReadOk_step1 ha hQ2 hOk
            have hRet' : (q1 + 1#64) + BitVec.ofNat 64 (cStrncpyCopyLen k xs) =
                dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) := by
              rw [← hRet]; simp only [cStrncpyCopyLen, beq_iff_eq, ha, ↓reduceIte]
              rw [BitVec.ofNat_add, BitVec.add_assoc]
            have hSplitD' : ptsTo q1 .full (cStrncpyBufBytes (a :: xs) (k + 1)) =
                (ptsTo q1 .full [a] ∗ ptsTo (q1 + 1#64) .full (cStrncpyBufBytes xs k)) := by
              rw [cStrncpyBufBytes_cons_ne ha]
              simpa using (ptsTo_append (addr := q1) (dq := .full) (bs1 := [a])
                (bs2 := cStrncpyBufBytes xs k) (by simp [cStrncpyBufBytes_length]; omega))
            have hRecomb' : ((F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a]) ∗
                ptsTo (q1 + 1#64) .full (cStrncpyBufBytes xs k) ∗ ptsTo (q2 + 1#64) dq xs) ⊢
                (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs) := by
              refine Entails.trans ?_ hRecomb
              rw [hSplitD', hSplitS]; sep_perm
            have hEndEq : q2 + rem = (q2 + 1#64) + (rem - 1#64) :=
              (bv64_add_sub_cancel_1 q2 rem).symm
            rw [hEndEq]
            exact Entails.trans (by sep_perm)
              (ih xs (q1 + 1#64) (q2 + 1#64) (rem - 1#64)
                (F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a])
                hRem' hOk' hQ1' hQ2' hRet' hRecomb')
      have hWordLoop : ∀ (k : Nat) (r : List (BitVec 8)) (q1 q2 rem : BitVec 64) (F : SepProp),
          rem.toNat = k →
          q2 &&& 7#64 = 0#64 →
          stpncpyReadOk q2 k r →
          q1.toNat + k ≤ 2 ^ 64 →
          q2.toNat + r.length ≤ 2 ^ 64 →
          q1 + BitVec.ofNat 64 (cStrncpyCopyLen k r) =
            dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) →
          (F ∗ ptsTo q1 .full (cStrncpyBufBytes r k) ∗ ptsTo q2 dq r) ⊢
            (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs) →
          (F ∗ ptsToUninit q1 k ∗ ptsTo q2 dq r) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o)) .erased ext {}
              extraStpncpy_l2 ab
              (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
              (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
              (fun o _ => onExit o) 14
              [Val.int .w64 q2, Val.int .w64 rem, Val.int .w64 q1,
               Val.int .w64 (rem &&& 7#64), Val.int .w64 18374403900871474943#64] := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro r q1 q2 rem F hRem hModQ2 hOk hQ1 hQ2 hRet hRecomb
          prog_steps_block
          by_cases hLt8 : k < 8
          · have hEqA : (rem == rem &&& 7#64) = true :=
              beq_iff_eq.mpr ((bv64_eq_and7_iff rem).mpr (by omega))
            simp only [hEqA, ↓reduceIte]
            prog_steps_block
            exact hByteTail k r q1 q2 rem F hRem hOk hQ1 hQ2 hRet hRecomb
          · have hNeA : (rem == rem &&& 7#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have := (bv64_eq_and7_iff rem).mp h; omega
            simp only [hNeA, Bool.false_eq_true, ↓reduceIte]
            have h8r : 8 ≤ r.length :=
              stpncpyReadOk_aligned8 ((bv64_and7_eq_zero_iff q2).mp hModQ2) (by omega) hOk
            let w := Arm64.word64OfBytesLE r 0
            have hSplitS : ptsTo q2 dq r = (ptsToU64 q2 dq w ∗ ptsTo (q2 + 8#64) dq (r.drop 8)) :=
              ptsTo_split_u64 h8r (by omega)
            have hSplitD : ptsToUninit q1 k =
                (ptsToUninit q1 8 ∗ ptsToUninit (q1 + 8#64) (k - 8)) := by
              simpa [Nat.add_sub_cancel' (show 8 ≤ k by omega)] using
                (ptsToUninit_split q1 8 (k - 8) (by omega))
            rw [hSplitS, hSplitD]
            prog_steps_block
            by_cases hMask : mycroftZeroMask w = 0#64
            · have hCondT : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) == 0#64) = true := by
                rw [mycroft_add_eq, beq_iff_eq]; exact hMask
              simp only [hCondT, ↓reduceIte]
              prog_steps_block
              have hNoZ : ∀ i (hi : i < 8), r[i]'(by omega) ≠ 0#8 := by
                intro i hi
                have hAll := (mycroftZeroMask_eq_zero_iff w).mp hMask i hi
                have hByte := word64OfBytesLE_extract_byte (bs := r) (off := 0) (k := i) (by omega) hi
                rw [show w = Arm64.word64OfBytesLE r 0 from rfl, hByte] at hAll
                simpa using hAll
              have hMod8' : (q2 + 8#64) &&& 7#64 = 0#64 := by
                rw [bv64_and7_eq_zero_iff] at hModQ2 ⊢
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hRem' : (rem - 8#64).toNat = k - 8 := bv64_sub8_toNat hRem (by omega)
              have hOk' : stpncpyReadOk (q2 + 8#64) (k - 8) (r.drop 8) :=
                stpncpyReadOk_step8 h8r hNoZ hQ2 (by simpa [Nat.sub_add_cancel (show 8 ≤ k by omega)] using hOk)
              have hQ1' : (q1 + 8#64).toNat + (k - 8) ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hQ2' : (q2 + 8#64).toNat + (r.drop 8).length ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
              have hRet' : (q1 + 8#64) + BitVec.ofNat 64 (cStrncpyCopyLen (k - 8) (r.drop 8)) =
                  dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) := by
                have hCL := cStrncpyCopyLen_drop8 (k := k - 8) h8r hNoZ
                rw [Nat.sub_add_cancel (show 8 ≤ k by omega)] at hCL
                rw [← hRet, hCL, BitVec.ofNat_add, BitVec.add_assoc]
              have hWBytes : Arm64.leBytes64 w = r.take 8 := by
                have hLe := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := r) (off := 0) h8r
                simpa [w] using hLe
              have hSplitD' : ptsTo q1 .full (cStrncpyBufBytes r k) =
                  (ptsTo q1 .full (Arm64.leBytes64 w) ∗
                   ptsTo (q1 + 8#64) .full (cStrncpyBufBytes (r.drop 8) (k - 8))) := by
                have hBuf := cStrncpyBufBytes_drop8 (k := k - 8) h8r hNoZ
                rw [Nat.sub_add_cancel (show 8 ≤ k by omega)] at hBuf
                rw [hBuf, hWBytes]
                have hLenT : (r.take 8).length = 8 := by simp [List.length_take, Nat.min_eq_left h8r]
                simpa [hLenT] using (ptsTo_append (addr := q1) (dq := .full)
                  (bs1 := r.take 8) (bs2 := cStrncpyBufBytes (r.drop 8) (k - 8))
                  (by simp [List.length_take, cStrncpyBufBytes_length]; omega))
              have hRecomb' : ((F ∗ ptsTo q1 .full (Arm64.leBytes64 w) ∗ ptsToU64 q2 dq w) ∗
                  ptsTo (q1 + 8#64) .full (cStrncpyBufBytes (r.drop 8) (k - 8)) ∗
                  ptsTo (q2 + 8#64) dq (r.drop 8)) ⊢
                  (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs) := by
                refine Entails.trans ?_ hRecomb
                rw [hSplitD', hSplitS]; sep_perm
              have hEnc : Val.encodeLE MemW.w64 (Val.int W.w64 w) = Arm64.leBytes64 w := rfl
              rw [hEnc, ← bv64_sub8_and7 rem]
              exact Entails.trans (by sep_perm)
                (ih (k - 8) (by omega) (r.drop 8) (q1 + 8#64) (q2 + 8#64) (rem - 8#64)
                  (F ∗ ptsTo q1 .full (Arm64.leBytes64 w) ∗ ptsToU64 q2 dq w)
                  hRem' hMod8' hOk' hQ1' hQ2' hRet' hRecomb')
            · have hCondF : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) == 0#64) = false := by
                rw [mycroft_add_eq, beq_eq_false_iff_ne]; exact hMask
              simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              prog_steps_block
              refine Entails.trans ?_
                (hByteTail k r q1 q2 rem F hRem hOk hQ1 hQ2 hRet hRecomb)
              rw [hSplitS, hSplitD]; sep_perm
      have hBlock6 : ∀ (k : Nat) (r : List (BitVec 8)) (q1 q2 rem : BitVec 64) (F : SepProp),
          rem.toNat = k →
          stpncpyReadOk q2 k r →
          q1.toNat + k ≤ 2 ^ 64 →
          q2.toNat + r.length ≤ 2 ^ 64 →
          q1 + BitVec.ofNat 64 (cStrncpyCopyLen k r) =
            dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) →
          (F ∗ ptsTo q1 .full (cStrncpyBufBytes r k) ∗ ptsTo q2 dq r) ⊢
            (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs) →
          (F ∗ ptsToUninit q1 k ∗ ptsTo q2 dq r) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext {} (fun o _ => onExit o)) .erased ext {}
              extraStpncpy_l2 ab
              (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
              (fun rets => matchGprList 1 rets (postFn [dst, src, n]))
              (fun o _ => onExit o) 6
              [Val.int .w64 q2, Val.int .w64 rem, Val.int .w64 q1] := by
        intro k
        induction k with
        | zero =>
          intro r q1 q2 rem F hRem hOk hQ1 hQ2 hRet hRecomb
          have hRem0 : rem = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hRem)
          subst hRem0
          prog_steps_block
          by_cases hMod : q2 &&& 7#64 = 0#64
          · simp only [hMod, beq_self_eq_true, ↓reduceIte]
            prog_steps_block
            prog_steps_block
            refine hTailMemset q1 0#64 _ (F ∗ ptsTo q2 dq r) (by simpa using hQ1)
              (by simpa [cStrncpyCopyLen] using hRet)
              (Entails.trans (by sep_perm) (bupd_intro _)) ?_
            refine Entails.trans ?_ hRecomb
            simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, cStrncpyBufBytes,
              cStrncpyCopyLen, List.take_zero, Nat.sub_zero, List.nil_append]
            sep_perm
          · have hModF : (q2 &&& 7#64 == 0#64) = false := beq_false_of_ne hMod
            simp only [hModF, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            prog_steps_block
            refine hTailMemset q1 0#64 _ (F ∗ ptsTo q2 dq r) (by simpa using hQ1)
              (by simpa [cStrncpyCopyLen] using hRet)
              (Entails.trans (by sep_perm) (bupd_intro _)) ?_
            refine Entails.trans ?_ hRecomb
            simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, cStrncpyBufBytes,
              cStrncpyCopyLen, List.take_zero, Nat.sub_zero, List.nil_append]
            sep_perm
        | succ k ih =>
          intro r q1 q2 rem F hRem hOk hQ1 hQ2 hRet hRecomb
          rcases stpncpyReadOk_pos_cons (by omega) hOk with ⟨a, xs, rfl⟩
          have hRemNe : (rem == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hRem
          have hSplitS : ptsTo q2 dq (a :: xs) =
              (ptsTo q2 dq [a] ∗ ptsTo (q2 + 1#64) dq xs) := by
            simpa using (ptsTo_append (addr := q2) (dq := dq) (bs1 := [a]) (bs2 := xs)
              (by simp at hQ2 ⊢; omega))
          prog_steps_block
          by_cases hMod : q2 &&& 7#64 = 0#64
          · simp only [hMod, beq_self_eq_true, ↓reduceIte]
            prog_steps_block
            simp only [hRemNe, Bool.false_eq_true, ↓reduceIte]
            rw [hSplitS]
            prog_steps_block
            by_cases ha : a = 0#8
            · subst ha
              simp only [show ((0#8 : BitVec 8).zeroExtend 32 == 0#32) = true from rfl, ↓reduceIte]
              refine hTailMemset q1 rem _ (F ∗ ptsTo q2 dq (0#8 :: xs)) (by omega)
                (by simpa [cStrncpyCopyLen] using hRet)
                (Entails.trans (by rw [hRem, hSplitS]; sep_perm) (bupd_intro _)) ?_
              refine Entails.trans ?_ hRecomb
              rw [hRem, cStrncpyBufBytes_cons_zero]
              sep_perm
            · have haZ : (a.zeroExtend 32 == 0#32) = false := by
                rw [beq_eq_false_iff_ne]; intro h
                exact ha ((bv8_zext32_eq_zero_iff a).mp (beq_iff_eq.mpr h))
              simp only [haZ, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_
                (hWordLoop (k + 1) (a :: xs) q1 q2 rem F hRem hMod hOk hQ1 hQ2 hRet hRecomb)
              rw [hSplitS]; sep_perm
          · have hModF : (q2 &&& 7#64 == 0#64) = false := beq_false_of_ne hMod
            simp only [hModF, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            simp only [hRemNe, Bool.false_eq_true, ↓reduceIte]
            have hSplitD : ptsToUninit q1 (k + 1) =
                (ptsToUninit q1 1 ∗ ptsToUninit (q1 + 1#64) k) := by
              simpa [Nat.add_comm 1 k] using (ptsToUninit_split q1 1 k (by omega))
            rw [hSplitD, hSplitS]
            prog_steps_block
            dsimp only [Val.encodeLE]
            by_cases ha : a = 0#8
            · subst ha
              simp only [show ((0#8 : BitVec 8).zeroExtend 32 != 0#32) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              have hUpd : (ptsTo q1 .full [0#8] ∗ F ∗ ptsToUninit (q1 + 1#64) k ∗
                  ptsTo q2 dq [0#8] ∗ ptsTo (q2 + 1#64) dq xs) ⊢
                  |==> ((F ∗ ptsTo q2 dq (0#8 :: xs)) ∗ ptsToUninit q1 rem.toNat) := by
                have hM := ProofLib.V4.Tactics.bupd_reclaim_merge (L := arm64V4Arch.logic)
                  (a₁ := q1) (a₂ := q1 + 1#64) (n₁ := 1) (n₂ := k) (total := rem.toNat)
                  (ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) q1 [0#8])
                  (ProofLib.V4.Tactics.bupd_reclaim_uninit (L := arm64V4Arch.logic) (q1 + 1#64) k)
                  rfl (by omega)
                refine Entails.trans (by rw [hSplitS]; sep_perm :
                    _ ⊢ (F ∗ ptsTo q2 dq (0#8 :: xs)) ∗ (ptsTo q1 .full [0#8] ∗ ptsToUninit (q1 + 1#64) k)) ?_
                refine Entails.trans (sepConj_mono_right _ hM) (bupd_frame_l _ _)
              refine hTailMemset q1 rem _ (F ∗ ptsTo q2 dq (0#8 :: xs)) (by omega)
                (by simpa [cStrncpyCopyLen] using hRet) hUpd ?_
              refine Entails.trans ?_ hRecomb
              rw [hRem, cStrncpyBufBytes_cons_zero]
              sep_perm
            · have haZ : (a.zeroExtend 32 != 0#32) = true := by
                rw [bne_iff_ne]; intro h
                exact ha ((bv8_zext32_eq_zero_iff a).mp (beq_iff_eq.mpr h))
              simp only [haZ, ↓reduceIte]
              prog_steps_block
              have hRem' : (rem - 1#64).toNat = k := bv64_sub1_toNat hRem
              have hQ1' : (q1 + 1#64).toNat + k ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hQ2' : (q2 + 1#64).toNat + xs.length ≤ 2 ^ 64 := by
                simp only [List.length_cons] at hQ2
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
              have hOk' : stpncpyReadOk (q2 + 1#64) k xs := stpncpyReadOk_step1 ha hQ2 hOk
              have hRet' : (q1 + 1#64) + BitVec.ofNat 64 (cStrncpyCopyLen k xs) =
                  dst + BitVec.ofNat 64 (cStrncpyCopyLen n.toNat srcBs) := by
                rw [← hRet]; simp only [cStrncpyCopyLen, beq_iff_eq, ha, ↓reduceIte]
                rw [BitVec.ofNat_add, BitVec.add_assoc]
              have hSplitD' : ptsTo q1 .full (cStrncpyBufBytes (a :: xs) (k + 1)) =
                  (ptsTo q1 .full [a] ∗ ptsTo (q1 + 1#64) .full (cStrncpyBufBytes xs k)) := by
                rw [cStrncpyBufBytes_cons_ne ha]
                simpa using (ptsTo_append (addr := q1) (dq := .full) (bs1 := [a])
                  (bs2 := cStrncpyBufBytes xs k) (by simp [cStrncpyBufBytes_length]; omega))
              have hRecomb' : ((F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a]) ∗
                  ptsTo (q1 + 1#64) .full (cStrncpyBufBytes xs k) ∗ ptsTo (q2 + 1#64) dq xs) ⊢
                  (ptsTo dst .full (cStrncpyBufBytes srcBs n.toNat) ∗ ptsTo src dq srcBs) := by
                refine Entails.trans ?_ hRecomb
                rw [hSplitD', hSplitS]; sep_perm
              exact Entails.trans (by sep_perm)
                (ih xs (q1 + 1#64) (q2 + 1#64) (rem - 1#64)
                  (F ∗ ptsTo q1 .full [a] ∗ ptsTo q2 dq [a])
                  hRem' hOk' hQ1' hQ2' hRet' hRecomb')
      by_cases hAlign : (src ^^^ dst) &&& 7#64 = 0#64
      · simp only [hAlign, beq_self_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (hBlock6 n.toNat srcBs dst src n emp rfl hRead hDstB hSrcB rfl (sepConj_elim_right _ _))
      · have hAlignF : ((src ^^^ dst) &&& 7#64 == 0#64) = false := beq_false_of_ne hAlign
        simp only [hAlignF, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        exact Entails.trans (by sep_perm)
          (hByteTail n.toNat srcBs dst src n emp rfl hRead hDstB hSrcB rfl (sepConj_elim_right _ _)))

/-! ### Derived `__stpcpy`, `__stpncpy`, & Combined `strcpy`/`strncpy` Theorems -/

private theorem abiCallOk_weaken_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {φ : MachineRegs → Prop} {R : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hsplit : ∀ rb, spec'.pre rb ⊢ ⌜φ rb⌝ ∗ R rb)
    (hpre : ∀ rb, φ rb → R rb ⊢ |==> spec.pre rb)
    (hpost : ∀ rb rb', φ rb → spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hsplit rb))))
      (by sep_perm : _ ⊢ ⌜φ rb⌝ ∗ ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ R rb)))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left (fun hφ => ?_)
  refine Reaches.bupd_in_pre (Entails.refl _) (hpre rb hφ) ?_
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (hok rb cap hsp (Nat.le_trans hneed hcap))
  refine sepConj_mono_right _ (sepExists_mono (fun rb' => ?_))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hφ)))

private theorem stpcpy_canon_align : stpcpyCanonAtom.align = 4 := rfl
private theorem stpcpy_canon_relocs : stpcpyCanonAtom.relocs = [] := rfl

/-- Canonical proof for `stpcpyCanonAtom` overwriting `ptsTo dst .full oldDst`. -/
public theorem stpcpy_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpcpyCanonAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr stpcpyCanonAtom.id) ctx (stpcpySpec dq oldDst s pad) := by
  refine abiCallOk_weaken_bupd (stpcpy_uninit_canon_ok hCode dq s pad)
    (φ := fun rb => stpcpySrcOk rb.x0 rb.x1 s pad ∧
      oldDst.length = s.length + 1 ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64)
    (R := fun rb => ptsTo rb.x0 .full oldDst ∗ ptsTo rb.x1 dq (s ++ [0#8] ++ pad))
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun rb ⟨hSrc, hLen, hDst⟩ => ?_)
    (fun _ _ _ => Entails.refl _)
  have hRec : ptsTo rb.x0 .full oldDst ⊢ |==> ptsToUninit rb.x0 (s.length + 1) := by
    rw [← hLen]
    exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) rb.x0 oldDst
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left ⟨hSrc, hDst⟩ (Entails.refl _))

/-- Canonical proof for `stpcpyCanonAtom` over `cstrAlignedTailPtsTo` into `ptsToUninit`. -/
public theorem stpcpy_uninit_padded_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpcpyCanonAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr stpcpyCanonAtom.id) ctx (stpcpyUninitPaddedSpec dq s pad) := by
  refine abiCallOk_weaken_bupd (stpcpy_uninit_canon_ok hCode dq s pad)
    (φ := fun rb => rb.x0.toNat + s.length + 1 ≤ 2 ^ 64 ∧ strlenAlignedTailOk rb.x1 s pad)
    (R := fun rb => ptsToUninit rb.x0 (s.length + 1) ∗ ptsTo rb.x1 dq (s ++ [0#8] ++ pad))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [stpcpyUninitPaddedSpec, cstrAlignedTailPtsTo]
      rw [← pure_sepConj_pure]
      sep_perm)
    (fun rb ⟨hDst, hTail⟩ => by
      rcases hTail with ⟨hNs, hSrcB, hPad⟩
      exact Entails.trans (pure_sepConj_intro_left ⟨⟨hNs, hSrcB, fun _ => hPad⟩, hDst⟩ (Entails.refl _))
        (bupd_intro _))
    (fun rb rb' ⟨_, hTail⟩ => by
      dsimp only [stpcpyUninitSpec, stpcpyUninitPaddedSpec, cstrAlignedTailPtsTo]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      exact pure_sepConj_intro_left hTail (Entails.refl _))

/-- Canonical proof for `stpcpyCanonAtom` over `cstrAlignedTailPtsTo` overwriting `oldDst`. -/
public theorem stpcpy_padded_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpcpyCanonAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr stpcpyCanonAtom.id) ctx (stpcpyPaddedSpec dq oldDst s pad) := by
  refine abiCallOk_weaken_bupd (stpcpy_uninit_padded_canon_ok hCode dq s pad)
    (φ := fun rb => oldDst.length = s.length + 1 ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64)
    (R := fun rb => ptsTo rb.x0 .full oldDst ∗ cstrAlignedTailPtsTo rb.x1 dq s pad)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun rb ⟨hLen, hDst⟩ => ?_)
    (fun _ _ _ => Entails.refl _)
  have hRec : ptsTo rb.x0 .full oldDst ⊢ |==> ptsToUninit rb.x0 (s.length + 1) := by
    rw [← hLen]
    exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) rb.x0 oldDst
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left hDst (Entails.refl _))

/-- Arbitrary `CodeAtom` proof for `__stpcpy` into `ptsToUninit`. -/
public theorem stpcpy_uninit_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesNoRelocAtom stpcpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpcpyUninitSpec dq s pad) :=
  stpcpy_uninit_canon_ok
    (pl := constAtomAddrPlacement atom.id pl)
    (Entails.trans hCode
      (codeAtomLoaded_of_matchesNoRelocAtom stpcpy_canon_align stpcpy_canon_relocs hMatch))
    dq s pad

/-- Arbitrary `CodeAtom` proof for `__stpcpy` overwriting `ptsTo dst .full oldDst`. -/
public theorem stpcpy_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesNoRelocAtom stpcpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpcpySpec dq oldDst s pad) :=
  stpcpy_canon_ok
    (pl := constAtomAddrPlacement atom.id pl)
    (Entails.trans hCode
      (codeAtomLoaded_of_matchesNoRelocAtom stpcpy_canon_align stpcpy_canon_relocs hMatch))
    dq oldDst s pad

/-- Arbitrary `CodeAtom` proof for `__stpcpy` over `cstrAlignedTailPtsTo` into `ptsToUninit`. -/
public theorem stpcpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesNoRelocAtom stpcpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpcpyUninitPaddedSpec dq s pad) :=
  stpcpy_uninit_padded_canon_ok
    (pl := constAtomAddrPlacement atom.id pl)
    (Entails.trans hCode
      (codeAtomLoaded_of_matchesNoRelocAtom stpcpy_canon_align stpcpy_canon_relocs hMatch))
    dq s pad

/-- Arbitrary `CodeAtom` proof for `__stpcpy` over `cstrAlignedTailPtsTo` overwriting `oldDst`. -/
public theorem stpcpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesNoRelocAtom stpcpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpcpyPaddedSpec dq oldDst s pad) :=
  stpcpy_padded_canon_ok
    (pl := constAtomAddrPlacement atom.id pl)
    (Entails.trans hCode
      (codeAtomLoaded_of_matchesNoRelocAtom stpcpy_canon_align stpcpy_canon_relocs hMatch))
    dq oldDst s pad

/-- Canonical buffer-level proof for `stpncpyCanonAtom` into `ptsToUninit dst n`. -/
public theorem stpncpy_uninit_buf_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx (stpncpyUninitBufSpec dq srcBs) :=
  abiCallOk_weaken_bupd (stpncpy_uninit_core_canon_ok hCode hVen dq srcBs hMemset)
    (φ := fun rb => rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + srcBs.length ≤ 2 ^ 64)
    (R := fun rb => ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun _ ⟨hLe, hD, hS⟩ =>
      Entails.trans (pure_sepConj_intro_left ⟨Or.inl hLe, hD, hS⟩ (Entails.refl _)) (bupd_intro _))
    (fun _ _ _ => Entails.refl _)

/-- Canonical buffer-level proof for `stpncpyCanonAtom` overwriting `ptsTo dst .full oldDst`. -/
public theorem stpncpy_buf_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (oldDst srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx (stpncpyBufSpec dq oldDst srcBs) := by
  refine abiCallOk_weaken_bupd (stpncpy_uninit_buf_canon_ok hCode hVen dq srcBs hMemset)
    (φ := fun rb => oldDst.length = rb.x2.toNat ∧ rb.x2.toNat ≤ srcBs.length ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + srcBs.length ≤ 2 ^ 64)
    (R := fun rb => ptsTo rb.x0 .full oldDst ∗ ptsTo rb.x1 dq srcBs)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun rb ⟨hLen, hLe, hD, hS⟩ => ?_)
    (fun _ _ _ => Entails.refl _)
  have hRec : ptsTo rb.x0 .full oldDst ⊢ |==> ptsToUninit rb.x0 rb.x2.toNat := by
    rw [← hLen]
    exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) rb.x0 oldDst
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left ⟨hLe, hD, hS⟩ (Entails.refl _))

/-- Canonical padded C-string proof for `stpncpyCanonAtom` into `ptsToUninit dst n`. -/
public theorem stpncpy_uninit_padded_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx (stpncpyUninitPaddedSpec dq s pad) := by
  refine abiCallOk_weaken_bupd (stpncpy_uninit_core_canon_ok hCode hVen dq (s ++ [0#8] ++ pad) hMemset)
    (φ := fun rb => rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ strlenAlignedTailOk rb.x1 s pad)
    (R := fun rb => ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq (s ++ [0#8] ++ pad))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [stpncpyUninitPaddedSpec, cstrAlignedTailPtsTo]
      rw [← pure_sepConj_pure]
      sep_perm)
    (fun rb ⟨hD, hTail⟩ => by
      rcases hTail with ⟨hNs, hSrcB, hPad⟩
      have hRead : stpncpyReadOk rb.x1 rb.x2.toNat (s ++ [0#8] ++ pad) :=
        Or.inr ⟨s, pad, rfl, hNs, hPad⟩
      have hSrcB' : rb.x1.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_singleton]; omega
      exact Entails.trans (pure_sepConj_intro_left ⟨hRead, hD, hSrcB'⟩ (Entails.refl _))
        (bupd_intro _))
    (fun rb rb' ⟨_, hTail⟩ => by
      rcases hTail with ⟨hNs, hSrcB, hPad⟩
      dsimp only [stpncpyUninitPaddedSpec, cstrAlignedTailPtsTo]
      rw [cStrncpyCopyLen_cstr s pad hNs rb.x2.toNat,
        cStrncpyBufBytes_cstr s pad hNs rb.x2.toNat]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      exact pure_sepConj_intro_left ⟨hNs, hSrcB, hPad⟩ (Entails.refl _))

/-- Canonical padded C-string proof for `stpncpyCanonAtom` overwriting `oldDst`. -/
public theorem stpncpy_padded_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx (stpncpyPaddedSpec dq oldDst s pad) := by
  refine abiCallOk_weaken_bupd (stpncpy_uninit_padded_canon_ok hCode hVen dq s pad hMemset)
    (φ := fun rb => oldDst.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (R := fun rb => ptsTo rb.x0 .full oldDst ∗ cstrAlignedTailPtsTo rb.x1 dq s pad)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun rb ⟨hLen, hD⟩ => ?_)
    (fun _ _ _ => Entails.refl _)
  have hRec : ptsTo rb.x0 .full oldDst ⊢ |==> ptsToUninit rb.x0 rb.x2.toNat := by
    rw [← hLen]
    exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := arm64V4Arch.logic) rb.x0 oldDst
  refine Entails.trans (sepConj_mono_left _ hRec) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left hD (Entails.refl _))

/-- Canonical exact C-string proof for `stpncpyCanonAtom` when `n ≤ s.length + 1`. -/
public theorem stpncpy_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded stpncpyCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stpncpyCanonAtom pl)
    (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr stpncpyCanonAtom.id) ctx (stpncpySpec dq oldDst s) := by
  refine abiCallOk_weaken_bupd (stpncpy_buf_canon_ok hCode hVen dq oldDst (s ++ [0#8]) hMemset)
    (φ := fun rb => 0#8 ∉ s ∧ oldDst.length = rb.x2.toNat ∧ rb.x2.toNat ≤ s.length + 1 ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + s.length + 1 ≤ 2 ^ 64)
    (R := fun rb => ptsTo rb.x0 .full oldDst ∗ ptsTo rb.x1 dq (s ++ [0#8]))
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun rb ⟨_, hLen, hLe, hD, hS⟩ => by
      have hS' : rb.x1.toNat + (s ++ [0#8]).length ≤ 2 ^ 64 := by simp; omega
      have hLe' : rb.x2.toNat ≤ (s ++ [0#8]).length := by simp; omega
      exact Entails.trans (pure_sepConj_intro_left ⟨hLen, hLe', hD, hS'⟩ (Entails.refl _))
        (bupd_intro _))
    (fun rb rb' ⟨hNs, _, _, _, _⟩ => by
      dsimp only [stpncpyBufSpec, stpncpySpec]
      have hCL : cStrncpyCopyLen rb.x2.toNat (s ++ [0#8]) = min s.length rb.x2.toNat := by
        simpa using cStrncpyCopyLen_cstr s [] hNs rb.x2.toNat
      have hBuf : cStrncpyBufBytes (s ++ [0#8]) rb.x2.toNat = cStrncpyBytes s rb.x2.toNat := by
        simpa using cStrncpyBufBytes_cstr s [] hNs rb.x2.toNat
      rw [hCL, hBuf]
      exact Entails.refl _)

/-- Arbitrary `CodeAtom` buffer-level proof for `__stpncpy` into `ptsToUninit`. -/
public theorem stpncpy_uninit_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) stpncpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpncpyUninitBufSpec dq srcBs) := by
  have h := stpncpy_uninit_buf_canon_ok
    (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    dq srcBs hMemset
  rwa [remapAtomPlacement_atomAddr hMatch] at h

/-- Arbitrary `CodeAtom` buffer-level proof for `__stpncpy` overwriting `oldDst`. -/
public theorem stpncpy_buf_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) stpncpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpncpyBufSpec dq oldDst srcBs) := by
  have h := stpncpy_buf_canon_ok
    (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    dq oldDst srcBs hMemset
  rwa [remapAtomPlacement_atomAddr hMatch] at h

/-- Arbitrary `CodeAtom` padded C-string proof for `__stpncpy` into `ptsToUninit`. -/
public theorem stpncpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) stpncpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpncpyUninitPaddedSpec dq s pad) := by
  have h := stpncpy_uninit_padded_canon_ok
    (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    dq s pad hMemset
  rwa [remapAtomPlacement_atomAddr hMatch] at h

/-- Arbitrary `CodeAtom` padded C-string proof for `__stpncpy` overwriting `oldDst`. -/
public theorem stpncpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) stpncpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpncpyPaddedSpec dq oldDst s pad) := by
  have h := stpncpy_padded_canon_ok
    (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    dq oldDst s pad hMemset
  rwa [remapAtomPlacement_atomAddr hMatch] at h

/-- Arbitrary `CodeAtom` exact C-string proof for `__stpncpy` when `n ≤ s.length + 1`. -/
public theorem stpncpy_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) stpncpyCanonAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stpncpySpec dq oldDst s) := by
  have h := stpncpy_canon_ok
    (pl := remapAtomPlacement (fun _ => atom.id) pl)
    (Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch))
    dq oldDst s hMemset
  rwa [remapAtomPlacement_atomAddr hMatch] at h

/-! ### Closed Combined `strcpy` + `__stpcpy` & `strncpy` + `__stpncpy` Theorems -/

/-- Closed theorem combining `strcpy` and `__stpcpy` for `strcpySpec`. -/
public theorem strcpy_with_stpcpy_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {strcpyAtom stpcpyAtom : CodeAtom}
    (hMatchStrcpy : matchesCodeAtomTemplate (fun _ => strcpyAtom.id) strcpyCanonAtom strcpyAtom = true)
    (hMatchStpcpy : matchesNoRelocAtom stpcpyCanonAtom stpcpyAtom = true)
    (hSym : pl.symAddr "__stpcpy" = pl.atomAddr stpcpyAtom.id)
    (hCodeStrcpy : ctx ⊢ CodeAtomLoaded strcpyAtom pl)
    (hVenStrcpy : ctx ⊢ AtomVeneersLoaded strcpyAtom pl)
    (hCodeStpcpy : ctx ⊢ CodeAtomLoaded stpcpyAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcpyAtom.id) ctx (strcpySpec dq oldDst s pad) :=
  strcpy_codeAtom_ok hMatchStrcpy hCodeStrcpy hVenStrcpy dq oldDst s pad
    (hSym ▸ stpcpy_codeAtom_ok hMatchStpcpy hCodeStpcpy dq oldDst s pad)

/-- Closed theorem combining `strcpy` and `__stpcpy` for `strcpyUninitSpec`. -/
public theorem strcpy_with_stpcpy_uninit_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strcpyAtom stpcpyAtom : CodeAtom}
    (hMatchStrcpy : matchesCodeAtomTemplate (fun _ => strcpyAtom.id) strcpyCanonAtom strcpyAtom = true)
    (hMatchStpcpy : matchesNoRelocAtom stpcpyCanonAtom stpcpyAtom = true)
    (hSym : pl.symAddr "__stpcpy" = pl.atomAddr stpcpyAtom.id)
    (hCodeStrcpy : ctx ⊢ CodeAtomLoaded strcpyAtom pl)
    (hVenStrcpy : ctx ⊢ AtomVeneersLoaded strcpyAtom pl)
    (hCodeStpcpy : ctx ⊢ CodeAtomLoaded stpcpyAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcpyAtom.id) ctx (strcpyUninitSpec dq s pad) :=
  strcpy_uninit_codeAtom_ok hMatchStrcpy hCodeStrcpy hVenStrcpy dq s pad
    (hSym ▸ stpcpy_uninit_codeAtom_ok hMatchStpcpy hCodeStpcpy dq s pad)

/-- Closed theorem combining `strcpy` and `__stpcpy` for `strcpyPaddedSpec`. -/
public theorem strcpy_with_stpcpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strcpyAtom stpcpyAtom : CodeAtom}
    (hMatchStrcpy : matchesCodeAtomTemplate (fun _ => strcpyAtom.id) strcpyCanonAtom strcpyAtom = true)
    (hMatchStpcpy : matchesNoRelocAtom stpcpyCanonAtom stpcpyAtom = true)
    (hSym : pl.symAddr "__stpcpy" = pl.atomAddr stpcpyAtom.id)
    (hCodeStrcpy : ctx ⊢ CodeAtomLoaded strcpyAtom pl)
    (hVenStrcpy : ctx ⊢ AtomVeneersLoaded strcpyAtom pl)
    (hCodeStpcpy : ctx ⊢ CodeAtomLoaded stpcpyAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcpyAtom.id) ctx (strcpyPaddedSpec dq oldDst s pad) :=
  strcpy_padded_codeAtom_ok hMatchStrcpy hCodeStrcpy hVenStrcpy dq oldDst s pad
    (hSym ▸ stpcpy_padded_codeAtom_ok hMatchStpcpy hCodeStpcpy dq oldDst s pad)

/-- Closed theorem combining `strcpy` and `__stpcpy` for `strcpyUninitPaddedSpec`. -/
public theorem strcpy_with_stpcpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strcpyAtom stpcpyAtom : CodeAtom}
    (hMatchStrcpy : matchesCodeAtomTemplate (fun _ => strcpyAtom.id) strcpyCanonAtom strcpyAtom = true)
    (hMatchStpcpy : matchesNoRelocAtom stpcpyCanonAtom stpcpyAtom = true)
    (hSym : pl.symAddr "__stpcpy" = pl.atomAddr stpcpyAtom.id)
    (hCodeStrcpy : ctx ⊢ CodeAtomLoaded strcpyAtom pl)
    (hVenStrcpy : ctx ⊢ AtomVeneersLoaded strcpyAtom pl)
    (hCodeStpcpy : ctx ⊢ CodeAtomLoaded stpcpyAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcpyAtom.id) ctx (strcpyUninitPaddedSpec dq s pad) :=
  strcpy_uninit_padded_codeAtom_ok hMatchStrcpy hCodeStrcpy hVenStrcpy dq s pad
    (hSym ▸ stpcpy_uninit_padded_codeAtom_ok hMatchStpcpy hCodeStpcpy dq s pad)

/-- Closed theorem combining `strncpy` and `__stpncpy` for `strncpySpec`. -/
public theorem strncpy_with_stpncpy_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strncpyAtom stpncpyAtom : CodeAtom}
    (hMatchStrncpy : matchesCodeAtomTemplate (fun _ => strncpyAtom.id) strncpyCanonAtom strncpyAtom = true)
    (hMatchStpncpy : matchesCodeAtomTemplate (fun _ => stpncpyAtom.id) stpncpyCanonAtom stpncpyAtom = true)
    (hSym : pl.symAddr "__stpncpy" = pl.atomAddr stpncpyAtom.id)
    (hCodeStrncpy : ctx ⊢ CodeAtomLoaded strncpyAtom pl)
    (hVenStrncpy : ctx ⊢ AtomVeneersLoaded strncpyAtom pl)
    (hCodeStpncpy : ctx ⊢ CodeAtomLoaded stpncpyAtom pl)
    (hVenStpncpy : ctx ⊢ AtomVeneersLoaded stpncpyAtom pl)
    (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyAtom.id) ctx (strncpySpec dq oldDst s) :=
  strncpy_codeAtom_ok hMatchStrncpy hCodeStrncpy hVenStrncpy dq oldDst s
    (hSym ▸ stpncpy_codeAtom_ok hMatchStpncpy hCodeStpncpy hVenStpncpy dq oldDst s hMemset)

/-- Closed theorem combining `strncpy` and `__stpncpy` for `strncpyBufSpec`. -/
public theorem strncpy_with_stpncpy_buf_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strncpyAtom stpncpyAtom : CodeAtom}
    (hMatchStrncpy : matchesCodeAtomTemplate (fun _ => strncpyAtom.id) strncpyCanonAtom strncpyAtom = true)
    (hMatchStpncpy : matchesCodeAtomTemplate (fun _ => stpncpyAtom.id) stpncpyCanonAtom stpncpyAtom = true)
    (hSym : pl.symAddr "__stpncpy" = pl.atomAddr stpncpyAtom.id)
    (hCodeStrncpy : ctx ⊢ CodeAtomLoaded strncpyAtom pl)
    (hVenStrncpy : ctx ⊢ AtomVeneersLoaded strncpyAtom pl)
    (hCodeStpncpy : ctx ⊢ CodeAtomLoaded stpncpyAtom pl)
    (hVenStpncpy : ctx ⊢ AtomVeneersLoaded stpncpyAtom pl)
    (dq : Dfrac) (oldDst srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyAtom.id) ctx (strncpyBufSpec dq oldDst srcBs) :=
  strncpy_buf_codeAtom_ok hMatchStrncpy hCodeStrncpy hVenStrncpy dq oldDst srcBs
    (hSym ▸ stpncpy_buf_codeAtom_ok hMatchStpncpy hCodeStpncpy hVenStpncpy dq oldDst srcBs hMemset)

/-- Closed theorem combining `strncpy` and `__stpncpy` for `strncpyUninitBufSpec`. -/
public theorem strncpy_with_stpncpy_uninit_buf_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strncpyAtom stpncpyAtom : CodeAtom}
    (hMatchStrncpy : matchesCodeAtomTemplate (fun _ => strncpyAtom.id) strncpyCanonAtom strncpyAtom = true)
    (hMatchStpncpy : matchesCodeAtomTemplate (fun _ => stpncpyAtom.id) stpncpyCanonAtom stpncpyAtom = true)
    (hSym : pl.symAddr "__stpncpy" = pl.atomAddr stpncpyAtom.id)
    (hCodeStrncpy : ctx ⊢ CodeAtomLoaded strncpyAtom pl)
    (hVenStrncpy : ctx ⊢ AtomVeneersLoaded strncpyAtom pl)
    (hCodeStpncpy : ctx ⊢ CodeAtomLoaded stpncpyAtom pl)
    (hVenStpncpy : ctx ⊢ AtomVeneersLoaded stpncpyAtom pl)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyAtom.id) ctx (strncpyUninitBufSpec dq srcBs) :=
  strncpy_uninit_buf_codeAtom_ok hMatchStrncpy hCodeStrncpy hVenStrncpy dq srcBs
    (hSym ▸ stpncpy_uninit_buf_codeAtom_ok hMatchStpncpy hCodeStpncpy hVenStpncpy dq srcBs hMemset)

/-- Closed theorem combining `strncpy` and `__stpncpy` for `strncpyPaddedSpec`. -/
public theorem strncpy_with_stpncpy_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strncpyAtom stpncpyAtom : CodeAtom}
    (hMatchStrncpy : matchesCodeAtomTemplate (fun _ => strncpyAtom.id) strncpyCanonAtom strncpyAtom = true)
    (hMatchStpncpy : matchesCodeAtomTemplate (fun _ => stpncpyAtom.id) stpncpyCanonAtom stpncpyAtom = true)
    (hSym : pl.symAddr "__stpncpy" = pl.atomAddr stpncpyAtom.id)
    (hCodeStrncpy : ctx ⊢ CodeAtomLoaded strncpyAtom pl)
    (hVenStrncpy : ctx ⊢ AtomVeneersLoaded strncpyAtom pl)
    (hCodeStpncpy : ctx ⊢ CodeAtomLoaded stpncpyAtom pl)
    (hVenStpncpy : ctx ⊢ AtomVeneersLoaded stpncpyAtom pl)
    (dq : Dfrac) (oldDst s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyAtom.id) ctx (strncpyPaddedSpec dq oldDst s pad) :=
  strncpy_padded_codeAtom_ok hMatchStrncpy hCodeStrncpy hVenStrncpy dq oldDst s pad
    (hSym ▸ stpncpy_padded_codeAtom_ok hMatchStpncpy hCodeStpncpy hVenStpncpy dq oldDst s pad hMemset)

/-- Closed theorem combining `strncpy` and `__stpncpy` for `strncpyUninitPaddedSpec`. -/
public theorem strncpy_with_stpncpy_uninit_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {strncpyAtom stpncpyAtom : CodeAtom}
    (hMatchStrncpy : matchesCodeAtomTemplate (fun _ => strncpyAtom.id) strncpyCanonAtom strncpyAtom = true)
    (hMatchStpncpy : matchesCodeAtomTemplate (fun _ => stpncpyAtom.id) stpncpyCanonAtom stpncpyAtom = true)
    (hSym : pl.symAddr "__stpncpy" = pl.atomAddr stpncpyAtom.id)
    (hCodeStrncpy : ctx ⊢ CodeAtomLoaded strncpyAtom pl)
    (hVenStrncpy : ctx ⊢ AtomVeneersLoaded strncpyAtom pl)
    (hCodeStpncpy : ctx ⊢ CodeAtomLoaded stpncpyAtom pl)
    (hVenStpncpy : ctx ⊢ AtomVeneersLoaded stpncpyAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr strncpyAtom.id) ctx (strncpyUninitPaddedSpec dq s pad) :=
  strncpy_uninit_padded_codeAtom_ok hMatchStrncpy hCodeStrncpy hVenStrncpy dq s pad
    (hSym ▸ stpncpy_uninit_padded_codeAtom_ok hMatchStpncpy hCodeStpncpy hVenStpncpy dq s pad hMemset)

end VerifiedLibraries.MuslRust.Extra
