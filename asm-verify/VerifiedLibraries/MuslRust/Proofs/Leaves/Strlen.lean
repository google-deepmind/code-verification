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
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.StrlenDecomp

/-!
# `strlen` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Strlen`)

Verifies `strlenAtom` (`88` B, `22` insns) in `MuslRustAtoms` on ProofLib V5 Tier 0 (`MidProg`)
over `StrlenDecomp.strlen_l2`:
- Exact alignment-tail contracts `strlenAlignedCallSpec` / `strlenAlignedSpec` (`strlen_aligned_fnSpecAt`,
  `strlen_aligned_sym_fnSpecAt`, `strlen_aligned_atom_ok`, `strlen_aligned_sym_ok`), requiring only
  `(7 - (ptr.toNat + s.length) % 8) ≤ pad.length`.
- Backwards-compatible `strlenPaddedSpec` exports (`strlen_atom_ok`, `@[fn_spec "strlen"] strlen_sym_ok`)
  derived directly from `strlen_aligned_fnSpecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.StrlenDecomp

private def strlenProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := strlen_l2, cc := 0 }

private def strlenExt (pl : LinkPlacement) : arm64V4Arch.EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr strlenAtom.id) strlen_ccTable

private theorem add_ofNat_add1 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 k) + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem add_ofNat_add8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 k) + 8#64 = base + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem alu_mycroft_eq (w : BitVec 64) :
    ((w + 0xfefefefefefefeff#64) &&& ~~~w) &&& 0x8080808080808080#64 = mycroftZeroMask w := by
  have hneg : (0xfefefefefefefeff#64 : BitVec 64) = -0x0101010101010101#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg]; rfl

private theorem full_byte_at_end (s pad : List (BitVec 8)) :
    (s ++ [0#8] ++ pad)[s.length]'(by simp) = 0#8 := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem full_byte_ne_zero {s pad : List (BitVec 8)} {k : Nat}
    (h0 : 0#8 ∉ s) (hk : k < s.length) :
    (s ++ [0#8] ++ pad)[k]'(by simp; omega) ≠ 0#8 := by
  have h1 : (s ++ [0#8] ++ pad)[k]'(by simp; omega) = s[k]'hk := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]
  rw [h1]
  intro hz
  exact h0 (hz ▸ List.getElem_mem hk)

private theorem eq_zero_of_zext32_beq_zero {b : BitVec 8} (h : (b.zeroExtend 32 == 0#32) = true) :
    b = 0#8 := by
  have ht := congrArg (BitVec.truncate 8) (eq_of_beq h)
  simpa using ht

private theorem mod8_zero_of_and7_eq_zero {ptr : BitVec 64} {k : Nat}
    (hLt : ptr.toNat + k < 2 ^ 64)
    (hAnd : ((ptr + BitVec.ofNat 64 k) &&& 7#64) = 0#64) :
    (ptr.toNat + k) % 8 = 0 := by
  have hToNat : (ptr + BitVec.ofNat 64 k).toNat = ptr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hLt]
  have hMod : ((ptr + BitVec.ofNat 64 k) &&& 7#64).toNat = (ptr + BitVec.ofNat 64 k).toNat % 8 := by
    change ((ptr + BitVec.ofNat 64 k) &&& BitVec.ofNat 64 (2 ^ 3 - 1)).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h7 : (2 ^ 3 - 1) % 2 ^ 64 = 2 ^ 3 - 1 := by decide
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  have h0 : ((ptr + BitVec.ofNat 64 k) &&& 7#64).toNat = 0 := by rw [hAnd]; rfl
  omega

private theorem aligned_word_in_bounds {ptr : BitVec 64} {s pad : List (BitVec 8)} {k : Nat}
    (hk : k ≤ s.length)
    (hAlign : (ptr.toNat + k) % 8 = 0)
    (hTail : (7 - (ptr.toNat + s.length) % 8) ≤ pad.length) :
    k + 8 ≤ (s ++ [0#8] ++ pad).length := by
  simp only [List.length_append, List.length_singleton]
  omega

private theorem step8_le_of_mycroft_zero {s pad : List (BitVec 8)} {k : Nat}
    (hk : k ≤ s.length)
    (hk8_full : k + 8 ≤ (s ++ [0#8] ++ pad).length)
    (hz : mycroftZeroMask (word64OfBytesLE (s ++ [0#8] ++ pad) k) = 0#64) :
    k + 8 ≤ s.length := by
  by_cases hle : k + 8 ≤ s.length
  · exact hle
  · exfalso
    have hj_lt : s.length - k < 8 := by omega
    have hne := (mycroftZeroMask_eq_zero_iff _).mp hz (s.length - k) hj_lt
    rw [word64OfBytesLE_extract_byte hk8_full hj_lt] at hne
    have hidx : k + (s.length - k) = s.length := by omega
    have hzero : (s ++ [0#8] ++ pad)[k + (s.length - k)]'(by omega) = 0#8 := by
      simp only [hidx]; exact full_byte_at_end s pad
    exact hne hzero

private theorem decodeLE_w64_slice {bs : List (BitVec 8)} {k : Nat} (hk8 : k + 8 ≤ bs.length) :
    Val.decodeLE .w64 ((bs.drop k).take 8) = .int .w64 (word64OfBytesLE bs k) := by
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE hk8]
  change Val.int .w64 (Arm64.word64OfBytesLE (leBytes64 (word64OfBytesLE bs k)) 0) = _
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64]

section V5Blocks

variable {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
  {ab : AllocaId → BitVec 64} {post : List Val → SepProp}

private abbrev strlenArch (pl : LinkPlacement) (onExit : ProcessOutcome → Prop) : V4Arch SepProp :=
  progArch arm64V4Arch .erased strlenProg (strlenExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev strlenCtx (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := strlenProg
    ext := strlenExt pl
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := strlen_l2
    ab := ab
    post := post }

private theorem strlen_tail_loop_v5 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s)
    (hPost : ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (rem k : Nat), k + rem = s.length →
      ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
        (strlenCtx pl onExit ab post).wpBlk 7
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  let full := s ++ [0#8] ++ pad
  intro rem
  induction rem with
  | zero =>
    intro k hrem
    have hk : k = s.length := by omega
    subst hk
    prog_enter
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ⊢ ptsTo ptr dq full ∗ emp) ?_
    refine wpOps_load_slice_u8_erased (A := strlenArch pl onExit)
      (base := ptr) (dq := dq) (bs := full) (off := s.length)
      rfl (by simp [full]) ?_
    rw [full_byte_at_end]
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ∗ emp ⊢ ptsTo ptr dq full) ?_
    prog_steps_block; prog_steps_block
    rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
    exact hPost
  | succ rem' ih =>
    intro k hrem
    have hk_lt : k < s.length := by omega
    have hk_full : k < full.length := by simp [full]; omega
    prog_enter
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ⊢ ptsTo ptr dq full ∗ emp) ?_
    refine wpOps_load_slice_u8_erased (A := strlenArch pl onExit)
      (base := ptr) (dq := dq) (bs := full) (off := k)
      rfl hk_full ?_
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ∗ emp ⊢ ptsTo ptr dq full) ?_
    prog_steps_block
    have hNe : ((full[k]'hk_full).zeroExtend 32 == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      exact full_byte_ne_zero (pad := pad) h0 hk_lt
        (eq_zero_of_zext32_beq_zero (beq_iff_eq.mpr hEq))
    simp only [hNe, Bool.false_eq_true, ite_false]
    prog_steps_block
    rw [add_ofNat_add1]
    exact ih (k + 1) (by omega)

private theorem strlen_word_loop_v5 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hTail : (7 - (ptr.toNat + s.length) % 8) ≤ pad.length)
    (hPost : ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (w k : Nat), k ≤ s.length → (ptr.toNat + k) % 8 = 0 → s.length < k + 8 * w →
      ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
        (strlenCtx pl onExit ab post).wpBlk 5
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k), .int .w64 0xfefefefefefefeff#64] := by
  let full := s ++ [0#8] ++ pad
  intro w
  induction w with
  | zero => intro k _ _ hw; omega
  | succ w' ih =>
    intro k hk hAlign hw
    have hk8_full : k + 8 ≤ full.length := aligned_word_in_bounds hk hAlign hTail
    prog_enter
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ⊢ ptsTo ptr dq full ∗ emp) ?_
    refine wpOps_load_slice_erased (A := strlenArch pl onExit)
      (w := .w64) (base := ptr) (dq := dq) (bs := full) (off := k)
      rfl hk8_full ?_
    rw [decodeLE_w64_slice hk8_full]
    refine Entails.trans (by sep_perm : ptsTo ptr dq full ∗ emp ⊢ ptsTo ptr dq full) ?_
    prog_steps_block
    rw [alu_mycroft_eq]
    by_cases hMask : mycroftZeroMask (word64OfBytesLE full k) = 0#64
    · simp only [hMask, bne_self_eq_false, Bool.false_eq_true, ite_false]
      prog_steps_block
      rw [add_ofNat_add8]
      exact ih (k + 8) (step8_le_of_mycroft_zero hk hk8_full hMask) (by omega) (by omega)
    · have hBne : (mycroftZeroMask (word64OfBytesLE full k) != 0#64) = true :=
        bne_iff_ne.mpr hMask
      simp only [hBne, ite_true]
      exact strlen_tail_loop_v5 ptr dq s pad h0 hPost (s.length - k) k (by omega)

private theorem strlen_blk4_v5 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hTail : (7 - (ptr.toNat + s.length) % 8) ≤ pad.length)
    (hPost : ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      post [.int .w64 (BitVec.ofNat 64 s.length)])
    {k : Nat} (hk : k ≤ s.length) (hAlign : (ptr.toNat + k) % 8 = 0) :
    ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      (strlenCtx pl onExit ab post).wpBlk 4
        [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  prog_steps_block
  exact strlen_word_loop_v5 ptr dq s pad h0 hTail hPost (s.length + 1) k hk hAlign (by omega)

private theorem strlen_head_loop_v5 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hNw : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (hTail : (7 - (ptr.toNat + s.length) % 8) ≤ pad.length)
    (hPost : ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
      post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (rem k : Nat), k + rem = s.length →
      ptsTo ptr dq (s ++ [0#8] ++ pad) ⊢
        (strlenCtx pl onExit ab post).wpBlk 1
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  let full := s ++ [0#8] ++ pad
  intro rem
  induction rem with
  | zero =>
    intro k hrem
    have hk : k = s.length := by omega
    subst hk
    prog_steps_block
    by_cases hAnd : ((ptr + BitVec.ofNat 64 s.length) &&& 7#64) = 0#64
    · simp only [hAnd, beq_self_eq_true, ite_true]
      exact strlen_blk4_v5 ptr dq s pad h0 hTail hPost (Nat.le_refl _)
        (mod8_zero_of_and7_eq_zero (by omega) hAnd)
    · have hBeq : (((ptr + BitVec.ofNat 64 s.length) &&& 7#64) == 0#64) = false :=
        beq_eq_false_iff_ne.mpr hAnd
      simp only [hBeq, Bool.false_eq_true, ite_false]
      prog_enter
      refine Entails.trans (by sep_perm : ptsTo ptr dq full ⊢ ptsTo ptr dq full ∗ emp) ?_
      refine wpOps_load_slice_u8_erased (A := strlenArch pl onExit)
        (base := ptr) (dq := dq) (bs := full) (off := s.length)
        rfl (by simp [full]) ?_
      rw [full_byte_at_end]
      refine Entails.trans (by sep_perm : ptsTo ptr dq full ∗ emp ⊢ ptsTo ptr dq full) ?_
      prog_steps_block; prog_steps_block
      rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
      exact hPost
  | succ rem' ih =>
    intro k hrem
    have hk_lt : k < s.length := by omega
    have hk_full : k < full.length := by simp [full]; omega
    prog_steps_block
    by_cases hAnd : ((ptr + BitVec.ofNat 64 k) &&& 7#64) = 0#64
    · simp only [hAnd, beq_self_eq_true, ite_true]
      exact strlen_blk4_v5 ptr dq s pad h0 hTail hPost (by omega)
        (mod8_zero_of_and7_eq_zero (by omega) hAnd)
    · have hBeq : (((ptr + BitVec.ofNat 64 k) &&& 7#64) == 0#64) = false :=
        beq_eq_false_iff_ne.mpr hAnd
      simp only [hBeq, Bool.false_eq_true, ite_false]
      prog_enter
      refine Entails.trans (by sep_perm : ptsTo ptr dq full ⊢ ptsTo ptr dq full ∗ emp) ?_
      refine wpOps_load_slice_u8_erased (A := strlenArch pl onExit)
        (base := ptr) (dq := dq) (bs := full) (off := k)
        rfl hk_full ?_
      refine Entails.trans (by sep_perm : ptsTo ptr dq full ∗ emp ⊢ ptsTo ptr dq full) ?_
      prog_steps_block
      have hNe : ((full[k]'hk_full).zeroExtend 32 == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        exact full_byte_ne_zero (pad := pad) h0 hk_lt
          (eq_zero_of_zext32_beq_zero (beq_iff_eq.mpr hEq))
      simp only [hNe, Bool.false_eq_true, ite_false]
      prog_steps_block
      rw [add_ofNat_add1]
      exact ih (k + 1) (by omega)

end V5Blocks

public section

/-- `strlenAtom` satisfies `strlenAlignedCallSpec dq s pad` (`FnSpecAt`, ProofLib V5 Tier 0). -/
theorem strlen_aligned_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr strlenAtom.id)
      (strlenAlignedCallSpec dq s pad) := by
  have hLookup0 : strlen_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hCcEq : strlen_cc = aapcs64CallConv 1 1 0 0 false := by decide
  have hSnEq : strlen_hints.frameSize + strlen_hints.maxCalleeStack = 0 := by decide
  have hVen : ctx ⊢ AtomVeneersLoaded strlenAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := strlenExt pl) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) (nArgs := 1) (nRets := 1) (sn := 0)
    (fn := strlen_l2) (spec := strlenAlignedCallSpec dq s pad)
    (arm64ExtSound_empty _ _ _) hLookup0 rfl (Nat.le_refl 0)
    (fun envCtx _ _ _ _ => by
      have hLo := strlen_lowerSound onExit pl ctx envCtx hcode hVen
      simpa [strlenExt, Arm64EnvCtx.empty, hCcEq, hSnEq] using hLo) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, strlenAlignedCallSpec, CallSpec.fn1]
  refine matchGprList_elim1 (Q := fun a =>
    wpProgCall arm64V4Arch .erased strlenProg (strlenExt pl) { tlsBase := 0#64 }
      (fun o _ => onExit o) 0 0 a
      (fun rets => matchGprList 1 a fun xs => matchGprList 1 rets fun rs =>
        ⌜CallSpec.a64 (rs.map AbiVal.gpr) 0 = BitVec.ofNat 64 s.length⌝ ∗
        ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 0) dq (s ++ [0#8] ++ pad)))
    fun ptr => ?_
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun ⟨h0, hNw, hTail⟩ => ?_
  prog_inline
  intro ab _
  prog_steps_block
  have hHead := strlen_head_loop_v5 (pl := pl) (onExit := onExit) (ab := ab)
    (post := fun rets => matchGprList 1 rets fun rs =>
      ⌜(match CallSpec.listGetD (List.map AbiVal.gpr rs) 0 (AbiVal.gpr 0#64) with
            | AbiVal.gpr v => v
            | AbiVal.simd v => BitVec.truncate 64 v) =
            BitVec.ofNat 64 s.length⌝ ∗
        ptsTo ptr dq (s ++ [0#8] ++ pad))
    ptr dq s pad h0 hNw hTail
    (by
      dsimp only [matchGprList, CallSpec.listGetD, List.map]
      exact pure_sepConj_intro_left rfl (Entails.refl _))
    s.length 0 (Nat.zero_add _)
  rw [show ptr + BitVec.ofNat 64 0 = ptr by simp] at hHead
  exact hHead

/-- `pl.symAddr "strlen"` satisfies `strlenAlignedCallSpec dq s pad` (`FnSpecAt`). -/
theorem strlen_aligned_sym_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strlen" = pl.atomAddr strlenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (dq : Dfrac) (s pad : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "strlen")
      (strlenAlignedCallSpec dq s pad) := by
  rw [hsym]
  exact strlen_aligned_fnSpecAt hcode dq s pad

/-- `strlenAtom` satisfies `strlenAlignedSpec ptr dq s pad` (`AbiCallOk`). -/
theorem strlen_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx
      (strlenAlignedSpec ptr dq s pad) := by
  have hCall : AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx
      (strlenAlignedCallSpec dq s pad).toAbiSpec :=
    abiCallOk_of_fnSpecAt_exact (spec := strlenAlignedCallSpec dq s pad)
      (nArgs := 1) (nRets := 1) (sn := 0) rfl (strlen_aligned_fnSpecAt hcode dq s pad)
  rw [AbiCallOk.def_iff] at hCall ⊢
  intro rb cap hsp hcap
  dsimp only [strlenAlignedSpec, cstrAlignedTailPtsTo]
  refine Reaches.conseq (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = ptr⌝ ∗ ⌜strlenAlignedTailOk ptr s pad⌝ ∗
        ptsTo ptr dq (s ++ [0#8] ++ pad))) ⊢
      ⌜rb.x0 = ptr⌝ ∗ ⌜strlenAlignedTailOk ptr s pad⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hEq => Reaches.pure_left fun hTail => ?_
  refine Reaches.conseq ?_ ?_ (hCall rb cap hsp hcap)
  · change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜strlenAlignedTailOk rb.x0 s pad⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8] ++ pad)))
    rw [hEq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left hTail (Entails.refl _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    change (⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8] ++ pad)) ⊢
      (⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ⌜strlenAlignedTailOk ptr s pad⌝ ∗
        ptsTo ptr dq (s ++ [0#8] ++ pad))
    rw [hEq]
    refine pure_sepConj_elim_left fun hRet => ?_
    exact pure_sepConj_intro_left hRet (pure_sepConj_intro_left hTail (Entails.refl _))

/-- `pl.symAddr "strlen"` satisfies `strlenAlignedSpec ptr dq s pad` (`AbiCallOk`). -/
theorem strlen_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strlen" = pl.atomAddr strlenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedSpec ptr dq s pad) := by
  rw [hsym]
  exact strlen_aligned_atom_ok hcode ptr dq s pad

/-- `strlenAtom` satisfies `strlenPaddedSpec ptr dq s pad`. -/
theorem strlen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx
      (strlenPaddedSpec ptr dq s pad) := by
  have hAligned := strlen_aligned_atom_ok (onExit := onExit) hcode ptr dq s pad
  rw [AbiCallOk.def_iff] at hAligned ⊢
  intro rb cap hsp hcap
  dsimp only [strlenPaddedSpec, cstrPaddedPtsTo]
  refine Reaches.conseq (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = ptr⌝ ∗ ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧
          ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq (s ++ [0#8] ++ pad))) ⊢
      ⌜rb.x0 = ptr⌝ ∗ ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧
        ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hEq =>
    Reaches.pure_left fun ⟨hNz, h0, hPad, hBnd⟩ => ?_
  refine Reaches.conseq ?_ ?_ (hAligned rb cap hsp hcap)
  · dsimp only [strlenAlignedSpec, cstrAlignedTailPtsTo]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left hEq (pure_sepConj_intro_left ⟨h0, hBnd, by omega⟩ (Entails.refl _))
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [strlenAlignedSpec, cstrAlignedTailPtsTo]
    refine pure_sepConj_elim_left fun hRet => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    exact pure_sepConj_intro_left hRet
      (pure_sepConj_intro_left ⟨hNz, h0, hPad, hBnd⟩ (Entails.refl _))

@[fn_spec "strlen"]
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strlen" = pl.atomAddr strlenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenPaddedSpec ptr dq s pad) := by
  rw [hsym]
  exact strlen_atom_ok hcode ptr dq s pad

end -- public section

end VerifiedLibraries.MuslRust
