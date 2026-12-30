/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft
import GeneratedLean.VDec.RuntimeV5MemcmpDecomp
import GeneratedLean.VDec.RuntimeV5BcmpDecomp
import GeneratedLean.VDec.RuntimeV5StrlenDecomp

/-!
# `memcmp`, `bcmp`, and `strlen` Proofs (`LibsignalBinary.Proofs.Runtime.MemcmpStrlen`)

ProofLib V5 verification of `memcmpAtom` (Tier 1 `BufReaches` + `v5_vcgen`), `bcmpAtom`
(Tier 0 `MidProg` tail-call), and `strlenAtom` (Tier 1 `BufReaches` + `v5_cfg_cases` + `v5_vcgen_block`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.MemcmpStrlen

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac AbiCallOk CodeAtomLoaded ptsTo emp
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noRelocs atomVeneersLoaded_of_relocs)
open ProofLib.V4 (Val SymId BlockId)
open ProofLib.Arm64.V4 (Arm64EnvCtx)
open ProofLib.Arm64.V4.Bridges (matchGprList)
open ProofLib.Core.V5 (Mem2RegPlan checkMem2Reg_empty promoteFn initRegs BufMem BufReaches)
open ProofLib.Arm64.V5 (bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_gpr arm64ExtSound_empty
  arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_single abiCallOk_of_wpProgCall_gpr
  wpProgTerm_tailCall_ext_gpr1)
open LibsignalBinary.Generated.Runtime (memcmpAtom bcmpAtom strlenAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec cstrPaddedPtsTo strlenPaddedSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open GeneratedLean.VDec.RuntimeV5MemcmpDecomp (rtMemcmp_l2 rtMemcmp_lowerSound)
open GeneratedLean.VDec.RuntimeV5BcmpDecomp (rtBcmp_ccTable rtBcmp_l2 rtBcmp_lowerSound)
open GeneratedLean.VDec.RuntimeV5StrlenDecomp (rtStrlen_l2 rtStrlen_lowerSound)

/-! ## 1. `memcmp` & `bcmp` (`bcmpSpec`) -/

private def memcmpRet : List (BitVec 8) → List (BitVec 8) → BitVec 64
  | b1 :: t1, b2 :: t2 => if b1 = b2 then memcmpRet t1 t2 else (b1.zeroExtend 32 - b2.zeroExtend 32).zeroExtend 64
  | _, _ => 0#64

private theorem memcmpRet_trunc32_eq_zero_iff :
    ∀ {bs1 bs2 : List (BitVec 8)}, bs1.length = bs2.length → ((memcmpRet bs1 bs2).truncate 32 = 0#32 ↔ bs1 = bs2)
  | [], [], _ => by simp [memcmpRet]
  | b1 :: t1, b2 :: t2, hlen => by
    dsimp only [memcmpRet]; by_cases hb : b1 = b2
    · subst hb; simp only [↓reduceIte, List.cons.injEq, true_and]
      exact memcmpRet_trunc32_eq_zero_iff (Nat.succ.inj hlen)
    · simp only [hb, ↓reduceIte, List.cons.injEq, false_and, iff_false]; intro hz; apply hb; bv_solve_fast

private def bcmpPre (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [a0, a1, a2] =>
    ⌜a0 = p1 ∧ a1 = p2 ∧ a2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  | _ => ⌜False⌝

private def bcmpPost (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  | _, _ => ⌜False⌝

private theorem trunc32_zext64_u8 (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by bv_solve_fast

/-- `memcmpAtom` satisfies `bcmpSpec p1 p2 dq1 dq2 bs1 bs2`. -/
theorem memcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (nArgs := 3) (nRets := 1) (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty rtMemcmp_l2) rfl (Nat.le_refl 0)
    (rtMemcmp_lowerSound onExit pl ctx (Arm64EnvCtx.empty (fun _ => 0#64) { lookup := fun _ => none })
      hcode (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (bcmpPre p1 p2 dq1 dq2 bs1 bs2) (bcmpPost p1 p2 dq1 dq2 bs1 bs2)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hxs; rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hxs
  dsimp only [bcmpPre]; refine pure_sepConj_elim_left fun ⟨h0, h1, hn, hlen, _, _⟩ => ?_; subst h0; subst h1
  let m0 : BufMem := [.init a0 dq1 bs1, .init a1 dq2 bs2]
  refine bufWitness_intro (m₀ := m0) (m₁ := m0) (F := emp) (rets := [.int .w64 (memcmpRet bs1 bs2)])
    (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) ?_
    (by simp [m0]; sep_perm)
    (by dsimp only [matchGprList, bcmpPost]
        exact pure_sepConj_intro_left (memcmpRet_trunc32_eq_zero_iff hlen) (by simp [m0]; sep_perm))
  have hn_eq : a2 = BitVec.ofNat 64 bs1.length := by rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt64 : bs1.length < 2 ^ 64 := by rw [← hn]; exact a2.isLt
  v5_vcgen_block
  let Inv : Nat → List Val → ProofLib.Core.V5.RegEnv → BufMem → Prop := fun rem vs rs m =>
    ∃ i : Nat, i + rem = bs1.length ∧ rs = [] ∧ m = m0 ∧
      vs = [.int .w64 a0, .int .w64 (a1 - 1#64), .int .w64 a2, .int .w64 (BitVec.ofNat 64 i)] ∧
      memcmpRet bs1 bs2 = memcmpRet (bs1.drop i) (bs2.drop i)
  refine BufReaches.loop_nat 1 Inv _ ?_ bs1.length _ _ m0 ⟨0, Nat.zero_add _, rfl, rfl, rfl, by simp⟩
  intro rem vs rs m ih hInv; rcases hInv with ⟨i, hsum, rfl, rfl, rfl, hret⟩
  have hidx2 : (a1 - 1#64 + (BitVec.ofNat 64 i + 1#64) - a1).toNat = i := by
    rw [show a1 - 1#64 + (BitVec.ofNat 64 i + 1#64) - a1 = BitVec.ofNat 64 i by bv_solve_fast,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  v5_vcgen
  · have his : i = bs1.length := by
      have h1 := congrArg BitVec.toNat (hn_eq ▸ beq_iff_eq.mp hCond)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlt64] at h1; exact h1
    rw [hret, List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)]; exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hCondNe
    have hlt1 : i < bs1.length := Nat.lt_of_le_of_ne (by omega) fun h => by subst h; rw [← hn_eq] at hCondNe; simp at hCondNe
    have hbeq : bs1[i]'hlt1 = bs2[i]'(by omega) := by simp only [hidx2] at hCond; bv_solve_fast
    refine ih (rem - 1) (by omega) _ _ m0 ⟨i + 1, by omega, rfl, rfl,
      by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add], ?_⟩
    simp only [hret, List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons (by omega : i < bs2.length),
      memcmpRet, hbeq, ↓reduceIte]
  · rename_i hCondNe
    have hlt1 : i < bs1.length := Nat.lt_of_le_of_ne (by omega) fun h => by subst h; rw [← hn_eq] at hCondNe; simp at hCondNe
    have hbne : bs1[i]'hlt1 ≠ bs2[i]'(by omega) := fun h => by simp only [hidx2, h] at hCond; simp at hCond
    simp only [hret, List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons (by omega : i < bs2.length),
      memcmpRet, hbne, ↓reduceIte, hidx2, trunc32_zext64_u8]
    exact ⟨⟨[], rfl⟩, trivial⟩

/-- `memcmp` symbol contract (delegating to `memcmp_atom_ok` via `hpl.sym_memcmp`). -/
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_memcmp]; exact memcmp_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `bcmpAtom` (1-instruction `b memcmp` tail-call) satisfies `bcmpSpec` given `memcmp`. -/
theorem bcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hpl : RuntimePlacement pl) (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :
    AbiCallOk onExit (pl.atomAddr bcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let symAddr : SymId → BitVec 64 | 0 => pl.symAddr "memcmp" | _ => pl.atomAddr bcmpAtom.id
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1)
    (preFn := bcmpPre p1 p2 dq1 dq2 bs1 bs2) (postFn := bcmpPost p1 p2 dq1 dq2 bs1 bs2)
    (arm64ExtSound_empty symAddr rtBcmp_ccTable (fun _ => 0)) rfl (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemcmp
  have hLinked := arm64ProgLinked_single (sym := 1) (ccId := 0) (fn := rtBcmp_l2) hExt rfl
    fun envCtx _ _ _ hEnv => rtBcmp_lowerSound onExit pl ctx envCtx hbcmp
      (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => by
        rw [show r.offset = 0x0 by revert r hr; decide]; exact hpl.ven_bcmp))
      fun _ calleeCc sig spec hMem hLk hSig hCall => by
        rcases List.mem_singleton.mp hMem with rfl; refine ⟨rfl, ?_⟩
        rw [show pl.resolveTarget (.sym "memcmp" false) 0 = pl.symAddr "memcmp" by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
        exact hEnv 0 1 calleeCc sig spec hLk hSig hCall
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 3) (nRets := 1) (tp := 0#64) (sym := 1) (ccId := 0)
    hLinked rfl (Nat.le_refl 0) (bcmpPre p1 p2 dq1 dq2 bs1 bs2) (bcmpPost p1 p2 dq1 dq2 bs1 bs2)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hxs; rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hxs
  prog_inline; intro ab _; prog_enter; prog_enter
  exact wpProgTerm_tailCall_ext_gpr1 (xs := [a0, a1, a2]) (F := ctx) rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    rfl rfl (by sep_perm) fun r0 => by dsimp only [matchGprList]; sep_cancel

/-- `bcmp` symbol contract. -/
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl)
    (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl) (hmemcmp : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; exact bcmp_atom_ok hpl hbcmp (memcmp_sym_ok hpl hmemcmp p1 p2 dq1 dq2 bs1 bs2)

/-! ## 2. `strlen` (`strlenPaddedSpec`) -/

/-- Mycroft 64-bit zero-byte test mask `((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64`. -/
@[expose] def mycroftZeroMask (w : BitVec 64) : BitVec 64 :=
  ((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64

/-- `mycroftZeroMask w = 0#64` iff all 8 bytes of `w` are non-zero. -/
theorem mycroftZeroMask_eq_zero_iff (w : BitVec 64) :
    mycroftZeroMask w = 0#64 ↔ ∀ i < 8, w.extractLsb' (8 * i) 8 ≠ 0#8 :=
  VerifiedLibraries.MuslRust.Pure.mycroftZeroMask_eq_zero_iff w

private theorem mycroft_zero_of_add {w : BitVec 64}
    (h : ((((w + 18374403900871474943#64) &&& ~~~w) &&& 9259542123273814144#64) != 0#64) = false) :
    mycroftZeroMask w = 0#64 := by dsimp only [mycroftZeroMask]; bv_solve_fast

private theorem step8_le_of_mycroft_zero {s pad : List (BitVec 8)} {i : Nat}
    (hi : i ≤ s.length) (hpad : 7 ≤ pad.length)
    (hz : mycroftZeroMask (AsmCore.word64OfBytesLE (s ++ [0#8] ++ pad) i) = 0#64) :
    i + 8 ≤ s.length := by
  refine Classical.byContradiction fun hlt => ?_
  have hne := (mycroftZeroMask_eq_zero_iff _).mp hz (s.length - i) (by omega)
  rw [VerifiedLibraries.MuslRust.Pure.word64OfBytesLE_extract_byte (by simp; omega) (by omega)] at hne
  simp [show i + (s.length - i) = s.length by omega] at hne

private theorem strlen_eq_of_byte_zero {s pad : List (BitVec 8)} (h0 : 0#8 ∉ s) {i : Nat} (hi : i ≤ s.length)
    (hz : (((s ++ [0#8] ++ pad)[i]'(by simp; omega)).zeroExtend 32 == 0#32) = true) : i = s.length := by
  refine Classical.byContradiction fun hne => ?_
  have hlt : i < s.length := by omega
  have hb : s[i]'hlt = 0#8 := by
    have hm : (s ++ [0#8] ++ pad)[i]'(by simp; omega) = s[i]'hlt := by simp [List.getElem_append_left hlt]
    rw [hm] at hz; bv_solve_fast
  exact h0 (hb ▸ List.getElem_mem hlt)

private theorem bv64_add_step (p : BitVec 64) (i k : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_sub_self (p x : BitVec 64) : p + x - p = x := by bv_solve_fast

/-- `strlenAtom` satisfies `strlenPaddedSpec ptr dq s pad`. -/
theorem strlen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx (strlenPaddedSpec ptr dq s pad) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (nArgs := 1) (nRets := 1) (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty rtStrlen_l2) rfl (Nat.le_refl 0)
    (rtStrlen_lowerSound onExit pl ctx (Arm64EnvCtx.empty (fun _ => 0#64) { lookup := fun _ => none })
      hcode (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs => match xs with | [a0] => ⌜a0 = ptr⌝ ∗ cstrPaddedPtsTo ptr dq s pad | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = BitVec.ofNat 64 s.length⌝ ∗ cstrPaddedPtsTo ptr dq s pad | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hxs; rcases xs with _ | ⟨a0, _ | _⟩ <;> simp at hxs
  dsimp only [cstrPaddedPtsTo]; refine pure_sepConj_elim_left fun h0 => ?_; subst h0
  refine pure_sepConj_elim_left fun ⟨hptr, h0s, hpad, hbnd⟩ => ?_
  let full : List (BitVec 8) := s ++ [0#8] ++ pad; let m0 : BufMem := [.init a0 dq full]
  refine bufWitness_intro (m₀ := m0) (m₁ := m0) (F := emp) (rets := [.int .w64 (BitVec.ofNat 64 s.length)])
    (hLe := ProofLib.Core.V5.instBufRawLeEmpty _) ?_
    (by simp [m0, full]; sep_perm)
    (by dsimp only [matchGprList, cstrPaddedPtsTo]
        exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left ⟨hptr, h0s, hpad, hbnd⟩ (by simp [m0, full]; sep_perm)))
  have hfull_len : full.length = s.length + 1 + pad.length := by simp [full]; omega
  have hfull_bnd : full.length ≤ 2 ^ 64 := by omega
  v5_vcgen_block
  let Inv : BlockId → List Val → ProofLib.Core.V5.RegEnv → BufMem → Nat → Prop := fun b vs rs m k =>
    rs = [] ∧ m = m0 ∧ match b with
    | 1 => ∃ i ≤ s.length, vs = [.int .w64 a0, .int .w64 (a0 + BitVec.ofNat 64 i)] ∧ k = 3 * (s.length - i) + 3
    | 5 => ∃ i ≤ s.length, vs = [.int .w64 a0, .int .w64 (a0 + BitVec.ofNat 64 i), .int .w64 0xfefefefefefefeff#64] ∧ k = 2 * (s.length - i) + 2
    | 7 => ∃ i ≤ s.length, vs = [.int .w64 a0, .int .w64 (a0 + BitVec.ofNat 64 i)] ∧ k = s.length - i + 1
    | _ => False
  refine BufReaches.of_cfgTable_blocks [1, 5, 7] Inv ?_ 1 (by decide) _ _ m0 (3 * s.length + 3)
    ⟨rfl, rfl, 0, Nat.zero_le _, by simp [BitVec.add_zero], by omega⟩
  v5_cfg_cases
  · rcases hInv with ⟨rfl, rfl, i, hi, rfl, rfl⟩; v5_vcgen_block
    · v5_vcgen_block; exact hJump 5 (by decide) _ _ _ (2 * (s.length - i) + 2) (by omega) ⟨rfl, rfl, i, hi, rfl, rfl⟩
    · v5_vcgen_block
      · v5_vcgen_block; have his := strlen_eq_of_byte_zero (pad := pad) h0s hi hCond
        subst his; exact ⟨⟨[], by rw [bv64_add_sub_self]⟩, rfl⟩
      · v5_vcgen_block; have hilt : i < s.length := Nat.lt_of_le_of_ne hi fun h => by subst h; simp [full] at hCond
        exact hJump 1 (by decide) _ _ _ (3 * (s.length - (i + 1)) + 3) (by omega)
          ⟨rfl, rfl, i + 1, by omega, by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_step], rfl⟩
  · rcases hInv with ⟨rfl, rfl, i, hi, rfl, rfl⟩; v5_vcgen_block
    · exact hJump 7 (by decide) _ _ _ (s.length - i + 1) (by omega) ⟨rfl, rfl, i, hi, rfl, rfl⟩
    · have hz : mycroftZeroMask (AsmCore.word64OfBytesLE full i) = 0#64 :=
        mycroft_zero_of_add hCond
      clear hCond; have hi8 : i + 8 ≤ s.length := step8_le_of_mycroft_zero hi hpad hz; v5_vcgen_block
      exact hJump 5 (by decide) _ _ _ (2 * (s.length - (i + 8)) + 2) (by omega)
        ⟨rfl, rfl, i + 8, hi8, by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_step], rfl⟩
  · rcases hInv with ⟨rfl, rfl, i, hi, rfl, rfl⟩; v5_vcgen_block
    · v5_vcgen_block; have his := strlen_eq_of_byte_zero (pad := pad) h0s hi hCond
      subst his; exact ⟨⟨[], by rw [bv64_add_sub_self]⟩, rfl⟩
    · v5_vcgen_block; have hilt : i < s.length := Nat.lt_of_le_of_ne hi fun h => by subst h; simp [full] at hCond
      exact hJump 7 (by decide) _ _ _ (s.length - (i + 1) + 1) (by omega)
        ⟨rfl, rfl, i + 1, by omega, by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_step], rfl⟩

/-- `strlen` symbol contract (delegating to `strlen_atom_ok` via `hpl.sym_strlen`). -/
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) := by
  rw [hpl.sym_strlen]; exact strlen_atom_ok hcode ptr dq s pad

/-! ## 3. `RuntimeLoadedCtx` Wrappers -/

/-- `memcmp` under `RuntimeLoadedCtx pl`. -/
theorem memcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) p1 p2 dq1 dq2 bs1 bs2

/-- `bcmp` under `RuntimeLoadedCtx pl`. -/
theorem bcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) p1 p2 dq1 dq2 bs1 bs2

/-- `strlen` under `RuntimeLoadedCtx pl`. -/
theorem strlen_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) :=
  strlen_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) ptr dq s pad

end LibsignalBinary.Proofs.Runtime.MemcmpStrlen
