/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Base
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWrite
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.BytesEqDecomp
import CaseStudies.Hashbrown.Generated.StripPrefixDecomp
import CaseStudies.Hashbrown.Generated.SplitOnceSpaceDecomp
import CaseStudies.Hashbrown.Generated.ParseDecimalU64Decomp
import CaseStudies.Hashbrown.Generated.ParseCommandDecomp

/-!
# CLI Line Parsing & `Stdout` Formatting Helpers (`CaseStudies.Hashbrown.Proofs.CliHelpers`)

Layout-generic verification of the helper functions in `hashbrown_cli` via ProofLib V5:
1. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`): byte-slice equality returning `1#64` iff `bsA == bsB`.
2. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`): niche-optimized `Option<&[u8]>` return matching
   `Pure.stripBytePrefix pfx bs`.
3. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`): indirect `Option<(&[u8], &[u8])>` return
   at `[x8]` matching `Pure.splitFirstByte 0x20#8 bs`.
4. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`): checked base-10 `u64` parser matching
   `Arm64.parseDecimalU64 bs`.
5. `parse_command` (`parseCommandAtom`, `@[fn_spec]`): 9-arm CLI command parser matching
   `Pure.parseCliCommand line` 1:1.
6. `core::fmt::write` literal fast path (`core_fmt_write_literal_stdout_ok`) and unified `StdoutCliOwn`
   state (`StdoutCliInvs`, `StdoutCliEnv`, `StdoutCliOwn`) across both cold-start (`sc = true`) and
   steady-state (`sc = false`) `Stdout`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.BytesEqDecomp
open CaseStudies.Hashbrown.Generated.StripPrefixDecomp
open CaseStudies.Hashbrown.Generated.SplitOnceSpaceDecomp
open CaseStudies.Hashbrown.Generated.ParseDecimalU64Decomp
open CaseStudies.Hashbrown.Generated.ParseCommandDecomp

/-! ## 1. `.rodata` Atom Abbreviations, Static Placement, & Persistent Context -/

abbrev falseLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_1Atom
abbrev trueLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_2Atom
abbrev insertPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_3Atom
abbrev removePfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_4Atom
abbrev getPfxAtom : ObjDataAtom := hashbrown_cli_bin_cst4Atom
abbrev containsPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_6Atom
abbrev withCapPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_7Atom
abbrev lenCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_8Atom
abbrev isEmptyCmdAtom : ObjDataAtom := hashbrown_cli_bin_cst8Atom
abbrev clearCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_10Atom
abbrev invalidCmdMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_11Atom
abbrev noneLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_12Atom
abbrev lineTooLongMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_13Atom
abbrev u64FmtTemplateAtom : ObjDataAtom := hashbrown_cli_bin_str1_1Atom

/-- Static symbol-to-atom and direct-call non-veneer conditions for `CliHelpers`. -/
structure CliHelpersPlacement (pl : LinkPlacement) : Prop where
  sym_bytes_eq : pl.symAddr bytesEqSym = pl.atomAddr bytesEqAtom.id := by decide
  sym_strip_prefix : pl.symAddr stripPrefixSym = pl.atomAddr stripPrefixAtom.id := by decide
  sym_split_once_space : pl.symAddr splitOnceSpaceSym = pl.atomAddr splitOnceSpaceAtom.id := by decide
  sym_parse_decimal_u64 : pl.symAddr parseDecimalU64Sym = pl.atomAddr parseDecimalU64Atom.id := by decide
  sym_parse_command : pl.symAddr parseCommandSym = pl.atomAddr parseCommandAtom.id := by decide
  sym_print_u64 : pl.symAddr printU64Sym = pl.atomAddr printU64Atom.id := by decide
  sym_print_bool : pl.symAddr printBoolSym = pl.atomAddr printBoolAtom.id := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_strip_beq : pl.veneerAt stripPrefixAtom.id 0x24 = none := by decide
  ven_pc_sp_ins : pl.veneerAt parseCommandAtom.id 0x2c = none := by decide
  ven_pc_split : pl.veneerAt parseCommandAtom.id 0x38 = none := by decide
  ven_pc_dec_ik : pl.veneerAt parseCommandAtom.id 0x4c = none := by decide
  ven_pc_dec_iv : pl.veneerAt parseCommandAtom.id 0x60 = none := by decide
  ven_pc_sp_rem : pl.veneerAt parseCommandAtom.id 0x88 = none := by decide
  ven_pc_dec_rem : pl.veneerAt parseCommandAtom.id 0x90 = none := by decide
  ven_pc_sp_get : pl.veneerAt parseCommandAtom.id 0xb4 = none := by decide
  ven_pc_dec_get : pl.veneerAt parseCommandAtom.id 0xbc = none := by decide
  ven_pc_sp_con : pl.veneerAt parseCommandAtom.id 0xe0 = none := by decide
  ven_pc_dec_con : pl.veneerAt parseCommandAtom.id 0xe8 = none := by decide
  ven_pc_sp_wc : pl.veneerAt parseCommandAtom.id 0x110 = none := by decide
  ven_pc_dec_wc : pl.veneerAt parseCommandAtom.id 0x118 = none := by decide
  ven_pc_beq_len : pl.veneerAt parseCommandAtom.id 0x144 = none := by decide
  ven_pc_beq_emp : pl.veneerAt parseCommandAtom.id 0x168 = none := by decide
  ven_pc_beq_clr : pl.veneerAt parseCommandAtom.id 0x18c = none := by decide
  ven_print_u64 : pl.veneerAt printU64Atom.id 0x2c = none := by decide
  ven_print_bool_t : pl.veneerAt printBoolAtom.id 0x10 = none := by decide
  ven_print_bool_f : pl.veneerAt printBoolAtom.id 0x20 = none := by decide

/-- Persistent code and `.rodata` context for `CliHelpers`. -/
@[expose] def CliHelpersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bytesEqAtom pl ∗
  CodeAtomLoaded stripPrefixAtom pl ∗
  CodeAtomLoaded splitOnceSpaceAtom pl ∗
  CodeAtomLoaded parseDecimalU64Atom pl ∗
  CodeAtomLoaded parseCommandAtom pl ∗
  CodeAtomLoaded printBoolAtom pl ∗
  CodeAtomLoaded printU64Atom pl ∗
  RODataAtomLoaded falseLitAtom pl ∗
  RODataAtomLoaded trueLitAtom pl ∗
  RODataAtomLoaded insertPfxAtom pl ∗
  RODataAtomLoaded removePfxAtom pl ∗
  RODataAtomLoaded getPfxAtom pl ∗
  RODataAtomLoaded containsPfxAtom pl ∗
  RODataAtomLoaded withCapPfxAtom pl ∗
  RODataAtomLoaded lenCmdAtom pl ∗
  RODataAtomLoaded isEmptyCmdAtom pl ∗
  RODataAtomLoaded clearCmdAtom pl ∗
  RODataAtomLoaded invalidCmdMsgAtom pl ∗
  RODataAtomLoaded noneLitAtom pl ∗
  RODataAtomLoaded lineTooLongMsgAtom pl ∗
  RODataAtomLoaded u64FmtTemplateAtom pl

instance instSepPersistentCliHelpersCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliHelpersCodeCtx pl) := by
  unfold CliHelpersCodeCtx; infer_instance

/-- Extract `.discarded` read-only bytes and 64-bit upper address bound from a relocation-free
    `ObjDataAtom`. -/
theorem roDataAtom_ptsTo_and_bound (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hdup : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl := by
    rw [← pers_dup (RODataAtomLoaded atom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_ (roDataAtomLoaded_noRelocs hnorel hlen))
  refine Entails.trans (roDataAtomLoaded_bounds atom pl) ?_
  apply pure_elim; rintro ⟨_hal, hbnd⟩
  apply pure_intro
  rw [hlen]
  have h48 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
  omega

/-- Introduce a relocation-free `.rodata` atom's bytes and 64-bit bound into a `Reaches` goal. -/
theorem reaches_with_roDataAtom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ (ctx ∗ P)) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have h1 : ctx ∗ P ⊢
      (⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ (ctx ∗ P) := by
    conv => lhs; rw [pers_dup ctx]
    refine Entails.trans (by sep_perm : (ctx ∗ ctx) ∗ P ⊢ ctx ∗ (ctx ∗ P)) ?_
    exact sepConj_mono_left _ (Entails.trans hro (roDataAtom_ptsTo_and_bound atom pl hnorel hlen))
  refine Reaches.mono_pre h1 ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left hk

/-! ## 2. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`) -/

private theorem ptr_add1_len_le {ptr : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)}
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    (ptr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
  have hbnd1 : ptr.toNat + (rest.length + 1) ≤ 2 ^ 64 := hbnd
  rcases Nat.eq_zero_or_pos rest.length with hz | hpos
  · rw [hz]; have := (ptr + 1#64).isLt; omega
  · have hp : (ptr + 1#64).toNat = ptr.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change ptr.toNat + 1 < 2 ^ 64; omega)
    omega

private theorem list_beq_false_of_length_ne {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hne : xs.length ≠ ys.length) :
    (xs == ys) = false := by
  cases h : xs == ys
  · rfl
  · exfalso; exact hne (congrArg List.length (beq_iff_eq.mp h))

private theorem ptsTo_cons_eq (ptr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    ptsTo ptr dq (b :: rest) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq rest) := by
  have h1 : ([b] : List (BitVec 8)).length + rest.length ≤ 2 ^ 64 := by
    simp only [List.length_cons, List.length_nil] at hbnd ⊢; omega
  change ptsTo ptr dq ([b] ++ rest) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq rest)
  rw [ptsTo_append h1]
  rfl

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change n = 0 at ht
  omega

private theorem bv64_ofNat_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]

private theorem u8_eq_of_zext32_eq {a b : BitVec 8}
    (h : BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := a.isLt; omega),
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := b.isLt; omega)] at ht
  exact BitVec.eq_of_toNat_eq ht

/-- AAPCS64 contract for `hashbrown_cli::bytes_eq(ptrA, bsA.length, ptrB, bsB.length) -> bool`. -/
@[expose] def bytesEqSpec (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧
      rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = ptrB ∧
      rb.x3 = BitVec.ofNat 64 bsB.length ∧
      ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧
      bsA.length < 2 ^ 64 ∧
      ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧
      bsB.length < 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB
  post := fun _ rb' =>
    ⌜rb'.x0 = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB

#derive_abi_frames bytesEqSpec

private theorem bytes_eq_loop_v5 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (dqA dqB : Dfrac) :
    ∀ (bsA bsB : List (BitVec 8)) (ptrA ptrB : BitVec 64) (Frame : SepProp),
      bsA.length = bsB.length →
      ptrA.toNat + bsA.length ≤ 2 ^ 64 →
      bsA.length < 2 ^ 64 →
      ptrB.toNat + bsB.length ≤ 2 ^ 64 →
      (∀ r : BitVec 64, r = (if bsA == bsB then 1#64 else 0#64) →
        (Frame ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢ post [.int .w64 r]) →
      (Frame ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg cliBytesEq_l2 ab post tailPost (fun o _ => onExit o) 1
        [.int .w64 ptrA, .int .w64 (BitVec.ofNat 64 bsA.length), .int .w64 ptrB]
  | [], [], ptrA, ptrB, Frame, _, _, _, _, hret => by
    prog_steps
    exact hret _ (by decide)
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by cases hlen
  | a :: restA, b :: restB, ptrA, ptrB, Frame, hlen, hbndA, hltA, hbndB, hret => by
    have hlen' : restA.length = restB.length := Nat.succ.inj hlen
    have hne0 : BitVec.ofNat 64 (restA.length + 1) ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hltA
    have hsplitA := ptsTo_cons_eq ptrA dqA a restA hbndA
    have hsplitB := ptsTo_cons_eq ptrB dqB b restB hbndB
    prog_steps_block
    simp only [List.length_cons]
    prog_branch_false by simp [hne0]
    rw [hsplitA, hsplitB]
    prog_steps_block
    split
    · rename_i heq
      have hab : a = b := u8_eq_of_zext32_eq (by simpa using heq)
      subst hab
      rw [bv64_ofNat_succ_sub_one]
      have hret' : ∀ r : BitVec 64, r = (if restA == restB then 1#64 else 0#64) →
          ((Frame ∗ ptsTo ptrA dqA [a] ∗ ptsTo ptrB dqB [a]) ∗
            ptsTo (ptrA + 1#64) dqA restA ∗ ptsTo (ptrB + 1#64) dqB restB) ⊢ post [.int .w64 r] := by
        intro r hr
        have hcons : ((a :: restA) == (a :: restB)) = (restA == restB) := by
          change (a == a && (restA == restB)) = _; rw [beq_self_eq_true, Bool.true_and]
        refine Entails.trans ?_ (hret r (by rw [hcons]; exact hr))
        rw [hsplitA, hsplitB]; sep_perm
      refine Entails.trans ?_
        (bytes_eq_loop_v5 dqA dqB restA restB (ptrA + 1#64) (ptrB + 1#64)
          (Frame ∗ ptsTo ptrA dqA [a] ∗ ptsTo ptrB dqB [a])
          hlen' (ptr_add1_len_le hbndA) (by simp only [List.length_cons] at hltA; omega) (ptr_add1_len_le hbndB) hret')
      sep_perm
    · rename_i hneq
      have hab : a ≠ b := fun h => by subst h; simp at hneq
      prog_steps
      have hcons : ((a :: restA) == (b :: restB)) = false := by
        change (a == b && (restA == restB)) = false
        rw [beq_false_of_ne hab]; rfl
      refine Entails.trans ?_ (hret _ (by simp only [hcons, bne_iff_ne.mpr hne0, ↓reduceIte, Bool.false_eq_true]; rfl))
      rw [hsplitA, hsplitB]; sep_perm

/-- `bytesEqAtom` satisfies `bytesEqSpec`. -/
theorem bytes_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr bytesEqAtom.id) ctx (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  have hven : ctx ⊢ AtomVeneersLoaded bytesEqAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun _ hr => by cases hr
  refine abiCallOk_of_midFn_ext (ccTable := cliBytesEq_ccTable) 0 0 4 1 cliBytesEq_l2 [] 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptrA ∧ xs.getD 1 0#64 = BitVec.ofNat 64 bsA.length ∧
        xs.getD 2 0#64 = ptrB ∧ xs.getD 3 0#64 = BitVec.ofNat 64 bsB.length ∧
        ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧ bsA.length < 2 ^ 64 ∧
        ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧ bsB.length < 2 ^ 64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ => cliBytesEq_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2, x3] =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hbndA, hltA, hbndB, hltB⟩ => ?_
        rw [hx0, hx1, hx2, hx3]
        prog_inline; intro ab _
        prog_steps_block
        split
        · rename_i hne
          have hlen_ne : bsA.length ≠ bsB.length := fun h => by
            simp [h] at hne
          prog_steps
          refine pure_sepConj_intro_left ?_ Entails.rfl
          simp only [list_beq_false_of_length_ne hlen_ne]; rfl
        · rename_i heq
          have hlen : bsA.length = bsB.length := by
            have hbv : BitVec.ofNat 64 bsA.length = BitVec.ofNat 64 bsB.length :=
              Classical.byContradiction fun hne => heq (bne_iff_ne.mpr hne)
            have ht := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltB] at ht
            exact ht
          refine Entails.trans (by sep_perm :
              ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB ⊢
                emp ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
            (bytes_eq_loop_v5 dqA dqB bsA bsB ptrA ptrB emp hlen hbndA hltA hbndB
              fun r hr => by
                rw [emp_sepConj]
                exact pure_sepConj_intro_left hr Entails.rfl))

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eq"]
theorem bytes_eq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr bytesEqSym) ctx (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  rw [hpl.sym_bytes_eq]
  exact bytes_eq_atom_ok ptrA dqA bsA ptrB dqB bsB hcode

/-! ## 3. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`) -/

theorem stripBytePrefix_of_lt {pfx bs : List (BitVec 8)} (hlt : bs.length < pfx.length) :
    Pure.stripBytePrefix pfx bs = none := by
  induction pfx generalizing bs with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix]
      split
      · exact ih (by simp only [List.length_cons] at hlt; omega)
      · rfl

theorem stripBytePrefix_eq_if_take {pfx bs : List (BitVec 8)} (hle : pfx.length ≤ bs.length) :
    Pure.stripBytePrefix pfx bs =
      if bs.take pfx.length == pfx then some (bs.drop pfx.length) else none := by
  induction pfx generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => cases hle
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      have hle' : ps.length ≤ bs'.length := by simp only [List.length_cons] at hle; omega
      by_cases hpb : p = b
      · subst hpb
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih hle']
        have hbeq : ((p :: bs'.take ps.length) == (p :: ps)) = (bs'.take ps.length == ps) := by
          change (p == p && (bs'.take ps.length == ps)) = _
          rw [beq_self_eq_true, Bool.true_and]
        simp only [hbeq]
        rfl
      · have hbp : (b == p) = false := beq_false_of_ne (Ne.symm hpb)
        have hpb' : (p == b) = false := beq_false_of_ne hpb
        have hbeq : ((b :: bs'.take ps.length) == (p :: ps)) = false := by
          change (b == p && (bs'.take ps.length == ps)) = false
          rw [hbp]; rfl
        simp only [hpb', hbeq, Bool.false_eq_true, ↓reduceIte]

/-- AAPCS64 contract for `hashbrown_cli::strip_prefix(bsPtr, bs.length, pfxPtr, pfx.length) -> Option<&[u8]>`. -/
@[expose] def stripPrefixSpec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pfxPtr ∧
      rb.x3 = BitVec.ofNat 64 pfx.length ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧
      pfx.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx
  post := fun _ rb' =>
    ⌜match Pure.stripBytePrefix pfx bs with
      | some rest =>
        rb'.x0 = bsPtr + BitVec.ofNat 64 pfx.length ∧
        rb'.x0 ≠ 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 rest.length ∧
        rest = bs.drop pfx.length
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx

#derive_abi_frames stripPrefixSpec

/-- `stripPrefixAtom` satisfies `stripPrefixSpec`. -/
theorem strip_prefix_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr stripPrefixAtom.id) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  have hven : ctx ⊢ AtomVeneersLoaded stripPrefixAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [stripPrefixAtom, rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtom,
          List.mem_singleton] at hr
        subst hr; exact hpl.ven_strip_beq
  let callees : List (Arm64ExtCallee onExit ctx cliStripPrefix_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.atomAddr bytesEqAtom.id)
        (fun xs =>
          ⌜xs.getD 0 0#64 = bsPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 (bs.take pfx.length).length ∧
            xs.getD 2 0#64 = pfxPtr ∧ xs.getD 3 0#64 = BitVec.ofNat 64 pfx.length ∧
            bsPtr.toNat + (bs.take pfx.length).length ≤ 2 ^ 64 ∧ (bs.take pfx.length).length < 2 ^ 64 ∧
            pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧ pfx.length < 2 ^ 64⌝ ∗
          ptsTo bsPtr dqBs (bs.take pfx.length) ∗ ptsTo pfxPtr dqPfx pfx)
        (fun _ rs =>
          ⌜rs.getD 0 0#64 = (if bs.take pfx.length == pfx then 1#64 else 0#64)⌝ ∗
          ptsTo bsPtr dqBs (bs.take pfx.length) ∗ ptsTo pfxPtr dqPfx pfx)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        (bytes_eq_atom_ok bsPtr dqBs (bs.take pfx.length) pfxPtr dqPfx pfx hcode_beq) ]
  refine abiCallOk_of_midFn_ext (ccTable := cliStripPrefix_ccTable) 1 0 4 2 cliStripPrefix_l2
    callees 48
    (fun xs =>
      ⌜xs.getD 0 0#64 = bsPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 bs.length ∧
        xs.getD 2 0#64 = pfxPtr ∧ xs.getD 3 0#64 = BitVec.ofNat 64 pfx.length ∧
        bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧ pfx.length < 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs ∗ ptsTo pfxPtr dqPfx pfx)
    (fun _ rs =>
      ⌜match Pure.stripBytePrefix pfx bs with
        | some rest =>
          rs.getD 0 0#64 = bsPtr + BitVec.ofNat 64 pfx.length ∧
          rs.getD 0 0#64 ≠ 0#64 ∧
          rs.getD 1 0#64 = BitVec.ofNat 64 rest.length ∧
          rest = bs.drop pfx.length
        | none => rs.getD 0 0#64 = 0#64⌝ ∗
      ptsTo bsPtr dqBs bs ∗ ptsTo pfxPtr dqPfx pfx)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      cliStripPrefix_lowerSoundWith onExit pl ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 1 48 callees d.sym) hcode hven
        (by
          intro d hd
          simp only [cliStripPrefix_hints, List.mem_singleton] at hd
          subst hd; exact Nat.le_refl 0)
        (Arm64ExtCallee.lowerCallsBridge (pl := pl) (calleesDesc := cliStripPrefix_hints.callees)
          hEnvCalls (by
            intro d hd
            simp only [cliStripPrefix_hints, List.mem_singleton] at hd
            subst hd
            exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, callees, LinkPlacement.resolveTarget,
                LinkPlacement.targetBase, BitVec.add_zero]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2, x3] =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hbs_ne0, hbs_lt64, hpfx_bnd, hpfx_lt64⟩ => ?_
        rw [hx0, hx1, hx2, hx3]
        have hbs_lt : bs.length < 2 ^ 64 := by omega
        prog_inline; intro ab _
        prog_steps_block
        split
        · rename_i hlt
          have hlt' : bs.length < pfx.length := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hpfx_lt64] at hlt
            exact hlt
          prog_steps
          rw [stripBytePrefix_of_lt hlt']
          exact pure_sepConj_intro_left rfl Entails.rfl
        · rename_i hge
          have hle : pfx.length ≤ bs.length := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hpfx_lt64] at hge
            omega
          have htake_len : (bs.take pfx.length).length = pfx.length := by
            rw [List.length_take]; exact Nat.min_eq_left hle
          have hsplit_bs : ptsTo bsPtr dqBs bs =
              (ptsTo bsPtr dqBs (bs.take pfx.length) ∗
                ptsTo (bsPtr + BitVec.ofNat 64 pfx.length) dqBs (bs.drop pfx.length)) := by
            conv => lhs; rw [← List.take_append_drop pfx.length bs]
            rw [ptsTo_append (by rw [List.length_take, List.length_drop]; omega), htake_len]
          rw [hsplit_bs]
          prog_steps_block
          prog_ext_call! => r0
          · exact ⟨rfl, by rw [htake_len]; rfl, rfl, rfl, by omega, by omega, hpfx_bnd, hpfx_lt64⟩
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hret => ?_
          prog_steps_block
          split
          · rename_i hbit0
            have hfalse : (bs.take pfx.length == pfx) = false := by
              rw [show r0 = (if bs.take pfx.length == pfx then 1#64 else 0#64) from hret] at hbit0
              cases hc : (bs.take pfx.length == pfx)
              · rfl
              · rw [hc] at hbit0; simp at hbit0
            prog_steps
            rw [stripBytePrefix_eq_if_take hle, hfalse]
            simp only [matchGprList, Bool.false_eq_true, ↓reduceIte]
            exact pure_sepConj_intro_left rfl (by sep_perm)
          · rename_i hbit1
            have htrue : (bs.take pfx.length == pfx) = true := by
              rw [show r0 = (if bs.take pfx.length == pfx then 1#64 else 0#64) from hret] at hbit1
              cases hc : (bs.take pfx.length == pfx)
              · rw [hc] at hbit1; simp at hbit1
              · rfl
            prog_steps
            rw [stripBytePrefix_eq_if_take hle, htrue]
            simp only [matchGprList, ↓reduceIte]
            have hadd_ne0 : bsPtr + BitVec.ofNat 64 pfx.length ≠ 0#64 := by
              intro h0
              have ht := congrArg BitVec.toNat h0
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
                Nat.mod_eq_of_lt (by omega)] at ht
              have hbs_nz : bsPtr.toNat ≠ 0 := fun h => hbs_ne0 (BitVec.eq_of_toNat_eq h)
              change bsPtr.toNat + pfx.length = 0 at ht
              omega
            have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pfx.length =
                BitVec.ofNat 64 (bs.drop pfx.length).length := by
              apply BitVec.eq_of_toNat_eq
              have hle_bv : BitVec.ofNat 64 pfx.length ≤ BitVec.ofNat 64 bs.length := by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
                exact hle
              rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
                List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact pure_sepConj_intro_left ⟨rfl, hadd_ne0, hsub, trivial⟩ (by sep_perm))
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefix"]
theorem strip_prefix_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr stripPrefixSym) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  rw [hpl.sym_strip_prefix]
  exact strip_prefix_atom_ok bsPtr dqBs bs pfxPtr dqPfx pfx hpl hcode hcode_beq

/-! ## 4. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`) -/

/-- 32-byte indirect return slot layout for `Option<(&[u8], &[u8])>` written by `split_once_space`. -/
@[expose] def SplitOnceSlotOwn (outPtr bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  match res with
  | none =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToUninit (outPtr + 8#64) 24
  | some (lhs, rhs) =>
    ptsToU64 outPtr .full bsPtr ∗
    ptsTo (outPtr + 8#64) .full
      (leBytes64 (BitVec.ofNat 64 lhs.length) ++
        leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ∗
    ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 rhs.length)

/-- AAPCS64 contract for `hashbrown_cli::split_once_space(bsPtr, bs.length)` writing to `[x8]`. -/
@[expose] def splitOnceSpaceSpec (outPtr bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x8 = outPtr ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo bsPtr dqBs bs ∗
    SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs)

#derive_abi_frames splitOnceSpaceSpec

theorem splitFirstByte_of_prefix_not_mem (sep : BitVec 8) :
    ∀ (pre suf : List (BitVec 8)),
      sep ∉ pre →
      Pure.splitFirstByte sep (pre ++ suf) =
        (Pure.splitFirstByte sep suf).map (fun p => (pre ++ p.1, p.2))
  | [], suf, _hnot => by
    dsimp only [List.nil_append]
    cases Pure.splitFirstByte sep suf <;> rfl
  | p :: ps, suf, hnot => by
    have hp : p ≠ sep := fun h => hnot (h ▸ List.Mem.head ps)
    have hps : sep ∉ ps := fun h => hnot (List.Mem.tail p h)
    dsimp only [List.cons_append, Pure.splitFirstByte]
    simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
    rw [splitFirstByte_of_prefix_not_mem sep ps suf hps]
    cases Pure.splitFirstByte sep suf <;> rfl

private theorem mvn_add_rest_len {p r : Nat} (hlt : p + 1 + r < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 p) + BitVec.ofNat 64 (p + 1 + r) = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  have hp : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpr : (BitVec.ofNat 64 (p + 1 + r)).toNat = p + 1 + r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hr : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnot : (~~~(BitVec.ofNat 64 p)).toNat = 2 ^ 64 - 1 - p := by
    rw [BitVec.toNat_not, hp]
  rw [BitVec.toNat_add, hnot, hpr, hr]
  have hsum : 2 ^ 64 - 1 - p + (p + 1 + r) = 2 ^ 64 + r := by omega
  rw [hsum, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem splitOnceSlotOwn_some_of_four (outPtr bsPtr : BitVec 64)
    (lhs rhs : List (BitVec 8)) :
    (ptsTo outPtr .full (leBytes64 bsPtr) ∗
      ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 lhs.length)) ∗
      ptsTo (outPtr + 16#64) .full (leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ∗
      ptsTo (outPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rhs.length))) ⊢
      SplitOnceSlotOwn outPtr bsPtr (some (lhs, rhs)) := by
  dsimp only [SplitOnceSlotOwn, ptsToU64]
  have hmerge :
      (ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 lhs.length)) ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)))) =
      ptsTo (outPtr + 8#64) .full
        (leBytes64 (BitVec.ofNat 64 lhs.length) ++
          leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    have h16 : (outPtr + 8#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lhs.length)).length =
        outPtr + 16#64 := by
      change (outPtr + 8#64) + 8#64 = outPtr + 16#64
      rw [BitVec.add_assoc]; rfl
    rw [h16]
  rw [← hmerge]
  sep_perm

private theorem split_once_space_loop_v5 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) :
    ∀ (suf pre : List (BitVec 8)),
      suf ≠ [] →
      0x20#8 ∉ pre →
      bsPtr.toNat + (pre ++ suf).length < 2 ^ 64 →
      ((ptsTo bsPtr dqBs (pre ++ suf) ∗
        SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 (pre ++ suf))) ⊢ post []) →
      (ptsTo bsPtr dqBs pre ∗
        ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs suf ∗
        ptsToUninit outPtr 32) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg cliSplitOnceSpace_l2 ab post tailPost (fun o _ => onExit o) 2
        [.int .w64 outPtr, .int .w64 bsPtr,
          .int .w64 (BitVec.ofNat 64 (pre ++ suf).length), .int .w64 (BitVec.ofNat 64 pre.length)]
  | [], _, hne, _, _, _ => absurd rfl hne
  | b :: rest, pre, _, hnot, hbnd, hret => by
    have hlen_tot : (pre ++ b :: rest).length = pre.length + 1 + rest.length := by
      rw [List.length_append, List.length_cons]; omega
    have hbnd_suf : (bsPtr + BitVec.ofNat 64 pre.length).toNat + (b :: rest).length ≤ 2 ^ 64 := by
      have hp_lt : pre.length < 2 ^ 64 := by omega
      have hadd : (bsPtr + BitVec.ofNat 64 pre.length).toNat = bsPtr.toNat + pre.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt,
          Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_cons]; omega
    have hsplit_suf := ptsTo_cons_eq (bsPtr + BitVec.ofNat 64 pre.length) dqBs b rest hbnd_suf
    have hmerge_all :
        (ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b] ∗
          ptsTo ((bsPtr + BitVec.ofNat 64 pre.length) + 1#64) dqBs rest) ⊢
        ptsTo bsPtr dqBs (pre ++ b :: rest) := by
      have h1 : (ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b] ∗
          ptsTo ((bsPtr + BitVec.ofNat 64 pre.length) + 1#64) dqBs rest) =
          ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs (b :: rest) := hsplit_suf.symm
      rw [h1, ← ptsTo_append (by simp only [List.length_cons]; omega)]
      exact Entails.rfl
    rw [hsplit_suf]
    prog_steps_block
    split
    · rename_i hsp
      have hb_eq : b = 0x20#8 := u8_eq_of_zext32_eq (by simpa using hsp)
      have hpre_lt : pre.length < 2 ^ 64 := by omega
      have htot_lt : (pre ++ b :: rest).length < 2 ^ 64 := by omega
      prog_steps_block
      prog_branch
      prog_steps_block
      prog_branch
      rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 16) (by decide)]
      rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 8) (by decide)]
      rw [ptsToUninit_add (addr := outPtr + 16#64) (m := 8) (n := 8) (by decide)]
      have h24 : (outPtr + 16#64) + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
      rw [h24]
      prog_steps
      have hsp_eq : Pure.splitFirstByte 0x20#8 (pre ++ b :: rest) = some (pre, rest) := by
        rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre (b :: rest) hnot, hb_eq]
        simp only [Pure.splitFirstByte, beq_self_eq_true, ↓reduceIte, Option.map_some,
          List.append_nil]
      have hptr_rhs : (bsPtr + BitVec.ofNat 64 pre.length) + 1#64 =
          bsPtr + BitVec.ofNat 64 (pre.length + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hlen_rhs : ~~~BitVec.ofNat 64 pre.length +
          BitVec.ofNat 64 (pre ++ b :: rest).length = BitVec.ofNat 64 rest.length := by
        rw [hlen_tot]; exact mvn_add_rest_len (by omega)
      rw [hlen_rhs, hptr_rhs]
      dsimp only [Val.encodeLE]
      refine Entails.trans ?_ hret
      rw [hsp_eq]
      refine Entails.trans ?_ (sepConj_mono hmerge_all (splitOnceSlotOwn_some_of_four outPtr bsPtr pre rest))
      rw [hptr_rhs]; sep_perm
    · rename_i hsp_ne
      have hb_ne : b ≠ 0x20#8 := fun h => by subst h; simp at hsp_ne
      prog_steps_block
      have hidx_succ : BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre.length + 1) := by
        rw [BitVec.ofNat_add]
      have htot_lt : (pre ++ b :: rest).length < 2 ^ 64 := by omega
      have hsucc_lt : pre.length + 1 < 2 ^ 64 := by omega
      split
      · rename_i hne
        have hbv_ne : BitVec.ofNat 64 (pre ++ b :: rest).length ≠ BitVec.ofNat 64 pre.length + 1#64 :=
          bne_iff_ne.mp hne
        cases rest with
        | nil =>
          exfalso
          simp only [List.length_nil, Nat.add_zero] at hlen_tot
          apply hbv_ne; rw [hidx_succ, hlen_tot]
        | cons b' rest' =>
          have hpre'_len : (pre ++ [b]).length = pre.length + 1 := by
            rw [List.length_append, List.length_singleton]
          have hpre'_assoc : (pre ++ [b]) ++ (b' :: rest') = pre ++ b :: b' :: rest' := by
            rw [List.append_assoc, List.singleton_append]
          have hpre'_not : 0x20#8 ∉ pre ++ [b] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hnot, Ne.symm hb_ne⟩
          have hptr_next : (bsPtr + BitVec.ofNat 64 pre.length) + 1#64 =
              bsPtr + BitVec.ofNat 64 (pre ++ [b]).length := by
            rw [hpre'_len, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmerge_pre : (ptsTo bsPtr dqBs pre ∗ ptsTo (bsPtr + BitVec.ofNat 64 pre.length) dqBs [b]) =
              ptsTo bsPtr dqBs (pre ++ [b]) :=
            (ptsTo_append (by simp only [List.length_singleton]; omega)).symm
          rw [hidx_succ, ← hpre'_len, ← hpre'_assoc]
          refine Entails.trans ?_
            (split_once_space_loop_v5 outPtr bsPtr dqBs (b' :: rest') (pre ++ [b])
              (List.cons_ne_nil _ _) hpre'_not (by rw [hpre'_assoc]; exact hbnd)
              (by rw [hpre'_assoc]; exact hret))
          rw [← hmerge_pre, ← hptr_next]; sep_perm
      · rename_i hne_f
        have hbv_eq : BitVec.ofNat 64 (pre ++ b :: rest).length = BitVec.ofNat 64 pre.length + 1#64 :=
          Classical.byContradiction fun hne => hne_f (bne_iff_ne.mpr hne)
        have hrest_nil : rest = [] := by
          rw [hidx_succ] at hbv_eq
          have ht := congrArg BitVec.toNat hbv_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsucc_lt] at ht
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest_nil
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)]
        prog_steps
        dsimp only [Val.encodeLE]
        have hsp_none : Pure.splitFirstByte 0x20#8 (pre ++ [b]) = none := by
          rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre [b] hnot]
          dsimp only [Pure.splitFirstByte]
          rw [beq_false_of_ne hb_ne]; rfl
        refine Entails.trans ?_ hret
        rw [hsp_none]
        dsimp only [SplitOnceSlotOwn, ptsToU64]
        refine Entails.trans ?_ (sepConj_mono hmerge_all Entails.rfl)
        rw [ptsTo_nil]; sep_perm

/-- `splitOnceSpaceAtom` satisfies `splitOnceSpaceSpec`. -/
theorem split_once_space_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.atomAddr splitOnceSpaceAtom.id) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  have hven : ctx ⊢ AtomVeneersLoaded splitOnceSpaceAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun _ hr => by cases hr
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := cliSplitOnceSpace_ccTable)
    (cc := cliSplitOnceSpace_cc) 0 0 2 cliSplitOnceSpace_l2 [] 0
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = bsPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 bs.length ∧
        sret = outPtr ∧ bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs ∗ ptsToUninit outPtr 32)
    (fun _ _ =>
      ptsTo bsPtr dqBs bs ∗ SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs))
    (fun rb => by
      dsimp only [splitOnceSpaceSpec, aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; exact Entails.rfl)
    (fun rb rb' => by
      dsimp only [splitOnceSpaceSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ _ => cliSplitOnceSpace_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun sret xs hLen => by
      match xs with
      | [x0, x1] =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, _hbs_ne0, hbs_lt64, _hout_al, _hout_bnd⟩ => ?_
        rw [hx0, hx1, hsret]
        prog_inline; intro ab _
        prog_steps_block
        cases bs with
        | nil =>
          simp only [List.length_nil]
          prog_branch
          rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)]
          prog_steps
          dsimp only [matchGprList, Pure.splitFirstByte, SplitOnceSlotOwn, ptsToU64, Val.encodeLE]
          sep_perm
        | cons b rest =>
          have hne0 : BitVec.ofNat 64 (b :: rest).length ≠ 0#64 :=
            bv64_ofNat_ne_zero (Nat.succ_pos _) (by omega)
          prog_branch_false by exact beq_false_of_ne hne0
          prog_steps_block
          refine Entails.trans ?_
            (split_once_space_loop_v5 outPtr bsPtr dqBs (b :: rest) []
              (List.cons_ne_nil _ _) List.not_mem_nil hbs_lt64
              (by dsimp only [List.nil_append, matchGprList]; exact Entails.rfl))
          rw [ptsTo_nil, show bsPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length = bsPtr from
            BitVec.add_zero bsPtr]
          sep_perm)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_space"]
theorem split_once_space_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.symAddr splitOnceSpaceSym) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  rw [hpl.sym_split_once_space]
  exact split_once_space_atom_ok outPtr bsPtr dqBs bs hcode

/-! ## 5. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`) -/

private def decimalStep (acc : Nat) (b : BitVec 8) : Option Nat :=
  if 0x30#8 ≤ b && b ≤ 0x39#8 then
    some (acc * 10 + (b.toNat - 0x30))
  else none

private def parseDecimalLoop (acc : BitVec 64) : List (BitVec 8) → Option (BitVec 64)
  | [] => some acc
  | b :: rest =>
    if 0x30#8 ≤ b && b ≤ 0x39#8 then
      let next := acc.toNat * 10 + (b.toNat - 0x30)
      if next < 2 ^ 64 then
        parseDecimalLoop (BitVec.ofNat 64 next) rest
      else none
    else none

private theorem foldlM_decimalStep_ge (acc : Nat) (rest : List (BitVec 8)) :
    ∀ {n : Nat}, List.foldlM decimalStep acc rest = some n → acc ≤ n := by
  induction rest generalizing acc with
  | nil =>
    intro n h
    injection h with h'
    omega
  | cons b rest' ih =>
    intro n h
    change (decimalStep acc b >>= fun y => List.foldlM decimalStep y rest') = some n at h
    unfold decimalStep at h
    split at h
    · change List.foldlM decimalStep (acc * 10 + (b.toNat - 0x30)) rest' = some n at h
      have hge := ih _ h
      omega
    · cases h

private theorem parseDecimalLoop_eq_foldlM (acc : BitVec 64) (rest : List (BitVec 8)) :
    (match List.foldlM decimalStep acc.toNat rest with
     | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
     | none => none) = parseDecimalLoop acc rest := by
  induction rest generalizing acc with
  | nil =>
    change (if acc.toNat < 2 ^ 64 then some (BitVec.ofNat 64 acc.toNat) else none) = some acc
    simp only [acc.isLt, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | cons b rest' ih =>
    dsimp only [parseDecimalLoop]
    change (match (decimalStep acc.toNat b >>= fun y => List.foldlM decimalStep y rest') with
            | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
            | none => none) = _
    unfold decimalStep
    by_cases hdig : (0x30#8 ≤ b && b ≤ 0x39#8) = true
    · simp only [hdig, ↓reduceIte]
      change (match List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
              | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
              | none => none) = _
      by_cases hlt : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64
      · simp only [hlt, ↓reduceIte]
        have hmod : (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))).toNat =
            acc.toNat * 10 + (b.toNat - 0x30) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [← ih (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))), hmod]
      · simp only [hlt, ↓reduceIte]
        cases hfm : List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
        | none => rfl
        | some n =>
          have hge := foldlM_decimalStep_ge _ _ hfm
          have hnot : ¬ n < 2 ^ 64 := by omega
          simp only [hnot, ↓reduceIte]
    · have hdig_f : (0x30#8 ≤ b && b ≤ 0x39#8) = false :=
        Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem parseDecimalU64_cons_eq_loop (b : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.parseDecimalU64 (b :: rest) = parseDecimalLoop 0#64 (b :: rest) := by
  unfold Arm64.parseDecimalU64 Arm64.parseDecimalUInt Arm64.parseDecimalNat
  dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact parseDecimalLoop_eq_foldlM 0#64 (b :: rest)

private theorem subDigit32_toNat (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - 0x30#32).toNat = (b.toNat + (2 ^ 32 - 48)) % 2 ^ 32 := by
  have hb32 : b.toNat < 2 ^ 32 := by have := b.isLt; omega
  rw [BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hb32, show (0x30#32).toNat = 48 from rfl, Nat.add_comm (2 ^ 32 - 48)]

private theorem isDigit_false_of_gt9 (b : BitVec 8)
    (hhi : 9 < (BitVec.zeroExtend 32 b - 0x30#32).toNat) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = false := by
  rw [subDigit32_toNat] at hhi
  have hb256 : b.toNat < 256 := b.isLt
  apply Bool.eq_false_iff.mpr
  intro hboth
  rcases Bool.and_eq_true_iff.mp hboth with ⟨hle1, hle2⟩
  have h1 : 0x30 ≤ b.toNat := by simpa [BitVec.le_def] using hle1
  have h2 : b.toNat ≤ 0x39 := by simpa [BitVec.le_def] using hle2
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hhi
  omega

private theorem isDigit_true_and_uxtb_of_le9 (b : BitVec 8)
    (hle9 : (BitVec.zeroExtend 32 b - 0x30#32).toNat ≤ 9) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = true ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 8
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 0x30#32)))).toNat = b.toNat - 0x30 := by
  rw [subDigit32_toNat] at hle9
  have hb256 : b.toNat < 256 := b.isLt
  have hge30 : 0x30 ≤ b.toNat := by
    apply Classical.byContradiction
    intro hlt30
    have hlt : b.toNat + (2 ^ 32 - 48) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hle9
    omega
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hle9
  have hle39 : b.toNat ≤ 0x39 := by omega
  refine ⟨?_, ?_⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa [BitVec.le_def] using hge30, by simpa [BitVec.le_def] using hle39⟩
  · have hd32 : (BitVec.zeroExtend 32 b - 0x30#32).toNat = b.toNat - 48 := by
      rw [subDigit32_toNat, hsum, hmod]
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hd32,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mul10_shift_toNat_of_lt (acc : BitVec 64) (hlt : acc.toNat * 10 < 2 ^ 64) :
    (((acc + (acc <<< 2)) <<< 1)).toNat = acc.toNat * 10 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hsh2 : acc.toNat <<< 2 = acc.toNat * 4 := Nat.shiftLeft_eq acc.toNat 2
  have h4 : acc.toNat * 4 < 2 ^ 64 := by omega
  have h5 : acc.toNat + acc.toNat * 4 < 2 ^ 64 := by omega
  rw [hsh2, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.shiftLeft_eq]
  have h10 : (acc.toNat + acc.toNat * 4) * 2 ^ 1 = acc.toNat * 10 := by omega
  rw [h10, Nat.mod_eq_of_lt hlt]

/-- AAPCS64 contract for `hashbrown_cli::parse_decimal_u64(bsPtr, bs.length) -> Option<u64>`. -/
@[expose] def parseDecimalU64Spec (bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs
  post := fun _ rb' =>
    ⌜match Arm64.parseDecimalU64 bs with
      | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs

#derive_abi_frames parseDecimalU64Spec

private theorem parse_decimal_u64_loop_v5 {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (dqBs : Dfrac) :
    ∀ (bs : List (BitVec 8)) (ptr acc : BitVec 64) (Frame : SepProp),
      ptr.toNat + bs.length ≤ 2 ^ 64 →
      bs.length < 2 ^ 64 →
      (∀ r0 r1 : BitVec 64,
        (match parseDecimalLoop acc bs with
          | some v => r0 = 1#64 ∧ r1 = v
          | none => r0 = 0#64) →
        (Frame ∗ ptsTo ptr dqBs bs) ⊢ post [.int .w64 r0, .int .w64 r1]) →
      (Frame ∗ ptsTo ptr dqBs bs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg cliParseDecimalU64_l2 ab post tailPost (fun o _ => onExit o) 2
        [.int .w64 ptr, .int .w64 acc, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 10#64]
  | [], ptr, acc, Frame, _, _, hret => by
    prog_steps
    exact hret _ _ ⟨by decide, rfl⟩
  | b :: rest, ptr, acc, Frame, hbnd, hlt, hret => by
    have hlt' : rest.length + 1 < 2 ^ 64 := hlt
    have hne0 : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 :=
      bv64_ofNat_ne_zero (Nat.succ_pos _) hlt'
    have hsplit := ptsTo_cons_eq ptr dqBs b rest hbnd
    prog_steps_block
    simp only [List.length_cons]
    prog_branch_false by simp [hne0]
    rw [hsplit]
    prog_steps_block
    split
    · rename_i hhi
      have hhi' : 9 < (BitVec.zeroExtend 32 b - 0x30#32).toNat := by
        simpa [BitVec.ult] using hhi
      have hndig := isDigit_false_of_gt9 b hhi'
      prog_steps
      refine Entails.trans ?_ (hret _ _ (by
        dsimp only [parseDecimalLoop]; simp only [hndig, Bool.false_eq_true, ↓reduceIte]))
      rw [hsplit]; sep_perm
    · rename_i hle
      have hle9 : (BitVec.zeroExtend 32 b - 0x30#32).toNat ≤ 9 := by
        have h' : ¬(9 < (BitVec.zeroExtend 32 b - 0x30#32).toNat) := by
          simpa [BitVec.ult] using hle
        omega
      obtain ⟨hdig, huxtb⟩ := isDigit_true_and_uxtb_of_le9 b hle9
      prog_steps_block
      split
      · rename_i hmul
        -- No multiplication overflow (`evalBinOp .mulhU acc 10 = 0`)
        have hmul_lt : acc.toNat * 10 < 2 ^ 64 := by
          have h0 : (0#64 : BitVec 64) = evalBinOp .mulhU .w64 acc 10#64 := beq_iff_eq.mp hmul
          have ht := congrArg BitVec.toNat h0.symm
          change (BitVec.ofNat 64 (acc.toNat * 10 / 2 ^ 64)).toNat = 0 at ht
          have hlt64 : acc.toNat * 10 / 2 ^ 64 < 2 ^ 64 := by
            have := acc.isLt; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht
          omega
        have hmul10_nat := mul10_shift_toNat_of_lt acc hmul_lt
        have hsub8_nat : (BitVec.zeroExtend 64 (b - 48#8)).toNat = b.toNat - 48 := by
          have hb48 : 48 ≤ b.toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at hdig
            exact hdig.1
          have hblt : b.toNat < 256 := b.isLt
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub]
          change (256 - 48 + b.toNat) % 256 = b.toNat - 48
          omega
        have hsub_eq : BitVec.zeroExtend 64
            (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 48#32))) =
            BitVec.zeroExtend 64 (b - 48#8) := by
          apply BitVec.eq_of_toNat_eq; rw [huxtb, hsub8_nat]
        prog_branch_false by decide
        prog_steps_block
        split
        · rename_i hadd
          have hnext_lt : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by
            rw [hsub_eq] at hadd
            have hovf : evalOvfPred .addU .w64 ((acc + acc <<< 2) <<< 1) (BitVec.zeroExtend 64 (b - 48#8)) = false := by
              cases hc : evalOvfPred .addU .w64 ((acc + acc <<< 2) <<< 1) (BitVec.zeroExtend 64 (b - 48#8))
              · rfl
              · exfalso; rw [hc] at hadd; simp at hadd
            change decide (2 ^ 64 ≤ ((acc + acc <<< 2) <<< 1).toNat + (BitVec.zeroExtend 64 (b - 48#8)).toNat) = false at hovf
            rw [hmul10_nat, hsub8_nat, decide_eq_false_iff_not] at hovf
            omega
          have hnext_eq :
              (((acc + (acc <<< 2)) <<< 1) + BitVec.zeroExtend 64 (b - 48#8)) =
              BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hmul10_nat, hsub8_nat,
              Nat.mod_eq_of_lt hnext_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt]
          rw [bv64_ofNat_succ_sub_one, hsub_eq, hnext_eq]
          have hret' : ∀ r0 r1 : BitVec 64,
              (match parseDecimalLoop (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))) rest with
                | some v => r0 = 1#64 ∧ r1 = v
                | none => r0 = 0#64) →
              ((Frame ∗ ptsTo ptr dqBs [b]) ∗ ptsTo (ptr + 1#64) dqBs rest) ⊢
                post [.int .w64 r0, .int .w64 r1] := by
            intro r0 r1 hr
            refine Entails.trans ?_ (hret r0 r1 (by
              dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnext_lt]; exact hr))
            rw [hsplit]; sep_perm
          refine Entails.trans ?_
            (parse_decimal_u64_loop_v5 dqBs rest (ptr + 1#64)
              (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30)))
              (Frame ∗ ptsTo ptr dqBs [b]) (ptr_add1_len_le hbnd) (by omega) hret')
          sep_perm
        · rename_i hadd
          have hnot_next : ¬ acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by
            rw [hsub_eq] at hadd
            have hovf : evalOvfPred .addU .w64 ((acc + acc <<< 2) <<< 1) (BitVec.zeroExtend 64 (b - 48#8)) = true := by
              cases hc : evalOvfPred .addU .w64 ((acc + acc <<< 2) <<< 1) (BitVec.zeroExtend 64 (b - 48#8))
              · exfalso; rw [hc] at hadd; simp at hadd
              · rfl
            change decide (2 ^ 64 ≤ ((acc + acc <<< 2) <<< 1).toNat + (BitVec.zeroExtend 64 (b - 48#8)).toNat) = true at hovf
            rw [hmul10_nat, hsub8_nat, decide_eq_true_eq] at hovf
            omega
          prog_branch
          prog_steps
          refine Entails.trans ?_ (hret _ _ (by
            dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnot_next]))
          rw [hsplit]; sep_perm
      · rename_i hmul
        -- Multiplication overflow (`evalBinOp .mulhU acc 10 ≠ 0`)
        have hge64 : ¬ acc.toNat * 10 < 2 ^ 64 := by
          intro hlt64
          apply hmul
          have h0 : evalBinOp .mulhU .w64 acc 10#64 = 0#64 := by
            change BitVec.ofNat 64 (acc.toNat * 10 / 2 ^ 64) = 0#64
            rw [Nat.div_eq_of_lt hlt64]
          rw [h0]; rfl
        have hnot_next : ¬ acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64 := by omega
        prog_branch_true by decide
        prog_steps
        refine Entails.trans ?_ (hret _ _ (by
          dsimp only [parseDecimalLoop]; simp only [hdig, ↓reduceIte, hnot_next]))
        rw [hsplit]; sep_perm

/-- `parseDecimalU64Atom` satisfies `parseDecimalU64Spec`. -/
theorem parse_decimal_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.atomAddr parseDecimalU64Atom.id) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  have hven : ctx ⊢ AtomVeneersLoaded parseDecimalU64Atom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun _ hr => by cases hr
  refine abiCallOk_of_midFn_ext (ccTable := cliParseDecimalU64_ccTable) 0 0 2 2
    cliParseDecimalU64_l2 [] 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = bsPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 bs.length ∧
        bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
      ptsTo bsPtr dqBs bs)
    (fun _ rs =>
      ⌜match Arm64.parseDecimalU64 bs with
        | some v => rs.getD 0 0#64 = 1#64 ∧ rs.getD 1 0#64 = v
        | none => rs.getD 0 0#64 = 0#64⌝ ∗
      ptsTo bsPtr dqBs bs)
    (fun rb => by
      dsimp only [parseDecimalU64Spec, aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; exact Entails.rfl)
    (fun rb rb' => by
      dsimp only [parseDecimalU64Spec, aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; exact Entails.rfl)
    (fun envCtx _ _ _ _ => cliParseDecimalU64_lowerSoundWith onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs with
      | [x0, x1] =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd, hlt⟩ => ?_
        rw [hx0, hx1]
        prog_inline; intro ab _
        prog_steps_block
        cases bs with
        | nil =>
          simp only [List.length_nil]
          prog_branch
          prog_steps
          exact pure_sepConj_intro_left rfl Entails.rfl
        | cons b rest =>
          have hne0 : BitVec.ofNat 64 (b :: rest).length ≠ 0#64 :=
            bv64_ofNat_ne_zero (Nat.succ_pos _) hlt
          prog_branch_false by exact beq_false_of_ne hne0
          prog_steps_block
          refine Entails.trans (by sep_perm :
              ptsTo bsPtr dqBs (b :: rest) ⊢ emp ∗ ptsTo bsPtr dqBs (b :: rest))
            (parse_decimal_u64_loop_v5 dqBs (b :: rest) bsPtr 0#64 emp hbnd hlt
              fun r0 r1 hr => by
                rw [parseDecimalU64_cons_eq_loop, emp_sepConj]
                exact pure_sepConj_intro_left hr Entails.rfl))

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64"]
theorem parse_decimal_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.symAddr parseDecimalU64Sym) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  rw [hpl.sym_parse_decimal_u64]
  exact parse_decimal_u64_atom_ok bsPtr dqBs bs hcode

/-! ## 6. `parse_command` (`parseCommandAtom`, `@[fn_spec]`) -/

/-- 24-byte indirect return slot layout for `Option<PureCliCmd>` written by `parse_command`. -/
@[expose] def CliCmdSlotOwn (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd) : SepProp :=
  match cmd with
  | some (.insert k v) =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToU64 (outPtr + 16#64) .full v
  | some (.get k) =>
    ptsToU64 outPtr .full 1#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.remove k) =>
    ptsToU64 outPtr .full 2#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.contains k) =>
    ptsToU64 outPtr .full 3#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.withCapacity cap) =>
    ptsToU64 outPtr .full 4#64 ∗
    ptsToU64 (outPtr + 8#64) .full cap ∗
    ptsToUninit (outPtr + 16#64) 8
  | some .len =>
    ptsToU64 outPtr .full 5#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .isEmpty =>
    ptsToU64 outPtr .full 6#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .clear =>
    ptsToU64 outPtr .full 7#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | none =>
    ptsToU64 outPtr .full 0xffffffffffffffff#64 ∗
    ptsToUninit (outPtr + 8#64) 16

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-- Reclaim any `CliCmdSlotOwn outPtr cmd` back to `ptsToUninit outPtr 24` inside `Reaches`. -/
theorem reaches_reclaim_cliCmdSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd)
    (hperm : P ⊢ CliCmdSlotOwn outPtr cmd ∗ R)
    (h : Reaches onExit pc (ptsToUninit outPtr 24 ∗ R) post) :
    Reaches onExit pc P post := by
  have h8_16 : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16) :=
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)
  have h8_8 : ptsToUninit (outPtr + 8#64) 16 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
    have hadd : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
  refine Reaches.mono_pre hperm ?_
  cases cmd with
  | none =>
    dsimp only [CliCmdSlotOwn]; unfold ptsToU64
    refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
    refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel
  | some c =>
    cases c with
    | insert k v =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 16#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | get k | remove k | contains k | withCapacity k =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | len | isEmpty | clear =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel

/-- AAPCS64 contract for `hashbrown_cli::parse_command(linePtr, line.length)` writing to `[x8]`. -/
@[expose] def parseCommandSpec (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = linePtr ∧
      rb.x1 = BitVec.ofNat 64 line.length ∧
      rb.x8 = outPtr ∧
      linePtr ≠ 0#64 ∧
      linePtr.toNat + line.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo linePtr dqLine line ∗
    ptsToUninit outPtr 24
  post := fun _ _ =>
    ptsTo linePtr dqLine line ∗
    CliCmdSlotOwn outPtr (Pure.parseCliCommand line)

#derive_abi_frames parseCommandSpec

private def parseFromLen (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  if line == lenCmdAtom.bytes then some .len
  else if line == isEmptyCmdAtom.bytes then some .isEmpty
  else if line == clearCmdAtom.bytes then some .clear
  else none

private def parseFromWithCap (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | some rest =>
    match Arm64.parseDecimalU64 rest with
    | some cap => if cap.toNat ≤ Pure.PureMaxWithCapacity then some (.withCapacity cap) else none
    | none => none
  | none => parseFromLen line

private def parseFromContains (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix containsPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .contains
  | none => parseFromWithCap line

private def parseFromGet (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix getPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .get
  | none => parseFromContains line

private def parseFromRemove (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix removePfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .remove
  | none => parseFromGet line

private theorem parseCliCommand_of_insert_some {line rest : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = some rest) :
    Pure.parseCliCommand line =
      match Pure.splitFirstByte 0x20#8 rest with
      | none => none
      | some (ks, vs) =>
        match Arm64.parseDecimalU64 ks with
        | none => none
        | some k =>
          match Arm64.parseDecimalU64 vs with
          | none => none
          | some v => some (.insert k v) := by
  have hpfx : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  unfold Pure.parseCliCommand
  rw [hpfx, h]
  simp only [Option.bind_eq_bind]
  cases hsp : Pure.splitFirstByte 0x20#8 rest with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ks, vs⟩
    simp only [Option.bind_some]
    cases hpk : Arm64.parseDecimalU64 ks with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      cases hpv : Arm64.parseDecimalU64 vs <;> rfl

private theorem parseCliCommand_of_insert_none {line : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = none) :
    Pure.parseCliCommand line = parseFromRemove line := by
  have hi : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  have hr : bytesOfString "remove " = removePfxAtom.bytes := rfl
  have hg : bytesOfString "get " = getPfxAtom.bytes := rfl
  have hc : bytesOfString "contains " = containsPfxAtom.bytes := rfl
  have hw : bytesOfString "with_capacity " = withCapPfxAtom.bytes := rfl
  have hl : bytesOfString "len" = lenCmdAtom.bytes := rfl
  have he : bytesOfString "is_empty" = isEmptyCmdAtom.bytes := rfl
  have hcl : bytesOfString "clear" = clearCmdAtom.bytes := rfl
  unfold Pure.parseCliCommand parseFromRemove parseFromGet parseFromContains parseFromWithCap parseFromLen
  rw [hi, hr, hg, hc, hw, hl, he, hcl, h]
  cases hrem : Pure.stripBytePrefix removePfxAtom.bytes line with
  | some r =>
    dsimp only [Option.bind_eq_bind]
    cases Arm64.parseDecimalU64 r <;> rfl
  | none =>
    cases hget : Pure.stripBytePrefix getPfxAtom.bytes line with
    | some r =>
      dsimp only [Option.bind_eq_bind]
      cases Arm64.parseDecimalU64 r <;> rfl
    | none =>
      cases hcon : Pure.stripBytePrefix containsPfxAtom.bytes line with
      | some r =>
        dsimp only [Option.bind_eq_bind]
        cases Arm64.parseDecimalU64 r <;> rfl
      | none =>
        cases hwc : Pure.stripBytePrefix withCapPfxAtom.bytes line with
        | some r =>
          dsimp only [Option.bind_eq_bind]
          cases hpr : Arm64.parseDecimalU64 r with
          | none => rfl
          | some cap =>
            dsimp only [Option.bind_some, guard]
            by_cases hle : cap.toNat ≤ Pure.PureMaxWithCapacity <;> simp only [hle, ↓reduceIte] <;> rfl
        | none =>
          cases line == lenCmdAtom.bytes <;> cases line == isEmptyCmdAtom.bytes <;>
            cases line == clearCmdAtom.bytes <;> rfl

private theorem ptr_add_pfx_bounds {linePtr : BitVec 64} {pfx rest line : List (BitVec 8)}
    (hline : line = pfx ++ rest) (hbnd : linePtr.toNat + line.length < 2 ^ 64) :
    (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length < 2 ^ 64 ∧
      (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length ≤ 2 ^ 64 ∧
      rest.length < 2 ^ 64 := by
  have hlen : line.length = pfx.length + rest.length := by rw [hline, List.length_append]
  have hpfx_lt : pfx.length < 2 ^ 64 := by omega
  have hpfx_sum : linePtr.toNat + pfx.length < 2 ^ 64 := by omega
  have hadd : (linePtr + BitVec.ofNat 64 pfx.length).toNat = linePtr.toNat + pfx.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt, Nat.mod_eq_of_lt hpfx_sum]
  exact ⟨by omega, by omega, by omega⟩

private theorem stripBytePrefix_eq_append {pfx bs rest : List (BitVec 8)}
    (h : Pure.stripBytePrefix pfx bs = some rest) : bs = pfx ++ rest := by
  by_cases hlt : bs.length < pfx.length
  · rw [stripBytePrefix_of_lt hlt] at h; cases h
  · have hle : pfx.length ≤ bs.length := Nat.not_lt.mp hlt
    rw [stripBytePrefix_eq_if_take hle] at h
    split at h
    · next htk =>
      injection h with hrest
      have htake_eq : bs.take pfx.length = pfx := beq_iff_eq.mp htk
      rw [← hrest]
      conv => lhs; rw [← List.take_append_drop pfx.length bs]
      rw [htake_eq]
    · cases h

private theorem splitFirstByte_eq_append {sep : BitVec 8} {rest ks vs : List (BitVec 8)}
    (h : Pure.splitFirstByte sep rest = some (ks, vs)) : rest = ks ++ [sep] ++ vs := by
  induction rest generalizing ks vs with
  | nil => cases h
  | cons b bs ih =>
    dsimp only [Pure.splitFirstByte] at h
    by_cases hb : b == sep
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [beq_iff_eq.mp hb]; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hsp : Pure.splitFirstByte sep bs with
      | none => rw [hsp] at h; cases h
      | some p =>
        rw [hsp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [ih hsp]; rfl

private theorem parse_command_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHelpersPlacement pl) :
    ctx ⊢ AtomVeneersLoaded parseCommandAtom pl := by
  refine Entails.trans (affine_elim ctx) <|
    atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hall : parseCommandAtom.relocs.all (fun r =>
      (r.kind != .call26 && r.kind != .jump26) || r.offset ∈ ([0x2c, 0x38, 0x4c, 0x60, 0x88, 0x90,
        0xb4, 0xbc, 0xe0, 0xe8, 0x110, 0x118, 0x144, 0x168, 0x18c] : List Nat)) = true := by decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
    rcases hkind with h | h <;> rw [h] <;> rfl
  rw [hnot, Bool.false_or, decide_eq_true_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_pc_sp_ins
  · exact hpl.ven_pc_split
  · exact hpl.ven_pc_dec_ik
  · exact hpl.ven_pc_dec_iv
  · exact hpl.ven_pc_sp_rem
  · exact hpl.ven_pc_dec_rem
  · exact hpl.ven_pc_sp_get
  · exact hpl.ven_pc_dec_get
  · exact hpl.ven_pc_sp_con
  · exact hpl.ven_pc_dec_con
  · exact hpl.ven_pc_sp_wc
  · exact hpl.ven_pc_dec_wc
  · exact hpl.ven_pc_beq_len
  · exact hpl.ven_pc_beq_emp
  · exact hpl.ven_pc_beq_clr

private abbrev pcSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr insertPfxAtom.id
  | 1 => pl.atomAddr stripPrefixAtom.id
  | 2 => pl.atomAddr splitOnceSpaceAtom.id
  | 3 => pl.atomAddr parseDecimalU64Atom.id
  | 4 => pl.atomAddr removePfxAtom.id
  | 5 => pl.atomAddr getPfxAtom.id
  | 6 => pl.atomAddr containsPfxAtom.id
  | 7 => pl.atomAddr withCapPfxAtom.id
  | 8 => pl.atomAddr lenCmdAtom.id
  | 9 => pl.atomAddr bytesEqAtom.id
  | 10 => pl.atomAddr isEmptyCmdAtom.id
  | 11 => pl.atomAddr clearCmdAtom.id
  | 12 => pl.atomAddr parseCommandAtom.id
  | _ => 0#64

private abbrev pcStackOf : SymId → Nat
  | 1 => 48
  | 12 => 128
  | _ => 0

private def pcStripPre (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs.getD 0 0#64 = linePtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 line.length ∧
    xs.getD 2 0#64 = pl.atomAddr a.id ∧ xs.getD 3 0#64 = BitVec.ofNat 64 a.bytes.length ∧
    linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
    (pl.atomAddr a.id).toNat + a.bytes.length ≤ 2 ^ 64 ∧ a.bytes.length < 2 ^ 64⌝ ∗
  ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes

private def pcStripPost (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) (_ rs : List (BitVec 64)) : SepProp :=
  ⌜match Pure.stripBytePrefix a.bytes line with
    | some rest =>
      rs.getD 0 0#64 = linePtr + BitVec.ofNat 64 a.bytes.length ∧
      rs.getD 0 0#64 ≠ 0#64 ∧
      rs.getD 1 0#64 = BitVec.ofNat 64 rest.length ∧
      rest = line.drop a.bytes.length
    | none => rs.getD 0 0#64 = 0#64⌝ ∗
  ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes

private def pcSplitPre (dqLine : Dfrac)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8)) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs.getD 0 0#64 = p.2.1 ∧ xs.getD 1 0#64 = BitVec.ofNat 64 p.2.2.length ∧
    sret = p.1 ∧ p.2.1 ≠ 0#64 ∧ p.2.1.toNat + p.2.2.length < 2 ^ 64 ∧
    p.1.toNat % 8 = 0 ∧ p.1.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo p.2.1 dqLine p.2.2 ∗ ptsToUninit p.1 32

private def pcSplitPost (dqLine : Dfrac)
    (p : BitVec 64 × BitVec 64 × List (BitVec 8)) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo p.2.1 dqLine p.2.2 ∗ SplitOnceSlotOwn p.1 p.2.1 (Pure.splitFirstByte 0x20#8 p.2.2)

private def pcDecPre (dqLine : Dfrac)
    (p : BitVec 64 × List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs.getD 0 0#64 = p.1 ∧ xs.getD 1 0#64 = BitVec.ofNat 64 p.2.length ∧
    p.1.toNat + p.2.length ≤ 2 ^ 64 ∧ p.2.length < 2 ^ 64⌝ ∗
  ptsTo p.1 dqLine p.2

private def pcDecPost (dqLine : Dfrac)
    (p : BitVec 64 × List (BitVec 8)) (_ rs : List (BitVec 64)) : SepProp :=
  ⌜match Arm64.parseDecimalU64 p.2 with
    | some v => rs.getD 0 0#64 = 1#64 ∧ rs.getD 1 0#64 = v
    | none => rs.getD 0 0#64 = 0#64⌝ ∗
  ptsTo p.1 dqLine p.2

private def pcBeqPre (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs.getD 0 0#64 = linePtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 line.length ∧
    xs.getD 2 0#64 = pl.atomAddr a.id ∧ xs.getD 3 0#64 = BitVec.ofNat 64 a.bytes.length ∧
    linePtr.toNat + line.length ≤ 2 ^ 64 ∧ line.length < 2 ^ 64 ∧
    (pl.atomAddr a.id).toNat + a.bytes.length ≤ 2 ^ 64 ∧ a.bytes.length < 2 ^ 64⌝ ∗
  ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes

private def pcBeqPost (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) (_ rs : List (BitVec 64)) : SepProp :=
  ⌜rs.getD 0 0#64 = (if line == a.bytes then 1#64 else 0#64)⌝ ∗
  ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes

private abbrev pcExt (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (pcSymAddr pl) cliParseCommand_ccTable).withCallFam 1 1
      (fun a => Bridges.mkV4GprSpec 1 4 2 (pcStripPre pl linePtr dqLine line a)
        (pcStripPost pl linePtr dqLine line a))).withCallFam 2 2
      (fun p => mkV4SretSpec 2 2 (pcSplitPre dqLine p) (pcSplitPost dqLine p))).withCallFam 3 3
      (fun p => Bridges.mkV4GprSpec 3 2 2 (pcDecPre dqLine p) (pcDecPost dqLine p))).withCallFam 9 4
      (fun a => Bridges.mkV4GprSpec 4 4 1 (pcBeqPre pl linePtr dqLine line a)
        (pcBeqPost pl linePtr dqLine line a))

private theorem pcExt_call_strip (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) :
    (pcExt pl linePtr dqLine line).calls 1 1
      (Bridges.mkV4GprSpec 1 4 2 (pcStripPre pl linePtr dqLine line a)
        (pcStripPost pl linePtr dqLine line a)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 1 _ a)))

private theorem pcExt_call_split (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (p : BitVec 64 × BitVec 64 × List (BitVec 8)) :
    (pcExt pl linePtr dqLine line).calls 2 2
      (mkV4SretSpec 2 2 (pcSplitPre dqLine p) (pcSplitPost dqLine p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 2 2 _ p))

private theorem pcExt_call_dec (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (p : BitVec 64 × List (BitVec 8)) :
    (pcExt pl linePtr dqLine line).calls 3 3
      (Bridges.mkV4GprSpec 3 2 2 (pcDecPre dqLine p) (pcDecPost dqLine p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 3 3 _ p)

private theorem pcExt_call_beq (pl : LinkPlacement) (linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (a : ObjDataAtom) :
    (pcExt pl linePtr dqLine line).calls 9 4
      (Bridges.mkV4GprSpec 4 4 1 (pcBeqPre pl linePtr dqLine line a)
        (pcBeqPost pl linePtr dqLine line a)) :=
  Arm64EnvCtx.withCallFam_self _ 9 4 _ a

private theorem pc_ab0_align8 {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout cliParseCommand_hints.frameSize cliParseCommand_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-80)).toNat % 8 = 0
  have hsub : sp0 + BitVec.ofInt 64 (-80) = sp0 - 80#64 := by bv_omega
  rw [hsub, BitVec.toNat_sub]
  have := sp0.isLt
  change (2 ^ 64 - 80 + sp0.toNat) % 2 ^ 64 % 8 = 0
  omega

private theorem entails_with_roDataAtom {ctx P Q : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) ⊢ Q) :
    (ctx ∗ P) ⊢ Q := by
  have h1 : ctx ∗ P ⊢ ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) := by
    conv => lhs; rw [pers_dup ctx]
    refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl
      (Entails.trans hro (roDataAtom_ptsTo_and_bound atom pl hnorel hlen))) Entails.rfl) ?_
    sep_perm
  exact Entails.trans h1 (pure_sepConj_elim_left hk)

private abbrev pcProg : MidProg :=
  Arm64ExtCallee.progOf 12 0 cliParseCommand_l2
    (FrameChunksAbLayout cliParseCommand_hints.frameSize cliParseCommand_hints.chunks)

private theorem pc_blk25_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {linePtr : BitVec 64} {dqLine : Dfrac} {line : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (Frame : SepProp)
    (hret : (Frame ∗ CliCmdSlotOwn outPtr none) ⊢ post []) :
    (Frame ∗ ptsToUninit outPtr 24) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased pcProg (pcExt pl linePtr dqLine line) {} (fun o _ => onExit o))
      .erased (pcExt pl linePtr dqLine line) {} cliParseCommand_l2 ab post tailPost (fun o _ => onExit o) 25
      [.int .w64 outPtr] := by
  rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
  prog_steps
  refine Entails.trans ?_ hret
  dsimp only [CliCmdSlotOwn, ptsToU64, Val.encodeLE]
  sep_perm

private theorem pc_blk19_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromLen line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased pcProg (pcExt pl linePtr dqLine line) {} (fun o _ => onExit o))
      .erased (pcExt pl linePtr dqLine line) {} cliParseCommand_l2 ab post tailPost (fun o _ => onExit o) 19
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 line.length), .int .w64 linePtr] := by
  have hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  refine entails_with_roDataAtom lenCmdAtom pl hro_len (by rfl) (by decide) fun hlen_bnd => ?_
  prog_steps_block
  prog_ext_call! (pcExt_call_beq pl linePtr dqLine line lenCmdAtom) => r_len
  · exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, hlen_bnd, by decide⟩
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hr_len => ?_
  have hr_len' : r_len = (if line == lenCmdAtom.bytes then 1#64 else 0#64) := hr_len
  rw [hr_len']
  cases hc_len : (line == lenCmdAtom.bytes) with
  | true =>
    simp only [↓reduceIte]
    rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
    prog_steps
    refine Entails.trans ?_ hret
    dsimp only [parseFromLen]
    simp only [hc_len, ↓reduceIte, CliCmdSlotOwn, ptsToU64, Val.encodeLE]
    refine Entails.trans (by sep_perm :
        ptsTo outPtr .full (leBytes64 5#64) ∗
          (ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes) ∗
          ctx ∗ ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes ∗ Frame ∗
          ptsToUninit (outPtr + 8#64) 16 ⊢
        (ctx ∗ ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes ∗
          ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes) ∗
        (Frame ∗ ptsTo linePtr dqLine line ∗ ptsTo outPtr .full (leBytes64 5#64) ∗
          ptsToUninit (outPtr + 8#64) 16)) ?_
    exact Entails.trans (sepConj_mono_left _ (affine_elim _)) (by rw [emp_sepConj]; exact Entails.rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
        (ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes) ∗
          ctx ∗ ptsTo (pl.atomAddr lenCmdAtom.id) .discarded lenCmdAtom.bytes ∗ Frame ∗
          ptsToUninit outPtr 24 ⊢
        ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
    refine entails_with_roDataAtom isEmptyCmdAtom pl hro_emp (by rfl) (by decide) fun hemp_bnd => ?_
    prog_steps_block
    prog_steps_block
    prog_ext_call! (pcExt_call_beq pl linePtr dqLine line isEmptyCmdAtom) => r_emp
    · exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, hemp_bnd, by decide⟩
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hr_emp => ?_
    have hr_emp' : r_emp = (if line == isEmptyCmdAtom.bytes then 1#64 else 0#64) := hr_emp
    rw [hr_emp']
    cases hc_emp : (line == isEmptyCmdAtom.bytes) with
    | true =>
      simp only [↓reduceIte]
      rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
      prog_steps
      refine Entails.trans ?_ hret
      dsimp only [parseFromLen]
      simp only [hc_len, hc_emp, Bool.false_eq_true, ↓reduceIte, CliCmdSlotOwn, ptsToU64, Val.encodeLE]
      sep_frame
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_frame :
          (ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr isEmptyCmdAtom.id) .discarded isEmptyCmdAtom.bytes) ∗
            ctx ∗ ptsTo (pl.atomAddr isEmptyCmdAtom.id) .discarded isEmptyCmdAtom.bytes ∗ Frame ∗
            ptsToUninit outPtr 24 ⊢
          ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
      refine entails_with_roDataAtom clearCmdAtom pl hro_clr (by rfl) (by decide) fun hclr_bnd => ?_
      prog_steps_block
      prog_steps_block
      prog_ext_call! (pcExt_call_beq pl linePtr dqLine line clearCmdAtom) => r_clr
      · exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, hclr_bnd, by decide⟩
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hr_clr => ?_
      have hr_clr' : r_clr = (if line == clearCmdAtom.bytes then 1#64 else 0#64) := hr_clr
      rw [hr_clr']
      cases hc_clr : (line == clearCmdAtom.bytes) with
      | true =>
        simp only [↓reduceIte]
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
        prog_steps
        refine Entails.trans ?_ hret
        dsimp only [parseFromLen]
        simp only [hc_len, hc_emp, hc_clr, Bool.false_eq_true, ↓reduceIte, CliCmdSlotOwn, ptsToU64, Val.encodeLE]
        sep_frame
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        refine Entails.trans (by sep_frame :
            (ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr clearCmdAtom.id) .discarded clearCmdAtom.bytes) ∗
              ctx ∗ ptsTo (pl.atomAddr clearCmdAtom.id) .discarded clearCmdAtom.bytes ∗ Frame ∗
              ptsToUninit outPtr 24 ⊢
            (Frame ∗ ptsTo linePtr dqLine line) ∗ ptsToUninit outPtr 24) ?_
        refine pc_blk25_v5 outPtr (Frame ∗ ptsTo linePtr dqLine line) ?_
        refine Entails.trans ?_ hret
        dsimp only [parseFromLen]
        simp only [hc_len, hc_emp, hc_clr, Bool.false_eq_true, ↓reduceIte]
        sep_perm

private theorem pc_blk15_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_ne0 : linePtr ≠ 0#64) (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromWithCap line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased pcProg (pcExt pl linePtr dqLine line) {} (fun o _ => onExit o))
      .erased (pcExt pl linePtr dqLine line) {} cliParseCommand_l2 ab post tailPost (fun o _ => onExit o) 15
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 line.length), .int .w64 linePtr] := by
  have hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  refine entails_with_roDataAtom withCapPfxAtom pl hro_wc (by rfl) (by decide) fun hwc_bnd => ?_
  prog_steps_block
  prog_ext_call! (pcExt_call_strip pl linePtr dqLine line withCapPfxAtom) => (r0, r1)
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hsp_res => ?_
  cases hstrip : Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hsp_res
    have hr0 : r0 = 0#64 := hsp_res
    rw [hr0]
    prog_steps_block
    refine Entails.trans (by sep_frame :
        (ptsTo linePtr dqLine line ∗ ptsTo (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes) ∗
          ctx ∗ ptsTo (pl.atomAddr withCapPfxAtom.id) .discarded withCapPfxAtom.bytes ∗ Frame ∗
          ptsToUninit outPtr 24 ⊢
        ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
    exact pc_blk19_v5 outPtr linePtr dqLine line Frame hline_lt hctx (by
      dsimp only [parseFromWithCap] at hret; rw [hstrip] at hret; exact hret)
  | some rest =>
    rw [hstrip] at hsp_res
    rcases hsp_res with ⟨hr0, hr0_ne0, hr1, _⟩
    have hr0' : r0 = linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length := hr0
    have hr0_ne0' : r0 ≠ 0#64 := hr0_ne0
    have hr1' : r1 = BitVec.ofNat 64 rest.length := hr1
    prog_steps_block
    prog_branch_false by simp [hr0_ne0']
    have hline_eq := stripBytePrefix_eq_append hstrip
    have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
    rw [hsplit_line, hr0', hr1']
    prog_steps_block
    prog_ext_call! (pcExt_call_dec pl linePtr dqLine line
      (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length, rest)) => (r0_1, r1_1)
    · exact ⟨rfl, rfl, by dsimp only; exact hrbnds.2.1, by dsimp only; exact hrbnds.2.2⟩
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hdec_res => ?_
    cases hparse : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hparse] at hdec_res
      have hr0_1 : r0_1 = 0#64 := hdec_res
      rw [hr0_1]
      prog_steps_block
      refine Entails.trans (by sep_frame : _ ⊢
          (Frame ∗ ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
            ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) ∗
          ptsToUninit outPtr 24) ?_
      refine pc_blk25_v5 outPtr _ ?_
      dsimp only [parseFromWithCap] at hret
      simp only [hstrip, hparse] at hret
      rw [hsplit_line] at hret
      refine Entails.trans ?_ hret; sep_perm
    | some cap =>
      rw [hparse] at hdec_res
      rcases hdec_res with ⟨hd0, hd1⟩
      have hd0' : r0_1 = 1#64 := hd0
      have hd1' : r1_1 = cap := hd1
      rw [hd0', hd1']
      prog_steps_block
      prog_steps_block
      split
      · rename_i hhi
        have hnot_le : ¬ cap.toNat ≤ Pure.PureMaxWithCapacity := by
          simp only [BitVec.ult, decide_eq_true_eq] at hhi
          change 4096 < cap.toNat at hhi; unfold Pure.PureMaxWithCapacity; omega
        refine Entails.trans (by sep_frame : _ ⊢
            (Frame ∗ ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) ∗
            ptsToUninit outPtr 24) ?_
        refine pc_blk25_v5 outPtr _ ?_
        dsimp only [parseFromWithCap] at hret
        simp only [hstrip, hparse, hnot_le, ↓reduceIte] at hret
        rw [hsplit_line] at hret
        refine Entails.trans ?_ hret; sep_perm
      · rename_i hle_c
        have hle : cap.toNat ≤ Pure.PureMaxWithCapacity := by
          simp only [BitVec.ult, decide_eq_true_eq] at hle_c
          change ¬(4096 < cap.toNat) at hle_c; unfold Pure.PureMaxWithCapacity; omega
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
        rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
        have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16]
        prog_steps
        dsimp only [parseFromWithCap] at hret
        simp only [hstrip, hparse, hle, ↓reduceIte, CliCmdSlotOwn, ptsToU64] at hret
        rw [hsplit_line] at hret
        dsimp only [Val.encodeLE]
        refine Entails.trans ?_ hret
        sep_frame

private theorem pc_blk5_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8)) (Frame : SepProp)
    (hline_ne0 : linePtr ≠ 0#64) (hline_lt : linePtr.toNat + line.length < 2 ^ 64)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hret : (Frame ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (parseFromRemove line)) ⊢ post []) :
    (ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased pcProg (pcExt pl linePtr dqLine line) {} (fun o _ => onExit o))
      .erased (pcExt pl linePtr dqLine line) {} cliParseCommand_l2 ab post tailPost (fun o _ => onExit o) 5
      [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 line.length), .int .w64 linePtr] := by
  have hro_rem : ctx ⊢ RODataAtomLoaded removePfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_get : ctx ⊢ RODataAtomLoaded getPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  -- Arm 1: `remove `
  refine entails_with_roDataAtom removePfxAtom pl hro_rem (by rfl) (by decide) fun hrem_bnd => ?_
  prog_steps_block
  prog_ext_call! (pcExt_call_strip pl linePtr dqLine line removePfxAtom) => (r0, r1)
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hsp_rem => ?_
  cases hstrip_r : Pure.stripBytePrefix removePfxAtom.bytes line with
  | some rest =>
    rw [hstrip_r] at hsp_rem
    rcases hsp_rem with ⟨hr0, hr0_ne0, hr1, _⟩
    have hr0' : r0 = linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length := hr0
    have hr0_ne0' : r0 ≠ 0#64 := hr0_ne0
    have hr1' : r1 = BitVec.ofNat 64 rest.length := hr1
    prog_steps_block; prog_branch_false by simp [hr0_ne0']
    have hline_eq := stripBytePrefix_eq_append hstrip_r
    have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine removePfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
    rw [hsplit_line, hr0', hr1']
    prog_steps_block
    prog_ext_call! (pcExt_call_dec pl linePtr dqLine line
      (linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length, rest)) => (rd0, rd1)
    · exact ⟨rfl, rfl, by dsimp only; exact hrbnds.2.1, by dsimp only; exact hrbnds.2.2⟩
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hdec => ?_
    cases hp : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hp] at hdec; have hrd0 : rd0 = 0#64 := hdec; rw [hrd0]
      prog_steps_block
      refine Entails.trans (by sep_frame : _ ⊢
          (Frame ∗ ptsTo linePtr dqLine removePfxAtom.bytes ∗
            ptsTo (linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length) dqLine rest) ∗
          ptsToUninit outPtr 24) ?_
      refine pc_blk25_v5 outPtr _ ?_
      dsimp only [parseFromRemove] at hret; simp only [hstrip_r, hp, Option.map_none] at hret
      rw [hsplit_line] at hret; refine Entails.trans ?_ hret; sep_perm
    | some k =>
      rw [hp] at hdec; rcases hdec with ⟨hd0, hd1⟩
      have hd0' : rd0 = 1#64 := hd0; have hd1' : rd1 = k := hd1; rw [hd0', hd1']
      rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
      rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
      have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [h16]
      prog_steps
      dsimp only [parseFromRemove] at hret
      simp only [hstrip_r, hp, Option.map_some, CliCmdSlotOwn, ptsToU64] at hret
      rw [hsplit_line] at hret; dsimp only [Val.encodeLE]
      refine Entails.trans ?_ hret; sep_frame
  | none =>
    rw [hstrip_r] at hsp_rem; have hr0 : r0 = 0#64 := hsp_rem; rw [hr0]
    prog_steps_block
    refine Entails.trans (by sep_frame : _ ⊢
        ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
    -- Arm 2: `get `
    refine entails_with_roDataAtom getPfxAtom pl hro_get (by rfl) (by decide) fun hget_bnd => ?_
    prog_steps_block
    prog_ext_call! (pcExt_call_strip pl linePtr dqLine line getPfxAtom) => (r0, r1)
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hsp_get => ?_
    cases hstrip_g : Pure.stripBytePrefix getPfxAtom.bytes line with
    | some rest =>
      rw [hstrip_g] at hsp_get
      rcases hsp_get with ⟨hr0, hr0_ne0, hr1, _⟩
      have hr0' : r0 = linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length := hr0
      have hr0_ne0' : r0 ≠ 0#64 := hr0_ne0
      have hr1' : r1 = BitVec.ofNat 64 rest.length := hr1
      prog_steps_block; prog_branch_false by simp [hr0_ne0']
      have hline_eq := stripBytePrefix_eq_append hstrip_g
      have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
      have hsplit_line : ptsTo linePtr dqLine line =
          (ptsTo linePtr dqLine getPfxAtom.bytes ∗
            ptsTo (linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length) dqLine rest) := by
        conv => lhs; rw [hline_eq]
        exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
      rw [hsplit_line, hr0', hr1']
      prog_steps_block
      prog_ext_call! (pcExt_call_dec pl linePtr dqLine line
        (linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length, rest)) => (rd0, rd1)
      · exact ⟨rfl, rfl, by dsimp only; exact hrbnds.2.1, by dsimp only; exact hrbnds.2.2⟩
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hdec => ?_
      cases hp : Arm64.parseDecimalU64 rest with
      | none =>
        rw [hp] at hdec; have hrd0 : rd0 = 0#64 := hdec; rw [hrd0]
        prog_steps_block
        refine Entails.trans (by sep_frame : _ ⊢
            (Frame ∗ ptsTo linePtr dqLine getPfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length) dqLine rest) ∗
            ptsToUninit outPtr 24) ?_
        refine pc_blk25_v5 outPtr _ ?_
        dsimp only [parseFromRemove, parseFromGet] at hret
        simp only [hstrip_r, hstrip_g, hp, Option.map_none] at hret
        rw [hsplit_line] at hret; refine Entails.trans ?_ hret; sep_perm
      | some k =>
        rw [hp] at hdec; rcases hdec with ⟨hd0, hd1⟩
        have hd0' : rd0 = 1#64 := hd0; have hd1' : rd1 = k := hd1; rw [hd0', hd1']
        rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
        rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
        have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16]
        prog_steps
        dsimp only [parseFromRemove, parseFromGet] at hret
        simp only [hstrip_r, hstrip_g, hp, Option.map_some, CliCmdSlotOwn, ptsToU64] at hret
        rw [hsplit_line] at hret; dsimp only [Val.encodeLE]
        refine Entails.trans ?_ hret; sep_frame
    | none =>
      rw [hstrip_g] at hsp_get; have hr0 : r0 = 0#64 := hsp_get; rw [hr0]
      prog_steps_block
      refine Entails.trans (by sep_frame : _ ⊢
          ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
      -- Arm 3: `contains `
      refine entails_with_roDataAtom containsPfxAtom pl hro_con (by rfl) (by decide) fun hcon_bnd => ?_
      prog_steps_block
      prog_ext_call! (pcExt_call_strip pl linePtr dqLine line containsPfxAtom) => (r0, r1)
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hsp_con => ?_
      cases hstrip_c : Pure.stripBytePrefix containsPfxAtom.bytes line with
      | some rest =>
        rw [hstrip_c] at hsp_con
        rcases hsp_con with ⟨hr0, hr0_ne0, hr1, _⟩
        have hr0' : r0 = linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length := hr0
        have hr0_ne0' : r0 ≠ 0#64 := hr0_ne0
        have hr1' : r1 = BitVec.ofNat 64 rest.length := hr1
        prog_steps_block; prog_branch_false by simp [hr0_ne0']
        have hline_eq := stripBytePrefix_eq_append hstrip_c
        have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
        have hsplit_line : ptsTo linePtr dqLine line =
            (ptsTo linePtr dqLine containsPfxAtom.bytes ∗
              ptsTo (linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length) dqLine rest) := by
          conv => lhs; rw [hline_eq]
          exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
        rw [hsplit_line, hr0', hr1']
        prog_steps_block
        prog_ext_call! (pcExt_call_dec pl linePtr dqLine line
          (linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length, rest)) => (rd0, rd1)
        · exact ⟨rfl, rfl, by dsimp only; exact hrbnds.2.1, by dsimp only; exact hrbnds.2.2⟩
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hdec => ?_
        cases hp : Arm64.parseDecimalU64 rest with
        | none =>
          rw [hp] at hdec; have hrd0 : rd0 = 0#64 := hdec; rw [hrd0]
          prog_steps_block
          refine Entails.trans (by sep_frame : _ ⊢
              (Frame ∗ ptsTo linePtr dqLine containsPfxAtom.bytes ∗
                ptsTo (linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length) dqLine rest) ∗
              ptsToUninit outPtr 24) ?_
          refine pc_blk25_v5 outPtr _ ?_
          dsimp only [parseFromRemove, parseFromGet, parseFromContains] at hret
          simp only [hstrip_r, hstrip_g, hstrip_c, hp, Option.map_none] at hret
          rw [hsplit_line] at hret; refine Entails.trans ?_ hret; sep_perm
        | some k =>
          rw [hp] at hdec; rcases hdec with ⟨hd0, hd1⟩
          have hd0' : rd0 = 1#64 := hd0; have hd1' : rd1 = k := hd1; rw [hd0', hd1']
          rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
          rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
          have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
          rw [h16]
          prog_steps
          dsimp only [parseFromRemove, parseFromGet, parseFromContains] at hret
          simp only [hstrip_r, hstrip_g, hstrip_c, hp, Option.map_some, CliCmdSlotOwn, ptsToU64] at hret
          rw [hsplit_line] at hret; dsimp only [Val.encodeLE]
          refine Entails.trans ?_ hret; sep_frame
      | none =>
        rw [hstrip_c] at hsp_con; have hr0 : r0 = 0#64 := hsp_con; rw [hr0]
        prog_steps_block
        refine Entails.trans (by sep_frame : _ ⊢
            ctx ∗ Frame ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
        exact pc_blk15_v5 outPtr linePtr dqLine line Frame hline_ne0 hline_lt hctx (by
          dsimp only [parseFromRemove, parseFromGet, parseFromContains] at hret
          simp only [hstrip_r, hstrip_g, hstrip_c] at hret; exact hret)

/-- `parseCommandAtom` satisfies `parseCommandSpec`, matching `Pure.parseCliCommand line` 1:1. -/
theorem parse_command_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr parseCommandAtom.id) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  have hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_split : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hven : ctx ⊢ AtomVeneersLoaded parseCommandAtom pl := parse_command_veneers_loaded hpl
  have hExtSound : Arm64ExtSound onExit ctx (pcExt pl linePtr dqLine line) pcStackOf := by
    have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
      (pcSymAddr pl) cliParseCommand_ccTable pcStackOf
    have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 4) (nRets := 2)
      (abiSpec := fun a : ObjDataAtom =>
        stripPrefixSpec linePtr dqLine line (pl.atomAddr a.id) .discarded a.bytes)
      (preFn := pcStripPre pl linePtr dqLine line) (postFn := pcStripPost pl linePtr dqLine line)
      h0 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun a => strip_prefix_atom_ok linePtr dqLine line (pl.atomAddr a.id) .discarded a.bytes
        hpl hcode_sp hcode_beq)
    have h2 := arm64ExtSound_withCallFam_sret (sym := 2) (ccId := 2) (nArgs := 2)
      (abiSpec := fun p : BitVec 64 × BitVec 64 × List (BitVec 8) =>
        splitOnceSpaceSpec p.1 p.2.1 dqLine p.2.2)
      (preFn := pcSplitPre dqLine) (postFn := pcSplitPost dqLine)
      h1 (by simp [Arm64EnvCtx.empty]; rfl) (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun p => by
        simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty]
        exact split_once_space_atom_ok p.1 p.2.1 dqLine p.2.2 hcode_split)
    have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3) (nArgs := 2) (nRets := 2)
      (abiSpec := fun p : BitVec 64 × List (BitVec 8) =>
        parseDecimalU64Spec p.1 dqLine p.2)
      (preFn := pcDecPre dqLine) (postFn := pcDecPost dqLine)
      h2 (by simp [Arm64EnvCtx.empty]; rfl) (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun p => by
        simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty]
        exact parse_decimal_u64_atom_ok p.1 dqLine p.2 hcode_dec)
    exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 9) (ccId := 4) (nArgs := 4) (nRets := 1)
      (abiSpec := fun a : ObjDataAtom =>
        bytesEqSpec linePtr dqLine line (pl.atomAddr a.id) .discarded a.bytes)
      (preFn := pcBeqPre pl linePtr dqLine line) (postFn := pcBeqPost pl linePtr dqLine line)
      h3 (by simp [Arm64EnvCtx.empty]; rfl) (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun a => by
        simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty]
        exact bytes_eq_atom_ok linePtr dqLine line (pl.atomAddr a.id) .discarded a.bytes hcode_beq)
  have hExtSym : (pcExt pl linePtr dqLine line).symAddr = pcSymAddr pl := rfl
  have hExtCc : (pcExt pl linePtr dqLine line).callConvs = cliParseCommand_ccTable := rfl
  have hCalleesOk : cliParseCommand_hints.callees.all (fun d =>
      d.sym != 12 && d.flavor == .sysv && d.addend == 0 &&
        match d.sym with
        | 1 => d.target == .atom stripPrefixAtom.id 0
        | 2 => d.target == .atom splitOnceSpaceAtom.id 0
        | 3 => d.target == .atom parseDecimalU64Atom.id 0
        | 9 => d.target == .atom bytesEqAtom.id 0
        | _ => false) = true := by decide +kernel
  have hSymsOk : cliParseCommand_hints.syms.all (fun d =>
      d.addend == 0 &&
        match d.sym with
        | 0 => d.target == .atom insertPfxAtom.id 0
        | 4 => d.target == .atom removePfxAtom.id 0
        | 5 => d.target == .atom getPfxAtom.id 0
        | 6 => d.target == .atom containsPfxAtom.id 0
        | 7 => d.target == .atom withCapPfxAtom.id 0
        | 8 => d.target == .atom lenCmdAtom.id 0
        | 10 => d.target == .atom isEmptyCmdAtom.id 0
        | 11 => d.target == .atom clearCmdAtom.id 0
        | _ => false) = true := by decide +kernel
  have hProgLinked : Arm64ProgLinked onExit ctx pcProg (pcExt pl linePtr dqLine line) pcStackOf :=
    (arm64ProgLinked_empty hExtSound).add (sym := 12) (cc := cliParseCommand_cc)
      (by rw [hExtCc]; rfl) fun envCtx hSym _ _ hEnv => by
      rw [hExtSym]
      exact cliParseCommand_lowerSoundWith onExit pl ctx envCtx 48 (fun d => pcStackOf d.sym) hcode hven
        (by
          intro d hd
          have hok := List.all_eq_true.mp hCalleesOk d hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hok
          have hne12 : d.sym ≠ 12 := hok.1.1.1
          match hs : d.sym with
          | 1 => exact Nat.le_refl 48
          | 12 => exact False.elim (hne12 hs)
          | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 13 => exact Nat.zero_le 48)
        (by
          intro desc calleeCc sig spec hMem hLk hSig hCall
          have hok := List.all_eq_true.mp hCalleesOk desc hMem
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rcases hok with ⟨⟨⟨_, hFlavB⟩, hAdd⟩, hTgt⟩
          have hFlav : desc.flavor = .sysv := by
            cases hf : desc.flavor <;> rw [hf] at hFlavB <;> first | rfl | cases hFlavB
          have hPair : pl.isUndefWeakTarget desc.target = false ∧
              (pcExt pl linePtr dqLine line).symAddr desc.sym =
                pl.resolveTarget desc.target desc.addend := by
            rw [hExtSym, hAdd]
            match hs : desc.sym with
            | 1 | 2 | 3 | 9 =>
              rw [hs] at hTgt; simp only [beq_iff_eq] at hTgt; rw [hTgt]
              exact ⟨rfl, by simp [pcSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]⟩
            | 0 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | _ + 12 => rw [hs] at hTgt; cases hTgt
          rw [hFlav] at hSig
          refine ⟨hPair.1, ?_⟩
          rw [← hPair.2]
          exact hEnv desc.sym desc.ccId calleeCc sig spec (by rw [hExtCc]; exact hLk) hSig hCall)
        (by
          intro d hd
          rw [hSym, hExtSym]
          have hok := List.all_eq_true.mp hSymsOk d hd
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rw [hok.1]
          have hTgt := hok.2
          match hs : d.sym with
          | 0 | 4 | 5 | 6 | 7 | 8 | 10 | 11 =>
            rw [hs] at hTgt; simp only [beq_iff_eq] at hTgt; rw [hTgt]
            simp [pcSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
          | 1 | 2 | 3 | 9 | _ + 12 => rw [hs] at hTgt; cases hTgt)
  have hEntryAddr : (pcExt pl linePtr dqLine line).symAddr 12 = pl.atomAddr parseCommandAtom.id := rfl
  rw [← hEntryAddr]
  refine abiCallOk_of_wpProgCall_sret_first (sym := 12) (ccId := 0) (cc := cliParseCommand_cc)
    (nArgs := 2) (tp := 0#64) hProgLinked (by rw [hExtCc]; rfl) (Nat.le_refl _)
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = linePtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 line.length ∧
        sret = outPtr ∧ linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
    (fun _ _ =>
      ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sret xs hLen => by
      match xs with
      | [x0, x1] =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (by sep_perm :
            ctx ∗ (⌜x0 = linePtr ∧ x1 = BitVec.ofNat 64 line.length ∧ sret = outPtr ∧
              linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
              outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ⊢
            ⌜x0 = linePtr ∧ x1 = BitVec.ofNat 64 line.length ∧ sret = outPtr ∧
              linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
              outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ctx ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hline_ne0, hline_lt, _hout_al, _hout_bnd⟩ => ?_
        rw [hx0, hx1, hsret]
        prog_inline; intro ab hAb
        have halloca_al : (ab 0).toNat % 8 = 0 := pc_ab0_align8 hAb
        have hMid : midAllocaRes instIpmLogicAtomSep cliParseCommand_l2.allocas ab =
            (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
        conv => lhs; rw [hMid, sepConj_comm, sepConj_assoc]
        refine pure_sepConj_elim_left fun halloca_bnd => ?_
        have hro_ins : ctx ⊢ RODataAtomLoaded insertPfxAtom pl :=
          Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
        refine Entails.trans (by sep_perm :
            (ptsToUninit (ab 0) 32 ∗ emp) ∗ ctx ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24 ⊢
            ctx ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24 ∗ ptsToUninit (ab 0) 32) ?_
        refine entails_with_roDataAtom insertPfxAtom pl hro_ins (by rfl) (by decide) fun hins_bnd => ?_
        prog_steps_block
        prog_ext_call! (pcExt_call_strip pl linePtr dqLine line insertPfxAtom) => (r0, r1)
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hsp_res => ?_
        cases hstrip : Pure.stripBytePrefix insertPfxAtom.bytes line with
        | none =>
          rw [hstrip] at hsp_res
          have hr0 : r0 = 0#64 := hsp_res
          rw [hr0]
          prog_steps_block
          refine Entails.trans (by sep_frame : _ ⊢
              ctx ∗ ptsToUninit (ab 0) 32 ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24) ?_
          refine pc_blk5_v5 outPtr linePtr dqLine line (ptsToUninit (ab 0) 32)
            hline_ne0 hline_lt hctx ?_
          rw [parseCliCommand_of_insert_none hstrip]
          dsimp only [matchGprList]
          prog_reclaim
        | some rest =>
          rw [hstrip] at hsp_res
          rcases hsp_res with ⟨hr0, hr0_ne0, hr1, _⟩
          have hr0' : r0 = linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length := hr0
          have hr0_ne0' : r0 ≠ 0#64 := hr0_ne0
          have hr1' : r1 = BitVec.ofNat 64 rest.length := hr1
          prog_steps_block
          prog_branch_false by simp [hr0_ne0']
          have hline_eq := stripBytePrefix_eq_append hstrip
          have hrbnds := ptr_add_pfx_bounds hline_eq hline_lt
          let restPtr := linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length
          have hsplit_line : ptsTo linePtr dqLine line =
              (ptsTo linePtr dqLine insertPfxAtom.bytes ∗ ptsTo restPtr dqLine rest) := by
            conv => lhs; rw [hline_eq]
            exact ptsTo_append (by rw [← List.length_append, ← hline_eq]; omega)
          rw [hsplit_line]
          prog_steps_block
          have hrest_ne0 : restPtr ≠ 0#64 := by dsimp only [restPtr]; rw [← hr0']; exact hr0_ne0'
          have hrest_lt : restPtr.toNat + rest.length < 2 ^ 64 := hrbnds.1
          rw [hr0', hr1']
          prog_ext_call! (pcExt_call_split pl linePtr dqLine line (ab 0, restPtr, rest)) => _
          cases hsp_sp : Pure.splitFirstByte 0x20#8 rest with
          | none =>
            dsimp only [SplitOnceSlotOwn, ptsToU64]
            prog_steps_block
            refine Entails.trans (by sep_frame : _ ⊢
                (ptsTo linePtr dqLine insertPfxAtom.bytes ∗ ptsTo restPtr dqLine rest ∗
                  ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 24) ∗
                ptsToUninit outPtr 24) ?_
            refine pc_blk25_v5 outPtr _ ?_
            simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, matchGprList]
            prog_reclaim; sep_perm
          | some pair =>
            rcases pair with ⟨ks, vs⟩
            dsimp only [SplitOnceSlotOwn, ptsToU64]
            have hhs12_split :
                ptsTo (ab 0 + 8#64) .full
                  (leBytes64 (BitVec.ofNat 64 ks.length) ++
                    leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) =
                (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                  ptsTo (ab 0 + 16#64) .full
                    (leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1)))) := by
              rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
              have h16 : (ab 0 + 8#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 ks.length)).length =
                  ab 0 + 16#64 := by
                change (ab 0 + 8#64) + 8#64 = ab 0 + 16#64; rw [BitVec.add_assoc]; rfl
              rw [h16]
            rw [hhs12_split]
            prog_steps_block
            prog_branch_false by simp [hrest_ne0]
            prog_steps_block
            have hrest_eq := splitFirstByte_eq_append hsp_sp
            have hrest_len : rest.length = ks.length + 1 + vs.length := by
              rw [hrest_eq, List.length_append, List.length_append, List.length_singleton]
            have hsplit_rest : ptsTo restPtr dqLine rest =
                (ptsTo restPtr dqLine ks ∗
                  ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                  ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dqLine vs) := by
              conv => lhs; rw [hrest_eq]
              rw [ptsTo_append (by rw [List.length_append, List.length_singleton]; omega),
                ptsTo_append (by rw [List.length_singleton]; omega), sepConj_assoc]
              simp only [List.length_append, List.length_singleton]
            rw [hsplit_rest]
            prog_ext_call! (pcExt_call_dec pl linePtr dqLine line (restPtr, ks)) => (r0_1, r1_1)
            · exact ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hdk_res => ?_
            cases hpk : Arm64.parseDecimalU64 ks with
            | none =>
              rw [hpk] at hdk_res
              have hr0_1 : r0_1 = 0#64 := hdk_res
              rw [hr0_1]
              prog_steps_block
              refine Entails.trans (by sep_frame : _ ⊢
                  (ptsTo linePtr dqLine insertPfxAtom.bytes ∗ ptsTo restPtr dqLine ks ∗
                    ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                    ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dqLine vs ∗
                    ptsTo (ab 0) .full (leBytes64 restPtr) ∗
                    ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                    ptsTo (ab 0 + 16#64) .full (leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                    ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 vs.length))) ∗
                  ptsToUninit outPtr 24) ?_
              refine pc_blk25_v5 outPtr _ ?_
              simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk, matchGprList]
              prog_reclaim; sep_perm
            | some k =>
              rw [hpk] at hdk_res
              rcases hdk_res with ⟨hdk0, hdk1⟩
              have hdk0' : r0_1 = 1#64 := hdk0
              have hdk1' : r1_1 = k := hdk1
              rw [hdk0', hdk1']
              prog_steps_block
              prog_steps_block
              let vsPtr := restPtr + BitVec.ofNat 64 (ks.length + 1)
              have hvs_bnd : vsPtr.toNat + vs.length ≤ 2 ^ 64 := by
                have hadd : vsPtr.toNat = restPtr.toNat + (ks.length + 1) := by
                  dsimp only [vsPtr]
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]
                omega
              prog_ext_call! (pcExt_call_dec pl linePtr dqLine line (vsPtr, vs)) => (r0_2, r1_2)
              · exact ⟨rfl, rfl, by dsimp only; exact hvs_bnd, by dsimp only; omega⟩
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hdv_res => ?_
              cases hpv : Arm64.parseDecimalU64 vs with
              | none =>
                rw [hpv] at hdv_res
                have hr0_2 : r0_2 = 0#64 := hdv_res
                rw [hr0_2]
                prog_steps_block
                refine Entails.trans (by sep_frame : _ ⊢
                    (ptsTo linePtr dqLine insertPfxAtom.bytes ∗ ptsTo restPtr dqLine ks ∗
                      ptsTo (restPtr + BitVec.ofNat 64 ks.length) dqLine [0x20#8] ∗
                      ptsTo vsPtr dqLine vs ∗
                      ptsTo (ab 0) .full (leBytes64 restPtr) ∗
                      ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                      ptsTo (ab 0 + 16#64) .full (leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                      ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 vs.length))) ∗
                    ptsToUninit outPtr 24) ?_
                refine pc_blk25_v5 outPtr _ ?_
                simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk, hpv, matchGprList]
                dsimp only [vsPtr]
                prog_reclaim; sep_perm
              | some v =>
                rw [hpv] at hdv_res
                rcases hdv_res with ⟨hdv0, hdv1⟩
                have hdv0' : r0_2 = 1#64 := hdv0
                have hdv1' : r1_2 = v := hdv1
                rw [hdv0', hdv1']
                rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 8) (by decide)]
                rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 8) (by decide)]
                prog_steps
                simp only [parseCliCommand_of_insert_some hstrip, hsp_sp, hpk, hpv,
                  CliCmdSlotOwn, ptsToU64, Val.encodeLE, matchGprList]
                dsimp only [vsPtr]
                prog_reclaim
                sep_perm)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli13parse_command"]
theorem parse_command_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr parseCommandSym) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  rw [hpl.sym_parse_command]
  exact parse_command_atom_ok outPtr linePtr dqLine line hpl hctx

/-! ## 7. `Stdout` Literal Fast Path, `print_bool`, & `print_u64` -/

/-- Lift `StdoutFmtWriteDeps` to a stronger persistent context `ctx ⊢ ctx0`. -/
theorem liftStdoutFmtWriteDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx0 ctx : SepProp} [SepPersistent ctx0] [SepPersistent ctx]
    {outBytes : List (BitVec 8)}
    (hctx : ctx ⊢ ctx0) (d : StdoutFmtWriteDeps onExit pl ctx0 outBytes) :
    StdoutFmtWriteDeps onExit pl ctx outBytes where
  hvtab_adapt := Entails.trans hctx d.hvtab_adapt
  hcode_astr  := Entails.trans hctx d.hcode_astr
  hcode_lwa   := Entails.trans hctx d.hcode_lwa
  hcode_mr    := Entails.trans hctx d.hcode_mr
  hcode_fl    := Entails.trans hctx d.hcode_fl
  hcode_uw    := Entails.trans hctx d.hcode_uw
  hgot_os     := Entails.trans hctx d.hgot_os
  hsym_lwa    := d.hsym_lwa
  hsym_mr     := d.hsym_mr
  hven_astr   := d.hven_astr
  hven_mr     := d.hven_mr
  hven_mc1    := d.hven_mc1
  hven_fl     := d.hven_fl
  hven_mc2    := d.hven_mc2
  hven_uw     := d.hven_uw
  hven_mc3    := d.hven_mc3
  hven_fl_wr  := d.hven_fl_wr
  hven_fl_mm  := d.hven_fl_mm
  hven_uw_wr  := d.hven_uw_wr
  hwrite      := fun dq bs out => AbiCallOk.mono_ctx hctx (d.hwrite dq bs out)
  hmemcpy     := fun dq s => AbiCallOk.mono_ctx hctx (d.hmemcpy dq s)
  hmemmove    := AbiCallOk.mono_ctx hctx d.hmemmove
  hsym_fw     := d.hsym_fw
  hcode_fw    := Entails.trans hctx d.hcode_fw
  hcode_disp  := Entails.trans hctx d.hcode_disp
  hcode_inner := Entails.trans hctx d.hcode_inner
  hlut        := Entails.trans hctx d.hlut
  hsym_pad    := d.hsym_pad
  hcode_pad   := Entails.trans hctx d.hcode_pad
  hcode_wp    := Entails.trans hctx d.hcode_wp
  hven_inner  := d.hven_inner
  hven_pad    := d.hven_pad
  hven_wp     := d.hven_wp

/-- Thread and `STDOUT` global invariants shared across all CLI `Stdout` calls. -/
structure StdoutCliInvs (pl : LinkPlacement) (tp tid : BitVec 64) : Prop where
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64
  tid_nonnull : tid ≠ 0#64
  tls_align : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0

/-- Read-only runtime environment (`OUTPUT_CAPTURE_USED`, `tpidr_el0`, TLS thread ID, LSE flag)
    preserved verbatim across every CLI `Stdout` call. -/
@[expose] def StdoutCliEnv (pl : LinkPlacement) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) : SepProp :=
  ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
  tpidrOwn dqTp tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag

/-- Unified `Stdout` global + stream ownership across cold-start (`sc = true`: uninitialized
    `RWDataAtomInit stdoutGlobalAtom pl`) and steady-state (`sc = false`: initialized
    `StdoutInstanceReady pl m []` with empty `LineWriter` buffer). -/
@[expose] def StdoutCliOwn {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (sc : Bool) (outBytes : List (BitVec 8)) : SepProp :=
  (if sc then RWDataAtomInit stdoutGlobalAtom pl else StdoutInstanceReady pl m []) ∗
  stdoutStream outBytes

/-- Stack budget upper-bounding both cold-start and steady-state `stdio::_print` calls. -/
@[expose] def stdioPrintCliStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (rs : RustStdIface onExit pl m) : Nat :=
  96 + Nat.max (176 + rs.allocStackNeed) 576

private theorem lineWriterStep_empty_of_last_newline (outBytes bs : List (BitVec 8))
    (hne : 0 < bs.length)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1)) :
    RustStd.Pure.lineWriterStep outBytes [] bs = (outBytes ++ bs, []) := by
  rw [RustStd.Pure.lineWriterStep_of_some hlast]
  have h1 : bs.length - 1 + 1 = bs.length := by omega
  rw [h1, List.nil_append, List.take_length, List.drop_length]

private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

private theorem step_atom_tail_call_br_framed {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hpre : P ⊢ spec.pre rb_cur ∗ ctx ∗ StackBelow rb.sp cap ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (regsOwn rb_cur ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  refine Reaches.mono_pre ?_
    (step_atom_tail_call_br hcode hoff_align hoff_bound hnone halign_atom hdec
      htarget hcs hx30 hsp hcap hok hpost)
  refine Entails.trans (sepConj_mono_right (regsOwn rb_cur) hpre) ?_
  sep_perm

/-- `core::fmt::write` fast path (`x3 = 2 * bs.length + 1`, odd `as_str()` representation) on
    `Adapter<StdoutLock>` for newline-terminated static byte slices of length `5` or `6`
    (`"true\n"`, `"false\n"`, `"none\n"`), flushing `bs` directly to `stdoutStream`. -/
theorem core_fmt_write_literal_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr lockPtr bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8))
    (hlen_cases : bs.length = 5 ∨ bs.length = 6)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1))
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl)
        strPtr (BitVec.ofNat 64 (2 * bs.length + 1)) 256
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream outBytes)
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs))
        0#32) := by
  rw [hdeps.hsym_fw]
  have hcode_fw := hdeps.hcode_fw
  have hws_ok := adapter_stdout_lock_write_str_of_deps adapterPtr .full lockPtr .full
    (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes
    (RustStd.Pure.LineWriterBufInv_init _) hdeps
  rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
  have hfit : ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  have hlws := lineWriterStep_empty_of_last_newline outBytes bs (by omega) hlast
  have hbit0 : (BitVec.ofNat 64 (2 * bs.length + 1)).getLsbD 0 = true := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  have hshr1 : (BitVec.ofNat 64 (2 * bs.length + 1)) >>> 1 = BitVec.ofNat 64 bs.length := by
    rcases hlen_cases with h | h <;> rw [h] <;> decide
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [coreFmtWriteTargetSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = adapterPtr ∧ rb.x1 = adapterStdoutLockVtableAddr pl ∧
      rb.x2 = strPtr ∧ rb.x3 = BitVec.ofNat 64 (2 * bs.length + 1))
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3⟩
  apply Reaches.assert_pure (φ := (adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0)
    (Entails.trans (by sep_frame : _ ⊢ ctx)
      (Entails.trans hdeps.hvtab_adapt (adapterVtable_slot24_align pl)))
  intro hvt_slot_align
  have hvtab_slot : ctx ⊢ ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
      (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) :=
    Entails.trans hdeps.hvtab_adapt (adapterStdoutLockVtable_write_str_slot pl)
  sym_stack_alloc 112
  sym_block 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  sym_branch htbnz
  · apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
    sym_block 11
    norm_regs
    sym_stack_free
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    refine step_atom_tail_call_br_framed
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
      (pl := pl) (off := 0x188) (rn := .gpr 3#5)
      (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
      (ctx := ctx)
      (R := ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
        (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)))
      (rb := rb) (rb_cur := rc) (cap := 256)
      (spec := adapterStdoutLockWriteStrSpec adapterPtr .full lockPtr .full
        (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes)
      ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by subst hrc; rfl)
      (by subst hrc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrc; rfl) hsp (Nat.le_refl 256) hws_ok ?_
    · dsimp only [adapterStdoutLockWriteStrSpec]
      have hx_rc : rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length := by
        subst hrc
        exact ⟨rfl, rfl, by simpa using hshr1⟩
      have hp : (rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 56 ≤ 2 ^ 64 ∧
          bufPtr.toNat + (1024#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          (1024#64 : BitVec 64).toNat < MuslRust.syscallErrThreshold.toNat ∧
          ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat) = True :=
        propext ⟨fun _ => trivial, fun _ =>
          ⟨hx_rc.1, hx_rc.2.1, hx_rc.2.2, hadapt_al, hlock_al, hr_al, hr_bnd,
           hbuf_bnd, hstr_bnd, hcap_err, hfit⟩⟩
      rw [hp, pure_true]; sep_cancel
    · intro rb' _hcs'
      dsimp only [adapterStdoutLockWriteStrSpec]
      rw [hlws]
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hx0_ret
      have htr : (rb'.x0.truncate 32 = 0#32) = True :=
        propext ⟨fun _ => trivial, fun _ => by rw [hx0_ret]; rfl⟩
      rw [htr, pure_true]; sep_frame

end CaseStudies.Hashbrown.Proofs.V2

end
