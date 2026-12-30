/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.CliParseLeaf

import CaseStudies.Hashbrown.Generated.X86.HbCliParseCmdCerts
import ProofLib.X86.Program.Link
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics

/-!
# ProofLib V5 Proof of `hashbrown_cli::parse_command` (`CaseStudies.Hashbrown.Proofs.X86.CliParseCmd`)

Proves the 24-byte `sret` command parser `hashbrown_cli::parse_command(outPtr, linePtr, lineLen) -> outPtr`
against the shared pure parser `CaseStudies.Hashbrown.Pure.parseCliCommand`, composing
`strip_prefix`, `split_once_space`, `parse_decimal_u64`, and `bytes_eq`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded ObjDataAtom)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Generated.X86.HbCliParseCmdCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.Fact.stepOp,
    L2.opMapVars, List.map, List.length_nil, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 1. Pure List, Slice, & Reclaim Helpers -/

private theorem stripBytePrefix_eq_pure (pfx bs : List (BitVec 8)) :
    Pure.stripBytePrefix pfx bs = stripBytePrefix pfx bs := by
  induction pfx generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      simp only [Pure.stripBytePrefix, stripBytePrefix]
      split <;> simp [ih]

private theorem splitFirstByte_eq_pure (sep : BitVec 8) (bs : List (BitVec 8)) :
    Pure.splitFirstByte sep bs = splitFirstByte sep bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Pure.splitFirstByte, splitFirstByte, ih]

private theorem stripBytePrefix_eq_append {pfx bs rest : List (BitVec 8)}
    (h : stripBytePrefix pfx bs = some rest) : bs = pfx ++ rest := by
  induction pfx generalizing bs with
  | nil => simp [stripBytePrefix] at h; exact h
  | cons p ps ih =>
    cases bs with
    | nil => simp [stripBytePrefix] at h
    | cons b bs' =>
      simp only [stripBytePrefix] at h
      split at h
      · rename_i heq
        have hpb : p = b := beq_iff_eq.mp heq
        subst hpb
        simp only [List.cons_append, ih h]
      · cases h

private theorem splitFirstByte_eq_append {sep : BitVec 8} {bs lhs rhs : List (BitVec 8)}
    (h : splitFirstByte sep bs = some (lhs, rhs)) : bs = lhs ++ [sep] ++ rhs := by
  induction bs generalizing lhs with
  | nil => simp [splitFirstByte] at h
  | cons b rest ih =>
    simp only [splitFirstByte] at h
    split at h
    · rename_i heq
      have hbs : b = sep := beq_iff_eq.mp heq
      subst hbs
      cases h; rfl
    · cases hRec : splitFirstByte sep rest with
      | none => rw [hRec] at h; cases h
      | some p =>
        rw [hRec] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [List.cons_append] using congrArg (b :: ·) (ih hRec)

private theorem bupd_reclaim_uninit_u64 (a : BitVec 64) (v : BitVec 64) :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := by
  dsimp only [X86.ptsToU64]
  have h := X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)
  rw [show (AsmCore.leBytes64 v).length = 8 from rfl] at h
  exact h

private theorem bupd_sepConj_pair {P Q P' Q' : X86.SepProp}
    (hP : P ⊢ |==> P') (hQ : Q ⊢ |==> Q') : (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  X86.Entails.trans (X86.sepConj_mono hP hQ) (X86.bupd_sepConj _ _)

private theorem bupd_reclaim_splitOnceSret (a bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) :
    splitOnceSretOwn a bsPtr res ⊢ |==> X86.ptsToUninit a 32 := by
  have h8_24 : X86.ptsToUninit a 32 = (X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 24) := by
    have h := X86.ptsToUninit_add (addr := a) (n := 8) (m := 24) (by omega)
    simpa using h
  have h32 : X86.ptsToUninit a 32 =
      (X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 8 ∗
        X86.ptsToUninit (a + 16#64) 8 ∗ X86.ptsToUninit (a + 24#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := a) (n := 8) (m := 24) (by omega)
    have h2 := X86.ptsToUninit_add (addr := a + 8#64) (n := 8) (m := 16) (by omega)
    have h3 := X86.ptsToUninit_add (addr := a + 16#64) (n := 8) (m := 8) (by omega)
    have ha16 : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha24 : a + 16#64 + 8#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16] at h2; rw [ha24] at h3
    rw [show (32 : Nat) = 8 + 24 from rfl, h1, show (24 : Nat) = 8 + 16 from rfl, h2,
        show (16 : Nat) = 8 + 8 from rfl, h3]
  cases res with
  | none =>
    dsimp only [splitOnceSretOwn]
    rw [h8_24]
    exact X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_uninit_u64 a 0#64) X86.Entails.rfl)
      (X86.bupd_frame_r _ _)
  | some p =>
    rcases p with ⟨lhs, rhs⟩
    dsimp only [splitOnceSretOwn]
    rw [h32]
    exact bupd_sepConj_pair (bupd_reclaim_uninit_u64 a bsPtr)
      (bupd_sepConj_pair (bupd_reclaim_uninit_u64 (a + 8#64) _)
        (bupd_sepConj_pair (bupd_reclaim_uninit_u64 (a + 16#64) _)
          (bupd_reclaim_uninit_u64 (a + 24#64) _)))

private theorem bupd_reclaim_ab40 (ab0 bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) :
    (X86.ptsToUninit ab0 8 ∗ splitOnceSretOwn (ab0 + 8#64) bsPtr res) ⊢
      |==> X86.ptsToUninit ab0 40 := by
  have h40 : X86.ptsToUninit ab0 40 = (X86.ptsToUninit ab0 8 ∗ X86.ptsToUninit (ab0 + 8#64) 32) := by
    have h := X86.ptsToUninit_add (addr := ab0) (n := 8) (m := 32) (by omega)
    simpa using h
  rw [h40]
  exact X86.Entails.trans
    (X86.sepConj_mono X86.Entails.rfl (bupd_reclaim_splitOnceSret (ab0 + 8#64) bsPtr res))
    (X86.bupd_frame_l _ _)

private theorem bupd_finish_post {A1 A2 B C : X86.SepProp} {φ ψ : Prop}
    (hφ : φ) (hψ : ψ) (hRec : A1 ⊢ |==> A2) :
    (B ∗ C ∗ A1) ⊢ |==> ((⌜φ⌝ ∗ (A2 ∗ X86.emp)) ∗ (⌜ψ⌝ ∗ B ∗ C)) := by
  refine X86.Entails.trans (by sep_perm : (B ∗ C ∗ A1) ⊢ (A1 ∗ (B ∗ C))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hRec X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  refine X86.sepConj_mono ?_ (X86.pure_sepConj_intro_left hψ X86.Entails.rfl)
  exact X86.pure_sepConj_intro_left hφ (X86.Entails.of_eq (X86.sepConj_emp _).symm)

private theorem dup_str_from_ctx {ctx P1 P2 P3 S : X86.SepProp} [X86.SepPersistent ctx]
    (hS : ctx ⊢ S) :
    (P1 ∗ P2 ∗ P3 ∗ ctx) ⊢ ((P2 ∗ S) ∗ (P1 ∗ P3 ∗ ctx)) := by
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
      (X86.sepConj_mono hS X86.Entails.rfl))))) ?_
  sep_perm

private theorem drop_str_after_call {P1 P2 P3 S C : X86.SepProp} :
    ((P2 ∗ S) ∗ (P1 ∗ P3 ∗ C)) ⊢ (P1 ∗ P2 ∗ P3 ∗ C) := by
  refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_elim_left _ _) X86.Entails.rfl) ?_
  sep_perm

private theorem ptsTo_split_prefix {base : BitVec 64} {dq : Dfrac} {pfx bs rest : List (BitVec 8)}
    (hLen : bs.length < 2 ^ 64) (hStrip : stripBytePrefix pfx bs = some rest) :
    X86.ptsTo base dq bs =
      (X86.ptsTo base dq pfx ∗ X86.ptsTo (base + BitVec.ofNat 64 pfx.length) dq rest) := by
  have hEq := stripBytePrefix_eq_append hStrip
  have hSum : pfx.length + rest.length ≤ 2 ^ 64 := by
    have := congrArg List.length hEq; rw [List.length_append] at this; omega
  calc X86.ptsTo base dq bs
      = X86.ptsTo base dq (pfx ++ rest) := by rw [← hEq]
    _ = X86.ptsTo base dq pfx ∗ X86.ptsTo (base + BitVec.ofNat 64 pfx.length) dq rest :=
      X86.ptsTo_append hSum

private theorem bv64_add_ne_zero {a : BitVec 64} {n : Nat}
    (ha : a ≠ 0#64) (hLt : a.toNat + n < 2 ^ 64) : a + BitVec.ofNat 64 n ≠ 0#64 := by
  intro hEq
  have h1 := congrArg BitVec.toNat hEq
  have haPos : 0 < a.toNat := by
    by_cases h0 : a.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) ha
    · omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt hLt] at h1
  simp only [show (0#64).toNat = 0 by decide] at h1
  omega

private theorem toNat_ofNat64_eq {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_and_self_ne_zero {x : BitVec 64} (hx : x ≠ 0#64) :
    (x &&& x == 0#64) = false := by
  rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hx

public section

/-! ## 2. Command Literal `.rodata` Atoms & `parse_command` Contracts -/

abbrev cliInsertStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_3Atom
abbrev cliRemoveStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_4Atom
abbrev cliGetStrAtom : ObjDataAtom := hashbrown_cli_bin_cst4Atom
abbrev cliContainsStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_6Atom
abbrev cliWithCapStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_7Atom
abbrev cliLenStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_8Atom
abbrev cliIsEmptyStrAtom : ObjDataAtom := cst8Atom
abbrev cliClearStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_10Atom

/-- Context assumptions for the 8 read-only CLI command strings referenced by `parse_command`. -/
structure CliCmdStringsCtx (pl : LinkPlacement) (ctx : X86.SepProp) : Prop where
  insertDef : pl.isUndefWeakTarget (.atom cliInsertStrAtom.id 0) = false
  insertPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliInsertStrAtom.id) .discarded (AsmCore.Process.bytesOfString "insert ")
  removeDef : pl.isUndefWeakTarget (.atom cliRemoveStrAtom.id 0) = false
  removePts : ctx ⊢ X86.ptsTo (pl.atomAddr cliRemoveStrAtom.id) .discarded (AsmCore.Process.bytesOfString "remove ")
  getDef : pl.isUndefWeakTarget (.atom cliGetStrAtom.id 0) = false
  getPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliGetStrAtom.id) .discarded (AsmCore.Process.bytesOfString "get ")
  containsDef : pl.isUndefWeakTarget (.atom cliContainsStrAtom.id 0) = false
  containsPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliContainsStrAtom.id) .discarded (AsmCore.Process.bytesOfString "contains ")
  withCapDef : pl.isUndefWeakTarget (.atom cliWithCapStrAtom.id 0) = false
  withCapPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliWithCapStrAtom.id) .discarded (AsmCore.Process.bytesOfString "with_capacity ")
  lenDef : pl.isUndefWeakTarget (.atom cliLenStrAtom.id 0) = false
  lenPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliLenStrAtom.id) .discarded (AsmCore.Process.bytesOfString "len")
  isEmptyDef : pl.isUndefWeakTarget (.atom cliIsEmptyStrAtom.id 0) = false
  isEmptyPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliIsEmptyStrAtom.id) .discarded (AsmCore.Process.bytesOfString "is_empty")
  clearDef : pl.isUndefWeakTarget (.atom cliClearStrAtom.id 0) = false
  clearPts : ctx ⊢ X86.ptsTo (pl.atomAddr cliClearStrAtom.id) .discarded (AsmCore.Process.bytesOfString "clear")

/-- Spatial ownership of `Option<PureCliCmd>` in a 24-byte `sret` slot at `outPtr`. -/
@[expose] def cliCmdSretOwn (outPtr : BitVec 64) (cmd : Option PureCliCmd) : X86.SepProp :=
  match cmd with
  | none =>
      X86.ptsToU64 outPtr .full 0xffffffffffffffff#64 ∗ X86.ptsToUninit (outPtr + 8#64) 16
  | some (.insert k v) =>
      X86.ptsToU64 outPtr .full 0#64 ∗
      X86.ptsToU64 (outPtr + 8#64) .full k ∗
      X86.ptsToU64 (outPtr + 16#64) .full v
  | some (.get k) =>
      X86.ptsToU64 outPtr .full 1#64 ∗
      X86.ptsToU64 (outPtr + 8#64) .full k ∗
      X86.ptsToUninit (outPtr + 16#64) 8
  | some (.remove k) =>
      X86.ptsToU64 outPtr .full 2#64 ∗
      X86.ptsToU64 (outPtr + 8#64) .full k ∗
      X86.ptsToUninit (outPtr + 16#64) 8
  | some (.contains k) =>
      X86.ptsToU64 outPtr .full 3#64 ∗
      X86.ptsToU64 (outPtr + 8#64) .full k ∗
      X86.ptsToUninit (outPtr + 16#64) 8
  | some (.withCapacity cap) =>
      X86.ptsToU64 outPtr .full 4#64 ∗
      X86.ptsToU64 (outPtr + 8#64) .full cap ∗
      X86.ptsToUninit (outPtr + 16#64) 8
  | some .len =>
      X86.ptsToU64 outPtr .full 5#64 ∗ X86.ptsToUninit (outPtr + 8#64) 16
  | some .isEmpty =>
      X86.ptsToU64 outPtr .full 6#64 ∗ X86.ptsToUninit (outPtr + 8#64) 16
  | some .clear =>
      X86.ptsToU64 outPtr .full 7#64 ∗ X86.ptsToUninit (outPtr + 8#64) 16

/-- V4 contract for `hashbrown_cli::parse_command(outPtr, linePtr, lineLen) -> outPtr`. -/
@[expose] def cliParseCommandV4Spec (outPtr linePtr : BitVec 64) (dq : Dfrac)
    (line : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 pout, .int .w64 pline, .int .w64 len, _, _, _] =>
      ⌜pout = outPtr ∧ pline = linePtr ∧ len.toNat = line.length ∧
        linePtr ≠ 0#64 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
        linePtr.toNat + line.length < 2 ^ 64 ∧ line.length < 2 ^ 64⌝ ∗
      X86.ptsToUninit outPtr 24 ∗ X86.ptsTo linePtr dq line
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 outPtr]⌝ ∗
    cliCmdSretOwn outPtr (parseCliCommand line) ∗
    X86.ptsTo linePtr dq line

/-- ABI `FnSpec` for `hashbrown_cli::parse_command`. -/
@[expose] def cliParseCommandFnSpec (outPtr linePtr : BitVec 64) (dq : Dfrac)
    (line : List (BitVec 8)) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 3072
  tls := tls
  spec := cliParseCommandV4Spec outPtr linePtr dq line

end

/-! ## 3. Private Block-Level Proof Helpers -/

private def cliParseCmdPost (ab0 pout pline : BitVec 64) (dq : Dfrac) (line : List (BitVec 8)) :
    List Val → X86.SepProp := fun rets =>
  |==> ((⌜ab0.toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit ab0 40 ∗ X86.emp)) ∗
    (⌜rets = [.int .w64 pout]⌝ ∗ cliCmdSretOwn pout (parseCliCommand line) ∗ X86.ptsTo pline dq line))

private theorem ptsToUninit24_split_8_16 (pout : BitVec 64) :
    X86.ptsToUninit pout 24 = (X86.ptsToUninit pout 8 ∗ X86.ptsToUninit (pout + 8#64) 16) := by
  have h := X86.ptsToUninit_add (addr := pout) (n := 8) (m := 16) (by omega)
  simpa using h

private theorem ptsToUninit24_split_8_8_8 (pout : BitVec 64) :
    X86.ptsToUninit pout 24 =
      (X86.ptsToUninit pout 8 ∗ X86.ptsToUninit (pout + 8#64) 8 ∗ X86.ptsToUninit (pout + 16#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := pout) (n := 8) (m := 16) (by omega)
  have h2 := X86.ptsToUninit_add (addr := pout + 8#64) (n := 8) (m := 8) (by omega)
  have ha16 : pout + 8#64 + 8#64 = pout + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha16] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem ptsToUninit40_split_8_32 (ab0 : BitVec 64) :
    X86.ptsToUninit ab0 40 = (X86.ptsToUninit ab0 8 ∗ X86.ptsToUninit (ab0 + 8#64) 32) := by
  have h := X86.ptsToUninit_add (addr := ab0) (n := 8) (m := 32) (by omega)
  simpa using h

/-- Block 25: `mov %rbx, %rax; ret`. -/
private theorem cliParseCmd_blk25
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp)
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (R : X86.SepProp) (hRec : R ⊢ |==> X86.ptsToUninit (ab 0) 40) :
    (cliCmdSretOwn pout (parseCliCommand line) ∗ X86.ptsTo pline dq line ∗ R ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 25
      [.int .w64 pout] := by
  prog_steps_block
  dsimp only [cliParseCmdPost]
  norm_l2_alias
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_elim_left _ _))) ?_
  exact bupd_finish_post hAbBd trivial hRec

/-- Block 24: `movq $-1, (%rbx); br 25`. -/
private theorem cliParseCmd_blk24
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp)
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (R : X86.SepProp) (hRec : R ⊢ |==> X86.ptsToUninit (ab 0) 40)
    (hNone : parseCliCommand line = none) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ R ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 24
      [.int .w64 pout] := by
  rw [ptsToUninit24_split_8_16 pout]
  prog_steps_block
  refine X86.Entails.trans ?_ (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd R hRec)
  rw [hNone]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm

/-- Block 22: `bytes_eq "clear"` -> tag 7 or Block 24. -/
private theorem cliParseCmd_blk22
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineLt : line.length < 2 ^ 64)
    (hNo10 : Prog.fns 10 = none)
    (hCallBytesEq : ext.calls 10 ccSysv6
      (cliBytesEqV4Spec pline dq line (ext.symAddr 12) .discarded (AsmCore.Process.bytesOfString "clear")))
    (hClearPts : ctx ⊢ X86.ptsTo (ext.symAddr 12) .discarded (AsmCore.Process.bytesOfString "clear"))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (h3 : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none)
    (h4 : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line = none)
    (h5 : stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line = none)
    (h6 : (line == AsmCore.Process.bytesOfString "len") = false)
    (h7 : (line == AsmCore.Process.bytesOfString "is_empty") = false) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 22
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  have hCmdEq : parseCliCommand line =
      if (line == AsmCore.Process.bytesOfString "clear") = true then some .clear else none := by
    unfold parseCliCommand
    simp only [stripBytePrefix_eq_pure,
      h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (line == AsmCore.Process.bytesOfString "clear") = true
    · simp [hc]
    · simp [hc]
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hClearPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 10)
    (spec := cliBytesEqV4Spec pline dq line (ext.symAddr 12) .discarded
      (AsmCore.Process.bytesOfString "clear"))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo10 hCallBytesEq ?_ ?_
  · dsimp only [cliBytesEqV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliBytesEqV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hTrunc⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    by_cases hClear : (line == AsmCore.Process.bytesOfString "clear") = true
    · have hT1 : BitVec.truncate W.w8.bits r = 1#8 := by simp only [hClear, ↓reduceIte] at hTrunc; exact hTrunc
      simp only [hT1, show (1#8 &&& 1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [ptsToUninit24_split_8_16 pout]
      prog_steps_block
      refine X86.Entails.trans ?_
        (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
      rw [hCmdEq]; simp only [hClear, ↓reduceIte]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm
    · have hT0 : BitVec.truncate W.w8.bits r = 0#8 := by simp only [hClear] at hTrunc; exact hTrunc
      simp only [hT0, show (0#8 &&& 0#8 == 0#8) = true by decide, ↓reduceIte]
      exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _)
        (by rw [hCmdEq]; simp [hClear])

/-- Block 20: `bytes_eq "is_empty"` -> tag 6 or Block 22. -/
private theorem cliParseCmd_blk20
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineLt : line.length < 2 ^ 64)
    (hNo10 : Prog.fns 10 = none)
    (hCallBytesEq : ext.calls 10 ccSysv6
      (cliBytesEqV4Spec pline dq line (ext.symAddr 11) .discarded (AsmCore.Process.bytesOfString "is_empty")))
    (hIsEmptyPts : ctx ⊢ X86.ptsTo (ext.symAddr 11) .discarded (AsmCore.Process.bytesOfString "is_empty"))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (h3 : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none)
    (h4 : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line = none)
    (h5 : stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line = none)
    (h6 : (line == AsmCore.Process.bytesOfString "len") = false)
    (hNext : (line == AsmCore.Process.bytesOfString "is_empty") = false →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 22
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 20
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hIsEmptyPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 10)
    (spec := cliBytesEqV4Spec pline dq line (ext.symAddr 11) .discarded
      (AsmCore.Process.bytesOfString "is_empty"))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo10 hCallBytesEq ?_ ?_
  · dsimp only [cliBytesEqV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliBytesEqV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hTrunc⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    by_cases hIsEmp : (line == AsmCore.Process.bytesOfString "is_empty") = true
    · have hT1 : BitVec.truncate W.w8.bits r = 1#8 := by simp only [hIsEmp, ↓reduceIte] at hTrunc; exact hTrunc
      have hCmd : parseCliCommand line = some .isEmpty := by
        unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, h4, h5, h6, hIsEmp]
      simp only [hT1, show (1#8 &&& 1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [ptsToUninit24_split_8_16 pout]
      prog_steps_block
      refine X86.Entails.trans ?_
        (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
      rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm
    · have hIsEmpF : (line == AsmCore.Process.bytesOfString "is_empty") = false := by
        cases h : (line == AsmCore.Process.bytesOfString "is_empty") <;> simp_all
      have hT0 : BitVec.truncate W.w8.bits r = 0#8 := by
        simp only [hIsEmpF, Bool.false_eq_true, ↓reduceIte] at hTrunc; exact hTrunc
      simp only [hT0, show (0#8 &&& 0#8 == 0#8) = true by decide, ↓reduceIte]
      exact hNext hIsEmpF

/-- Block 18: `bytes_eq "len"` -> tag 5 or Block 20. -/
private theorem cliParseCmd_blk18
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineLt : line.length < 2 ^ 64)
    (hNo10 : Prog.fns 10 = none)
    (hCallBytesEq : ext.calls 10 ccSysv6
      (cliBytesEqV4Spec pline dq line (ext.symAddr 9) .discarded (AsmCore.Process.bytesOfString "len")))
    (hLenPts : ctx ⊢ X86.ptsTo (ext.symAddr 9) .discarded (AsmCore.Process.bytesOfString "len"))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (h3 : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none)
    (h4 : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line = none)
    (h5 : stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line = none)
    (hNext : (line == AsmCore.Process.bytesOfString "len") = false →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 20
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 18
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hLenPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 10)
    (spec := cliBytesEqV4Spec pline dq line (ext.symAddr 9) .discarded
      (AsmCore.Process.bytesOfString "len"))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo10 hCallBytesEq ?_ ?_
  · dsimp only [cliBytesEqV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliBytesEqV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hTrunc⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    by_cases hLenCmd : (line == AsmCore.Process.bytesOfString "len") = true
    · have hT1 : BitVec.truncate W.w8.bits r = 1#8 := by simp only [hLenCmd, ↓reduceIte] at hTrunc; exact hTrunc
      have hCmd : parseCliCommand line = some .len := by
        unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, h4, h5, hLenCmd]
      simp only [hT1, show (1#8 &&& 1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [ptsToUninit24_split_8_16 pout]
      prog_steps_block
      refine X86.Entails.trans ?_
        (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
      rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm
    · have hLenF : (line == AsmCore.Process.bytesOfString "len") = false := by
        cases h : (line == AsmCore.Process.bytesOfString "len") <;> simp_all
      have hT0 : BitVec.truncate W.w8.bits r = 0#8 := by
        simp only [hLenF, Bool.false_eq_true, ↓reduceIte] at hTrunc; exact hTrunc
      simp only [hT0, show (0#8 &&& 0#8 == 0#8) = true by decide, ↓reduceIte]
      exact hNext hLenF

/-- Block 14: `strip_prefix "with_capacity "` -> `parse_dec` + `cap ≤ 4096` -> tag 4 or Block 18. -/
private theorem cliParseCmd_blk14
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineNz : pline ≠ 0#64)
    (hLineBd : pline.toNat + line.length < 2 ^ 64) (hLineLt : line.length < 2 ^ 64)
    (hNo2 : Prog.fns 2 = none) (hNo4 : Prog.fns 4 = none)
    (hCallStrip : ext.calls 2 ccSysv6Ret2
      (cliStripPrefixV4Spec pline dq line (ext.symAddr 8) .discarded (AsmCore.Process.bytesOfString "with_capacity ")))
    (hCallDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 4 ccSysv6Ret2 (cliParseDecimalU64V4Spec bsPtr dq bs))
    (hWithCapPts : ctx ⊢ X86.ptsTo (ext.symAddr 8) .discarded (AsmCore.Process.bytesOfString "with_capacity "))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (h3 : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none)
    (h4 : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line = none)
    (hNext : stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line = none →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 18
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 14
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hWithCapPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 2)
    (spec := cliStripPrefixV4Spec pline dq line (ext.symAddr 8) .discarded
      (AsmCore.Process.bytesOfString "with_capacity "))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo2 hCallStrip ?_ ?_
  · dsimp only [cliStripPrefixV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineNz, hLineBd, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliStripPrefixV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r0 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r1 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hMatch⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    cases hStrip : stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line with
    | none =>
      rw [hStrip] at hMatch; subst hMatch
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      exact hNext hStrip
    | some rest =>
      rw [hStrip] at hMatch; rcases hMatch with ⟨rfl, rfl⟩
      have hRestLen : rest.length + 14 = line.length := by
        have := congrArg List.length (stripBytePrefix_eq_append hStrip)
        rw [List.length_append] at this; simp only [show (AsmCore.Process.bytesOfString "with_capacity ").length = 14 by decide] at this; omega
      have hNz : pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "with_capacity ").length ≠ 0#64 :=
        bv64_add_ne_zero hLineNz (by simp only [show (AsmCore.Process.bytesOfString "with_capacity ").length = 14 by decide]; omega)
      simp only [bv64_and_self_ne_zero hNz, Bool.false_eq_true, ↓reduceIte]
      have hSplit := ptsTo_split_prefix (base := pline) (dq := dq) hLineLt hStrip
      have hIn : (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
          (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "with_capacity ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "with_capacity ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) := by
        rw [hSplit]; sep_perm
      prog_steps_block
      refine X86.Entails.trans hIn ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
        (spec := cliParseDecimalU64V4Spec (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "with_capacity ").length) dq rest)
        (F := X86.ptsTo pline dq (AsmCore.Process.bytesOfString "with_capacity ") ∗
          X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
        hNo4 (hCallDec _ rest) ?_ ?_
      · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
      · intro rets'
        dsimp only [cliParseDecimalU64V4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d0 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d1 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets', hDecMatch⟩ => ?_
        subst hRets'
        have hOut : (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "with_capacity ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "with_capacity ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) ⊢
            (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) := by
          rw [hSplit]; sep_perm
        refine X86.Entails.trans hOut ?_
        prog_steps_block
        norm_l2_alias
        cases hDec : AsmCore.parseDecimalU64 rest with
        | none =>
          rw [hDec] at hDecMatch; subst hDecMatch
          have hNone : parseCliCommand line = none := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, h4, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
          exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _) hNone
        | some cap =>
          rw [hDec] at hDecMatch; rcases hDecMatch with ⟨rfl, rfl⟩
          simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          by_cases hCapOk : cap.toNat ≤ PureMaxWithCapacity
          · have hUgeF : (0x1001#64).ule cap = false := by
              simp only [BitVec.ule, decide_eq_false_iff_not, show (0x1001#64).toNat = 4097 by decide]
              unfold PureMaxWithCapacity at hCapOk; omega
            have hCmd : parseCliCommand line = some (.withCapacity cap) := by
              unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, h4, hStrip, hDec, hCapOk, guard]
            simp only [evalCmpPred, L2.cmpPredInvert, hUgeF, Bool.false_eq_true, ↓reduceIte]
            rw [ptsToUninit24_split_8_8_8 pout]
            prog_steps_block
            refine X86.Entails.trans ?_
              (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
            rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm
          · have hUgeT : (0x1001#64).ule cap = true := by
              simp only [BitVec.ule, decide_eq_true_eq, show (0x1001#64).toNat = 4097 by decide]
              unfold PureMaxWithCapacity at hCapOk; omega
            have hNone : parseCliCommand line = none := by
              unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, h4, hStrip, hDec, hCapOk, guard]
            simp only [evalCmpPred, L2.cmpPredInvert, hUgeT, ↓reduceIte]
            exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _) hNone

/-- Block 11: `strip_prefix "contains "` -> `parse_dec` -> tag 3 or Block 14. -/
private theorem cliParseCmd_blk11
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineNz : pline ≠ 0#64)
    (hLineBd : pline.toNat + line.length < 2 ^ 64) (hLineLt : line.length < 2 ^ 64)
    (hNo2 : Prog.fns 2 = none) (hNo4 : Prog.fns 4 = none)
    (hCallStrip : ext.calls 2 ccSysv6Ret2
      (cliStripPrefixV4Spec pline dq line (ext.symAddr 7) .discarded (AsmCore.Process.bytesOfString "contains ")))
    (hCallDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 4 ccSysv6Ret2 (cliParseDecimalU64V4Spec bsPtr dq bs))
    (hContainsPts : ctx ⊢ X86.ptsTo (ext.symAddr 7) .discarded (AsmCore.Process.bytesOfString "contains "))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (h3 : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none)
    (hNext : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line = none →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 14
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 11
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hContainsPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 2)
    (spec := cliStripPrefixV4Spec pline dq line (ext.symAddr 7) .discarded
      (AsmCore.Process.bytesOfString "contains "))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo2 hCallStrip ?_ ?_
  · dsimp only [cliStripPrefixV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineNz, hLineBd, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliStripPrefixV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r0 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r1 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hMatch⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    cases hStrip : stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line with
    | none =>
      rw [hStrip] at hMatch; subst hMatch
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      exact hNext hStrip
    | some rest =>
      rw [hStrip] at hMatch; rcases hMatch with ⟨rfl, rfl⟩
      have hRestLen : rest.length + 9 = line.length := by
        have := congrArg List.length (stripBytePrefix_eq_append hStrip)
        rw [List.length_append] at this; simp only [show (AsmCore.Process.bytesOfString "contains ").length = 9 by decide] at this; omega
      have hNz : pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "contains ").length ≠ 0#64 :=
        bv64_add_ne_zero hLineNz (by simp only [show (AsmCore.Process.bytesOfString "contains ").length = 9 by decide]; omega)
      simp only [bv64_and_self_ne_zero hNz, Bool.false_eq_true, ↓reduceIte]
      have hSplit := ptsTo_split_prefix (base := pline) (dq := dq) hLineLt hStrip
      have hIn : (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
          (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "contains ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "contains ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) := by
        rw [hSplit]; sep_perm
      prog_steps_block
      refine X86.Entails.trans hIn ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
        (spec := cliParseDecimalU64V4Spec (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "contains ").length) dq rest)
        (F := X86.ptsTo pline dq (AsmCore.Process.bytesOfString "contains ") ∗
          X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
        hNo4 (hCallDec _ rest) ?_ ?_
      · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
      · intro rets'
        dsimp only [cliParseDecimalU64V4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d0 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d1 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets', hDecMatch⟩ => ?_
        subst hRets'
        have hOut : (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "contains ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "contains ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) ⊢
            (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) := by
          rw [hSplit]; sep_perm
        refine X86.Entails.trans hOut ?_
        prog_steps_block
        norm_l2_alias
        cases hDec : AsmCore.parseDecimalU64 rest with
        | none =>
          rw [hDec] at hDecMatch; subst hDecMatch
          have hNone : parseCliCommand line = none := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
          exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _) hNone
        | some k =>
          rw [hDec] at hDecMatch; rcases hDecMatch with ⟨rfl, rfl⟩
          have hCmd : parseCliCommand line = some (.contains k) := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, h3, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          rw [ptsToUninit24_split_8_8_8 pout]
          prog_steps_block
          refine X86.Entails.trans ?_
            (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
          rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm

/-- Block 8: `strip_prefix "get "` -> `parse_dec` -> tag 1 or Block 11. -/
private theorem cliParseCmd_blk8
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineNz : pline ≠ 0#64)
    (hLineBd : pline.toNat + line.length < 2 ^ 64) (hLineLt : line.length < 2 ^ 64)
    (hNo2 : Prog.fns 2 = none) (hNo4 : Prog.fns 4 = none)
    (hCallStrip : ext.calls 2 ccSysv6Ret2
      (cliStripPrefixV4Spec pline dq line (ext.symAddr 6) .discarded (AsmCore.Process.bytesOfString "get ")))
    (hCallDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 4 ccSysv6Ret2 (cliParseDecimalU64V4Spec bsPtr dq bs))
    (hGetPts : ctx ⊢ X86.ptsTo (ext.symAddr 6) .discarded (AsmCore.Process.bytesOfString "get "))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (h2 : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none)
    (hNext : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line = none →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 11
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 8
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hGetPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 2)
    (spec := cliStripPrefixV4Spec pline dq line (ext.symAddr 6) .discarded
      (AsmCore.Process.bytesOfString "get "))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo2 hCallStrip ?_ ?_
  · dsimp only [cliStripPrefixV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineNz, hLineBd, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliStripPrefixV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r0 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r1 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hMatch⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    cases hStrip : stripBytePrefix (AsmCore.Process.bytesOfString "get ") line with
    | none =>
      rw [hStrip] at hMatch; subst hMatch
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      exact hNext hStrip
    | some rest =>
      rw [hStrip] at hMatch; rcases hMatch with ⟨rfl, rfl⟩
      have hRestLen : rest.length + 4 = line.length := by
        have := congrArg List.length (stripBytePrefix_eq_append hStrip)
        rw [List.length_append] at this; simp only [show (AsmCore.Process.bytesOfString "get ").length = 4 by decide] at this; omega
      have hNz : pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "get ").length ≠ 0#64 :=
        bv64_add_ne_zero hLineNz (by simp only [show (AsmCore.Process.bytesOfString "get ").length = 4 by decide]; omega)
      simp only [bv64_and_self_ne_zero hNz, Bool.false_eq_true, ↓reduceIte]
      have hSplit := ptsTo_split_prefix (base := pline) (dq := dq) hLineLt hStrip
      have hIn : (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
          (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "get ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "get ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) := by
        rw [hSplit]; sep_perm
      prog_steps_block
      refine X86.Entails.trans hIn ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
        (spec := cliParseDecimalU64V4Spec (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "get ").length) dq rest)
        (F := X86.ptsTo pline dq (AsmCore.Process.bytesOfString "get ") ∗
          X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
        hNo4 (hCallDec _ rest) ?_ ?_
      · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
      · intro rets'
        dsimp only [cliParseDecimalU64V4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d0 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d1 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets', hDecMatch⟩ => ?_
        subst hRets'
        have hOut : (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "get ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "get ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) ⊢
            (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) := by
          rw [hSplit]; sep_perm
        refine X86.Entails.trans hOut ?_
        prog_steps_block
        norm_l2_alias
        cases hDec : AsmCore.parseDecimalU64 rest with
        | none =>
          rw [hDec] at hDecMatch; subst hDecMatch
          have hNone : parseCliCommand line = none := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
          exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _) hNone
        | some k =>
          rw [hDec] at hDecMatch; rcases hDecMatch with ⟨rfl, rfl⟩
          have hCmd : parseCliCommand line = some (.get k) := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, h2, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          rw [ptsToUninit24_split_8_8_8 pout]
          prog_steps_block
          refine X86.Entails.trans ?_
            (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
          rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm

/-- Block 5: `strip_prefix "remove "` -> `parse_dec` -> tag 2 or Block 8. -/
private theorem cliParseCmd_blk5
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineNz : pline ≠ 0#64)
    (hLineBd : pline.toNat + line.length < 2 ^ 64) (hLineLt : line.length < 2 ^ 64)
    (hNo2 : Prog.fns 2 = none) (hNo4 : Prog.fns 4 = none)
    (hCallStrip : ext.calls 2 ccSysv6Ret2
      (cliStripPrefixV4Spec pline dq line (ext.symAddr 5) .discarded (AsmCore.Process.bytesOfString "remove ")))
    (hCallDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 4 ccSysv6Ret2 (cliParseDecimalU64V4Spec bsPtr dq bs))
    (hRemovePts : ctx ⊢ X86.ptsTo (ext.symAddr 5) .discarded (AsmCore.Process.bytesOfString "remove "))
    (h1 : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none)
    (hNext : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line = none →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 8
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit 5
      [.int .w64 pout, .int .w64 len, .int .w64 pline] := by
  prog_steps_block
  refine X86.Entails.trans (dup_str_from_ctx hRemovePts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 2)
    (spec := cliStripPrefixV4Spec pline dq line (ext.symAddr 5) .discarded
      (AsmCore.Process.bytesOfString "remove "))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo2 hCallStrip ?_ ?_
  · dsimp only [cliStripPrefixV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineNz, hLineBd, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliStripPrefixV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r0 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r1 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hMatch⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    cases hStrip : stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line with
    | none =>
      rw [hStrip] at hMatch; subst hMatch
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      exact hNext hStrip
    | some rest =>
      rw [hStrip] at hMatch; rcases hMatch with ⟨rfl, rfl⟩
      have hRestLen : rest.length + 7 = line.length := by
        have := congrArg List.length (stripBytePrefix_eq_append hStrip)
        rw [List.length_append] at this; simp only [show (AsmCore.Process.bytesOfString "remove ").length = 7 by decide] at this; omega
      have hNz : pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "remove ").length ≠ 0#64 :=
        bv64_add_ne_zero hLineNz (by simp only [show (AsmCore.Process.bytesOfString "remove ").length = 7 by decide]; omega)
      simp only [bv64_and_self_ne_zero hNz, Bool.false_eq_true, ↓reduceIte]
      have hSplit := ptsTo_split_prefix (base := pline) (dq := dq) hLineLt hStrip
      have hIn : (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
          (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "remove ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "remove ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) := by
        rw [hSplit]; sep_perm
      prog_steps_block
      refine X86.Entails.trans hIn ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
        (spec := cliParseDecimalU64V4Spec (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "remove ").length) dq rest)
        (F := X86.ptsTo pline dq (AsmCore.Process.bytesOfString "remove ") ∗
          X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
        hNo4 (hCallDec _ rest) ?_ ?_
      · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
      · intro rets'
        dsimp only [cliParseDecimalU64V4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d0 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun d1 => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets', hDecMatch⟩ => ?_
        subst hRets'
        have hOut : (X86.ptsTo (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "remove ").length) dq rest ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "remove ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)) ⊢
            (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) := by
          rw [hSplit]; sep_perm
        refine X86.Entails.trans hOut ?_
        prog_steps_block
        norm_l2_alias
        cases hDec : AsmCore.parseDecimalU64 rest with
        | none =>
          rw [hDec] at hDecMatch; subst hDecMatch
          have hNone : parseCliCommand line = none := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
          exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _) hNone
        | some k =>
          rw [hDec] at hDecMatch; rcases hDecMatch with ⟨rfl, rfl⟩
          have hCmd : parseCliCommand line = some (.remove k) := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, h1, hStrip, hDec]
          simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          rw [ptsToUninit24_split_8_8_8 pout]
          prog_steps_block
          refine X86.Entails.trans ?_
            (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _ (X86.bupd_intro _))
          rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm

/-- Entry Block 0: `strip_prefix "insert "` -> `split_once_space` -> `parse_dec k` -> `parse_dec v` -> tag 0. -/
private theorem cliParseCmd_blk0
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pline len : BitVec 64) (a3 a4 a5 : Val) (dq : Dfrac) (line : List (BitVec 8))
    (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (hAbBd : (ab 0).toNat + 40 ≤ 2 ^ 64)
    (hlen : len.toNat = line.length) (hLineNz : pline ≠ 0#64)
    (hLineBd : pline.toNat + line.length < 2 ^ 64) (hLineLt : line.length < 2 ^ 64)
    (hNo2 : Prog.fns 2 = none) (hNo3 : Prog.fns 3 = none) (hNo4 : Prog.fns 4 = none)
    (hCallStrip : ext.calls 2 ccSysv6Ret2
      (cliStripPrefixV4Spec pline dq line (ext.symAddr 1) .discarded (AsmCore.Process.bytesOfString "insert ")))
    (hCallSplit : ∀ (sretPtr bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 3 ccSysv6 (cliSplitOnceSpaceV4Spec sretPtr bsPtr dq bs))
    (hCallDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      ext.calls 4 ccSysv6Ret2 (cliParseDecimalU64V4Spec bsPtr dq bs))
    (hInsertPts : ctx ⊢ X86.ptsTo (ext.symAddr 1) .discarded (AsmCore.Process.bytesOfString "insert "))
    (hNext : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line = none →
      (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
        (cliParseCmdPost (ab 0) pout pline dq line)
        (cliParseCmdPost (ab 0) pout pline dq line) onExit 5
        [.int .w64 pout, .int .w64 len, .int .w64 pline]) :
    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
    wpFnTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
      rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn ab
      (cliParseCmdPost (ab 0) pout pline dq line)
      (cliParseCmdPost (ab 0) pout pline dq line) onExit
      [.int .w64 pout, .int .w64 pline, .int .w64 len, a3, a4, a5] := by
  prog_steps
  refine X86.Entails.trans (dup_str_from_ctx hInsertPts) ?_
  refine wpProgOps_call_ext (A := x86V4Arch) (sym := 2)
    (spec := cliStripPrefixV4Spec pline dq line (ext.symAddr 1) .discarded
      (AsmCore.Process.bytesOfString "insert "))
    (F := X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx)
    hNo2 hCallStrip ?_ ?_
  · dsimp only [cliStripPrefixV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
    norm_l2_alias
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    exact X86.pure_sepConj_intro_left ⟨trivial, hlen, rfl, by decide, hLineNz, hLineBd, hLineLt, by decide⟩ X86.Entails.rfl
  · intro rets
    dsimp only [cliStripPrefixV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r0 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun r1 => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets, hMatch⟩ => ?_
    subst hRets
    refine X86.Entails.trans drop_str_after_call ?_
    prog_steps_block
    try norm_l2_alias
    cases hStrip : stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line with
    | none =>
      rw [hStrip] at hMatch; subst hMatch
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      exact hNext hStrip
    | some rest =>
      rw [hStrip] at hMatch; rcases hMatch with ⟨rfl, rfl⟩
      have hRestLen : rest.length + 7 = line.length := by
        have := congrArg List.length (stripBytePrefix_eq_append hStrip)
        rw [List.length_append] at this; simp only [show (AsmCore.Process.bytesOfString "insert ").length = 7 by decide] at this; omega
      let restPtr := pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "insert ").length
      have hRestNz : restPtr ≠ 0#64 :=
        bv64_add_ne_zero hLineNz (by simp only [show (AsmCore.Process.bytesOfString "insert ").length = 7 by decide]; omega)
      have hRestBd : restPtr.toNat + rest.length < 2 ^ 64 := by
        dsimp only [restPtr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (AsmCore.Process.bytesOfString "insert ").length = 7 by decide,
            Nat.mod_eq_of_lt (by decide : 7 < 2 ^ 64),
            Nat.mod_eq_of_lt (by change pline.toNat + 7 < 2 ^ 64; omega)]
        omega
      have hRestNz' : (pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "insert ").length &&&
          pline + BitVec.ofNat 64 (AsmCore.Process.bytesOfString "insert ").length == 0#64) = false :=
        bv64_and_self_ne_zero hRestNz
      simp only [hRestNz', Bool.false_eq_true, ↓reduceIte]
      have hSplit : X86.ptsTo pline dq line =
          (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗ X86.ptsTo restPtr dq rest) :=
        ptsTo_split_prefix (base := pline) (dq := dq) hLineLt hStrip
      have hInSp : (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx) ⊢
          ((X86.ptsToUninit (ab 0 + 8#64) 32 ∗ X86.ptsTo restPtr dq rest) ∗
            (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)) := by
        rw [hSplit, ptsToUninit40_split_8_32 (ab 0)]; sep_perm
      prog_steps_block
      refine X86.Entails.trans hInSp ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 3)
        (spec := cliSplitOnceSpaceV4Spec (ab 0 + 8#64) restPtr dq rest)
        (F := X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
          X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)
        hNo3 (hCallSplit (ab 0 + 8#64) restPtr rest) ?_ ?_
      · dsimp only [cliSplitOnceSpaceV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        have hAb8Bd : (ab 0 + 8#64).toNat + 32 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (8#64).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]; omega
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left
          ⟨trivial, rfl, toNat_ofNat64_eq (by omega),
            hRestNz, hAb8Bd, hRestBd, by omega⟩ X86.Entails.rfl
      · intro retsSp
        dsimp only [cliSplitOnceSpaceV4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun hRetsSp => ?_
        subst hRetsSp
        cases hSp : splitFirstByte 0x20#8 rest with
        | none =>
          have hNone : parseCliCommand line = none := by
            unfold parseCliCommand; simp [stripBytePrefix_eq_pure, splitFirstByte_eq_pure, hStrip, hSp]
          have hPermN : ((splitOnceSretOwn (ab 0 + 8#64) restPtr none ∗
                X86.ptsTo restPtr dq rest) ∗
              (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)) ⊢
              (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 0#64) ∗
                X86.ptsToUninit (ab 0 + 8#64 + 8#64) 24 ∗
                X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx) := by
            rw [hSplit]; dsimp only [splitOnceSretOwn, X86.ptsToU64]; sep_perm
          refine X86.Entails.trans hPermN ?_
          prog_steps_block
          refine X86.Entails.trans ?_
            (cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd
              (X86.ptsToUninit (ab 0) 8 ∗ splitOnceSretOwn (ab 0 + 8#64) restPtr none)
              (bupd_reclaim_ab40 (ab 0) restPtr none) hNone)
          dsimp only [splitOnceSretOwn, X86.ptsToU64]; sep_perm
        | some p =>
          rcases p with ⟨ks, vs⟩
          have hRestApp := splitFirstByte_eq_append hSp
          have hLenSp : ks.length + 1 + vs.length = rest.length := by
            have := congrArg List.length hRestApp
            simp only [List.length_append, List.length_singleton] at this; omega
          have hSplitRest : X86.ptsTo restPtr dq rest =
              (X86.ptsTo restPtr dq ks ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs) := by
            have h1 : X86.ptsTo restPtr dq (ks ++ ([0x20#8] ++ vs)) =
                (X86.ptsTo restPtr dq ks ∗ X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq ([0x20#8] ++ vs)) :=
              X86.ptsTo_append (by simp only [List.length_append, List.length_singleton]; omega)
            have h2 : X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq ([0x20#8] ++ vs) =
                (X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                  X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length + BitVec.ofNat 64 1) dq vs) :=
              X86.ptsTo_append (by simp only [List.length_singleton]; omega)
            have hA : restPtr + BitVec.ofNat 64 ks.length + BitVec.ofNat 64 1 =
                restPtr + BitVec.ofNat 64 (ks.length + 1) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hA] at h2
            calc X86.ptsTo restPtr dq rest
                = X86.ptsTo restPtr dq (ks ++ ([0x20#8] ++ vs)) := by
                  rw [List.append_assoc] at hRestApp; rw [← hRestApp]
              _ = X86.ptsTo restPtr dq ks ∗ X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq ([0x20#8] ++ vs) := h1
              _ = _ := by rw [h2]
          have hPermS : ((splitOnceSretOwn (ab 0 + 8#64) restPtr (some (ks, vs)) ∗
                X86.ptsTo restPtr dq rest) ∗
              (X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)) ⊢
              (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
                X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
                X86.ptsTo restPtr dq ks ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs ∗
                X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx) := by
            rw [hSplitRest]; dsimp only [splitOnceSretOwn, X86.ptsToU64]
            have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
            have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
            have h32 : ab 0 + 8#64 + 24#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
            rw [h16, h24, h32]; sep_perm
          refine X86.Entails.trans hPermS ?_
          prog_steps_block
          simp only [beq_eq_false_iff_ne.mpr hRestNz, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (X86.ptsTo restPtr dq ks ∗
              (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
                X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs ∗
                X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx))) ?_
          refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
            (spec := cliParseDecimalU64V4Spec restPtr dq ks)
            (F := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
              X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
              X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
              X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
              X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs ∗
              X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
              X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)
            hNo4 (hCallDec restPtr ks) ?_ ?_
          · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
            norm_l2_alias
            refine X86.sepConj_mono ?_ X86.Entails.rfl
            exact X86.pure_sepConj_intro_left
              ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
          · intro retsK
            dsimp only [cliParseDecimalU64V4Spec]
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_elim fun k0 => ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_elim fun k1 => ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
            refine X86.pure_sepConj_elim_left fun ⟨hRetsK, hKMatch⟩ => ?_
            subst hRetsK
            prog_steps_block
            cases hDecK : AsmCore.parseDecimalU64 ks with
            | none =>
              rw [hDecK] at hKMatch; subst hKMatch
              have hNone : parseCliCommand line = none := by
                unfold parseCliCommand; simp [stripBytePrefix_eq_pure, splitFirstByte_eq_pure, hStrip, hSp, hDecK]
              simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
              refine X86.Entails.trans ?_
                (cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd
                  (X86.ptsToUninit (ab 0) 8 ∗ splitOnceSretOwn (ab 0 + 8#64) restPtr (some (ks, vs)))
                  (bupd_reclaim_ab40 (ab 0) restPtr (some (ks, vs))) hNone)
              rw [hSplit, hSplitRest]; dsimp only [splitOnceSretOwn, X86.ptsToU64]
              have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
              have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
              have h32 : ab 0 + 8#64 + 24#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
              rw [h16, h24, h32]; sep_perm
            | some k =>
              rw [hDecK] at hKMatch; rcases hKMatch with ⟨rfl, rfl⟩
              simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine X86.Entails.trans (by sep_perm : _ ⊢
                (X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs ∗
                  (X86.ptsTo restPtr dq ks ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                    X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                    X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
                    X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                    X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                    X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx))) ?_
              refine wpProgOps_call_ext (A := x86V4Arch) (sym := 4)
                (spec := cliParseDecimalU64V4Spec (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs)
                (F := X86.ptsTo restPtr dq ks ∗
                  X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
                  X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                  X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                  X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
                  X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                  X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                  X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)
                hNo4 (hCallDec (restPtr + BitVec.ofNat 64 (ks.length + 1)) vs) ?_ ?_
              · dsimp only [cliParseDecimalU64V4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
                norm_l2_alias
                refine X86.sepConj_mono ?_ X86.Entails.rfl
                exact X86.pure_sepConj_intro_left
                  ⟨trivial, toNat_ofNat64_eq (by omega), by omega⟩ X86.Entails.rfl
              · intro retsV
                dsimp only [cliParseDecimalU64V4Spec]
                refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
                refine X86.sepExists_elim fun v0 => ?_
                refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
                refine X86.sepExists_elim fun v1 => ?_
                refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
                refine X86.pure_sepConj_elim_left fun ⟨hRetsV, hVMatch⟩ => ?_
                subst hRetsV
                have hRecomb : (X86.ptsTo (restPtr + BitVec.ofNat 64 (ks.length + 1)) dq vs ∗
                    (X86.ptsTo restPtr dq ks ∗
                      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 restPtr) ∗
                      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 ks.length)) ∗
                      X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 (restPtr + BitVec.ofNat 64 (ks.length + 1))) ∗
                      X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 vs.length)) ∗
                      X86.ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
                      X86.ptsTo pline dq (AsmCore.Process.bytesOfString "insert ") ∗
                      X86.ptsToUninit pout 24 ∗ X86.ptsToUninit (ab 0) 8 ∗ ctx)) ⊢
                    (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗
                      (X86.ptsToUninit (ab 0) 8 ∗ splitOnceSretOwn (ab 0 + 8#64) restPtr (some (ks, vs))) ∗ ctx) := by
                  rw [hSplit, hSplitRest]; dsimp only [splitOnceSretOwn, X86.ptsToU64]
                  have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
                  have h24 : ab 0 + 8#64 + 16#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
                  have h32 : ab 0 + 8#64 + 24#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
                  rw [h16, h24, h32]; sep_perm
                refine X86.Entails.trans hRecomb ?_
                prog_steps_block
                norm_l2_alias
                cases hDecV : AsmCore.parseDecimalU64 vs with
                | none =>
                  rw [hDecV] at hVMatch; subst hVMatch
                  have hNone : parseCliCommand line = none := by
                    unfold parseCliCommand; simp [stripBytePrefix_eq_pure, splitFirstByte_eq_pure, hStrip, hSp, hDecK, hDecV]
                  simp only [show (BitVec.truncate W.w8.bits 0#64 &&& 1#8 == 0#8) = true by decide, ↓reduceIte]
                  exact cliParseCmd_blk24 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _
                    (bupd_reclaim_ab40 (ab 0) restPtr (some (ks, vs))) hNone
                | some v =>
                  rw [hDecV] at hVMatch; rcases hVMatch with ⟨rfl, rfl⟩
                  have hCmd : parseCliCommand line = some (.insert k v) := by
                    unfold parseCliCommand; simp [stripBytePrefix_eq_pure, splitFirstByte_eq_pure, hStrip, hSp, hDecK, hDecV]
                  simp only [show (BitVec.truncate W.w8.bits 1#64 &&& 1#8 == 0#8) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [ptsToUninit24_split_8_8_8 pout]
                  prog_steps_block
                  refine X86.Entails.trans ?_
                    (cliParseCmd_blk25 Prog ext cfg onExit ab pout pline dq line ctx hAbBd _
                      (bupd_reclaim_ab40 (ab 0) restPtr (some (ks, vs))))
                  rw [hCmd]; dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm

public section

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::parse_command`. -/
theorem cliParseCommand_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dq : Dfrac) (line : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hNoExt : ∀ pc, X86.CpuProgram.externAt? runCfg.prog pc = none)
    (hStrs : CliCmdStringsCtx pl ctx)
    (hStripPrefix : ∀ (pfxPtr : BitVec 64) (pfx : List (BitVec 8)),
      FnSpecAt runCfg (pl.atomAddr stripPrefixAtom.id) ctx
        (cliStripPrefixFnSpec linePtr dq line pfxPtr .discarded pfx tls))
    (hSplitOnce : ∀ (sretPtr bsPtr : BitVec 64) (bs : List (BitVec 8)),
      FnSpecAt runCfg (pl.atomAddr splitOnceSpaceAtom.id) ctx
        (cliSplitOnceSpaceFnSpec sretPtr bsPtr dq bs tls))
    (hParseDec : ∀ (bsPtr : BitVec 64) (bs : List (BitVec 8)),
      FnSpecAt runCfg (pl.atomAddr parseDecimalU64Atom.id) ctx
        (cliParseDecimalU64FnSpec bsPtr dq bs tls))
    (hBytesEq : ∀ (bPtr : BitVec 64) (bBs : List (BitVec 8)),
      FnSpecAt runCfg (pl.atomAddr bytesEqAtom.id) ctx
        (cliBytesEqFnSpec linePtr dq line bPtr .discarded bBs tls)) :
    FnSpecAt runCfg (pl.atomAddr parseCommandAtom.id) ctx
      (cliParseCommandFnSpec outPtr linePtr dq line tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 0 => pl.atomAddr parseCommandAtom.id
        | 1 => pl.atomAddr cliInsertStrAtom.id
        | 2 => pl.atomAddr stripPrefixAtom.id
        | 3 => pl.atomAddr splitOnceSpaceAtom.id
        | 4 => pl.atomAddr parseDecimalU64Atom.id
        | 5 => pl.atomAddr cliRemoveStrAtom.id
        | 6 => pl.atomAddr cliGetStrAtom.id
        | 7 => pl.atomAddr cliContainsStrAtom.id
        | 8 => pl.atomAddr cliWithCapStrAtom.id
        | 9 => pl.atomAddr cliLenStrAtom.id
        | 10 => pl.atomAddr bytesEqAtom.id
        | 11 => pl.atomAddr cliIsEmptyStrAtom.id
        | _ => pl.atomAddr cliClearStrAtom.id
      calls := fun s cId sp =>
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ ∃ pfxPtr pfx, sp = cliStripPrefixV4Spec linePtr dq line pfxPtr .discarded pfx) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ ∃ sretPtr bsPtr bs, sp = cliSplitOnceSpaceV4Spec sretPtr bsPtr dq bs) ∨
        (s = 4 ∧ cId = ccSysv6Ret2 ∧ ∃ bsPtr bs, sp = cliParseDecimalU64V4Spec bsPtr dq bs) ∨
        (s = 10 ∧ cId = ccSysv6 ∧ ∃ bPtr bBs, sp = cliBytesEqV4Spec linePtr dq line bPtr .discarded bBs)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        match s with
        | 0 => 3072
        | 2 => 2560
        | 4 => 2560
        | _ => 2048
      tls := tls }
  let Prog : MidProg :=
    MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysv6Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, pfxPtr, pfx, rfl⟩ | ⟨rfl, rfl, sretPtr, bsPtr, bs, rfl⟩ |
          ⟨rfl, rfl, bsPtr, bs, rfl⟩ | ⟨rfl, rfl, bPtr, bBs, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Ret2Cc] at hLk
        cases hLk; exact hStripPrefix pfxPtr pfx
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk
        cases hLk; exact hSplitOnce sretPtr bsPtr bs
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Ret2Cc] at hLk
        cases hLk; exact hParseDec bsPtr bs
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk
        cases hLk; exact hBytesEq bPtr bBs
    · exact rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨rfl, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at *
          calleeStacks := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [env, rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert]
          dataRefAddrs := fun d hd => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hStrs.insertDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.removeDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.getDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.containsDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.withCapDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.lenDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.isEmptyDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
            · exact ⟨hStrs.clearDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase]; rfl⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hGot
          callIndSound := fun h => by simp [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert] at h
          switchTables := fun _ hsw => by simp [rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert] at hsw }
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_cert_sysv6Cc fun args => ?_
  dsimp only [cliParseCommandV4Spec]; split
  · rename_i pout pline len a3 a4 a5
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hpout, hpline, hlen, hLineNz, _hOutBd, hLineBd, hLineLt⟩ => ?_
    subst hpout; subst hpline
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvCsbrTBXTtLVdp_13hashbrown_cli13parse_commandCert.toMidFn.fn.allocas =
        [{ size := 40, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change (((X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line) ∗ ctx) ∗
      (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 40 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗
        (X86.ptsToUninit pout 24 ∗ X86.ptsTo pline dq line ∗ X86.ptsToUninit (ab 0) 40 ∗ ctx))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    exact cliParseCmd_blk0 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
      pout pline len a3 a4 a5 dq line ctx hAbBd hlen hLineNz hLineBd hLineLt
      rfl rfl rfl
      (Or.inl ⟨rfl, rfl, pl.atomAddr cliInsertStrAtom.id, AsmCore.Process.bytesOfString "insert ", rfl⟩)
      (fun sretPtr bsPtr bs => Or.inr (Or.inl ⟨rfl, rfl, sretPtr, bsPtr, bs, rfl⟩))
      (fun bsPtr bs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsPtr, bs, rfl⟩)))
      hStrs.insertPts
      (fun h1 =>
        cliParseCmd_blk5 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
          pout pline len dq line ctx hAbBd hlen hLineNz hLineBd hLineLt
          rfl rfl
          (Or.inl ⟨rfl, rfl, pl.atomAddr cliRemoveStrAtom.id, AsmCore.Process.bytesOfString "remove ", rfl⟩)
          (fun bsPtr bs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsPtr, bs, rfl⟩)))
          hStrs.removePts h1
          (fun h2 =>
            cliParseCmd_blk8 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
              pout pline len dq line ctx hAbBd hlen hLineNz hLineBd hLineLt
              rfl rfl
              (Or.inl ⟨rfl, rfl, pl.atomAddr cliGetStrAtom.id, AsmCore.Process.bytesOfString "get ", rfl⟩)
              (fun bsPtr bs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsPtr, bs, rfl⟩)))
              hStrs.getPts h1 h2
              (fun h3 =>
                cliParseCmd_blk11 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
                  pout pline len dq line ctx hAbBd hlen hLineNz hLineBd hLineLt
                  rfl rfl
                  (Or.inl ⟨rfl, rfl, pl.atomAddr cliContainsStrAtom.id, AsmCore.Process.bytesOfString "contains ", rfl⟩)
                  (fun bsPtr bs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsPtr, bs, rfl⟩)))
                  hStrs.containsPts h1 h2 h3
                  (fun h4 =>
                    cliParseCmd_blk14 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
                      pout pline len dq line ctx hAbBd hlen hLineNz hLineBd hLineLt
                      rfl rfl
                      (Or.inl ⟨rfl, rfl, pl.atomAddr cliWithCapStrAtom.id, AsmCore.Process.bytesOfString "with_capacity ", rfl⟩)
                      (fun bsPtr bs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsPtr, bs, rfl⟩)))
                      hStrs.withCapPts h1 h2 h3 h4
                      (fun h5 =>
                        cliParseCmd_blk18 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
                          pout pline len dq line ctx hAbBd hlen hLineLt rfl
                          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, pl.atomAddr cliLenStrAtom.id, AsmCore.Process.bytesOfString "len", rfl⟩)))
                          hStrs.lenPts h1 h2 h3 h4 h5
                          (fun h6 =>
                            cliParseCmd_blk20 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
                              pout pline len dq line ctx hAbBd hlen hLineLt rfl
                              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, pl.atomAddr cliIsEmptyStrAtom.id, AsmCore.Process.bytesOfString "is_empty", rfl⟩)))
                              hStrs.isEmptyPts h1 h2 h3 h4 h5 h6
                              (fun h7 =>
                                cliParseCmd_blk22 Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
                                  pout pline len dq line ctx hAbBd hlen hLineLt rfl
                                  (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, pl.atomAddr cliClearStrAtom.id, AsmCore.Process.bytesOfString "clear", rfl⟩)))
                                  hStrs.clearPts h1 h2 h3 h4 h5 h6 h7)))))))
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Hashbrown.X86
