/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel

import CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
import CaseStudies.Hashbrown.Generated.X86.HbCliRet2Certs
import ProofLib.X86.Program.Link
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics

/-!
# ProofLib V5 Proofs of CLI Leaf Parsers (`CaseStudies.Hashbrown.Proofs.X86.CliParseLeaf`)

Proves the 4 task-local x86-64 CLI parsing leaves against the shared pure models in
`CaseStudies.Hashbrown.Proofs.Pure.CliModel` and `AsmCore.parseDecimalU64`:
1. `hashbrown_cli::bytes_eq` (`cliBytesEq_fnSpecAt`),
2. `hashbrown_cli::strip_prefix` (`cliStripPrefix_fnSpecAt`, `ccSysv6Ret2`),
3. `hashbrown_cli::split_once_space` (`cliSplitOnceSpace_fnSpecAt`, 32-byte `sret`),
4. `hashbrown_cli::parse_decimal_u64` (`cliParseDecimalU64_fnSpecAt`, `ccSysv6Ret2`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
open CaseStudies.Hashbrown.Generated.X86.HbCliRet2Certs
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.Fact.stepOp,
    L2.opMapVars, List.map, List.length_nil, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 1. Pure List & ASCII-Digit Helpers -/

private theorem list_eq_from_idx {α : Type} [DecidableEq α] (a b : List α) (hLen : a.length = b.length)
    (i : Nat) (_hi : i ≤ a.length) :
    (∀ j, j < i → a[j]? = b[j]?) →
    ((a == b) = true ↔ ∀ j, i ≤ j → (hj : j < a.length) → a[j] = b[j]'(hLen ▸ hj)) := by
  intro hPre
  constructor
  · intro heq j _ hj
    have hEq : a = b := beq_iff_eq.mp heq
    subst hEq; rfl
  · intro hSuf
    refine beq_iff_eq.mpr (List.ext_getElem hLen fun j hj1 hj2 => ?_)
    by_cases hji : j < i
    · have h := hPre j hji
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h
      exact Option.some.inj h
    · exact hSuf j (Nat.le_of_not_lt hji) hj1

private theorem stripBytePrefix_iff_take (pfx bs : List (BitVec 8)) :
    (pfx.length ≤ bs.length ∧ bs.take pfx.length = pfx) ↔
    stripBytePrefix pfx bs = some (bs.drop pfx.length) := by
  induction pfx generalizing bs with
  | nil => simp [stripBytePrefix]
  | cons p ps ih =>
    cases bs with
    | nil => simp [stripBytePrefix]
    | cons b rest =>
      simp only [stripBytePrefix, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      by_cases hpb : p = b
      · subst hpb
        simp only [beq_self_eq_true, ↓reduceIte, Nat.add_le_add_iff_right, List.cons.injEq, true_and]
        exact ih rest
      · have hne : (p == b) = false := beq_eq_false_iff_ne.mpr hpb
        simp only [hne, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false, not_and]
        intro _ hEq; exact hpb (List.cons.inj hEq).1.symm

private theorem stripBytePrefix_none_of_lt {pfx bs : List (BitVec 8)} (hLt : bs.length < pfx.length) :
    stripBytePrefix pfx bs = none := by
  induction pfx generalizing bs with
  | nil => simp at hLt
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [stripBytePrefix]
      split
      · exact ih (by simp at hLt; omega)
      · rfl

private theorem stripBytePrefix_none_of_take_ne {pfx bs : List (BitVec 8)}
    (hNe : bs.take pfx.length ≠ pfx) :
    stripBytePrefix pfx bs = none := by
  cases h : stripBytePrefix pfx bs with
  | none => rfl
  | some rest =>
    exfalso
    have hRest : rest = bs.drop pfx.length := by
      clear hNe
      induction pfx generalizing bs with
      | nil => simp [stripBytePrefix] at h; simpa using h.symm
      | cons p ps ih =>
        cases bs with
        | nil => simp [stripBytePrefix] at h
        | cons b bs' =>
          simp only [stripBytePrefix] at h
          split at h
          · simp only [List.length_cons, List.drop_succ_cons]; exact ih h
          · cases h
    subst hRest
    exact hNe ((stripBytePrefix_iff_take pfx bs).mpr h).2

private theorem bvInsertBits_0_8_truncate (base val : BitVec 64) :
    (bvInsertBits 0 8 base val).truncate 8 = val.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : (255#8)[i] = true := by revert i hi; decide
  simp [bvInsertBits, BitVec.truncate, hi, hMask]

private theorem sepExists_intro_pure {α : Type} {P R : X86.SepProp} {Q : α → Prop}
    (a : α) (hQ : Q a) (hR : P ⊢ R) : P ⊢ ∃ₛ x, ⌜Q x⌝ ∗ R :=
  X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR) (X86.sepExists_intro (fun x => ⌜Q x⌝ ∗ R) a)

private theorem sepExists2_intro_pure {α β : Type} {P R : X86.SepProp} {Q : α → β → Prop}
    (a : α) (b : β) (hQ : Q a b) (hR : P ⊢ R) : P ⊢ ∃ₛ x y, ⌜Q x y⌝ ∗ R :=
  X86.Entails.trans (sepExists_intro_pure b hQ hR)
    (X86.sepExists_intro (fun x => ∃ₛ y, ⌜Q x y⌝ ∗ R) a)

private theorem cliBytesEq_loop
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pa pb la : BitVec 64) (dqA dqB : Dfrac) (aBs bBs : List (BitVec 8))
    (hla : la.toNat = aBs.length) (hLen : aBs.length = bBs.length) (_haLt : aBs.length < 2 ^ 64) :
    ∀ (rem : Nat) (i : Nat) (acc : Val),
      rem = aBs.length - i → i ≤ aBs.length →
      (∀ j, j < i → aBs[j]? = bBs[j]?) →
      (X86.ptsTo pa dqA aBs ∗ X86.ptsTo pb dqB bBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli8bytes_eqCert.toMidFn.fn ab
        (fun rets =>
          ∃ₛ r : BitVec 64,
            ⌜rets = [.int .w64 r] ∧ r.truncate 8 = (if aBs == bBs then 1#8 else 0#8)⌝ ∗
            X86.ptsTo pa dqA aBs ∗ X86.ptsTo pb dqB bBs)
        (fun rets =>
          ∃ₛ r : BitVec 64,
            ⌜rets = [.int .w64 r] ∧ r.truncate 8 = (if aBs == bBs then 1#8 else 0#8)⌝ ∗
            X86.ptsTo pa dqA aBs ∗ X86.ptsTo pb dqB bBs)
        onExit 2
        [acc, .int .w64 (BitVec.ofNat 64 i), .int .w64 pb, .int .w64 la, .int .w64 pa] := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hrem hi hPre
    have hiEq : i = aBs.length := by omega
    have hiBv : BitVec.ofNat 64 i = la := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hla, hiEq])
    have hAllEq : (aBs == bBs) = true :=
      (list_eq_from_idx aBs bBs hLen i hi hPre).mpr (fun j hji hj => by omega)
    prog_steps_block
    simp only [hiBv, beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    norm_l2_alias
    exact sepExists_intro_pure _
      ⟨rfl, by simp only [bvInsertBits_0_8_truncate, hAllEq, ↓reduceIte]; rfl⟩
      X86.Entails.rfl
  | succ rem' ih =>
    intro i acc hrem hi hPre
    have hiLt : i < aBs.length := by omega
    have hiLtB : i < bBs.length := by omega
    have hiNe : (la == BitVec.ofNat 64 i) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      have := congrArg BitVec.toNat h
      rw [hla, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_steps_block
    simp only [hiNe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine wpOps_load_slice_u8_erased
      (A := progArch x86V4Arch .erased Prog ext cfg onExit)
      (base := pa) (dq := dqA) (bs := aBs) (off := i)
      (F := X86.ptsTo pb dqB bBs) (by simp only [envGet]; norm_l2_alias) hiLt ?_
    prog_steps_block
    by_cases hByteEq : aBs[i] = bBs[i]
    · simp only [hByteEq, beq_self_eq_true, ↓reduceIte]
      have hNextBv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), show 1 % 2 ^ 64 = 1 by decide,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hNextBv]
      exact ih (i + 1) _ (by omega) (by omega) fun j hj => by
        by_cases hji : j < i
        · exact hPre j hji
        · have : j = i := by omega
          subst this
          rw [List.getElem?_eq_getElem hiLt, List.getElem?_eq_getElem hiLtB, hByteEq]
    · have hByteF : (aBs[i] == bBs[i]) = false := beq_eq_false_iff_ne.mpr hByteEq
      simp only [hByteF, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hListNe : (aBs == bBs) = false := by
        cases heq : (aBs == bBs)
        · rfl
        · exfalso
          have h := (list_eq_from_idx aBs bBs hLen i hi hPre).mp heq i (Nat.le_refl _) hiLt
          exact hByteEq h
      norm_l2_alias
      exact sepExists_intro_pure _
        ⟨rfl, by simp only [bvInsertBits_0_8_truncate, hListNe, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        X86.Entails.rfl

public section

/-! ## 2. V4 & ABI Specifications for the 4 CLI Leaf Parsers -/

/-- V4 contract for `hashbrown_cli::bytes_eq(aPtr, aLen, bPtr, bLen) -> bool`. -/
@[expose] def cliBytesEqV4Spec (aPtr : BitVec 64) (dqA : Dfrac) (aBs : List (BitVec 8))
    (bPtr : BitVec 64) (dqB : Dfrac) (bBs : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 pa, .int .w64 la, .int .w64 pb, .int .w64 lb, _, _] =>
      ⌜pa = aPtr ∧ la.toNat = aBs.length ∧ pb = bPtr ∧ lb.toNat = bBs.length ∧
        aBs.length < 2 ^ 64 ∧ bBs.length < 2 ^ 64⌝ ∗
      X86.ptsTo aPtr dqA aBs ∗ X86.ptsTo bPtr dqB bBs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ r : BitVec 64,
      ⌜rets = [.int .w64 r] ∧ r.truncate 8 = (if aBs == bBs then 1#8 else 0#8)⌝ ∗
      X86.ptsTo aPtr dqA aBs ∗ X86.ptsTo bPtr dqB bBs

/-- ABI `FnSpec` for `hashbrown_cli::bytes_eq`. -/
@[expose] def cliBytesEqFnSpec (aPtr : BitVec 64) (dqA : Dfrac) (aBs : List (BitVec 8))
    (bPtr : BitVec 64) (dqB : Dfrac) (bBs : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 2048
  tls := tls
  spec := cliBytesEqV4Spec aPtr dqA aBs bPtr dqB bBs

/-- V4 contract for `hashbrown_cli::strip_prefix(bsPtr, bsLen, pfxPtr, pfxLen) -> Option<&[u8]>`
    returning `(rax, rdx)` via `ccSysv6Ret2` (null-pointer niche: `rax = 0` means `None`;
    `rax = bsPtr + pfxLen`, `rdx = rest.length` means `Some(rest)`). -/
@[expose] def cliStripPrefixV4Spec (bsPtr : BitVec 64) (dqA : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqB : Dfrac) (pfx : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args => match args with
    | [.int .w64 pa, .int .w64 la, .int .w64 pb, .int .w64 lb, _, _] =>
      ⌜pa = bsPtr ∧ la.toNat = bs.length ∧ pb = pfxPtr ∧ lb.toNat = pfx.length ∧
        bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        bs.length < 2 ^ 64 ∧ pfx.length < 2 ^ 64⌝ ∗
      X86.ptsTo bsPtr dqA bs ∗ X86.ptsTo pfxPtr dqB pfx
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ r0 r1 : BitVec 64,
      ⌜rets = [.int .w64 r0, .int .w64 r1] ∧
        match stripBytePrefix pfx bs with
        | some rest => r0 = bsPtr + BitVec.ofNat 64 pfx.length ∧ r1 = BitVec.ofNat 64 rest.length
        | none => r0 = 0#64⌝ ∗
      X86.ptsTo bsPtr dqA bs ∗ X86.ptsTo pfxPtr dqB pfx

/-- ABI `FnSpec` for `hashbrown_cli::strip_prefix`. -/
@[expose] def cliStripPrefixFnSpec (bsPtr : BitVec 64) (dqA : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqB : Dfrac) (pfx : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 2560
  tls := tls
  spec := cliStripPrefixV4Spec bsPtr dqA bs pfxPtr dqB pfx

/-- Spatial ownership of `Option<(&[u8], &[u8])>` in a 32-byte `sret` slot at `outPtr`. -/
@[expose] def splitOnceSretOwn (outPtr bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) : X86.SepProp :=
  match res with
  | none =>
      X86.ptsToU64 outPtr .full 0#64 ∗ X86.ptsToUninit (outPtr + 8#64) 24
  | some (lhs, rhs) =>
      X86.ptsToU64 outPtr .full bsPtr ∗
      X86.ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 lhs.length) ∗
      X86.ptsToU64 (outPtr + 16#64) .full (bsPtr + BitVec.ofNat 64 (lhs.length + 1)) ∗
      X86.ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 rhs.length)

/-- V4 contract for `hashbrown_cli::split_once_space(sretPtr, bsPtr, bsLen) -> sretPtr`. -/
@[expose] def cliSplitOnceSpaceV4Spec (outPtr bsPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 pout, .int .w64 pbs, .int .w64 len, _, _, _] =>
      ⌜pout = outPtr ∧ pbs = bsPtr ∧ len.toNat = bs.length ∧
        bsPtr ≠ 0#64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        bs.length < 2 ^ 64⌝ ∗
      X86.ptsToUninit outPtr 32 ∗ X86.ptsTo bsPtr dq bs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 outPtr]⌝ ∗
    splitOnceSretOwn outPtr bsPtr (splitFirstByte 0x20#8 bs) ∗
    X86.ptsTo bsPtr dq bs

/-- ABI `FnSpec` for `hashbrown_cli::split_once_space`. -/
@[expose] def cliSplitOnceSpaceFnSpec (outPtr bsPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 2048
  tls := tls
  spec := cliSplitOnceSpaceV4Spec outPtr bsPtr dq bs

/-- V4 contract for `hashbrown_cli::parse_decimal_u64(bsPtr, bsLen) -> Option<u64>`
    returning `(rax, rdx)` via `ccSysv6Ret2` (`rax = 1, rdx = v` for `Some(v)`; `rax = 0` for `None`). -/
@[expose] def cliParseDecimalU64V4Spec (bsPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args => match args with
    | [.int .w64 pbs, .int .w64 len, _, _, _, _] =>
      ⌜pbs = bsPtr ∧ len.toNat = bs.length ∧ bs.length < 2 ^ 64⌝ ∗
      X86.ptsTo bsPtr dq bs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ (r0 : BitVec 64) (r1 : Val),
      ⌜rets = [.int .w64 r0, r1] ∧
        match AsmCore.parseDecimalU64 bs with
        | some v => r0 = 1#64 ∧ r1 = .int .w64 v
        | none => r0 = 0#64⌝ ∗
      X86.ptsTo bsPtr dq bs

/-- ABI `FnSpec` for `hashbrown_cli::parse_decimal_u64`. -/
@[expose] def cliParseDecimalU64FnSpec (bsPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 2560
  tls := tls
  spec := cliParseDecimalU64V4Spec bsPtr dq bs

/-! ## 3. Whole-Atom Proofs -/

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::bytes_eq`. -/
theorem cliBytesEq_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (aPtr : BitVec 64) (dqA : Dfrac) (aBs : List (BitVec 8))
    (bPtr : BitVec 64) (dqB : Dfrac) (bBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr bytesEqAtom.id) ctx
      (cliBytesEqFnSpec aPtr dqA aBs bPtr dqB bBs tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr bytesEqAtom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 2048, tls := tls }
  let Prog : MidProg := MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli8bytes_eqCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => rNvCsbrTBXTtLVdp_13hashbrown_cli8bytes_eqLowerCert
        (calleeStack := env.stackOf) (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [cliBytesEqV4Spec]; split
  · rename_i pa la pb lb a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hpa, hla, hpb, hlb, haLt, hbLt⟩ => ?_
    subst hpa; subst hpb
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    by_cases hLenEq : la = lb
    · subst hLenEq
      have hLen : aBs.length = bBs.length := hla.symm.trans hlb
      simp only [L2.cmpPredInvert, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact cliBytesEq_loop Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
        pa pb la dqA dqB aBs bBs hla hLen haLt
        aBs.length 0 _ (by omega) (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
    · have hLenNe : (la == lb) = false := beq_eq_false_iff_ne.mpr hLenEq
      have hListNe : (aBs == bBs) = false := by
        cases heq : (aBs == bBs)
        · rfl
        · exfalso
          have hEq := beq_iff_eq.mp heq
          apply hLenEq
          exact BitVec.eq_of_toNat_eq (by rw [hla, hlb, hEq])
      have hLenBne : (la != lb) = true := bne_iff_ne.mpr hLenEq
      simp only [L2.cmpPredInvert, hLenBne, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
      refine X86.pure_sepConj_intro_left ⟨rfl, ?_⟩ X86.Entails.rfl
      simp only [hListNe, Bool.false_eq_true, ↓reduceIte]; rfl
  · exact X86.pure_elim False.elim

/-- Proof of `hashbrown_cli::strip_prefix` (`ccSysv6Ret2`), composing `bytes_eq`. -/
theorem cliStripPrefix_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {bsPtr pfxPtr : BitVec 64} {dqA dqB : Dfrac} {bs pfx : List (BitVec 8)}
    (hCode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hBytesEq : ∀ (aPtr : BitVec 64) (aBs : List (BitVec 8)),
      FnSpecAt runCfg (pl.atomAddr bytesEqAtom.id) ctx
        (cliBytesEqFnSpec aPtr dqA aBs pfxPtr dqB pfx tls))
    (hNoExt : ∀ pc, X86.CpuProgram.externAt? runCfg.prog pc = none) :
    FnSpecAt runCfg (pl.atomAddr stripPrefixAtom.id) ctx
      (cliStripPrefixFnSpec bsPtr dqA bs pfxPtr dqB pfx tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr stripPrefixAtom.id
        else pl.atomAddr bytesEqAtom.id
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧
        ∃ (aPtr : BitVec 64) (aBs : List (BitVec 8)),
          sp = cliBytesEqV4Spec aPtr dqA aBs pfxPtr dqB pfx
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      callConvs := x86CertCallConvTable
      stackOf := fun s => if s = 0 then 2560 else 2048
      tls := tls }
  let Prog : MidProg :=
    MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysv6Ret2Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, aPtr, aBs, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk
      cases hLk
      exact hBytesEq aPtr aBs
    · exact rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert, List.mem_singleton] at hc
            subst hc; exact ⟨by rfl, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert, List.mem_singleton] at hc
            subst hc; simp at *
          calleeStacks := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert, List.mem_singleton] at hc
            subst hc; simp [env, rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert]
          dataRefAddrs := fun _ hd => by
            simp [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert] at hd
          dataRefGotSlots := fun _ hd => by
            simp [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert] at hd
          callIndSound := fun hInd _ => by
            simp [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert] at hInd
          switchTables := fun _ hs => by
            simp [rNvCsbrTBXTtLVdp_13hashbrown_cli12strip_prefixCert] at hs }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Ret2Cc fun args => ?_
  dsimp only [cliStripPrefixV4Spec]; split
  · rename_i pa la pb lb a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hpa, hla, hpb, hlb, hNz, hNoWrap, hbsLt, hpfxLt⟩ => ?_
    subst hpa; subst hpb
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    by_cases hLe : pfx.length ≤ bs.length
    · have hUlt : la.ult lb = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hla, hlb]; omega
      simp only [hUlt, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      -- Split `bs = bs.take pfx.length ++ bs.drop pfx.length` before calling `bytes_eq`.
      have hBsEq : bs = bs.take pfx.length ++ bs.drop pfx.length :=
        (List.take_append_drop pfx.length bs).symm
      have hTakeLen : (bs.take pfx.length).length = pfx.length := by
        rw [List.length_take]; omega
      have hDropLen : (bs.drop pfx.length).length = bs.length - pfx.length := List.length_drop
      have hSplitPts : X86.ptsTo pa dqA bs =
          (X86.ptsTo pa dqA (bs.take pfx.length) ∗
            X86.ptsTo (pa + BitVec.ofNat 64 pfx.length) dqA (bs.drop pfx.length)) := by
        calc X86.ptsTo pa dqA bs
            = X86.ptsTo pa dqA (bs.take pfx.length ++ bs.drop pfx.length) := by rw [← hBsEq]
          _ = X86.ptsTo pa dqA (bs.take pfx.length) ∗
              X86.ptsTo (pa + BitVec.ofNat 64 pfx.length) dqA (bs.drop pfx.length) := by
            rw [X86.ptsTo_append (by rw [hTakeLen, hDropLen]; omega), hTakeLen]
      have hPermIn : X86.ptsTo pa dqA bs ∗ X86.ptsTo pb dqB pfx ⊢
          (X86.ptsTo pa dqA (bs.take pfx.length) ∗ X86.ptsTo pb dqB pfx) ∗
            X86.ptsTo (pa + BitVec.ofNat 64 pfx.length) dqA (bs.drop pfx.length) := by
        rw [hSplitPts]; sep_perm
      refine X86.Entails.trans hPermIn ?_
      refine wpProgOps_call_ext (A := x86V4Arch) (sym := 1)
        (spec := cliBytesEqV4Spec pa dqA (bs.take pfx.length) pb dqB pfx)
        (F := X86.ptsTo (pa + BitVec.ofNat 64 pfx.length) dqA (bs.drop pfx.length))
        rfl ⟨rfl, rfl, pa, bs.take pfx.length, rfl⟩ ?_ ?_
      · dsimp only [cliBytesEqV4Spec, envGetList, envGet, List.map, List.reverse, List.reverseAux]
        norm_l2_alias
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left
          ⟨trivial, by rw [hlb, hTakeLen], trivial, hlb, by omega, hpfxLt⟩
          X86.Entails.rfl
      · intro rets
        dsimp only [cliBytesEqV4Spec]
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
        refine X86.sepExists_elim fun r => ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets, hTrunc⟩ => ?_
        subst hRets
        -- Recombine `bs.take pfx.length ++ bs.drop pfx.length = bs`.
        refine X86.Entails.trans (by
          have h1 : (X86.ptsTo pa dqA (bs.take pfx.length) ∗ X86.ptsTo pb dqB pfx) ∗
              X86.ptsTo (pa + BitVec.ofNat 64 pfx.length) dqA (bs.drop pfx.length) ⊢
              X86.ptsTo pa dqA bs ∗ X86.ptsTo pb dqB pfx := by
            rw [hSplitPts]; sep_perm
          exact h1) ?_
        prog_steps_block
        norm_l2_alias
        by_cases hEq : bs.take pfx.length = pfx
        · have hBeq : (bs.take pfx.length == pfx) = true := beq_iff_eq.mpr hEq
          have hT1 : BitVec.truncate W.w8.bits r = 1#8 := by
            simp only [hBeq, ↓reduceIte] at hTrunc; exact hTrunc
          have hStrip : stripBytePrefix pfx bs = some (bs.drop pfx.length) :=
            (stripBytePrefix_iff_take pfx bs).mp ⟨hLe, hEq⟩
          have hSubEq : la - lb = BitVec.ofNat 64 (bs.drop pfx.length).length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, hla, hlb]; omega),
                hla, hlb, hDropLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hLbEq : lb = BitVec.ofNat 64 pfx.length :=
            BitVec.eq_of_toNat_eq (by rw [hlb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfxLt])
          simp only [hT1, show (1#8 &&& 1#8 == 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          norm_l2_alias
          exact sepExists2_intro_pure _ _
            ⟨rfl, by rw [hStrip, hSubEq, hLbEq]; exact ⟨rfl, rfl⟩⟩
            X86.Entails.rfl
        · have hBeq : (bs.take pfx.length == pfx) = false := beq_eq_false_iff_ne.mpr hEq
          have hT0 : BitVec.truncate W.w8.bits r = 0#8 := by
            simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hTrunc; exact hTrunc
          have hStrip : stripBytePrefix pfx bs = none := stripBytePrefix_none_of_take_ne hEq
          simp only [hT0, show (0#8 &&& 0#8 == 0#8) = true by decide, ↓reduceIte]
          prog_steps
          norm_l2_alias
          exact sepExists2_intro_pure _ _
            ⟨rfl, by rw [hStrip]⟩
            X86.Entails.rfl
    · have hUlt : la.ult lb = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hla, hlb]; omega
      have hStrip : stripBytePrefix pfx bs = none := stripBytePrefix_none_of_lt (by omega)
      simp only [hUlt, ↓reduceIte]
      prog_steps
      norm_l2_alias
      exact sepExists2_intro_pure _ _
        ⟨rfl, by rw [hStrip]⟩
        X86.Entails.rfl
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
