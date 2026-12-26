/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Phase 1a (`FloatscanPrefix`): `__floatscan` Prefix Dispatch & Shared Exits

ProofLib V5 (`MidProg`) verification of `__floatscan`'s prefix dispatch (`bEntry = 0` through
`prec` switch, `isspace` skip loop, `±` sign, `inf`/`infinity`, `nan`/`nan(...)`, `0x`/`0X`
tail-call to `bHexfloatTail = 28`, and shared error/return exits `b100..b105`), handing off
decimal inputs to `bDecNonZero = 33` and `bDecZero = 47` for `DecfloatParse.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

public theorem v128_ret_elim {P : List Val → SepProp} {F : SepProp} {G : List Val → SepProp}
    (hNone : ∀ rets, (∀ r, rets ≠ [.v128 r]) → P rets = ⌜False⌝)
    (hSome : ∀ r : BitVec 128, (P [.v128 r] ∗ F) ⊢ G [.v128 r]) :
    ∀ rets : List Val, (P rets ∗ F) ⊢ G rets := by
  intro rets
  cases rets with
  | nil => rw [hNone [] (by simp)]; ipm enter as [pure h, _]; exact h.elim
  | cons a rest =>
    cases a with
    | v128 r =>
      cases rest with
      | nil => exact hSome r
      | cons b bs => rw [hNone _ (by simp)]; ipm enter as [pure h, _]; exact h.elim
    | _ => rw [hNone _ (by simp)]; ipm enter as [pure h, _]; exact h.elim

local macro "unpack_v128_ret" r:ident : tactic =>
  `(tactic| (
    apply v128_ret_elim
    · intro rets hne
      cases rets with
      | nil => rfl
      | cons a rest =>
        cases a with
        | v128 rv =>
          cases rest with
          | nil => exact (hne rv rfl).elim
          | cons _ _ => rfl
        | _ => rfl
    intro $r:ident
    dsimp only [fsFloatsitfV4Spec, fsExtendsftf2V4Spec, fsFloatunsitfV4Spec,
      fsMultf3V4Spec, fsExtenddftf2V4Spec, fsDivtf3V4Spec, fsHexfloatV4Spec]))

public section

/-- Block ID where `decfloat` starts when the first non-space post-sign char is not `'0'`. -/
@[expose] def bDecNonZero : BlockId := 33
/-- Block ID where `decfloat` starts when the first char is `'0'` and the second is not `'x'`/`'X'`. -/
@[expose] def bDecZero : BlockId := 47

/-! ## 1. Pure Helpers for Stream Bounds, Character Classification, & FP Constants -/

theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

theorem bv64_add_ofNat_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_ofNat_sub_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k + 1) - 1#64 = base + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem bv64_add_ofNat_sub_nat (base : BitVec 64) (k m : Nat) (h : m ≤ k) :
    base + BitVec.ofNat 64 k - BitVec.ofNat 64 m = base + BitVec.ofNat 64 (k - m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : k = (k - m) + m := by omega
  rw [h1]
  omega

theorem shString_next_lt {bs : List (BitVec 8)} {k : Nat}
    (hLast : bs.getLast? = some 0#8) (hk : k < bs.length) (hne : bs[k] ≠ 0#8) :
    k + 1 < bs.length := by
  by_cases hlt : k + 1 < bs.length
  · exact hlt
  · exfalso
    have heq : k = bs.length - 1 := by omega
    have hget : bs.getLast? = some bs[k] := by
      rw [List.getLast?_eq_getElem?]; simp [heq]
    rw [hLast] at hget
    exact hne (Option.some.inj hget).symm

theorem isSpaceByte_zero : isSpaceByte 0#8 = false := by decide

theorem isSpaceByte_iff_code (b : BitVec 8) :
    (BitVec.ult (b.zeroExtend 32 - 9#32) 5#32 || (b.zeroExtend 32 == 0x20#32)) =
      isSpaceByte b := by
  revert b; decide

theorem isSpaceByte_ne_zero {b : BitVec 8} (h : isSpaceByte b = true) : b ≠ 0#8 := by
  intro h0; subst h0; revert h; decide

theorem isNanSeqByte_iff_code (b : BitVec 8) :
    (BitVec.ult (b.zeroExtend 32 - 0x30#32) 0xa#32 ||
     BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 ||
     (b.zeroExtend 32 == 0x5f#32) ||
     BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32) = isNanSeqByte b := by
  revert b; decide

theorem isNanSeqByte_ne_zero {b : BitVec 8} (h : isNanSeqByte b = true) : b ≠ 0#8 := by
  intro h0; subst h0; revert h; decide

theorem lower_match_i (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x49#32) ↔ ((b ||| 0x20#8) = 0x69#8) := by
  revert b; decide

theorem lower_match_n (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x4e#32) ↔ ((b ||| 0x20#8) = 0x6e#8) := by
  revert b; decide

theorem lower_match_f (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x46#32) ↔ ((b ||| 0x20#8) = 0x66#8) := by
  revert b; decide

theorem lower_match_a (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x41#32) ↔ ((b ||| 0x20#8) = 0x61#8) := by
  revert b; decide

theorem lower_match_t (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x54#32) ↔ ((b ||| 0x20#8) = 0x74#8) := by
  revert b; decide

theorem lower_match_y (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x59#32) ↔ ((b ||| 0x20#8) = 0x79#8) := by
  revert b; decide

theorem lower_match_x (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 0xffffffdf#32) = 0x58#32) ↔ ((b ||| 0x20#8) = 0x78#8) := by
  revert b; decide

theorem f128OfInt32_zero_eq : f128OfInt32 0#32 = f128Zero := by decide

theorem countSpaces_lt {bs : List (BitVec 8)} (hLast : bs.getLast? = some 0#8) :
    countSpaces bs < bs.length := by
  induction bs with
  | nil => simp at hLast
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast; simp [countSpaces, isSpaceByte_zero]
    | cons b' rest' =>
      have hLast' : (b' :: rest').getLast? = some 0#8 := by simpa using hLast
      unfold countSpaces
      split
      · have := ih hLast'; simp only [List.length_cons] at this ⊢; omega
      · simp

theorem floatscanNanSeq_bounds (cnt : Nat) :
    ∀ (rest : List (BitVec 8)), rest.getLast? = some 0#8 →
      cnt + 1 ≤ (floatscanNanSeq cnt rest).2 ∧
      (floatscanNanSeq cnt rest).2 ≤ cnt + rest.length ∧
      ((floatscanNanSeq cnt rest).1 = true → (floatscanNanSeq cnt rest).2 < cnt + rest.length)
  | [], h => by simp at h
  | [b], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    have h1 : isNanSeqByte 0#8 = false := by decide
    simp [floatscanNanSeq, h1]
  | b :: b' :: rest, h => by
    have hLast' : (b' :: rest).getLast? = some 0#8 := by simpa using h
    unfold floatscanNanSeq
    by_cases hseq : isNanSeqByte b = true
    · simp only [hseq, ↓reduceIte]
      have ih := floatscanNanSeq_bounds (cnt + 1) (b' :: rest) hLast'
      simp only [List.length_cons] at ih ⊢
      refine ⟨by omega, by omega, fun ht => by have := ih.2.2 ht; omega⟩
    · simp only [hseq, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : b = 0x29#8
      · simp only [hp, ↓reduceIte, List.length_cons]
        exact ⟨by omega, by omega, fun _ => by omega⟩
      · simp only [hp, ↓reduceIte, List.length_cons]
        exact ⟨by omega, by omega, fun ht => by cases ht⟩

/-! ## 2. Callee Lookup Helpers & Shared Exit/Error Blocks (`B105..B100`, `B99..B98`, `B79`, `B28`) -/

theorem ptsTo_encodeLE_w64_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

theorem ptsTo_encodeLE_w32_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl

theorem ptsTo_encodeLE_w128_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo a dq (Val.encodeLE .w128 (.v128 v)) = ptsToU128 a dq v := rfl

theorem floatscanEnvCtx_calls_floatsitf {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symFloatsitf 3 fsFloatsitfV4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_extendsftf2 {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symExtendsftf2 4 fsExtendsftf2V4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_errnoLocation {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symErrnoLocation 5 (fsErrnoLocationV4Spec tp) :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_floatunsitf {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symFloatunsitf 3 fsFloatunsitfV4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_multf3 {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symMultf3 8 fsMultf3V4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_extenddftf2 {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symExtenddftf2 4 fsExtenddftf2V4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

theorem floatscanEnvCtx_calls_divtf3 {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {bufDq : Option Dfrac} (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab bufDq).calls symDivtf3 8 fsDivtf3V4Spec :=
  floatscanEnvCtx_of_nonTail (hCall := by
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCall_prev | apply Arm64EnvCtx.withCallFam_prev))

/-- `B105` (`bRet`): return `v0`, reclaiming stack resource `S` via `hReclaim`. -/
theorem wp_bRet {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S : SepProp} {rv : BitVec 128}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab) :
    (S ∗ post [.v128 rv]) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        bRet [.v128 rv] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  exact AtomSep.Entails.trans (sepConj_mono hReclaim (Entails.refl _))
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 rv]))

/-- `B104`: call `__floatsitf(0)` (`0.0L`) and return via `B105`. -/
theorem wp_b104 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S : SepProp}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab) :
    (S ∗ post [.v128 f128Zero]) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        104 [] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  refine fs_wpOps_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
    List.reverse, List.reverseAux, List.append]
  unpack_v128_ret r0
  ipm enter as [pure hr0, hS, hP]
  have h0 : r0 = f128Zero := by simpa [f128OfInt32_zero_eq] using hr0
  subst h0
  ipm exit
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ S ∗ post [.v128 f128Zero]) ?_
  exact AtomSep.Entails.trans (sepConj_mono hReclaim (Entails.refl _))
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 f128Zero]))

/-- `B103`: call `__shlim(f, 0)` (resets `shcnt := bufPtr - rpos`) and return `0.0L` via `B104`. -/
theorem wp_b103 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S F : SepProp} {rpos shcnt : BitVec 64}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab)
    (hPost : (shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64
                (bufPtr - rpos) ∗ F) ⊢ post [.v128 f128Zero]) :
    (S ∗ shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        103 [.int .w64 fPtr] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  have hPre :
      (S ∗ shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      |==> (S ∗ shFilePreShlim fPtr rpos 0xffffffffffffffff#64 bufPtr ∗ F) := by
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (sepConj_mono (shFileMem_to_preShlim _ _ _ _ _ _ _) (Entails.refl _))) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.bupd_frame_r _ _))
      (AtomSep.bupd_frame_l _ _)
  refine Entails.trans hPre (Entails.trans (bupd_mono ?_) fs_wpOps_call_bupd)
  refine fs_wpOps_call (floatscanEnvCtx_calls_shlim symAddr fPtr bufPtr tp bs rpos 0xffffffffffffffff#64 bufPtr)
    (F := S ∗ F) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD, fsShlimV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (shFilePreShlim fPtr rpos 0xffffffffffffffff#64 bufPtr ∗ (S ∗ F))) ?_
    exact Entails.trans (sepConj_mono (pure_intro (rfl : fPtr = fPtr)) (Entails.refl _)) (by sep_perm)
  · intro rets
    cases rets with
    | cons _ _ =>
      dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD, fsShlimV4Spec]
      exact pure_sepConj_elim_left False.elim
    | nil =>
      dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
        List.reverse, List.reverseAux, List.append, fsShlimV4Spec]
      have hSimp : (if (0#64 : BitVec 64) ≠ 0#64 ∧ BitVec.slt 0#64 (0xffffffffffffffff#64 - rpos)
          then rpos + 0#64 else 0xffffffffffffffff#64) = 0xffffffffffffffff#64 := by simp
      rw [hSimp]
      prog_steps_block
      refine fs_wpOps_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs) rfl ?_
      dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
        List.reverse, List.reverseAux, List.append]
      unpack_v128_ret r0
      ipm enter as [pure hr0, hFile, hS, hF]
      have h0 : r0 = f128Zero := by simpa [f128OfInt32_zero_eq] using hr0
      subst h0
      ipm exit
      prog_steps_block
      refine Entails.trans ?_ (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 f128Zero]))
      refine Entails.trans ?_ (sepConj_mono hReclaim hPost)
      unfold shFileMem; sep_perm

/-- `B102`: write `errno := EINVAL (22)` via `___errno_location`, then jump to `B103`. -/
theorem wp_b102 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S F : SepProp} {rpos shcnt : BitVec 64} {oldErrno : BitVec 32}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab)
    (hPost : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
              shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64
                (bufPtr - rpos) ∗ F) ⊢ post [.v128 f128Zero]) :
    (S ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        102 [.int .w64 fPtr] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  refine fs_wpOps_call (floatscanEnvCtx_calls_errnoLocation symAddr fPtr bufPtr tp bs)
    (F := S ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
          shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F)
    (by dsimp only [envGetList, List.map, fsErrnoLocationV4Spec]; sep_perm) ?_
  intro rets
  match rets with
  | [.int .w64 eptr] =>
    dsimp only [envGetList, List.map, List.reverse, List.reverseAux, List.append, fsErrnoLocationV4Spec]
    ipm enter as [[hTp, pure heptr], hS, hErr, hFile, hF]
    subst heptr
    ipm exit
    prog_steps_block
    rw [ptsTo_encodeLE_w32_eq]
    refine Entails.trans ?_ (wp_b103 (rpos := rpos) (shcnt := shcnt)
      (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗ F)
      hReclaim ?_)
    · sep_perm
    · refine Entails.trans ?_ hPost; sep_perm
  | [] | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
    dsimp only [envGetList, List.map, fsErrnoLocationV4Spec]; ipm enter as [pure h, _]; exact h.elim
  | a :: _ :: _ =>
    cases a <;> (try rename_i w _; cases w) <;>
      (dsimp only [envGetList, List.map, fsErrnoLocationV4Spec]; ipm enter as [pure h, _]; exact h.elim)

/-- `B100`: `shunget` (`rpos -= 1` since `shlim = 0`) and jump to `B102`. -/
theorem wp_b100 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S F : SepProp} {rpos shcnt : BitVec 64} {oldErrno : BitVec 32}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab)
    (hPost : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
              shFileMem fPtr (rpos - 1#64) 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64
                (bufPtr - (rpos - 1#64)) ∗ F) ⊢ post [.v128 f128Zero]) :
    (S ∗ tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr rpos 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        100 [.int .w64 fPtr] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq]
  refine Entails.trans ?_ (wp_b102 (rpos := rpos - 1#64) (shcnt := shcnt) (oldErrno := oldErrno) hReclaim hPost)
  unfold shFileMem; sep_perm

/-- `B99`: call `__extendsftf2(v0)` and return via `B105`. -/
theorem wp_b99 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S : SepProp} {v0 : BitVec 128}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab) :
    (S ∗ post [.v128 (f32ToF128 (v0.truncate 32))]) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        99 [.v128 v0] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  refine fs_wpOps_call_emp (floatscanEnvCtx_calls_extendsftf2 symAddr fPtr bufPtr tp bs) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
    List.reverse, List.reverseAux, List.append]
  unpack_v128_ret r0
  ipm enter as [pure hr0, hS, hP]
  subst hr0
  ipm exit
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ S ∗ post [.v128 (f32ToF128 (v0.truncate 32))]) ?_
  exact AtomSep.Entails.trans (sepConj_mono hReclaim (Entails.refl _))
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 (f32ToF128 (v0.truncate 32))]))

/-- `B79`: materialize `QNaN` (`0x7fc00000`) and widen via `B99` → `f128QNaN`. -/
theorem wp_b79 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S : SepProp}
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab) :
    (S ∗ post [.v128 f128QNaN]) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        79 [] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  refine Entails.trans ?_ (wp_b99 hReclaim)
  have hq : f32ToF128 (((BitVec.truncate 32 (0x7fc00000#64 : BitVec 64)).zeroExtend 128).truncate 32) =
      f128QNaN := by decide
  rw [hq]
  exact Entails.refl _

/-- `B98`: compute `sign * +INFINITY` (`scvtf` + `fmul` f32) and widen via `B99`. -/
theorem wp_b98 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {S : SepProp} {sign64 : BitVec 64}
    (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = -1#32)
    (hReclaim : S ⊢ |==> allocaRes floatscan_l2.allocas ab) :
    (S ∗ post [.v128 (if sign64.truncate 32 = -1#32 then f128NegInf else f128PosInf)]) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        98 [.int .w64 sign64] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  refine Entails.trans ?_ (wp_b99 hReclaim)
  rcases hSign with h1 | hm1
  · simp only [h1]
    have hne : (1#32 : BitVec 32) ≠ -1#32 := by decide
    simp only [hne, ↓reduceIte]
    have hinf : f32ToF128 (BitVec.truncate 32 (BitVec.zeroExtend 128
        (Arm64.evalFp2Op32 0b0000#4
          (BitVec.truncate 32 (BitVec.zeroExtend 128 (Arm64.evalIntToFp32_32 false 1#32)))
          (BitVec.truncate 32 (BitVec.zeroExtend 128 (BitVec.truncate 32 (0x7f800000#64 : BitVec 64))))))) =
        f128PosInf := by decide
    rw [hinf]
    exact Entails.refl _
  · simp only [hm1, ↓reduceIte]
    have hinf : f32ToF128 (BitVec.truncate 32 (BitVec.zeroExtend 128
        (Arm64.evalFp2Op32 0b0000#4
          (BitVec.truncate 32 (BitVec.zeroExtend 128 (Arm64.evalIntToFp32_32 false (-1#32))))
          (BitVec.truncate 32 (BitVec.zeroExtend 128 (BitVec.truncate 32 (0x7f800000#64 : BitVec 64))))))) =
        f128NegInf := by decide
    rw [hinf]
    exact Entails.refl _

/-- `B28` (`bHexfloatTail`): tail-call `hexfloat(f, bits, emin, sign, pok)`, surrendering
    `|==> allocaRes floatscan_l2.allocas ab` via `V4CallSpec.withTailAlloca`. -/
theorem wp_bHexfloatTail {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {retPost post : List Val → SepProp}
    {bits64 emin64 sign64 pok64 : BitVec 64} {cur : Nat} {shcnt : BitVec 64} {oldErrno : BitVec 32}
    {dq : Dfrac}
    (hCurGe : 2 ≤ cur)
    (hValid : ShStringValid bufPtr bs cur)
    (hArgs : HexfloatArgsValid (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32))
    (hPost : ∀ rv : BitVec 128,
      let res := hexfloatPure muslF128Ops (bs.drop cur)
        (bits64.truncate 32) (emin64.truncate 32) (sign64.truncate 32) (pok64.truncate 32)
      let rpos' := bufPtr + BitVec.ofNat 64 (cur - 2 + res.consumed)
      let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
      (⌜rv = res.retVal ∧ cur - 2 + res.consumed < bs.length⌝ ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
       shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
       ptsTo bufPtr dq bs) ⊢ post [.v128 rv]) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 cur) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        retPost
        bHexfloatTail [.int .w64 fPtr, .int .w64 pok64, .int .w64 bits64, .int .w64 emin64, .int .w64 sign64]
        (fun rets => |==> post rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  refine fs_wpTerm_tailCall (floatscanEnvCtx_calls_hexfloat symAddr fPtr bufPtr tp bs ab cur shcnt oldErrno dq)
    (F := emp) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
      V4CallSpec.withTailAlloca, fsHexfloatV4Spec]
    have hPure : (fPtr = fPtr ∧ 2 ≤ cur ∧ ShStringValid bufPtr bs cur ∧
        HexfloatArgsValid (((bits64.truncate 32).zeroExtend 64).truncate 32)
          (((emin64.truncate 32).zeroExtend 64).truncate 32)
          (((sign64.truncate 32).zeroExtend 64).truncate 32)) := by
      refine ⟨rfl, hCurGe, hValid, ?_⟩
      simpa [bv32_trunc_zext64] using hArgs
    refine Entails.trans (sepConj_mono (bupd_intro (allocaRes floatscan_l2.allocas ab)) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    exact Entails.trans (sepConj_mono (pure_intro hPure) (Entails.refl _)) (by sep_perm)
  · dsimp only [envGetList, List.map, envGet, List.getD, GetElem?.getElem?, List.get?Internal, Option.getD,
      V4CallSpec.withTailAlloca]
    unpack_v128_ret rv
    simp only [bv32_trunc_zext64]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (hPost rv)
    sep_perm

/-! ## 3. Leading Whitespace Loop (`B8..B10` → `B11`) -/

private theorem countSpaces_drop_step {bs : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length) :
    countSpaces (bs.drop idx) =
      if isSpaceByte bs[idx] then countSpaces (bs.drop (idx + 1)) + 1 else 0 := by
  rw [List.drop_eq_getElem_cons hlt]; rfl

/-- `B8..B10`: skip leading ASCII whitespace bytes matching `countSpaces (bs.drop idx)` and
    hand off to `B11` with `c = bs[k]` and `rpos = bufPtr + (k + 1)`. -/
private theorem wp_b8_isspace_exact {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {dq : Dfrac}
    {F : SepProp} {pokZ precNe0 bits64 emin64 shcnt : BitVec 64}
    {pos : Nat} (hValid : ShStringValid bufPtr bs pos) :
    ∀ (rem idx : Nat), bs.length - idx = rem → idx < bs.length →
      let k := idx + countSpaces (bs.drop idx)
      ∀ (hk : k < bs.length),
      (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (k + 1)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗ F ⊢
       FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
         11 [.int .w64 (bs[k].zeroExtend 64), .int .w64 fPtr, .int .w64 pokZ,
             .int .w64 precNe0, .int .w64 bits64, .int .w64 emin64] tailPost bufDq) →
      (shFileMem fPtr (bufPtr + BitVec.ofNat 64 idx) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
        8 [.int .w64 fPtr, .int .w64 pokZ, .int .w64 precNe0, .int .w64 bits64, .int .w64 emin64] tailPost bufDq := by
  intro rem
  induction rem with
  | zero => intro idx hrem hlt; omega
  | succ rem ih =>
    intro idx hrem hlt k hk hB11
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    unfold shFileMem
    prog_enter
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 idx ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases h1 : BitVec.ult (bs[idx].zeroExtend 32 - 9#32) 5#32 = true
    · prog_branch_true
      have hSp : isSpaceByte bs[idx] = true := by rw [← isSpaceByte_iff_code, h1]; rfl
      have hNext : idx + 1 < bs.length := shString_next_lt hValid.1 hlt (isSpaceByte_ne_zero hSp)
      have hEq : idx + countSpaces (bs.drop idx) = (idx + 1) + countSpaces (bs.drop (idx + 1)) := by
        rw [countSpaces_drop_step hlt, hSp]; simp; omega
      have hk' : (idx + 1) + countSpaces (bs.drop (idx + 1)) < bs.length := by omega
      have hRec := ih (idx + 1) (by omega) hNext hk' (by
        simpa only [← hEq] using hB11)
      refine Entails.trans ?_ hRec
      unfold shFileMem; sep_perm
    · have h1f : BitVec.ult (bs[idx].zeroExtend 32 - 9#32) 5#32 = false :=
        Bool.eq_false_iff.mpr h1
      prog_branch_false
      prog_steps_block
      by_cases h2 : (bs[idx].zeroExtend 64).truncate 32 = 0x20#32
      · prog_branch_true
        have hSp : isSpaceByte bs[idx] = true := by
          rw [← isSpaceByte_iff_code]
          have h2' : bs[idx].zeroExtend 32 = 0x20#32 := by simpa [bv32_trunc_zext64] using h2
          simp [h2']
        have hNext : idx + 1 < bs.length := shString_next_lt hValid.1 hlt (isSpaceByte_ne_zero hSp)
        have hEq : idx + countSpaces (bs.drop idx) = (idx + 1) + countSpaces (bs.drop (idx + 1)) := by
          rw [countSpaces_drop_step hlt, hSp]; simp; omega
        have hk' : (idx + 1) + countSpaces (bs.drop (idx + 1)) < bs.length := by omega
        have hRec := ih (idx + 1) (by omega) hNext hk' (by
          simpa only [← hEq] using hB11)
        refine Entails.trans ?_ hRec
        unfold shFileMem; sep_perm
      · prog_branch_false
        have hSp : isSpaceByte bs[idx] = false := by
          rw [← isSpaceByte_iff_code, h1f]
          have h2' : bs[idx].zeroExtend 32 ≠ 0x20#32 := by
            intro heq; apply h2; simpa [bv32_trunc_zext64] using heq
          simp [h2']
        have hZero : countSpaces (bs.drop idx) = 0 := by
          rw [countSpaces_drop_step hlt, hSp]; rfl
        have hEq : idx + countSpaces (bs.drop idx) = idx := by omega
        have hB11' :
            (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (idx + 1)) 0xffffffffffffffff#64
              bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ ptsTo bufPtr dq bs ∗ F) ⊢
            FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
              11 [.int .w64 (bs[idx].zeroExtend 64), .int .w64 fPtr, .int .w64 pokZ,
                  .int .w64 precNe0, .int .w64 bits64, .int .w64 emin64] tailPost bufDq := by
          dsimp only [k] at hB11; simpa only [hEq] using hB11
        refine Entails.trans ?_ hB11'
        unfold shFileMem; sep_perm

/-! ## 4. `"inf"` / `"infinity"` Prefix Matcher (`B15..B17`, `B30..B32`, `B40..B45`, `B72..B97`) -/

private theorem wp_b94_inf_rewind {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac}
    {F : SepProp} {pokZ sign64 c3And negLen shcnt : BitVec 64} {cIdx iInf : Nat}
    (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = -1#32)
    (hI : 3 ≤ iInf ∧ iInf ≤ 7)
    (hNeg : negLen = -BitVec.ofNat 64 iInf)
    (hCase : (iInf = 3 ∧ c3And.truncate 32 ≠ 0x49#32) ∨
             (4 ≤ iInf ∧ pokZ.truncate 32 ≠ 0#32 ∧ c3And.truncate 32 = 0x49#32))
    (hPost : (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      post [.v128 (if sign64.truncate 32 = -1#32 then f128NegInf else f128PosInf)]) :
    (allocaRes floatscan_l2.allocas ab ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + iInf + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        94 [.int .w64 fPtr, .int .w64 pokZ, .int .w64 c3And, .int .w64 negLen, .int .w64 sign64] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  rcases hCase with ⟨rfl, hneI⟩ | ⟨hge4, hpok, heqI⟩
  · by_cases hpok0 : pokZ.truncate 32 = 0#32
    · prog_branch_true
      refine Entails.trans ?_ (wp_b98 hSign (bupd_intro _))
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hPost)
      unfold shFileMem; sep_perm
    · prog_branch_false
      prog_steps_block
      prog_branch_true
      refine Entails.trans ?_ (wp_b98 hSign (bupd_intro _))
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hPost)
      unfold shFileMem; sep_perm
  · prog_branch_false
    prog_steps_block
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, hNeg]
    have hAddr : bufPtr + BitVec.ofNat 64 (cIdx + iInf) + (-BitVec.ofNat 64 iInf) + 3#64 =
        bufPtr + BitVec.ofNat 64 (cIdx + 3) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
      have h1 : iInf < 2 ^ 64 := by omega
      have h2 : iInf % 2 ^ 64 = iInf := Nat.mod_eq_of_lt h1
      omega
    rw [hAddr]
    refine Entails.trans ?_ (wp_b98 hSign (bupd_intro _))
    refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hPost)
    unfold shFileMem; sep_perm

private theorem wp_b93_inf_partial {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {dq : Dfrac}
    {pokZ sign64 c3And negLen shcnt : BitVec 64} {oldErrno : BitVec 32} {cIdx iInf : Nat}
    (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = -1#32)
    (hI : 4 ≤ iInf ∧ iInf ≤ 7)
    (hNeg : negLen = -BitVec.ofNat 64 iInf)
    (hC3 : c3And.truncate 32 = 0x49#32)
    (hPostErr : pokZ.truncate 32 = 0#32 →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + iInf)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64
         (bufPtr - (bufPtr + BitVec.ofNat 64 (cIdx + iInf))) ∗
       ptsTo bufPtr dq bs) ⊢ post [.v128 f128Zero])
    (hPostInf : pokZ.truncate 32 ≠ 0#32 →
      (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
      post [.v128 (if sign64.truncate 32 = -1#32 then f128NegInf else f128PosInf)]) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + iInf + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        93 [.int .w64 fPtr, .int .w64 pokZ, .int .w64 c3And, .int .w64 negLen, .int .w64 sign64] tailPost bufDq := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  by_cases hpok0 : pokZ.truncate 32 = 0#32
  · prog_branch_true
    refine Entails.trans ?_ (wp_b100 (rpos := bufPtr + BitVec.ofNat 64 (cIdx + iInf + 1))
      (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
      (bupd_intro _) ?_)
    · sep_perm
    · rw [bv64_add_ofNat_sub_one]; exact hPostErr hpok0
  · prog_branch_false
    refine Entails.trans ?_ (wp_b94_inf_rewind
      (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ ptsTo bufPtr dq bs)
      (shcnt := shcnt) (cIdx := cIdx) (iInf := iInf) hSign (by omega) hNeg (Or.inr ⟨hI.1, hpok0, hC3⟩) ?_)
    · sep_perm
    · refine Entails.trans ?_ (hPostInf hpok0); sep_perm

private theorem wp_b15_inf {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {dq : Dfrac}
    {pokZ sign64 shcnt : BitVec 64} {oldErrno : BitVec 32} {pos cIdx : Nat}
    (hValid : ShStringValid bufPtr bs pos)
    (hCIdx : cIdx < bs.length)
    (hSign : sign64.truncate 32 = 1#32 ∨ sign64.truncate 32 = -1#32)
    (hMatch0 : (bs[cIdx] ||| 0x20#8) = 0x69#8)
    (hPost :
      let infPat : List (BitVec 8) := [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
      let iInf := matchLowerPrefix infPat (bs.drop cIdx)
      let infVal := if sign64.truncate 32 = -1#32 then f128NegInf else f128PosInf
      if iInf == 3 || iInf == 8 || (3 < iInf && pokZ.truncate 32 != 0#32) then
        let cEnd := cIdx + if iInf == 8 then 8 else 3
        cEnd < bs.length →
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 cEnd) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
         ptsTo bufPtr dq bs) ⊢ post [.v128 infVal]
      else
        let cEnd := cIdx + iInf
        cEnd < bs.length →
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 cEnd) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 (bufPtr - (bufPtr + BitVec.ofNat 64 cEnd)) ∗
         ptsTo bufPtr dq bs) ⊢ post [.v128 f128Zero]) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        15 [.int .w64 fPtr, .int .w64 pokZ, .int .w64 sign64] tailPost bufDq := by
  have hNe0 : bs[cIdx] ≠ 0#8 := by intro h0; rw [h0] at hMatch0; revert hMatch0; decide
  have h1lt : cIdx + 1 < bs.length := shString_next_lt hValid.1 hCIdx hNe0
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  have hNeA1 : bufPtr + BitVec.ofNat 64 (cIdx + 1) ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  by_cases hM1 : (bs[cIdx + 1] ||| 0x20#8) = 0x6e#8
  · have hC1 : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) = 0x4e#32 :=
      (lower_match_n _).mpr hM1
    prog_branch_true
    have hNe1 : bs[cIdx + 1] ≠ 0#8 := by intro h0; rw [h0] at hM1; revert hM1; decide
    have h2lt : cIdx + 2 < bs.length := shString_next_lt hValid.1 h1lt hNe1
    prog_steps_block
    have hNeA2 : bufPtr + BitVec.ofNat 64 (cIdx + 2) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hM2 : (bs[cIdx + 2] ||| 0x20#8) = 0x66#8
    · have hC2 : (bs[cIdx + 2].zeroExtend 32 &&& 0xffffffdf#32) = 0x46#32 :=
        (lower_match_f _).mpr hM2
      prog_branch_false
      have hNe2 : bs[cIdx + 2] ≠ 0#8 := by intro h0; rw [h0] at hM2; revert hM2; decide
      have h3lt : cIdx + 3 < bs.length := shString_next_lt hValid.1 h2lt hNe2
      prog_steps_block
      prog_steps_block
      have hNeA3 : bufPtr + BitVec.ofNat 64 (cIdx + 3) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
      by_cases hM3 : (bs[cIdx + 3] ||| 0x20#8) = 0x69#8
      · have hC3 : (bs[cIdx + 3].zeroExtend 32 &&& 0xffffffdf#32) = 0x49#32 :=
          (lower_match_i _).mpr hM3
        prog_branch_false
        have hNe3 : bs[cIdx + 3] ≠ 0#8 := by intro h0; rw [h0] at hM3; revert hM3; decide
        have h4lt : cIdx + 4 < bs.length := shString_next_lt hValid.1 h3lt hNe3
        prog_steps_block
        have hNeA4 : bufPtr + BitVec.ofNat 64 (cIdx + 4) ≠ 0xffffffffffffffff#64 :=
          hValid.addr_ne_neg1 (by omega)
        prog_branch_false
        prog_steps_block
        rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
        by_cases hM4 : (bs[cIdx + 4] ||| 0x20#8) = 0x6e#8
        · have hC4 : (bs[cIdx + 4].zeroExtend 32 &&& 0xffffffdf#32) = 0x4e#32 :=
            (lower_match_n _).mpr hM4
          prog_branch_false
          have hNe4 : bs[cIdx + 4] ≠ 0#8 := by intro h0; rw [h0] at hM4; revert hM4; decide
          have h5lt : cIdx + 5 < bs.length := shString_next_lt hValid.1 h4lt hNe4
          prog_steps_block
          have hNeA5 : bufPtr + BitVec.ofNat 64 (cIdx + 5) ≠ 0xffffffffffffffff#64 :=
            hValid.addr_ne_neg1 (by omega)
          prog_branch_false
          prog_steps_block
          rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
          prog_steps_block
          by_cases hM5 : (bs[cIdx + 5] ||| 0x20#8) = 0x69#8
          · have hC5 : (bs[cIdx + 5].zeroExtend 32 &&& 0xffffffdf#32) = 0x49#32 :=
              (lower_match_i _).mpr hM5
            have hC5' : ((bs[cIdx + 5].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) = 0x49#32 := by
              simpa [bv32_trunc_zext64] using hC5
            prog_branch_false
            have hNe5 : bs[cIdx + 5] ≠ 0#8 := by intro h0; rw [h0] at hM5; revert hM5; decide
            have h6lt : cIdx + 6 < bs.length := shString_next_lt hValid.1 h5lt hNe5
            prog_steps_block
            have hNeA6 : bufPtr + BitVec.ofNat 64 (cIdx + 6) ≠ 0xffffffffffffffff#64 :=
              hValid.addr_ne_neg1 (by omega)
            prog_branch_false
            prog_steps_block
            rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
            prog_steps_block
            by_cases hM6 : (bs[cIdx + 6] ||| 0x20#8) = 0x74#8
            · have hC6 : (bs[cIdx + 6].zeroExtend 32 &&& 0xffffffdf#32) = 0x54#32 :=
                (lower_match_t _).mpr hM6
              have hC6' : ((bs[cIdx + 6].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) = 0x54#32 := by
                simpa [bv32_trunc_zext64] using hC6
              prog_branch_false
              have hNe6 : bs[cIdx + 6] ≠ 0#8 := by intro h0; rw [h0] at hM6; revert hM6; decide
              have h7lt : cIdx + 7 < bs.length := shString_next_lt hValid.1 h6lt hNe6
              prog_steps_block
              have hNeA7 : bufPtr + BitVec.ofNat 64 (cIdx + 7) ≠ 0xffffffffffffffff#64 :=
                hValid.addr_ne_neg1 (by omega)
              prog_branch_false
              prog_steps_block
              rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
              prog_steps_block
              by_cases hM7 : (bs[cIdx + 7] ||| 0x20#8) = 0x79#8
              · have hC7 : (bs[cIdx + 7].zeroExtend 32 &&& 0xffffffdf#32) = 0x59#32 :=
                  (lower_match_y _).mpr hM7
                have hC7' : ((bs[cIdx + 7].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) = 0x59#32 := by
                  simpa [bv32_trunc_zext64] using hC7
                prog_branch_true
                have hNe7 : bs[cIdx + 7] ≠ 0#8 := by intro h0; rw [h0] at hM7; revert hM7; decide
                have h8lt : cIdx + 8 < bs.length := shString_next_lt hValid.1 h7lt hNe7
                have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
                    (bs.drop cIdx) = 8 := by
                  rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
                      List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt,
                      List.drop_eq_getElem_cons h4lt, List.drop_eq_getElem_cons h5lt,
                      List.drop_eq_getElem_cons h6lt, List.drop_eq_getElem_cons h7lt]
                  simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3, hM4, hM5, hM6, hM7]
                dsimp only at hPost; rw [hML] at hPost; simp only [beq_self_eq_true, Bool.or_true,
                  Bool.true_or, ↓reduceIte] at hPost
                refine Entails.trans ?_ (wp_b98 hSign (bupd_intro _))
                refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (hPost h8lt))
                unfold shFileMem; sep_perm
              · have hC7 : (bs[cIdx + 7].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x59#32 := by
                  intro h; exact hM7 ((lower_match_y _).mp h)
                have hC7' : ((bs[cIdx + 7].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) ≠ 0x59#32 := by
                  simpa [bv32_trunc_zext64] using hC7
                prog_branch_false
                prog_steps_block
                have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
                    (bs.drop cIdx) = 7 := by
                  rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
                      List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt,
                      List.drop_eq_getElem_cons h4lt, List.drop_eq_getElem_cons h5lt,
                      List.drop_eq_getElem_cons h6lt, List.drop_eq_getElem_cons h7lt]
                  simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3, hM4, hM5, hM6, hM7]
                dsimp only at hPost; rw [hML] at hPost
                refine Entails.trans ?_ (wp_b93_inf_partial (cIdx := cIdx) (iInf := 7)
                  (oldErrno := oldErrno) (shcnt := shcnt) hSign ⟨by omega, by omega⟩ rfl
                  (by simpa [bv32_trunc_zext64] using hC3)
                  (fun hpok0 => by simp [hpok0] at hPost; exact hPost h7lt)
                  (fun hpok1 => by simp [hpok1] at hPost; exact hPost h3lt))
                unfold shFileMem; sep_perm
            · have hC6 : (bs[cIdx + 6].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x54#32 := by
                intro h; exact hM6 ((lower_match_t _).mp h)
              have hC6' : ((bs[cIdx + 6].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) ≠ 0x54#32 := by
                simpa [bv32_trunc_zext64] using hC6
              prog_branch_true
              prog_steps_block
              have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
                  (bs.drop cIdx) = 6 := by
                rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
                    List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt,
                    List.drop_eq_getElem_cons h4lt, List.drop_eq_getElem_cons h5lt,
                    List.drop_eq_getElem_cons h6lt]
                simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3, hM4, hM5, hM6]
              dsimp only at hPost; rw [hML] at hPost
              refine Entails.trans ?_ (wp_b93_inf_partial (cIdx := cIdx) (iInf := 6)
                (oldErrno := oldErrno) (shcnt := shcnt) hSign ⟨by omega, by omega⟩ rfl
                (by simpa [bv32_trunc_zext64] using hC3)
                (fun hpok0 => by simp [hpok0] at hPost; exact hPost h6lt)
                (fun hpok1 => by simp [hpok1] at hPost; exact hPost h3lt))
              unfold shFileMem; sep_perm
          · have hC5 : (bs[cIdx + 5].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x49#32 := by
              intro h; exact hM5 ((lower_match_i _).mp h)
            have hC5' : ((bs[cIdx + 5].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) ≠ 0x49#32 := by
              simpa [bv32_trunc_zext64] using hC5
            prog_branch_true
            prog_steps_block
            have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
                (bs.drop cIdx) = 5 := by
              rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
                  List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt,
                  List.drop_eq_getElem_cons h4lt, List.drop_eq_getElem_cons h5lt]
              simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3, hM4, hM5]
            dsimp only at hPost; rw [hML] at hPost
            refine Entails.trans ?_ (wp_b93_inf_partial (cIdx := cIdx) (iInf := 5)
              (oldErrno := oldErrno) (shcnt := shcnt) hSign ⟨by omega, by omega⟩ rfl
              (by simpa [bv32_trunc_zext64] using hC3)
              (fun hpok0 => by simp [hpok0] at hPost; exact hPost h5lt)
              (fun hpok1 => by simp [hpok1] at hPost; exact hPost h3lt))
            unfold shFileMem; sep_perm
        · have hC4 : (bs[cIdx + 4].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x4e#32 := by
            intro h; exact hM4 ((lower_match_n _).mp h)
          prog_branch_true
          prog_steps_block
          have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop cIdx) = 4 := by
            rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
                List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt,
                List.drop_eq_getElem_cons h4lt]
            simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3, hM4]
          dsimp only at hPost; rw [hML] at hPost
          refine Entails.trans ?_ (wp_b93_inf_partial (cIdx := cIdx) (iInf := 4)
            (oldErrno := oldErrno) (shcnt := shcnt) hSign ⟨by omega, by omega⟩ rfl
            (by simpa [bv32_trunc_zext64] using hC3)
            (fun hpok0 => by simp [hpok0] at hPost; exact hPost h4lt)
            (fun hpok1 => by simp [hpok1] at hPost; exact hPost h3lt))
          unfold shFileMem; sep_perm
      · have hC3 : (bs[cIdx + 3].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x49#32 := by
          intro h; exact hM3 ((lower_match_i _).mp h)
        prog_branch_true
        prog_steps_block
        have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
            (bs.drop cIdx) = 3 := by
          rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
              List.drop_eq_getElem_cons h2lt, List.drop_eq_getElem_cons h3lt]
          simp [matchLowerPrefix, hMatch0, hM1, hM2, hM3]
        dsimp only at hPost; rw [hML] at hPost; simp only [beq_self_eq_true, Bool.true_or,
          ↓reduceIte] at hPost
        have h3ne8 : ((3 : Nat) == 8) = false := rfl
        rw [h3ne8] at hPost; simp only [Bool.false_eq_true, ↓reduceIte] at hPost
        refine Entails.trans ?_ (wp_b94_inf_rewind
          (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ ptsTo bufPtr dq bs)
          (cIdx := cIdx) (iInf := 3) (shcnt := shcnt) hSign ⟨by omega, by omega⟩ rfl
          (Or.inl ⟨rfl, by simpa [bv32_trunc_zext64] using hC3⟩) ?_)
        · unfold shFileMem; sep_perm
        · refine Entails.trans ?_ (hPost h3lt); sep_perm
    · have hC2 : (bs[cIdx + 2].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x46#32 := by
        intro h; exact hM2 ((lower_match_f _).mp h)
      prog_branch_true
      have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
          (bs.drop cIdx) = 2 := by
        rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
            List.drop_eq_getElem_cons h2lt]
        simp [matchLowerPrefix, hMatch0, hM1, hM2]
      dsimp only at hPost; rw [hML] at hPost; simp at hPost
      refine Entails.trans ?_ (wp_b100 (rpos := bufPtr + BitVec.ofNat 64 (cIdx + 3))
        (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
        (bupd_intro _) ?_)
      · unfold shFileMem; sep_perm
      · rw [bv64_add_ofNat_sub_one]; exact hPost h2lt
  · have hC1 : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x4e#32 := by
      intro h; exact hM1 ((lower_match_n _).mp h)
    prog_branch_false
    prog_steps_block
    have hML : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
        (bs.drop cIdx) = 1 := by
      rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt]
      simp [matchLowerPrefix, hMatch0, hM1]
    dsimp only at hPost; rw [hML] at hPost; simp at hPost
    refine Entails.trans ?_ (wp_b100 (rpos := bufPtr + BitVec.ofNat 64 (cIdx + 2))
      (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
      (bupd_intro _) ?_)
    · unfold shFileMem; sep_perm
    · rw [bv64_add_ofNat_sub_one]; exact hPost h1lt

/-! ## 5. `"nan"` / `"nan(...)"` Matcher (`B20..B22`, `B36..B38`, `B53..B70`, `B76..B79`) -/

private theorem wp_b57_nanSeq {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {dq : Dfrac}
    {pokZ shcnt : BitVec 64} {oldErrno : BitVec 32} {pos cIdx : Nat}
    (hValid : ShStringValid bufPtr bs pos) :
    ∀ (rem cnt : Nat), bs.length - (cIdx + 4 + cnt) = rem → cIdx + 4 + cnt < bs.length →
      let (okParen, seqLen) := floatscanNanSeq cnt (bs.drop (cIdx + 4 + cnt))
      (if okParen then
         cIdx + 4 + seqLen < bs.length →
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 4 + seqLen)) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
          ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN]
       else if pokZ.truncate 32 ≠ 0#32 then
         cIdx + 3 < bs.length →
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
          ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN]
       else
         cIdx + 3 + seqLen < bs.length →
         (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3 + seqLen)) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64
            (bufPtr - (bufPtr + BitVec.ofNat 64 (cIdx + 3 + seqLen))) ∗
          ptsTo bufPtr dq bs) ⊢ post [.v128 f128Zero]) →
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 4 + cnt)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        57 [.int .w64 fPtr, .int .w64 pokZ, .int .w64 (BitVec.ofNat 64 (cnt + 1))] tailPost bufDq := by
  intro rem
  induction rem with
  | zero => intro cnt hrem hlt; omega
  | succ rem ih =>
    intro cnt hrem hlt hPost
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    unfold shFileMem
    prog_enter
    prog_steps_block
    have hNeA : bufPtr + BitVec.ofNat 64 (cIdx + 4 + cnt) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hDrop := List.drop_eq_getElem_cons hlt
    have hCntAdd : BitVec.ofNat 64 (cnt + 1) + 1#64 = BitVec.ofNat 64 (cnt + 1 + 1) := by
      rw [← BitVec.ofNat_add]
    have hStepSeq : isNanSeqByte bs[cIdx + 4 + cnt] = true →
        let idx' := cIdx + 4 + (cnt + 1)
        idx' < bs.length ∧
        floatscanNanSeq cnt (bs.drop (cIdx + 4 + cnt)) =
          floatscanNanSeq (cnt + 1) (bs.drop idx') := by
      intro hseq
      have hNext : cIdx + 4 + cnt + 1 < bs.length :=
        shString_next_lt hValid.1 hlt (isNanSeqByte_ne_zero hseq)
      refine ⟨by omega, ?_⟩
      rw [hDrop]; simp only [floatscanNanSeq, hseq, ↓reduceIte]
      rfl
    by_cases hd : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) 0xa#32 = true
    · have hUge : BitVec.ule 0xa#32 (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) = false := by
        revert hd; generalize (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) = x
        simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not]; omega
      prog_branch_false
      prog_steps_block
      prog_steps_block
      rw [hCntAdd]
      have hSeq : isNanSeqByte bs[cIdx + 4 + cnt] = true := by
        rw [← isNanSeqByte_iff_code, hd]; rfl
      obtain ⟨hNext, hEq⟩ := hStepSeq hSeq
      have hRec := ih (cnt + 1) (by omega) hNext (by simpa only [← hEq] using hPost)
      refine Entails.trans ?_ hRec
      have hIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
      rw [hIdx]; unfold shFileMem; sep_perm
    · have hdf : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) 0xa#32 = false :=
        Bool.eq_false_iff.mpr hd
      have hUge : BitVec.ule 0xa#32 (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) = true := by
        revert hdf; generalize (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x30#32) = x
        simp only [BitVec.ule, BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq]; omega
      prog_branch_true
      prog_steps_block
      by_cases hU : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x41#32) 0x1a#32 = true
      · have hU' : BitVec.ult ((bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 - 0x41#32) 0x1a#32 = true := by
          simpa [bv32_trunc_zext64] using hU
        prog_branch_true
        prog_steps_block
        rw [hCntAdd]
        have hSeq : isNanSeqByte bs[cIdx + 4 + cnt] = true := by
          rw [← isNanSeqByte_iff_code, hU]; simp
        obtain ⟨hNext, hEq⟩ := hStepSeq hSeq
        have hRec := ih (cnt + 1) (by omega) hNext (by simpa only [← hEq] using hPost)
        refine Entails.trans ?_ hRec
        have hIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
        rw [hIdx]; unfold shFileMem; sep_perm
      · have hUf : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x41#32) 0x1a#32 = false :=
          Bool.eq_false_iff.mpr hU
        have hUf' : BitVec.ult ((bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 - 0x41#32) 0x1a#32 = false := by
          simpa [bv32_trunc_zext64] using hUf
        prog_branch_false
        prog_steps_block
        by_cases hUnd : bs[cIdx + 4 + cnt].zeroExtend 32 = 0x5f#32
        · have hUnd' : (bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 = 0x5f#32 := by
            simpa [bv32_trunc_zext64] using hUnd
          prog_branch_true
          prog_steps_block
          rw [hCntAdd]
          have hSeq : isNanSeqByte bs[cIdx + 4 + cnt] = true := by
            rw [← isNanSeqByte_iff_code, hUnd]; simp
          obtain ⟨hNext, hEq⟩ := hStepSeq hSeq
          have hRec := ih (cnt + 1) (by omega) hNext (by simpa only [← hEq] using hPost)
          refine Entails.trans ?_ hRec
          have hIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
          rw [hIdx]; unfold shFileMem; sep_perm
        · have hUnd' : (bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 ≠ 0x5f#32 := by
            intro h; apply hUnd; simpa [bv32_trunc_zext64] using h
          prog_branch_false
          prog_steps_block
          by_cases hL : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x61#32) 0x1a#32 = true
          · have hL' : BitVec.ult ((bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 - 0x61#32) 0x1a#32 = true := by
              simpa [bv32_trunc_zext64] using hL
            prog_branch_true
            prog_steps_block
            rw [hCntAdd]
            have hSeq : isNanSeqByte bs[cIdx + 4 + cnt] = true := by
              rw [← isNanSeqByte_iff_code, hL]; simp
            obtain ⟨hNext, hEq⟩ := hStepSeq hSeq
            have hRec := ih (cnt + 1) (by omega) hNext (by simpa only [← hEq] using hPost)
            refine Entails.trans ?_ hRec
            have hIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
            rw [hIdx]; unfold shFileMem; sep_perm
          · have hLf : BitVec.ult (bs[cIdx + 4 + cnt].zeroExtend 32 - 0x61#32) 0x1a#32 = false :=
              Bool.eq_false_iff.mpr hL
            have hLf' : BitVec.ult ((bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 - 0x61#32) 0x1a#32 = false := by
              simpa [bv32_trunc_zext64] using hLf
            prog_branch_false
            prog_steps_block
            have hNotSeq : isNanSeqByte bs[cIdx + 4 + cnt] = false := by
              rw [← isNanSeqByte_iff_code, hdf, hUf, hLf]; simp [hUnd]
            by_cases hPar : bs[cIdx + 4 + cnt] = 0x29#8
            · have hPar' : (bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 = 0x29#32 := by
                rw [hPar]; rfl
              prog_branch_true
              have hNePar : bs[cIdx + 4 + cnt] ≠ 0#8 := by rw [hPar]; decide
              have hNext : cIdx + 4 + (cnt + 1) < bs.length := by
                have := shString_next_lt hValid.1 hlt hNePar; omega
              rw [hDrop] at hPost
              simp only [floatscanNanSeq, ↓reduceIte, hPar] at hPost
              refine Entails.trans ?_ (wp_b79 (bupd_intro _))
              refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (hPost hNext))
              have hIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
              rw [hIdx]; unfold shFileMem; sep_perm
            · have hPar' : (bs[cIdx + 4 + cnt].zeroExtend 64).truncate 32 ≠ 0x29#32 := by
                intro heq; apply hPar
                have h8 : bs[cIdx + 4 + cnt].zeroExtend 32 = (0x29#8 : BitVec 8).zeroExtend 32 := by
                  simpa [bv32_trunc_zext64] using heq
                have := congrArg (BitVec.truncate 8) h8
                simpa using this
              prog_branch_false
              prog_steps_block
              prog_steps_block
              rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
              prog_steps_block
              rw [hDrop] at hPost
              simp only [floatscanNanSeq, hNotSeq, Bool.false_eq_true, ↓reduceIte, hPar] at hPost
              by_cases hpok0 : pokZ.truncate 32 = 0#32
              · prog_branch_true
                simp only [hpok0, ne_eq, not_true_eq_false, ↓reduceIte] at hPost
                have hIdx : cIdx + 4 + cnt = cIdx + 3 + (cnt + 1) := by omega
                rw [hIdx]
                refine Entails.trans ?_ (wp_b102
                  (rpos := bufPtr + BitVec.ofNat 64 (cIdx + 3 + (cnt + 1)))
                  (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
                  (bupd_intro _) (hPost (by omega)))
                unfold shFileMem; sep_perm
              · prog_branch_false
                simp only [hpok0, ne_eq, not_false_eq_true, ↓reduceIte] at hPost
                prog_steps_block
                have hCntNe0 : BitVec.ofNat 64 (cnt + 1) ≠ 0#64 := by
                  intro h0
                  have hto := congrArg BitVec.toNat h0
                  have hlt64 : cnt + 1 < 2 ^ 64 := by have := hValid.2.2; omega
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hto
                  simp at hto
                prog_branch_false
                prog_steps_block
                prog_steps_block
                prog_steps_block
                rw [ptsTo_encodeLE_w64_eq]
                rw [bv64_add_ofNat_sub_nat bufPtr (cIdx + 4 + cnt) (cnt + 1) (by omega)]
                have hIdx : cIdx + 4 + cnt - (cnt + 1) = cIdx + 3 := by omega
                rw [hIdx]
                refine Entails.trans ?_ (wp_b79 (bupd_intro _))
                refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (hPost (by omega)))
                unfold shFileMem; sep_perm

private theorem wp_b20_nan {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bufDq : Option Dfrac} {dq : Dfrac}
    {pokZ shcnt : BitVec 64} {oldErrno : BitVec 32} {pos cIdx : Nat}
    (hValid : ShStringValid bufPtr bs pos)
    (hCIdx : cIdx < bs.length)
    (hMatch0 : (bs[cIdx] ||| 0x20#8) = 0x6e#8)
    (hPost :
      let nanPat : List (BitVec 8) := [0x6e#8, 0x61#8, 0x6e#8]
      let iNan := matchLowerPrefix nanPat (bs.drop cIdx)
      if iNan == 3 then
        match (bs.drop cIdx).drop 3 with
        | 0x28#8 :: rest4 =>
          let (okParen, seqLen) := floatscanNanSeq 0 rest4
          if okParen then
            cIdx + 4 + seqLen < bs.length →
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
             shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 4 + seqLen)) 0xffffffffffffffff#64
               bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN]
          else if pokZ.truncate 32 ≠ 0#32 then
            cIdx + 3 < bs.length →
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
             shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
               bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN]
          else
            cIdx + 3 + seqLen < bs.length →
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
             shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3 + seqLen)) 0xffffffffffffffff#64
               bufPtr 0xffffffffffffffff#64 0#64
               (bufPtr - (bufPtr + BitVec.ofNat 64 (cIdx + 3 + seqLen))) ∗
             ptsTo bufPtr dq bs) ⊢ post [.v128 f128Zero]
        | _ =>
          cIdx + 3 < bs.length →
          (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
           shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
             bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
           ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN]
      else
        cIdx + iNan < bs.length →
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full 22#32 ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + iNan)) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 (bufPtr - (bufPtr + BitVec.ofNat 64 (cIdx + iNan))) ∗
         ptsTo bufPtr dq bs) ⊢ post [.v128 f128Zero]) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        20 [.int .w64 fPtr, .int .w64 pokZ] tailPost bufDq := by
  have hNe0 : bs[cIdx] ≠ 0#8 := by intro h0; rw [h0] at hMatch0; revert hMatch0; decide
  have h1lt : cIdx + 1 < bs.length := shString_next_lt hValid.1 hCIdx hNe0
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold shFileMem
  prog_enter
  prog_steps_block
  have hNeA1 : bufPtr + BitVec.ofNat 64 (cIdx + 1) ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  by_cases hM1 : (bs[cIdx + 1] ||| 0x20#8) = 0x61#8
  · have hC1 : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) = 0x41#32 :=
      (lower_match_a _).mpr hM1
    prog_branch_false
    have hNe1 : bs[cIdx + 1] ≠ 0#8 := by intro h0; rw [h0] at hM1; revert hM1; decide
    have h2lt : cIdx + 2 < bs.length := shString_next_lt hValid.1 h1lt hNe1
    prog_steps_block
    prog_steps_block
    have hNeA2 : bufPtr + BitVec.ofNat 64 (cIdx + 2) ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hM2 : (bs[cIdx + 2] ||| 0x20#8) = 0x6e#8
    · have hC2 : (bs[cIdx + 2].zeroExtend 32 &&& 0xffffffdf#32) = 0x4e#32 :=
        (lower_match_n _).mpr hM2
      prog_branch_false
      have hNe2 : bs[cIdx + 2] ≠ 0#8 := by intro h0; rw [h0] at hM2; revert hM2; decide
      have h3lt : cIdx + 3 < bs.length := shString_next_lt hValid.1 h2lt hNe2
      prog_steps_block
      prog_steps_block
      have hNeA3 : bufPtr + BitVec.ofNat 64 (cIdx + 3) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
      have hML : matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) = 3 := by
        rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
            List.drop_eq_getElem_cons h2lt]
        simp [matchLowerPrefix, hMatch0, hM1, hM2]
      dsimp only at hPost; rw [hML] at hPost; simp only [beq_self_eq_true, ↓reduceIte] at hPost
      rw [List.drop_drop, List.drop_eq_getElem_cons (by omega : cIdx + 3 < bs.length)] at hPost
      by_cases hPar : bs[cIdx + 3] = 0x28#8
      · have hPar' : bs[cIdx + 3].zeroExtend 32 = 0x28#32 := by rw [hPar]; rfl
        prog_branch_false
        prog_steps_block
        have hNePar : bs[cIdx + 3] ≠ 0#8 := by rw [hPar]; decide
        have h4lt : cIdx + 4 < bs.length := shString_next_lt hValid.1 h3lt hNePar
        simp only [hPar] at hPost
        have hDrop4 : bs.drop (cIdx + 3 + 1) = bs.drop (cIdx + 4 + 0) := by rfl
        rw [hDrop4] at hPost
        refine Entails.trans ?_ (wp_b57_nanSeq (cIdx := cIdx) (oldErrno := oldErrno) (shcnt := shcnt)
          hValid (bs.length - (cIdx + 4 + 0)) 0 rfl (by omega) hPost)
        unfold shFileMem; sep_perm
      · have hPar' : bs[cIdx + 3].zeroExtend 32 ≠ 0x28#32 := by
          intro heq; apply hPar
          have := congrArg (BitVec.truncate 8) heq; simpa using this
        prog_branch_true
        prog_steps_block
        prog_steps_block
        prog_steps_block
        rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
        have hPost' :
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
             shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 3)) 0xffffffffffffffff#64
               bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
             ptsTo bufPtr dq bs) ⊢ post [.v128 f128QNaN] := by
          split at hPost
          · rename_i hEq; exact (hPar (List.cons.inj hEq).1).elim
          · exact hPost h3lt
        refine Entails.trans ?_ (wp_b79 (bupd_intro _))
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hPost')
        unfold shFileMem; sep_perm
    · have hC2 : (bs[cIdx + 2].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x4e#32 := by
        intro h; exact hM2 ((lower_match_n _).mp h)
      prog_branch_true
      have hML : matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) = 2 := by
        rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt,
            List.drop_eq_getElem_cons h2lt]
        simp [matchLowerPrefix, hMatch0, hM1, hM2]
      dsimp only at hPost; rw [hML] at hPost; simp at hPost
      refine Entails.trans ?_ (wp_b100 (rpos := bufPtr + BitVec.ofNat 64 (cIdx + 3))
        (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
        (bupd_intro _) ?_)
      · unfold shFileMem; sep_perm
      · rw [bv64_add_ofNat_sub_one]; exact hPost h2lt
  · have hC1 : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x41#32 := by
      intro h; exact hM1 ((lower_match_a _).mp h)
    prog_branch_true
    have hML : matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) = 1 := by
      rw [List.drop_eq_getElem_cons hCIdx, List.drop_eq_getElem_cons h1lt]
      simp [matchLowerPrefix, hMatch0, hM1]
    dsimp only at hPost; rw [hML] at hPost; simp at hPost
    refine Entails.trans ?_ (wp_b100 (rpos := bufPtr + BitVec.ofNat 64 (cIdx + 2))
      (shcnt := shcnt) (oldErrno := oldErrno) (F := ptsTo bufPtr dq bs)
      (bupd_intro _) ?_)
    · unfold shFileMem; sep_perm
    · rw [bv64_add_ofNat_sub_one]; exact hPost h1lt

/-! ## 6. Main Prefix Dispatch Theorem (`bEntry = 0` → Exits or `bDecNonZero` / `bDecZero`) -/

private theorem floatscanPost_of_eq {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {pos : Nat} {shcnt : BitVec 64} {oldErrno prec pok : BitVec 32} {dq : Dfrac}
    {rv : BitVec 128} {cons : Nat} {eo : Option (BitVec 32)} {reset : Bool}
    (hRes : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      { retVal := rv, consumed := cons, errnoOpt := eo, didResetShlim := reset })
    (hConsLt : pos + cons < bs.length) :
    (tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full (eo.getD oldErrno) ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + cons)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64
       (if reset then bufPtr - (bufPtr + BitVec.ofNat 64 (pos + cons)) else shcnt) ∗
     ptsTo bufPtr dq bs) ⊢
    floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq [.v128 rv] := by
  dsimp only [floatscanPost]
  rw [hRes]
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨rfl, hConsLt⟩) (Entails.refl _))

/-- Post-sign character dispatch (`B19` when `c0` is not `'i'`/`'I'`, plus `B25..B28`). -/
private theorem wp_b19_after_i {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    {pos cIdx : Nat} {shcnt : BitVec 64} {oldErrno prec pok sign : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hLe : prec.toNat ≤ 2)
    (hPosLe : pos ≤ cIdx)
    (hCIdx : cIdx < bs.length)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hNotI : (bs[cIdx] ||| 0x20#8) ≠ 0x69#8)
    (hPureEq :
      let bits := floatscanBits prec.toNat
      let emin := floatscanEmin prec.toNat
      let afterSign := bs.drop cIdx
      let c0 := bs[cIdx]
      let rest1 := bs.drop (cIdx + 1)
      let nanPat : List (BitVec 8) := [0x6e#8, 0x61#8, 0x6e#8]
      let iNan := matchLowerPrefix nanPat afterSign
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        if iNan == 3 then
          match afterSign.drop 3 with
          | 0x28#8 :: rest4 =>
            let (okParen, seqLen) := floatscanNanSeq 0 rest4
            if okParen then
              { retVal := f128QNaN, consumed := (cIdx - pos) + 4 + seqLen,
                errnoOpt := none, didResetShlim := false }
            else if pok != 0#32 then
              { retVal := f128QNaN, consumed := (cIdx - pos) + 3,
                errnoOpt := none, didResetShlim := false }
            else
              { retVal := f128Zero, consumed := (cIdx - pos) + 3 + seqLen,
                errnoOpt := some 22#32, didResetShlim := true }
          | _ =>
            { retVal := f128QNaN, consumed := (cIdx - pos) + 3,
              errnoOpt := none, didResetShlim := false }
        else if iNan != 0 then
          { retVal := f128Zero, consumed := (cIdx - pos) + iNan,
            errnoOpt := some 22#32, didResetShlim := true }
        else if c0 = 0x30#8 then
          match rest1 with
          | c1 :: rest2 =>
            if (c1 ||| 0x20#8) = 0x78#8 then
              let hr := hexfloatPure muslF128Ops rest2 bits emin sign pok
              { hr with consumed := (cIdx - pos) + hr.consumed }
            else
              let dr := decfloatPure muslF128Ops rest1 c0 bits emin sign pok
              { dr with consumed := (cIdx - pos) + dr.consumed }
          | [] =>
            let dr := decfloatPure muslF128Ops [] c0 bits emin sign pok
            { dr with consumed := (cIdx - pos) + dr.consumed }
        else
          let dr := decfloatPure muslF128Ops rest1 c0 bits emin sign pok
          { dr with consumed := (cIdx - pos) + dr.consumed })
    (hDecNonZero : bs[cIdx] ≠ 0x30#8 →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) bs[cIdx]
           (floatscanBits prec.toNat) (floatscanEmin prec.toNat) sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecNonZero
        [.int .w64 (bs[cIdx].zeroExtend 64), .int .w64 fPtr,
         .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 ((floatscanBits prec.toNat).zeroExtend 64),
         .int .w64 ((floatscanEmin prec.toNat).zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq))
    (hDecZero : ∀ (hc1 : cIdx + 1 < bs.length),
      bs[cIdx] = 0x30#8 →
      (bs[cIdx + 1] ||| 0x20#8) ≠ 0x78#8 →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) 0x30#8
           (floatscanBits prec.toNat) (floatscanEmin prec.toNat) sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 2)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecZero
        [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 ((floatscanBits prec.toNat).zeroExtend 64),
         .int .w64 ((floatscanEmin prec.toNat).zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq)) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        19 [.int .w64 (bs[cIdx].zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
            .int .w64 (if prec = 0#32 then 0#64 else 1#64),
            .int .w64 ((floatscanBits prec.toNat).zeroExtend 64),
            .int .w64 ((floatscanEmin prec.toNat).zeroExtend 64),
            .int .w64 ((bs[cIdx].zeroExtend 32 &&& 0xffffffdf#32).zeroExtend 64),
            .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  by_cases hMN : (bs[cIdx] ||| 0x20#8) = 0x6e#8
  · have hCN : ((bs[cIdx].zeroExtend 32 &&& 0xffffffdf#32).zeroExtend 64).truncate 32 = 0x4e#32 := by
      rw [bv32_trunc_zext64]; exact (lower_match_n _).mpr hMN
    prog_branch_false
    refine Entails.trans ?_ (wp_b20_nan (dq := dq) (cIdx := cIdx) (oldErrno := oldErrno) (shcnt := shcnt)
      hValid hCIdx hMN ?_)
    · refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ floatscanRodataMem symAddr)) (sepConj_elim_left _ _)
    · dsimp only at hPureEq ⊢
      split
      · rename_i h3
        simp only [h3, ↓reduceIte] at hPureEq
        cases hDrop3 : (bs.drop cIdx).drop 3 with
        | nil =>
          rw [hDrop3] at hPureEq
          intro hlt3
          have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
            (shcnt := shcnt) (oldErrno := oldErrno) hPureEq (by omega)
          have hIdx : pos + (cIdx - pos + 3) = cIdx + 3 := by omega
          simpa only [hIdx, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
        | cons b3 rest4 =>
          rw [hDrop3] at hPureEq
          by_cases hb3 : b3 = 0x28#8
          · subst hb3
            simp only [] at hPureEq ⊢
            by_cases hOk : (floatscanNanSeq 0 rest4).1 = true
            · simp only [hOk, ↓reduceIte] at hPureEq ⊢
              intro hlt
              have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
                (shcnt := shcnt) (oldErrno := oldErrno) hPureEq (by omega)
              have hIdx : pos + (cIdx - pos + 4 + (floatscanNanSeq 0 rest4).2) =
                  cIdx + 4 + (floatscanNanSeq 0 rest4).2 := by omega
              simpa only [hIdx, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
            · simp only [hOk] at hPureEq ⊢
              by_cases hpok0 : pok = 0#32
              · have hpokT : (pok.zeroExtend 64).truncate 32 = 0#32 := by
                  rw [bv32_trunc_zext64]; exact hpok0
                simp only [hpokT, ne_eq, not_true_eq_false, ↓reduceIte]
                simp only [hpok0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hPureEq
                intro hlt
                have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
                  (shcnt := shcnt) (oldErrno := oldErrno) hPureEq (by omega)
                have hIdx : pos + (cIdx - pos + 3 + (floatscanNanSeq 0 rest4).2) =
                    cIdx + 3 + (floatscanNanSeq 0 rest4).2 := by omega
                simpa only [← hpok0, hIdx, Option.getD_some, ↓reduceIte] using hP
              · have hpokT : (pok.zeroExtend 64).truncate 32 ≠ 0#32 := by
                  rw [bv32_trunc_zext64]; exact hpok0
                have hpokB : (pok != 0#32) = true := bne_iff_ne.mpr hpok0
                simp only [hpokT, ne_eq, not_false_eq_true, ↓reduceIte]
                simp only [hpokB, ↓reduceIte] at hPureEq
                intro hlt
                have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
                  (shcnt := shcnt) (oldErrno := oldErrno) hPureEq (by omega)
                have hIdx : pos + (cIdx - pos + 3) = cIdx + 3 := by omega
                simpa only [hIdx, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
          · split
            · rename_i hEq; cases hEq; exact (hb3 rfl).elim
            · intro hlt3
              have hPureEq' : floatscanPure muslF128Ops (bs.drop pos) prec pok =
                  { retVal := f128QNaN, consumed := (cIdx - pos) + 3,
                    errnoOpt := none, didResetShlim := false } := by
                split at hPureEq
                · rename_i hEq; cases hEq; exact (hb3 rfl).elim
                · exact hPureEq
              have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
                (shcnt := shcnt) (oldErrno := oldErrno) hPureEq' (by omega)
              have hIdx : pos + (cIdx - pos + 3) = cIdx + 3 := by omega
              simpa only [hIdx, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
      · rename_i hNot3
        have hGe1 : matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) ≠ 0 := by
          rw [List.drop_eq_getElem_cons hCIdx]; simp [matchLowerPrefix, hMN]
        have hBne : (matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) != 0) = true :=
          bne_iff_ne.mpr hGe1
        simp only [hNot3, Bool.false_eq_true, ↓reduceIte, hBne] at hPureEq
        intro hlt
        have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
          (shcnt := shcnt) (oldErrno := oldErrno) hPureEq (by omega)
        have hIdx : pos + (cIdx - pos + matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx)) =
            cIdx + matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) := by omega
        simpa only [hIdx, Option.getD_some, ↓reduceIte] using hP
  · have hCN : ((bs[cIdx].zeroExtend 32 &&& 0xffffffdf#32).zeroExtend 64).truncate 32 ≠ 0x4e#32 := by
      rw [bv32_trunc_zext64]; intro h; exact hMN ((lower_match_n _).mp h)
    have hNan0 : matchLowerPrefix [0x6e#8, 0x61#8, 0x6e#8] (bs.drop cIdx) = 0 := by
      rw [List.drop_eq_getElem_cons hCIdx]; simp [matchLowerPrefix, hMN]
    dsimp only at hPureEq; rw [hNan0] at hPureEq
    simp only [show ((0 : Nat) == 3) = false by rfl, show ((0 : Nat) != 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte] at hPureEq
    prog_branch_true
    prog_steps_block
    by_cases hZero : bs[cIdx] = 0x30#8
    · have hZ' : (bs[cIdx].zeroExtend 64).truncate 32 = 0x30#32 := by rw [hZero]; rfl
      prog_branch_false
      have hNe0 : bs[cIdx] ≠ 0#8 := by rw [hZero]; decide
      have h1lt : cIdx + 1 < bs.length := shString_next_lt hValid.1 hCIdx hNe0
      unfold shFileMem
      prog_steps_block
      have hNeA1 : bufPtr + BitVec.ofNat 64 (cIdx + 1) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
      have hDrop1 : bs.drop (cIdx + 1) = bs[cIdx + 1] :: bs.drop (cIdx + 2) :=
        List.drop_eq_getElem_cons h1lt
      simp only [hZero, ↓reduceIte] at hPureEq
      rw [hDrop1] at hPureEq
      by_cases hMX : (bs[cIdx + 1] ||| 0x20#8) = 0x78#8
      · have hCX : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) = 0x58#32 :=
          (lower_match_x _).mpr hMX
        prog_branch_false
        have hNe1 : bs[cIdx + 1] ≠ 0#8 := by intro h0; rw [h0] at hMX; revert hMX; decide
        have h2lt : cIdx + 2 < bs.length := shString_next_lt hValid.1 h1lt hNe1
        simp only [hMX, ↓reduceIte] at hPureEq
        have hValid2 : ShStringValid bufPtr bs (cIdx + 2) := ⟨hValid.1, h2lt, hValid.2.2⟩
        have hArgs : HexfloatArgsValid
            ((floatscanBits prec.toNat).zeroExtend 64 |>.truncate 32)
            ((floatscanEmin prec.toNat).zeroExtend 64 |>.truncate 32)
            ((sign.zeroExtend 64).truncate 32) := by
          simp only [bv32_trunc_zext64]
          exact ⟨⟨prec.toNat, by omega, rfl, rfl⟩, hSign⟩
        refine Entails.trans ?_ (wp_bHexfloatTail (cur := cIdx + 2) (shcnt := shcnt)
          (oldErrno := oldErrno) (by omega) hValid2 hArgs ?_)
        · unfold shFileMem
          refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ floatscanRodataMem symAddr))
            (sepConj_elim_left _ _)
        · intro rv
          simp only [bv32_trunc_zext64]
          dsimp only [floatscanPost]
          rw [hPureEq]
          have hSub : cIdx + 2 - 2 + (hexfloatPure muslF128Ops (bs.drop (cIdx + 2))
              (floatscanBits prec.toNat) (floatscanEmin prec.toNat) sign pok).consumed =
              pos + ((cIdx - pos) + (hexfloatPure muslF128Ops (bs.drop (cIdx + 2))
              (floatscanBits prec.toNat) (floatscanEmin prec.toNat) sign pok).consumed) := by omega
          rw [hSub]
          exact Entails.refl _
      · have hCX : (bs[cIdx + 1].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x58#32 := by
          intro h; exact hMX ((lower_match_x _).mp h)
        prog_branch_true
        simp only [hMX, ↓reduceIte] at hPureEq
        rw [← hDrop1] at hPureEq
        refine Entails.trans ?_ (hDecZero h1lt hZero hMX hPureEq)
        unfold shFileMem; sep_perm
    · have hZ' : (bs[cIdx].zeroExtend 64).truncate 32 ≠ 0x30#32 := by
        intro heq; apply hZero
        have h8 : bs[cIdx].zeroExtend 32 = (0x30#8 : BitVec 8).zeroExtend 32 := by
          simpa [bv32_trunc_zext64] using heq
        have := congrArg (BitVec.truncate 8) h8; simpa using this
      prog_branch_true
      simp only [hZero, ↓reduceIte] at hPureEq
      exact hDecNonZero hZero hPureEq

/-- Complete Phase 1a theorem: executes `__floatscan` from `bEntry = 0` through `prec` switch,
    whitespace skip, `±` sign, `inf`/`infinity`, `nan`/`nan(...)`, and `0x`/`0X` → `hexfloat`
    tail-call, delegating decimal inputs to `hDecNonZero` (`B33`) and `hDecZero` (`B47`). -/
theorem wp_floatscan_prefix {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    {pos : Nat} {shcnt prec64 pok64 : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos)
    (hDecNonZero : ∀ (cIdx : Nat) (hc : cIdx < bs.length)
      (bits emin sign : BitVec 32),
      let prec := prec64.truncate 32
      let pok := pok64.truncate 32
      prec.toNat ≤ 2 →
      bits = floatscanBits prec.toNat →
      emin = floatscanEmin prec.toNat →
      (sign = 1#32 ∨ sign = -1#32) →
      bs[cIdx] ≠ 0x30#8 →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) bs[cIdx] bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      pos ≤ cIdx →
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecNonZero
        [.int .w64 (bs[cIdx].zeroExtend 64), .int .w64 fPtr,
         .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq))
    (hDecZero : ∀ (cIdx : Nat) (hc1 : cIdx + 1 < bs.length)
      (bits emin sign : BitVec 32),
      let prec := prec64.truncate 32
      let pok := pok64.truncate 32
      prec.toNat ≤ 2 →
      bits = floatscanBits prec.toNat →
      emin = floatscanEmin prec.toNat →
      (sign = 1#32 ∨ sign = -1#32) →
      bs[cIdx] = 0x30#8 →
      (bs[cIdx + 1] ||| 0x20#8) ≠ 0x78#8 →
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        (let dr := decfloatPure muslF128Ops (bs.drop (cIdx + 1)) 0x30#8 bits emin sign pok
         { dr with consumed := (cIdx - pos) + dr.consumed }) →
      pos ≤ cIdx →
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 2)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        bDecZero
        [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
         .int .w64 (if prec = 0#32 then 0#64 else 1#64),
         .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64),
         .int .w64 (sign.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq)) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets))
        bEntry [.int .w64 fPtr, .int .w64 prec64, .int .w64 pok64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets) (some dq) := by
  let prec := prec64.truncate 32
  let pok := pok64.truncate 32
  have hDropLast : (bs.drop pos).getLast? = some 0#8 := hValid.drop_getLast?
  have hAfterPrec : ∀ (hLe : prec.toNat ≤ 2),
      let bits := floatscanBits prec.toNat
      let emin := floatscanEmin prec.toNat
      let precNe0 : BitVec 64 := if prec = 0#32 then 0#64 else 1#64
      (allocaRes floatscan_l2.allocas ab ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs ∗
       floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
        8 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 precNe0,
           .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64)]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
    intro hLe bits emin precNe0
    have hSpLtDrop : countSpaces (bs.drop pos) < (bs.drop pos).length := countSpaces_lt hDropLast
    have hSpIdx : pos + countSpaces (bs.drop pos) < bs.length := by
      simp only [List.length_drop] at hSpLtDrop; omega
    refine Entails.trans ?_ (wp_b8_isspace_exact (dq := dq)
      (F := allocaRes floatscan_l2.allocas ab ∗ tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full oldErrno ∗ floatscanRodataMem symAddr)
      (shcnt := shcnt) hValid (bs.length - pos) pos rfl hValid.2.1 hSpIdx ?_)
    · sep_perm
    let spOff := countSpaces (bs.drop pos)
    let k := pos + spOff
    have hNotGt : ¬ (2 < prec.toNat) := by omega
    have hDropK : (bs.drop pos).drop spOff = bs[k] :: bs.drop (k + 1) := by
      rw [List.drop_drop, List.drop_eq_getElem_cons hSpIdx]
    have hInfDispatch : ∀ (cIdx : Nat) (hCIdx : cIdx < bs.length) (sign : BitVec 32),
        pos ≤ cIdx → (sign = 1#32 ∨ sign = -1#32) → (bs[cIdx] ||| 0x20#8) = 0x69#8 →
        floatscanPure muslF128Ops (bs.drop pos) prec pok =
          (let infVal := if sign = -1#32 then f128NegInf else f128PosInf
           let infPat : List (BitVec 8) := [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
           let iInf := matchLowerPrefix infPat (bs.drop cIdx)
           if iInf == 3 || iInf == 8 || (3 < iInf && pok != 0#32) then
             { retVal := infVal,
               consumed := (cIdx - pos) + if iInf == 8 then 8 else 3,
               errnoOpt := none, didResetShlim := false }
           else
             { retVal := f128Zero, consumed := (cIdx - pos) + iInf,
               errnoOpt := some 22#32, didResetShlim := true }) →
        (allocaRes floatscan_l2.allocas ab ∗
         tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 (cIdx + 1)) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
         ptsTo bufPtr dq bs ∗
         floatscanRodataMem symAddr) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          15 [.int .w64 fPtr, .int .w64 (pok.zeroExtend 64), .int .w64 (sign.zeroExtend 64)]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
      intro cIdx hCIdx sign hPosLe hSign hMI hPure
      refine Entails.trans ?_ (wp_b15_inf (dq := dq) (cIdx := cIdx) (oldErrno := oldErrno) (shcnt := shcnt)
        hValid hCIdx (by simpa [bv32_trunc_zext64] using hSign) hMI ?_)
      · refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ floatscanRodataMem symAddr))
          (sepConj_elim_left _ _)
      · simp only [bv32_trunc_zext64]
        dsimp only at hPure ⊢
        split
        · rename_i hCond
          simp only [hCond, ↓reduceIte] at hPure
          intro hlt
          have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
            (shcnt := shcnt) (oldErrno := oldErrno) hPure (by omega)
          have hIdx : pos + (cIdx - pos + if matchLowerPrefix
              [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] (bs.drop cIdx) == 8
              then 8 else 3) =
              cIdx + if matchLowerPrefix
              [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] (bs.drop cIdx) == 8
              then 8 else 3 := by omega
          simpa only [hIdx, Option.getD_none, Bool.false_eq_true, ↓reduceIte] using hP
        · rename_i hCond
          simp only [hCond] at hPure
          intro hlt
          have hP := floatscanPost_of_eq (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (dq := dq)
            (shcnt := shcnt) (oldErrno := oldErrno) hPure (by omega)
          have hIdx : pos + (cIdx - pos + matchLowerPrefix
              [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] (bs.drop cIdx)) =
              cIdx + matchLowerPrefix
              [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8] (bs.drop cIdx) := by omega
          simpa only [hIdx, Option.getD_some, ↓reduceIte] using hP
    -- Helper proving the signed (`B13..B14`) path for `b0 = '-'` or `'+'`
    have hSigned : bs[k] = 0x2d#8 ∨ bs[k] = 0x2b#8 →
        (shFileMem fPtr (bufPtr + BitVec.ofNat 64 (k + 1)) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
         ptsTo bufPtr dq bs ∗
         allocaRes floatscan_l2.allocas ab ∗
         tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         floatscanRodataMem symAddr) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets))
          13 [.int .w64 (bs[k].zeroExtend 64), .int .w64 fPtr, .int .w64 (pok.zeroExtend 64),
              .int .w64 precNe0, .int .w64 (bits.zeroExtend 64), .int .w64 (emin.zeroExtend 64)]
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets) (some dq) := by
      intro hSgn
      have hNe0 : bs[k] ≠ 0#8 := by rcases hSgn with h | h <;> (rw [h]; decide)
      have hk1 : k + 1 < bs.length := shString_next_lt hValid.1 hSpIdx hNe0
      let sign : BitVec 32 := if bs[k] = 0x2d#8 then -1#32 else 1#32
      have hSignVal : sign = 1#32 ∨ sign = -1#32 := by
        rcases hSgn with h | h <;> simp [sign, h]
      have hSelEq : (if ((bs[k].zeroExtend 64).truncate 32 == 0x2d#32) = true
          then (0xffffffff#32 : BitVec 32) else 1#32).zeroExtend 64 = sign.zeroExtend 64 := by
        rcases hSgn with h | h <;> simp [sign, h]
      dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
      unfold shFileMem
      prog_enter
      prog_steps_block
      have hNeA : bufPtr + BitVec.ofNat 64 (k + 1) ≠ 0xffffffffffffffff#64 :=
        hValid.addr_ne_neg1 (by omega)
      prog_branch_false
      prog_steps_block
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one, hSelEq]
      have hDropAfter : bs.drop (k + 1) = bs[k + 1] :: bs.drop (k + 2) :=
        List.drop_eq_getElem_cons hk1
      by_cases hMI : (bs[k + 1] ||| 0x20#8) = 0x69#8
      · have hCI : (bs[k + 1].zeroExtend 32 &&& 0xffffffdf#32) = 0x49#32 :=
          (lower_match_i _).mpr hMI
        prog_branch_false
        have hPureInf : floatscanPure muslF128Ops (bs.drop pos) prec pok =
            (let infVal := if sign = -1#32 then f128NegInf else f128PosInf
             let infPat : List (BitVec 8) := [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
             let iInf := matchLowerPrefix infPat (bs.drop (k + 1))
             if iInf == 3 || iInf == 8 || (3 < iInf && pok != 0#32) then
               { retVal := infVal,
                 consumed := (k + 1 - pos) + if iInf == 8 then 8 else 3,
                 errnoOpt := none, didResetShlim := false }
             else
               { retVal := f128Zero, consumed := (k + 1 - pos) + iInf,
                 errnoOpt := some 22#32, didResetShlim := true }) := by
          have hInfPos : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop (k + 1)) ≠ 0 := by rw [hDropAfter]; simp [matchLowerPrefix, hMI]
          have hInfBne : (matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop (k + 1)) != 0) = true := bne_iff_ne.mpr hInfPos
          have hSub : k + 1 - pos = spOff + 1 := by omega
          unfold floatscanPure
          simp only [hNotGt, ↓reduceIte]
          rw [hDropK]
          rcases hSgn with h | h
          · simp only [h, ↓reduceIte, sign, hSub]
            rw [hDropAfter]; simp only [← hDropAfter, hInfBne, ↓reduceIte]
            split <;> rfl
          · have hne : (0x2b#8 : BitVec 8) ≠ 0x2d#8 := by decide
            have h1ne : (1#32 : BitVec 32) ≠ -1#32 := by decide
            simp only [h, hne, ↓reduceIte, sign, hSub, h1ne]
            rw [hDropAfter]; simp only [← hDropAfter, hInfBne, ↓reduceIte]
            split <;> rfl
        refine Entails.trans ?_ (hInfDispatch (k + 1) hk1 sign (by omega) hSignVal hMI hPureInf)
        unfold shFileMem; sep_perm
      · have hCI : (bs[k + 1].zeroExtend 32 &&& 0xffffffdf#32) ≠ 0x49#32 := by
          intro h; exact hMI ((lower_match_i _).mp h)
        prog_branch_true
        have hInf0 : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
            (bs.drop (k + 1)) = 0 := by rw [hDropAfter]; simp [matchLowerPrefix, hMI]
        have hSub : k + 1 - pos = spOff + 1 := by omega
        refine Entails.trans ?_ (wp_b19_after_i (cIdx := k + 1) (oldErrno := oldErrno) (shcnt := shcnt)
          hValid hLe (by omega) hk1 hSignVal hMI
          (by
            unfold floatscanPure
            simp only [hNotGt, ↓reduceIte]
            rw [hDropK]
            rcases hSgn with h | h
            · simp only [h, ↓reduceIte, sign, hSub]
              rw [hDropAfter]; simp only [← hDropAfter, hInf0,
                show ((0 : Nat) == 3) = false by rfl, show ((0 : Nat) == 8) = false by rfl,
                show ((0 : Nat) != 0) = false by rfl, Bool.false_or, Bool.false_eq_true,
                show ¬ (3 < 0) by omega, ↓reduceIte]
              rfl
            · have hne : (0x2b#8 : BitVec 8) ≠ 0x2d#8 := by decide
              simp only [h, hne, ↓reduceIte, sign, hSub]
              rw [hDropAfter]; simp only [← hDropAfter, hInf0,
                show ((0 : Nat) == 3) = false by rfl, show ((0 : Nat) == 8) = false by rfl,
                show ((0 : Nat) != 0) = false by rfl, Bool.false_or, Bool.false_eq_true,
                show ¬ (3 < 0) by omega, ↓reduceIte]
              rfl)
          (fun hnz hEq => hDecNonZero (k + 1) hk1 bits emin sign hLe rfl rfl hSignVal hnz hEq (by omega))
          (fun hc1 hz hnx hEq => hDecZero (k + 1) hc1 bits emin sign hLe rfl rfl hSignVal hz hnx hEq (by omega)))
        unfold shFileMem; sep_perm
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
    prog_enter
    prog_steps_block
    by_cases hMin : bs[k] = 0x2d#8
    · have hMin' : (bs[k].zeroExtend 64).truncate 32 = 0x2d#32 := by rw [hMin]; rfl
      prog_branch_true
      exact hSigned (Or.inl hMin)
    · have hMin' : (bs[k].zeroExtend 64).truncate 32 ≠ 0x2d#32 := by
        intro heq; apply hMin
        have h8 : bs[k].zeroExtend 32 = (0x2d#8 : BitVec 8).zeroExtend 32 := by
          simpa [bv32_trunc_zext64] using heq
        have := congrArg (BitVec.truncate 8) h8; simpa using this
      prog_branch_false
      prog_steps_block
      by_cases hPls : bs[k] = 0x2b#8
      · have hPls' : (bs[k].zeroExtend 64).truncate 32 = 0x2b#32 := by rw [hPls]; rfl
        prog_branch_false
        exact hSigned (Or.inr hPls)
      · have hPls' : (bs[k].zeroExtend 64).truncate 32 ≠ 0x2b#32 := by
          intro heq; apply hPls
          have h8 : bs[k].zeroExtend 32 = (0x2b#8 : BitVec 8).zeroExtend 32 := by
            simpa [bv32_trunc_zext64] using heq
          have := congrArg (BitVec.truncate 8) h8; simpa using this
        prog_branch_true
        prog_steps_block
        have hDropAfter : bs.drop k = bs[k] :: bs.drop (k + 1) :=
          List.drop_eq_getElem_cons hSpIdx
        have hSub : k - pos = spOff := by omega
        by_cases hMI : (bs[k] ||| 0x20#8) = 0x69#8
        · have hCI : ((bs[k].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) = 0x49#32 := by
            rw [trunc32_zext64_bv8]; exact (lower_match_i _).mpr hMI
          prog_branch_true
          have hInfPos : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop k) ≠ 0 := by rw [hDropAfter]; simp [matchLowerPrefix, hMI]
          have hInfBne : (matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop k) != 0) = true := bne_iff_ne.mpr hInfPos
          have h1ne : (1#32 : BitVec 32) ≠ -1#32 := by decide
          have hPureInf : floatscanPure muslF128Ops (bs.drop pos) prec pok =
              (let infVal := if (1#32 : BitVec 32) = -1#32 then f128NegInf else f128PosInf
               let infPat : List (BitVec 8) := [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
               let iInf := matchLowerPrefix infPat (bs.drop k)
               if iInf == 3 || iInf == 8 || (3 < iInf && pok != 0#32) then
                 { retVal := infVal,
                   consumed := (k - pos) + if iInf == 8 then 8 else 3,
                   errnoOpt := none, didResetShlim := false }
               else
                 { retVal := f128Zero, consumed := (k - pos) + iInf,
                   errnoOpt := some 22#32, didResetShlim := true }) := by
            unfold floatscanPure
            simp only [hNotGt, ↓reduceIte]
            rw [hDropK]
            simp only [hMin, hPls, ↓reduceIte, hSub, h1ne]
            have hListEq : bs[k] :: bs.drop (k + 1) = bs.drop k := hDropAfter.symm
            rw [hListEq]
            simp only [hInfBne, ↓reduceIte]
            split <;> rfl
          refine Entails.trans ?_ (hInfDispatch k hSpIdx 1#32 (by omega) (Or.inl rfl) hMI hPureInf)
          sep_perm
        · have hCI : ((bs[k].zeroExtend 64).truncate 32 &&& 0xffffffdf#32) ≠ 0x49#32 := by
            rw [trunc32_zext64_bv8]; intro h; exact hMI ((lower_match_i _).mp h)
          prog_branch_false
          have hInf0 : matchLowerPrefix [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
              (bs.drop k) = 0 := by rw [hDropAfter]; simp [matchLowerPrefix, hMI]
          have hAndEq : ((bs[k].zeroExtend 64).truncate 32 &&& 0xffffffdf#32).zeroExtend 64 =
              (bs[k].zeroExtend 32 &&& 0xffffffdf#32).zeroExtend 64 := by
            rw [trunc32_zext64_bv8]
          rw [hAndEq]
          refine Entails.trans ?_ (wp_b19_after_i (cIdx := k) (oldErrno := oldErrno) (shcnt := shcnt)
            hValid hLe (by omega) hSpIdx (Or.inl rfl) hMI
            (by
              unfold floatscanPure
              simp only [hNotGt, ↓reduceIte]
              rw [hDropK]
              simp only [hMin, hPls, ↓reduceIte, hSub]
              have hListEq : bs[k] :: bs.drop (k + 1) = bs.drop k := hDropAfter.symm
              rw [hListEq, hInf0]
              simp only [show ((0 : Nat) == 3) = false by rfl, show ((0 : Nat) == 8) = false by rfl,
                show ((0 : Nat) != 0) = false by rfl, Bool.false_or,
                Bool.false_eq_true, show ¬ (3 < 0) by omega, ↓reduceIte]
              rfl)
            (fun hnz hEq => hDecNonZero k hSpIdx bits emin 1#32 hLe rfl rfl (Or.inl rfl) hnz hEq (by omega))
            (fun hc1 hz hnx hEq => hDecZero k hc1 bits emin 1#32 hLe rfl rfl (Or.inl rfl) hz hnx hEq (by omega)))
          sep_perm
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  by_cases hp0 : prec = 0#32
  · prog_branch_true
    prog_steps_block
    have hLe : prec.toNat ≤ 2 := by rw [hp0]; decide
    have hRec := hAfterPrec hLe
    have hBits : (floatscanBits prec.toNat).zeroExtend 64 = 0x18#64 := by rw [hp0]; decide
    have hEmin : (floatscanEmin prec.toNat).zeroExtend 64 = 0xffffff6b#64 := by rw [hp0]; decide
    have hNe0 : (if prec = 0#32 then (0#64 : BitVec 64) else 1#64) = 0#64 := by simp [hp0]
    simpa only [hBits, hEmin, hNe0] using hRec
  · prog_branch_false
    prog_steps_block
    by_cases hp2 : prec = 2#32
    · prog_branch_true
      prog_steps_block
      prog_steps_block
      have hLe : prec.toNat ≤ 2 := by rw [hp2]; decide
      have hRec := hAfterPrec hLe
      have hBits : (floatscanBits prec.toNat).zeroExtend 64 = 0x71#64 := by rw [hp2]; decide
      have hEmin : (floatscanEmin prec.toNat).zeroExtend 64 = 0xffffbf92#64 := by rw [hp2]; decide
      have hNe0 : (if prec = 0#32 then (0#64 : BitVec 64) else 1#64) = 1#64 := by simp [hp0]
      simpa only [hBits, hEmin, hNe0] using hRec
    · prog_branch_false
      prog_steps_block
      by_cases hp1 : prec = 1#32
      · prog_branch_false
        prog_steps_block
        prog_steps_block
        have hLe : prec.toNat ≤ 2 := by rw [hp1]; decide
        have hRec := hAfterPrec hLe
        have hBits : (floatscanBits prec.toNat).zeroExtend 64 = 0x35#64 := by rw [hp1]; decide
        have hEmin : (floatscanEmin prec.toNat).zeroExtend 64 = 0xfffffbce#64 := by rw [hp1]; decide
        have hNe0 : (if prec = 0#32 then (0#64 : BitVec 64) else 1#64) = 1#64 := by simp [hp0]
        simpa only [hBits, hEmin, hNe0] using hRec
      · prog_branch_true
        have hGt : 2 < prec.toNat := by
          have h0 : prec.toNat ≠ 0 := fun h => hp0 (BitVec.eq_of_toNat_eq h)
          have h1 : prec.toNat ≠ 1 := fun h => hp1 (BitVec.eq_of_toNat_eq h)
          have h2 : prec.toNat ≠ 2 := fun h => hp2 (BitVec.eq_of_toNat_eq h)
          omega
        have hPure : floatscanPure muslF128Ops (bs.drop pos) prec pok =
            { retVal := f128Zero, consumed := 0, errnoOpt := none, didResetShlim := false } := by
          unfold floatscanPure; simp [hGt]
        refine Entails.trans ?_ (wp_b104 (bupd_intro _))
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
          (floatscanPost_of_eq hPure (by have := hValid.2.1; omega)))
        simp only [Nat.add_zero, Option.getD_none, Bool.false_eq_true, ↓reduceIte]
        sep_perm

end

end VerifiedLibraries.Musl.Floatscan
