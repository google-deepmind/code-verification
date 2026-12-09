/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.MlKemSelectCtDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# `libcrux_ml_kem::constant_time_ops` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect`)

Proves `0-sorry` `AbiCallOk` contracts for `inz`, `is_non_zero`, `select_ct` (via VDec `LowIR`
decompilation `GeneratedLean.VDec.MlKemSelectCtDecomp`), and `select_shared_secret_in_constant_time`.

Part of `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU8
  ptsTo_append ptsTo_nil ptsToUninit ptsToUninit_add sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
)
open GeneratedLean.VDec.MlKemSelectCtDecomp (
  mlKemSelectCtMachCFG mlKemSelectCtHints mlKemSelectCtIR
  mlKemSelectCt_decompiled
)
open VDec.IR (AllocaId BasicBlock Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpBlock_step)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  abiToCallSpec1 fnSpecAt_of_abiCallOk_1 liftFn_abiCallOk_liveVen noLiveVen_of_offsets
  ptsToU64_to_uninit
)

/-- Constant-time nonzero indicator (`0#64` if `b == 0#8`, `1#64` otherwise). -/
@[expose] def ctIsNonZero (b : BitVec 8) : BitVec 64 :=
  if b == 0#8 then 0#64 else 1#64

theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

/-! ## 1. `constant_time_ops::inz` & `constant_time_ops::is_non_zero` -/

/-- AAPCS64 contract for `constant_time_ops::inz(value: u8) -> u8`. -/
@[expose] def inzSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = ctIsNonZero (rb.x0.truncate 8)⌝

private theorem inz_arith (x0 : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 (0#64 - BitVec.zeroExtend 64 (BitVec.truncate 8 x0))) >>> 31)) =
    ctIsNonZero (x0.truncate 8) := by
  generalize x0.truncate 8 = b
  unfold ctIsNonZero
  by_cases hb : b = 0#8
  · subst hb; rfl
  · have hpos : 0 < b.toNat ∧ b.toNat < 256 := by
      refine ⟨?_, b.isLt⟩
      cases h0 : b.toNat with
      | zero =>
        exfalso
        apply hb
        apply BitVec.eq_of_toNat_eq
        exact h0
      | succ _ => omega
    have hneg : (BitVec.truncate 32 (0#64 - BitVec.zeroExtend 64 b)).toNat = 2 ^ 32 - b.toNat := by
      simp [BitVec.toNat_setWidth]
      omega
    have hsh :
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.zeroExtend 64 b)) >>> 31).toNat = 1 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hneg]
      simp only [Nat.mod_eq_of_lt (show 2 ^ 32 - b.toNat < 2 ^ 64 by omega)]
      omega
    have h1 :
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 (0#64 - BitVec.zeroExtend 64 b)) >>> 31)) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsh]
      decide
    have hbf : (b == 0#8) = false := beq_false_of_ne hb
    rw [hbf]
    exact h1

theorem inz_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.id)
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl)
      inzSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [inzSpec]
  sym_steps
  sym_ret
  simpa [ubfm_beq_self] using inz_arith rb.x0

/-- Persistent code context for `is_non_zero`. -/
@[expose] def IsNonZeroCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl

instance instSepPersistentIsNonZeroCtx (pl : LinkPlacement) :
    SepPersistent (IsNonZeroCtx pl) := by
  unfold IsNonZeroCtx; infer_instance

/-- AAPCS64 contract for `constant_time_ops::is_non_zero(value: u8) -> u8`. -/
@[expose] def isNonZeroSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = ctIsNonZero (rb.x0.truncate 8)⌝

theorem is_non_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
      (IsNonZeroCtx pl)
      isNonZeroSpec := by
  have hinz : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.id)
      (IsNonZeroCtx pl) inzSpec :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) (inz_atom_ok onExit pl)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [isNonZeroSpec, IsNonZeroCtx] at hinz ⊢
  sym_stack_alloc 32
  sym_steps
  sym_call hinz
  sym_steps
  sym_stack_free
  sym_ret
  rcases h : rb.x0.truncate 8 == 0#8 <;> simp_all [ctIsNonZero]

/-! ## 2. `constant_time_ops::select_ct` & `select_shared_secret_in_constant_time` -/

private def selectBlkTemplate (k : Nat) : BasicBlock :=
  let off := BitVec.ofNat 64 k
  let nextOff := BitVec.ofNat 64 (k + 1)
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 off) [],
      .pure .add64 [6, 0],
      .load .B8 false false 0,
      .pure (.const64 off) [],
      .pure .add64 [8, 0],
      .load .B8 false false 0,
      .pure (.const64 nextOff) [],
      .pure .sub64 [10, 0],
      .pure .subFlags64 [11, 1],
      .pure .trunc64to32 [11],
      .pure .and32 [7, 0],
      .pure .trunc64to32 [12],
      .pure .and32 [6, 0],
      .pure .or32 [0, 2],
      .pure (.const64 off) [],
      .pure .add64 [15, 0],
      .store .B8 0 2
    ],
    term := .condBr (.flags .EQ 7) (k + 34) [] (k + 2) [21, 20, 19, 18, 17, 16] }

private theorem mlKemSelectCtIR_blks_all :
    (List.range 29).all (fun i =>
      mlKemSelectCtIR.blocks[i + 2]? == some (selectBlkTemplate (i + 1))) = true := by
  decide

private theorem mlKemSelectCtIR_blk_eq {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 30) :
    mlKemSelectCtIR.blocks[k + 1]? = some (selectBlkTemplate k) := by
  have hall := List.all_eq_true.mp mlKemSelectCtIR_blks_all (k - 1) (List.mem_range.mpr (by omega))
  have h1 : k - 1 + 2 = k + 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at hall
  exact beq_iff_eq.mp hall

private theorem selectByte32_eq (sel l r : BitVec 8) :
    let c := (ctIsNonZero sel).truncate 32
    ((r.zeroExtend 32 &&& (0#32 - c)) ||| (l.zeroExtend 32 &&& (c - 1#32))).truncate 8 =
      if sel == 0#8 then l else r := by
  simp only [ctIsNonZero]
  split
  · have h1 : ((0#64 : BitVec 64).truncate 32) = 0#32 := rfl
    have h2 : (0#32 : BitVec 32) - 1#32 = BitVec.allOnes 32 := rfl
    rw [h1, h2, BitVec.sub_self, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]
    ext i hi; simp
  · have h1 : ((1#64 : BitVec 64).truncate 32) = 1#32 := rfl
    have h2 : (0#32 : BitVec 32) - 1#32 = BitVec.allOnes 32 := rfl
    rw [h1, h2, BitVec.sub_self, BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero]
    ext i hi; simp

private theorem trunc32_zext64_eq (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  ext i hi; simp

private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  ext i hi; simp

private theorem subFlags64_eq_false_of_lt {k : Nat} (hk : k < 31) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState 32#64 (BitVec.ofNat 64 (k + 1))) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_z]
  apply beq_false_of_ne
  intro h
  have := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
  omega

private theorem ptsTo_take_succ {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k < bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo a dq (bs.take k) ∗ ptsTo (a + BitVec.ofNat 64 k) dq [bs[k]'hk]) ⊢
      ptsTo a dq (bs.take (k + 1)) := by
  rw [List.take_succ_eq_append_getElem hk, ptsTo_append (by simp; omega),
    List.length_take_of_le (by omega)]
  exact Entails.rfl

private theorem ptsToUninit_split_succ (a : BitVec 64) {k : Nat} (hk : k < 32) :
    ptsToUninit (a + BitVec.ofNat 64 k) (32 - k) ⊢
      ptsToUninit (a + BitVec.ofNat 64 k) 1 ∗ ptsToUninit (a + BitVec.ofNat 64 (k + 1)) (32 - (k + 1)) := by
  have hlen : 32 - k = 1 + (32 - (k + 1)) := by omega
  rw [hlen, ptsToUninit_add (by omega)]
  have hadd : a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
  rw [hadd]
  exact Entails.rfl

private theorem ptsToUninit_32_of_split3 (a : BitVec 64) :
    (ptsToUninit a 17 ∗ ptsToUninit (a + 17#64) 8 ∗ ptsToUninit (a + 25#64) 7) ⊢
      ptsToUninit a 32 := by
  have h1 : ptsToUninit a 32 = (ptsToUninit a 17 ∗ ptsToUninit (a + 17#64) 15) :=
    ptsToUninit_add (addr := a) (m := 17) (n := 15) (by omega)
  have h2 : ptsToUninit (a + 17#64) 15 = (ptsToUninit (a + 17#64) 8 ∗ ptsToUninit (a + 25#64) 7) := by
    simpa [BitVec.add_assoc] using ptsToUninit_add (addr := a + 17#64) (m := 8) (n := 7) (by omega)
  rw [h1, h2]; iStart; iFrame

private theorem ptsToUninit_32_of_split2 (a : BitVec 64) :
    (ptsToUninit a 24 ∗ ptsToUninit (a + 24#64) 8) ⊢ ptsToUninit a 32 := by
  rw [show (32 : Nat) = 24 + 8 from rfl, ptsToUninit_add (by decide)]
  exact Entails.rfl

private theorem headD_take_drop_one {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    ((bs.drop k).take 1).headD 0#8 = bs[k]'hk := by
  rw [List.drop_eq_getElem_cons hk]
  rfl

private theorem headD_take_one {bs : List (BitVec 8)} (h : 0 < bs.length) :
    (bs.take 1).headD 0#8 = bs[0]'h := by
  cases bs with | nil => simp at h | cons _ _ => rfl

private theorem select_ct_loop_ok {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {a0 a1 a3 a4 : BitVec 64} {dqL dqR : Dfrac} {lhs rhs : List (BitVec 8)}
    (hlhs : lhs.length = 32) (hrhs : rhs.length = 32) :
    ∀ n : Nat, (hn : n ≤ 29) →
      let k := 30 - n
      let c := (ctIsNonZero (a4.truncate 8)).truncate 32
      let res := if a4.truncate 8 == 0#8 then lhs else rhs
      (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
        ptsTo a0 .full (res.take k) ∗ ptsToUninit (a0 + BitVec.ofNat 64 k) (32 - k) ∗
        ((ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
          ptsTo a0 .full (res.take 30) ∗ ptsToUninit (a0 + 30#64) 2) -∗
          wpBlock onExit cfg mlKemSelectCtIR ab post 31
            [.i64 a1, .i64 a3, .i64 32#64, .i64 ((c - 1#32).zeroExtend 64),
             .i64 ((0#32 - c).zeroExtend 64), .i64 a0] tailPost)) ⊢
      wpBlock onExit cfg mlKemSelectCtIR ab post (k + 1)
        [.i64 a1, .i64 a3, .i64 32#64, .i64 ((c - 1#32).zeroExtend 64),
         .i64 ((0#32 - c).zeroExtend 64), .i64 a0] tailPost := by
  intro n
  induction n with
  | zero =>
    intro _
    iStart as [hL hR hOut hUn hCont]
    iApply hCont
    iFrame
  | succ n ih =>
    intro hn
    dsimp only
    generalize hk_eq : 30 - (n + 1) = k
    have hk1 : 1 ≤ k := by omega
    have hk30 : k < 30 := by omega
    have hkL : k < lhs.length := by omega
    have hkR : k < rhs.length := by omega
    let res := if a4.truncate 8 == 0#8 then lhs else rhs
    have hres_len : res.length = 32 := by dsimp only [res]; split <;> omega
    have hkRes : k < res.length := by omega
    iStart as [hL hR hOut hUn hCont]
    iApply (wpBlock_step (mlKemSelectCtIR_blk_eq hk1 hk30))
    dsimp only [selectBlkTemplate]
    iFocusRo hL at k, 1 as [hLk hLback]
    iFocusRo hR at k, 1 as [hRk hRback]
    iDestruct (ptsToUninit_split_succ a0 (k := k) (by omega)) with [hUn] as [hUn1 hUnRest]
    wp_steps
    iApplyWand hLback hLk as hL
    iApplyWand hRback hRk as hR
    rw [headD_take_drop_one hkL, headD_take_drop_one hkR,
        trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]
    have hbyte : (if a4.truncate 8 == 0#8 then lhs[k]'hkL else rhs[k]'hkR) = res[k]'hkRes := by
      dsimp only [res]; split <;> rfl
    rw [hbyte]
    iDestruct (ptsTo_take_succ (a := a0) (dq := .full) (bs := res) hkRes (by omega))
      with [hOut hUn1] as hOut'
    wp_branch hbr
    · exfalso; rw [subFlags64_eq_false_of_lt (k := k) (by omega)] at hbr; cases hbr
    · have hkeq : 30 - n = k + 1 := by omega
      have hih := ih (by omega)
      dsimp only at hih
      rw [hkeq] at hih
      iApply (hih)
      iFrame

/-- Persistent code context for `select_ct`. -/
@[expose] def SelectCtCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
  IsNonZeroCtx pl

/-- AAPCS64 contract for `select_ct` on 32-byte shared secrets (`rb.x2 = 32#64`, sret `rb.x0`). -/
@[expose] def selectCt32Spec (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜lhs.length = 32 ∧ rhs.length = 32 ∧ rb.x2 = 32#64⌝ ∗
    ptsTo rb.x1 dqL lhs ∗
    ptsTo rb.x3 dqR rhs ∗
    ptsToUninit rb.x0 32
  post := fun rb _ =>
    ptsTo rb.x1 dqL lhs ∗
    ptsTo rb.x3 dqR rhs ∗
    ptsTo rb.x0 .full (if rb.x4.truncate 8 == 0#8 then lhs else rhs)

private abbrev selectCt32CallSpec (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : CallSpec :=
  .fn5_void (stackNeed := 80)
    (pre := fun a0 a1 a2 a3 _ =>
      ⌜lhs.length = 32 ∧ rhs.length = 32 ∧ a2 = 32#64⌝ ∗
      ptsTo a1 dqL lhs ∗
      ptsTo a3 dqR rhs ∗
      ptsToUninit a0 32)
    (post := fun a0 a1 _ a3 a4 =>
      ptsTo a1 dqL lhs ∗
      ptsTo a3 dqR rhs ∗
      ptsTo a0 .full (if a4.truncate 8 == 0#8 then lhs else rhs))

private theorem select_ct_chkShape :
    checkFnCallSpecShape mlKemSelectCtMachCFG mlKemSelectCtHints mlKemSelectCtIR
      (CallSig.c 5 0 80).argLocs (CallSig.c 5 0 80).retLocs = true := by
  decide

theorem reaches_mono_pre_flip {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre h hreach

theorem select_ct_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_sel : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none)
    (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id)
      (SelectCtCtx pl)
      (selectCt32Spec dqL dqR lhs rhs) := by
  haveI : SepPersistent (SelectCtCtx pl) := by unfold SelectCtCtx; infer_instance
  have hinzV2 : SelectCtCtx pl ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId)
      (abiToCallSpec1 isNonZeroSpec 32) :=
    fnSpecAt_of_abiCallOk_1
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (is_non_zero_atom_ok onExit pl hven_inz))
      (hsn := Nat.le_refl _)
  refine liftFn_abiCallOk_liveVen
    rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
    mlKemSelectCtMachCFG mlKemSelectCtHints mlKemSelectCtIR
    (selectCt32CallSpec dqL dqR lhs rhs) 32
    (sepConj_elim_left _ _)
    (noLiveVen_of_offsets [0x24] (by intro off h; simp at h; subst h; exact hven_sel) (by decide))
    mlKemSelectCt_decompiled ?_
    (hstack := rfl) (hchkShape := select_ct_chkShape)
  v2_start as [#hctx [%hpre hL hR hUn]]
  obtain ⟨hlhs, hrhs, hlen⟩ := hpre
  subst hlen
  let res := if a4.truncate 8 == 0#8 then lhs else rhs
  have hres_len : res.length = 32 := by dsimp only [res]; split <;> omega
  iDestruct (hinzV2) with [#hctx] as #hInzCall
  wp_steps
  wp_call (abiToCallSpec1 isNonZeroSpec 32)
  iSplitL []
  · dsimp only [abiToCallSpec1, CallSpec.fn1, CallSpec.a64, isNonZeroSpec]; iFrame
  dsimp only [abiToCallSpec1, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, isNonZeroSpec]
  iIntros %r0 %hv0
  rw [trunc8_zext64_trunc32] at hv0
  subst hv0
  -- Store 0#64 at a0 + 17#64 and reclaim back to ptsToUninit a0 32
  wp_steps
  iMod (ptsToU64_to_uninit (a0 + 17#64) 0#64) with [hUn] as hUnMid
  iDestruct (ptsToUninit_32_of_split3 a0) with [hUn_pre hUnMid hUn_suf] as hUn
  -- Store 0#64 at a0 + 24#64 and reclaim back to ptsToUninit a0 32
  wp_steps
  iMod (ptsToU64_to_uninit (a0 + 24#64) 0#64) with [hUn] as hUnHi
  iDestruct (ptsToUninit_32_of_split2 a0) with [hUn_pre hUnHi] as hUn
  wp_branch hbr0
  · exfalso; simp at hbr0
  · -- Block 1: byte 0
    iFocusRo hL at 0, 1 as [hL0 hLback]
    iFocusRo hR at 0, 1 as [hR0 hRback]
    iDestruct (Entails.of_eq (ptsToUninit_add (addr := a0) (m := 1) (n := 31) (by decide)))
      with [hUn] as [hUn0 hUnRest]
    wp_steps
    iApplyWand hLback hL0 as hL
    iApplyWand hRback hR0 as hR
    rw [headD_take_one (by omega : 0 < lhs.length),
        headD_take_one (by omega : 0 < rhs.length), selectByte32_eq]
    have hbyte0 : (if a4.truncate 8 == 0#8 then lhs[0]'(by omega) else rhs[0]'(by omega)) =
        res[0]'(by omega) := by dsimp only [res]; split <;> rfl
    rw [hbyte0]
    have htk0 : ptsTo a0 .full [res[0]'(by omega)] ⊢ ptsTo a0 .full (res.take 1) := by
      have := ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 0) (by omega) (by omega)
      simpa [ptsTo_nil] using this
    iDestruct (htk0) with [hUn0] as hOut
    wp_branch hbr1
    · exfalso; rw [subFlags64_eq_false_of_lt (k := 0) (by omega)] at hbr1; cases hbr1
    · -- Blocks 2..30 via select_ct_loop_ok
      iApply (select_ct_loop_ok (dqL := dqL) (dqR := dqR) hlhs hrhs 29 (Nat.le_refl 29))
      iFrame
      iIntros [hL hR hOut hUn]
      -- Block 31: byte 30
      iFocusRo hL at 30, 1 as [hL30 hLback]
      iFocusRo hR at 30, 1 as [hR30 hRback]
      iDestruct (ptsToUninit_split_succ a0 (k := 30) (by omega)) with [hUn] as [hUn30 hUn31]
      wp_steps
      iApplyWand hLback hL30 as hL
      iApplyWand hRback hR30 as hR
      rw [headD_take_drop_one (by omega : 30 < lhs.length),
          headD_take_drop_one (by omega : 30 < rhs.length),
          trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]
      have hbyte30 : (if a4.truncate 8 == 0#8 then lhs[30]'(by omega) else rhs[30]'(by omega)) =
          res[30]'(by omega) := by dsimp only [res]; split <;> rfl
      rw [hbyte30]
      iDestruct (ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 30) (by omega) (by omega))
        with [hOut hUn30] as hOut
      wp_branch hbr30
      · exfalso; rw [subFlags64_eq_false_of_lt (k := 30) (by omega)] at hbr30; cases hbr30
      · -- Block 32: byte 31
        iFocusRo hL at 31, 1 as [hL31 hLback]
        iFocusRo hR at 31, 1 as [hR31 hRback]
        wp_steps
        iApplyWand hLback hL31 as hL
        iApplyWand hRback hR31 as hR
        rw [headD_take_drop_one (by omega : 31 < lhs.length),
            headD_take_drop_one (by omega : 31 < rhs.length),
            trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]
        have hbyte31 : (if a4.truncate 8 == 0#8 then lhs[31]'(by omega) else rhs[31]'(by omega)) =
            res[31]'(by omega) := by dsimp only [res]; split <;> rfl
        rw [hbyte31]
        iDestruct (ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 31) (by omega) (by omega))
          with [hOut hUn31] as hOut
        rw [List.take_of_length_le (by omega : res.length ≤ 32)]
        wp_ret

/-- Persistent code context for `select_shared_secret_in_constant_time`. -/
@[expose] def SelectSharedSecretCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
  SelectCtCtx pl

/-- AAPCS64 contract for `select_shared_secret_in_constant_time`. -/
@[expose] def selectSharedSecretSpec (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : AbiSpec :=
  { selectCt32Spec dqL dqR lhs rhs with stackNeed := 112 }

#derive_abi_frames selectSharedSecretSpec

theorem select_shared_secret_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_sel : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none)
    (hven_ss : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id 0x10 = none)
    (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id)
      (SelectSharedSecretCtx pl)
      (selectSharedSecretSpec dqL dqR lhs rhs) := by
  have hsel : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id)
      (SelectSharedSecretCtx pl) (selectCt32Spec dqL dqR lhs rhs) :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (select_ct_atom_ok onExit pl hven_inz hven_sel dqL dqR lhs rhs)
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [selectSharedSecretSpec, selectCt32Spec, SelectSharedSecretCtx, SelectCtCtx, IsNonZeroCtx] at hsel ⊢
  sym_stack_alloc 32
  sym_steps
  sym_call hsel
  sym_steps
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
