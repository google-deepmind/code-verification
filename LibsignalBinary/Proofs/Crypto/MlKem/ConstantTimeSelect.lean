/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import GeneratedLean.VDec.MlKemSelectCtDecomp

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
open Carbon (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU8
  ptsToU64 ptsTo_append ptsTo_nil ptsToUninit ptsToUninit_add sepConj_mono sepConj_elim_left
  sepConj_elim_right bupd_mono bupd_frame_r stackFrame_ptsTo_to_uninit_len)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
)
open GeneratedLean.VDec.MlKemSelectCtDecomp (
  mlKemSelectCtMachCFG mlKemSelectCtHints mlKemSelectCtIR
  mlKemSelectCt_decompiled mlKemSelectCt_all64
  mlKemSelectCt_ir_0 mlKemSelectCt_ir_1 mlKemSelectCt_ir_31 mlKemSelectCt_ir_32
)
open VDec.IR (AllocaId BasicBlock CalleeEnv IRFn IRReaches Val allocasUninit envGet envGetList
  evalCond wpOps wpOps_bupd wpOps_call1 wpOps_load8_u32_byte_dq wpOps_pure_left
  wpOps_store64_uninit wpOps_store8_uninit_at)
open VDec.Lift (CalleeAbiEnv abiCallPost abiCallSpec calleeAbiEnv_1 calleeEntryOk_abi_atom
  calleeEnvOfList irFnOk_abi5 liftFnAtom_abi_sound_withMaxCalleeStack packArgsAux regsOfArgs)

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

theorem inzSpec_frameX16 : inzSpec.FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem inzSpec_frameX30 : inzSpec.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    Carbon.SepPersistent (IsNonZeroCtx pl) := by
  unfold IsNonZeroCtx; infer_instance

/-- AAPCS64 contract for `constant_time_ops::is_non_zero(value: u8) -> u8`. -/
@[expose] def isNonZeroSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = ctIsNonZero (rb.x0.truncate 8)⌝

theorem isNonZeroSpec_frameX16 : isNonZeroSpec.FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem isNonZeroSpec_frameX30 : isNonZeroSpec.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem is_non_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
      (IsNonZeroCtx pl)
      isNonZeroSpec := by
  have hinz : AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.id)
      (IsNonZeroCtx pl) inzSpec :=
    AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _) (inz_atom_ok onExit pl)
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
    Arm64.ConditionHolds .EQ (Carbon.subPState 32#64 (BitVec.ofNat 64 (k + 1))) = false := by
  simp only [Arm64.ConditionHolds, Carbon.subPState_z]
  apply beq_false_of_ne
  intro h
  have := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
  omega

private theorem ptsTo_take_succ {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k < bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo a dq (bs.take k) ∗ ptsToU8 (a + BitVec.ofNat 64 k) dq (bs[k]'hk)) ⊢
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

private theorem ptsToU64_bupd_uninit (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  stackFrame_ptsTo_to_uninit_len (addr := a) (bs := Arm64.leBytes64 v) (len := 8) rfl

private theorem select_ct_loop_ok {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {a0 a1 a3 a4 : BitVec 64} {dqL dqR : Dfrac} {lhs rhs : List (BitVec 8)}
    (hlhs : lhs.length = 32) (hrhs : rhs.length = 32)
    (h31 :
      let c := (ctIsNonZero (a4.truncate 8)).truncate 32
      let res := if a4.truncate 8 == 0#8 then lhs else rhs
      IRReaches mlKemSelectCtIR callees ab post 31
        [.i64 a1, .i64 a3, .i64 32#64, .i64 ((c - 1#32).zeroExtend 64),
         .i64 ((0#32 - c).zeroExtend 64), .i64 a0]
        (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
          ptsTo a0 .full (res.take 30) ∗ ptsToUninit (a0 + 30#64) 2)) :
    ∀ n : Nat, (hn : n ≤ 29) →
      let k := 30 - n
      let c := (ctIsNonZero (a4.truncate 8)).truncate 32
      let res := if a4.truncate 8 == 0#8 then lhs else rhs
      IRReaches mlKemSelectCtIR callees ab post (k + 1)
        [.i64 a1, .i64 a3, .i64 32#64, .i64 ((c - 1#32).zeroExtend 64),
         .i64 ((0#32 - c).zeroExtend 64), .i64 a0]
        (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
          ptsTo a0 .full (res.take k) ∗ ptsToUninit (a0 + BitVec.ofNat 64 k) (32 - k)) := by
  intro n
  induction n with
  | zero =>
      intro _
      exact h31
  | succ n ih =>
      intro hn
      dsimp only
      generalize hk_eq : 30 - (n + 1) = k
      have hk1 : 1 ≤ k := by omega
      have hk30 : k < 30 := by omega
      apply IRReaches.step (mlKemSelectCtIR_blk_eq hk1 hk30)
      dsimp only [selectBlkTemplate]
      ir_pure
      ir_load8_u32_byte_dq dqL, a1, k, lhs, rfl, (by omega)
      ir_load8_u32_byte_dq dqR, a3, k, rhs, rfl, (by omega)
      apply wpOps_store8_uninit_at (addr := a0 + BitVec.ofNat 64 k)
        (newV := (if a4.truncate 8 == 0#8 then lhs else rhs)[k]'(by split <;> omega))
        (R := ptsToUninit (a0 + BitVec.ofNat 64 (k + 1)) (32 - (k + 1)) ∗
          ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
          ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take k))
      · rfl
      · dsimp only [envGet, Val.as32]
        rw [trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]
        split <;> rfl
      · have hsp := ptsToUninit_split_succ a0 (k := k) (by omega)
        refine Entails.trans (Q := ptsToUninit (a0 + BitVec.ofNat 64 k) (32 - k) ∗
          (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
            ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take k))) (by sep_cancel) ?_
        exact (sepConj_mono hsp Entails.rfl).trans (by sep_cancel)
      · apply wpOps.nil
        constructor
        · intro h; dsimp only [evalCond, envGet, Val.asFlags] at h
          rw [subFlags64_eq_false_of_lt (k := k) (by omega)] at h; cases h
        · intro _
          dsimp only [envGetList, envGet]
          have hnext := ih (by omega)
          have hkeq : 30 - n = k + 1 := by omega
          rw [hkeq] at hnext
          refine IRReaches.conseq ?_ hnext
          have htk := ptsTo_take_succ (a := a0) (dq := .full)
            (bs := if a4.truncate 8 == 0#8 then lhs else rhs) (k := k) (by split <;> omega) (by split <;> omega)
          refine Entails.trans (Q := (ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take k) ∗
              ptsToU8 (a0 + BitVec.ofNat 64 k) .full
                ((if a4.truncate 8 == 0#8 then lhs else rhs)[k]'(by split <;> omega))) ∗
            (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
              ptsToUninit (a0 + BitVec.ofNat 64 (k + 1)) (32 - (k + 1)))) (by sep_cancel) ?_
          exact (sepConj_mono htk Entails.rfl).trans (by sep_cancel)

private theorem select_ct_reloc_inz_only :
    rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.relocs.all (fun r =>
      !(r.target == .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId 0) ||
      r.offset == 0x24) = true := by
  decide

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

theorem selectCt32Spec_frameX16 (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (selectCt32Spec dqL dqR lhs rhs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem selectCt32Spec_frameX30 (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (selectCt32Spec dqL dqR lhs rhs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
  let callees : CalleeEnv :=
    calleeEnvOfList pl mlKemSelectCtMachCFG.symSigs [fun s => s = abiCallSpec 1 1 isNonZeroSpec]
  have hcallees : CalleeAbiEnv onExit
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl
      (SelectCtCtx pl) 32 mlKemSelectCtMachCFG.symSigs callees := by
    apply calleeAbiEnv_1
    refine calleeEntryOk_abi_atom (calleeId := rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
      rfl ?_ ?_
    · intro r hr _ htrg
      have hall := List.all_eq_true.mp select_ct_reloc_inz_only r hr
      have hbeq : (r.target == .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtomId 0) = true :=
        beq_iff_eq.mpr htrg
      rw [hbeq] at hall
      have hoff : r.offset = 0x24 := beq_iff_eq.mp (by simpa using hall)
      rw [hoff]
      exact hven_sel
    · intro irSpec hir
      refine ⟨isNonZeroSpec, hir, ⟨by intro _; rfl, by intro _ _; rfl⟩, by decide, ?_⟩
      exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (is_non_zero_atom_ok onExit pl hven_inz)
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
    mlKemSelectCtMachCFG mlKemSelectCtHints mlKemSelectCtIR callees
    (selectCt32Spec dqL dqR lhs rhs) 5 0 32
    (sepConj_elim_left _ _) mlKemSelectCt_decompiled mlKemSelectCt_all64 rfl rfl rfl rfl
    ⟨by intro _; rfl, by intro _ _; rfl⟩ hcallees ?_
  apply irFnOk_abi5
  intro ab a0 a1 a2 a3 a4
  dsimp only [selectCt32Spec, IRFn.allocas, IRFn.entry, allocasUninit]
  ir_enter
  apply wpOps.conseq (Q := ⌜lhs.length = 32 ∧ rhs.length = 32 ∧ a2 = 32#64⌝ ∗
    (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit a0 32)) (by sep_cancel)
  apply wpOps_pure_left; intro ⟨hlhs, hrhs, hlen⟩; subst hlen
  ir_pure
  apply wpOps_call1 (spec := abiCallSpec 1 1 isNonZeroSpec) (R := ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit a0 32)
  · exact rfl
  · ir_abi_simp; dsimp only [isNonZeroSpec]; sep_cancel
  · intro v0
    ir_abi_simp; dsimp only [isNonZeroSpec]
    apply wpOps.conseq (Q := ⌜v0 = ctIsNonZero (a4.truncate 8)⌝ ∗
      (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit a0 32))
    · rw [trunc8_zext64_trunc32]; sep_cancel
    · apply wpOps_pure_left; intro hv0; subst hv0
      ir_pure
      apply wpOps_store64_uninit (R := ptsToUninit a0 17 ∗ ptsToUninit (a0 + 25#64) 7 ∗ ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs)
      · have h1 : ptsToUninit a0 32 = (ptsToUninit a0 17 ∗ ptsToUninit (a0 + 17#64) 15) :=
          ptsToUninit_add (addr := a0) (m := 17) (n := 15) (by omega)
        have h2 : ptsToUninit (a0 + 17#64) 15 = (ptsToUninit (a0 + 17#64) 8 ∗ ptsToUninit (a0 + 25#64) 7) := by
          simpa [BitVec.add_assoc] using ptsToUninit_add (addr := a0 + 17#64) (m := 8) (n := 7) (by omega)
        rw [h1, h2]; sep_cancel
      · ir_pure
        apply wpOps_bupd (Q := ptsToUninit a0 24 ∗ ptsToUninit (a0 + 24#64) 8 ∗ ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs)
        · have hto := ptsToU64_bupd_uninit (a0 + 17#64) 0#64
          have hsp : ptsToUninit (a0 + 17#64) 8 = (ptsToUninit (a0 + 17#64) 7 ∗ ptsToUninit (a0 + 24#64) 1) := by
            simpa [BitVec.add_assoc] using ptsToUninit_add (addr := a0 + 17#64) (m := 7) (n := 1) (by omega)
          have hm1 : (ptsToUninit a0 17 ∗ ptsToUninit (a0 + 17#64) 7) = ptsToUninit a0 24 :=
            (ptsToUninit_add (addr := a0) (m := 17) (n := 7) (by omega)).symm
          have hm2 : (ptsToUninit (a0 + 24#64) 1 ∗ ptsToUninit (a0 + 25#64) 7) = ptsToUninit (a0 + 24#64) 8 := by
            simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := a0 + 24#64) (m := 1) (n := 7) (by omega)).symm
          refine Entails.trans (sepConj_mono hto Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) ?_
          apply bupd_mono
          rw [hsp, ← hm1, ← hm2]; sep_cancel
        apply wpOps_store64_uninit (R := ptsToUninit a0 24 ∗ ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs)
        · sep_cancel
        · apply wpOps_bupd (Q := ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit a0 32)
          · have hto := ptsToU64_bupd_uninit (a0 + 24#64) 0#64
            have hm : (ptsToUninit a0 24 ∗ ptsToUninit (a0 + 24#64) 8) = ptsToUninit a0 32 :=
              (ptsToUninit_add (addr := a0) (m := 24) (n := 8) (by omega)).symm
            refine Entails.trans (sepConj_mono hto Entails.rfl) ?_
            refine Entails.trans (bupd_frame_r _ _) ?_
            apply bupd_mono
            rw [← hm]; sep_cancel
          apply wpOps.nil
          constructor
          · intro h; dsimp only [evalCond, envGet, Val.as64] at h; simp at h
          · intro _
            dsimp only [envGetList, envGet]
            ir_enter; ir_pure
            ir_load8_u32_byte_dq dqL, a1, 0, lhs, (by simp), (by omega)
            ir_load8_u32_byte_dq dqR, a3, 0, rhs, (by simp), (by omega)
            apply wpOps_store8_uninit_at (addr := a0)
              (newV := (if a4.truncate 8 == 0#8 then lhs else rhs)[0]'(by split <;> omega))
              (R := ptsToUninit (a0 + 1#64) 31 ∗ ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs)
            · rfl
            · dsimp only [envGet, Val.as32]; rw [selectByte32_eq]; split <;> rfl
            · rw [ptsToUninit_add (addr := a0) (m := 1) (n := 31) (by omega)]; sep_cancel
            · ir_pure
              constructor
              · intro h; rw [subFlags64_eq_false_of_lt (k := 0) (by omega)] at h; cases h
              · intro _
                refine IRReaches.conseq ?_ (select_ct_loop_ok (callees := callees) (ab := ab)
                  (a0 := a0) (a1 := a1) (a3 := a3) (a4 := a4) (dqL := dqL) (dqR := dqR)
                  hlhs hrhs ?_ 29 (Nat.le_refl 29))
                · have htk : ptsToU8 a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs)[0]'(by split <;> omega)) ⊢
                      ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take 1) := by
                    have := ptsTo_take_succ (a := a0) (dq := .full)
                      (bs := if a4.truncate 8 == 0#8 then lhs else rhs) (k := 0) (by split <;> omega) (by split <;> omega)
                    simpa [ptsTo_nil] using this
                  refine Entails.trans (Q := ptsToU8 a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs)[0]'(by split <;> omega)) ∗
                      (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit (a0 + 1#64) 31)) (by sep_cancel) ?_
                  exact (sepConj_mono htk Entails.rfl).trans (by sep_cancel)
                · ir_enter; ir_pure
                  ir_load8_u32_byte_dq dqL, a1, 30, lhs, rfl, (by omega)
                  ir_load8_u32_byte_dq dqR, a3, 30, rhs, rfl, (by omega)
                  apply wpOps_store8_uninit_at (addr := a0 + 30#64)
                    (newV := (if a4.truncate 8 == 0#8 then lhs else rhs)[30]'(by split <;> omega))
                    (R := ptsToUninit (a0 + 31#64) 1 ∗ ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
                      ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take 30))
                  · rfl
                  · dsimp only [envGet, Val.as32]
                    rw [trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]; split <;> rfl
                  · have hsp := ptsToUninit_split_succ a0 (k := 30) (by omega)
                    refine Entails.trans (Q := ptsToUninit (a0 + 30#64) 2 ∗
                        (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
                          ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take 30))) (by sep_cancel) ?_
                    exact (sepConj_mono hsp Entails.rfl).trans (by sep_cancel)
                  · apply wpOps.nil
                    constructor
                    · intro h; dsimp only [evalCond, envGet, Val.asFlags] at h
                      rw [subFlags64_eq_false_of_lt (k := 30) (by omega)] at h; cases h
                    · intro _
                      dsimp only [envGetList, envGet]
                      ir_enter; ir_pure
                      ir_load8_u32_byte_dq dqL, a1, 31, lhs, rfl, (by omega)
                      ir_load8_u32_byte_dq dqR, a3, 31, rhs, rfl, (by omega)
                      apply wpOps_store8_uninit_at (addr := a0 + 31#64)
                        (newV := (if a4.truncate 8 == 0#8 then lhs else rhs)[31]'(by split <;> omega))
                        (R := ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
                          ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take 30) ∗
                          ptsToU8 (a0 + 30#64) .full ((if a4.truncate 8 == 0#8 then lhs else rhs)[30]'(by split <;> omega)))
                      · rfl
                      · dsimp only [envGet, Val.as32]
                        rw [trunc32_zext64_eq, trunc32_zext64_eq, selectByte32_eq]; split <;> rfl
                      · sep_cancel
                      · apply wpOps.nil
                        dsimp only [VDec.IR.wpTerm]
                        change _ ⊢ (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
                          ptsTo a0 .full (if a4.truncate 8 == 0#8 then lhs else rhs)) ∗ emp
                        have htk30 := ptsTo_take_succ (a := a0) (dq := .full)
                          (bs := if a4.truncate 8 == 0#8 then lhs else rhs) (k := 30) (by split <;> omega) (by split <;> omega)
                        have htk31 := ptsTo_take_succ (a := a0) (dq := .full)
                          (bs := if a4.truncate 8 == 0#8 then lhs else rhs) (k := 31) (by split <;> omega) (by split <;> omega)
                        have hfull : (if a4.truncate 8 == 0#8 then lhs else rhs).take 32 =
                            (if a4.truncate 8 == 0#8 then lhs else rhs) :=
                          List.take_of_length_le (by split <;> omega)
                        refine Entails.trans (Q := ((ptsTo a0 .full ((if a4.truncate 8 == 0#8 then lhs else rhs).take 30) ∗
                              ptsToU8 (a0 + 30#64) .full ((if a4.truncate 8 == 0#8 then lhs else rhs)[30]'(by split <;> omega))) ∗
                            ptsToU8 (a0 + 31#64) .full ((if a4.truncate 8 == 0#8 then lhs else rhs)[31]'(by split <;> omega))) ∗
                            (ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs)) (by sep_cancel) ?_
                        refine Entails.trans (sepConj_mono (sepConj_mono htk30 Entails.rfl) Entails.rfl) ?_
                        refine Entails.trans (sepConj_mono htk31 Entails.rfl) ?_
                        rw [hfull]; sep_cancel

/-- Persistent code context for `select_shared_secret_in_constant_time`. -/
@[expose] def SelectSharedSecretCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
  SelectCtCtx pl

/-- AAPCS64 contract for `select_shared_secret_in_constant_time`. -/
@[expose] def selectSharedSecretSpec (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : AbiSpec :=
  { selectCt32Spec dqL dqR lhs rhs with stackNeed := 112 }

theorem selectSharedSecretSpec_frameX16 (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (selectSharedSecretSpec dqL dqR lhs rhs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem selectSharedSecretSpec_frameX30 (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    (selectSharedSecretSpec dqL dqR lhs rhs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _)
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
