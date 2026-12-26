/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5CtInzDecomp
import GeneratedLean.VDec.MlKemV5CtIsNonZeroDecomp
import GeneratedLean.VDec.MlKemV5CtSelectDecomp
import GeneratedLean.VDec.MlKemV5CtSelectSsDecomp

/-!
# `libcrux_ml_kem::constant_time_ops` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect`)

Proves `0-sorry` `AbiCallOk` contracts for `inz`, `is_non_zero`, `select_ct`, and
`select_shared_secret_in_constant_time` via ProofLib V5 (`MidProg` + `Arm64AtomBridge`).

Part of `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU8
  ptsTo_append ptsTo_nil ptsToUninit ptsToUninit_add sepConj_elim_left sepConj_elim_right
  pure_intro pure_sepConj_elim_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs atomVeneersLoaded_of_noCallRelocs)
open ProofLib.V4 (AllocaId BlockId V4Block Val wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64AtomHints AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs)
open ProofLib.Core.V5 (MidProg progArch wpProgCall wpBlockTerm_enter_erased_eq)
open ProofLib.Arm64.V5 (Arm64ExtCallee abiCallOk_of_midFn_ext matchGprList ptsToU64_to_uninit)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
)
open GeneratedLean.VDec.MlKemV5CtInzDecomp (
  mlkemV5CtInz_ccTable mlkemV5CtInz_l2 mlkemV5CtInz_lowerSoundWith
)
open GeneratedLean.VDec.MlKemV5CtIsNonZeroDecomp (
  mlkemV5CtIsNonZero_ccTable mlkemV5CtIsNonZero_hints mlkemV5CtIsNonZero_l2
  mlkemV5CtIsNonZero_lowerSoundWith
)
open GeneratedLean.VDec.MlKemV5CtSelectDecomp (
  mlkemV5CtSelect_ccTable mlkemV5CtSelect_hints mlkemV5CtSelect_l2
  mlkemV5CtSelect_lowerSoundWith_liveVeneers
)
open GeneratedLean.VDec.MlKemV5CtSelectSsDecomp (
  mlkemV5CtSelectSs_ccTable mlkemV5CtSelectSs_hints mlkemV5CtSelectSs_l2
  mlkemV5CtSelectSs_lowerSoundWith
)

/-- Constant-time nonzero indicator (`0#64` if `b == 0#8`, `1#64` otherwise). -/
@[expose] def ctIsNonZero (b : BitVec 8) : BitVec 64 :=
  if b == 0#8 then 0#64 else 1#64

theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

/-! ## 0. Veneer Discharge Helpers -/

private theorem atomVeneersLoaded_of_single_offset
    (atom : AtomSep.ObjLink.CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hven : pl.veneerAt atom.id off = none)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = off)) = true) :
    emp ⊢ AtomVeneersLoaded atom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  rw [hall]
  exact hven

private theorem atomLiveVeneersLoaded_of_single_offset
    (atom : AtomSep.ObjLink.CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (off : Nat)
    (hven : pl.veneerAt atom.id off = none)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
      decide (r.offset = off)) = true) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have hany : hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hany, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  rw [hall]
  exact hven

/-! ## 1. `constant_time_ops::inz` & `constant_time_ops::is_non_zero` -/

/-- AAPCS64 contract for `constant_time_ops::inz(value: u8) -> u8`. -/
@[expose] def inzSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = ctIsNonZero (rb.x0.truncate 8)⌝

private theorem inz_arith (x0 : BitVec 64) :
    BitVec.zeroExtend 64 ((0#32 - BitVec.zeroExtend 32 (x0.truncate 8)) >>> 31) =
    ctIsNonZero (x0.truncate 8) := by
  generalize x0.truncate 8 = b
  unfold ctIsNonZero
  by_cases hb : b = 0#8
  · subst hb; rfl
  · have hpos : 0 < b.toNat ∧ b.toNat < 256 := by
      refine ⟨?_, b.isLt⟩
      cases h0 : b.toNat with
      | zero => exact False.elim (hb (BitVec.eq_of_toNat_eq h0))
      | succ _ => omega
    have hneg : (0#32 - BitVec.zeroExtend 32 b).toNat = 2 ^ 32 - b.toNat := by
      simp [BitVec.toNat_setWidth]
      omega
    have h1 : BitVec.zeroExtend 64 ((0#32 - BitVec.zeroExtend 32 b) >>> 31) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hneg, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (2 ^ 32 - b.toNat) / 2 ^ 31 < 2 ^ 64 by omega)]
      omega
    rw [beq_false_of_ne hb]
    exact h1

private def inzPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = ctIsNonZero (x0.truncate 8)⌝
  | _, _ => ⌜False⌝

theorem inz_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.id)
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom pl)
      inzSpec :=
  abiCallOk_of_midFn_ext (ccTable := mlkemV5CtInz_ccTable) 1 0 1 1 mlkemV5CtInz_l2 [] 0
    (fun _ => emp) inzPost (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ =>
      mlkemV5CtInz_lowerSoundWith onExit pl _ envCtx Entails.rfl
        (Entails.trans (by sep_frame)
          (atomVeneersLoaded_of_relocs fun r hr hkind => by
            exfalso
            have hall : rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.relocs.all
                (fun r => !(r.kind == .call26 || r.kind == .jump26)) = true := by decide +kernel
            have h := List.all_eq_true.mp hall r hr
            rcases hkind with hk | hk <;> simp [hk] at h)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
          prog_inline; intro _ _; prog_steps
          dsimp only [matchGprList, inzPost]
          exact pure_intro (inz_arith x0))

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
      isNonZeroSpec :=
  abiCallOk_of_midFn_ext (ccTable := mlkemV5CtIsNonZero_ccTable) 1 0 1 1 mlkemV5CtIsNonZero_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom.id)
        (fun _ => emp) inzPost (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (inz_atom_ok onExit pl)) ]
    32 (fun _ => emp) inzPost (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mlkemV5CtIsNonZero_lowerSoundWith onExit pl _ envCtx 0 _
        (sepConj_elim_left _ _)
        (Entails.trans (by sep_frame)
          (atomVeneersLoaded_of_single_offset _ pl 0x0c hven (by decide +kernel)))
        (fun d hd => by
          have hd' := List.mem_singleton.mp hd; subst hd'
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, inzSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have hd' := List.mem_singleton.mp hd; subst hd'
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
          prog_inline; intro ab _
          prog_alloca_split (ab 0) into [12, 1, 3]
          prog_steps
          prog_ext_call! => r0
          dsimp only [inzPost]
          refine pure_sepConj_elim_left fun hr0 => ?_
          prog_steps
          prog_reclaim
          dsimp only [matchGprList, inzPost]
          exact pure_intro (by
            rw [hr0]
            rcases h : x0.truncate 8 == 0#8 <;> simp [ctIsNonZero, h]))

/-! ## 2. `constant_time_ops::select_ct` & `select_shared_secret_in_constant_time` -/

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

private theorem ptsToUninit_32_split3 (a : BitVec 64) :
    ptsToUninit a 32 =
      (ptsToUninit a 17 ∗ ptsToUninit (a + 17#64) 8 ∗ ptsToUninit (a + 25#64) 7) := by
  have h1 : ptsToUninit a 32 = (ptsToUninit a 17 ∗ ptsToUninit (a + 17#64) 15) :=
    ptsToUninit_add (addr := a) (m := 17) (n := 15) (by omega)
  have h2 : ptsToUninit (a + 17#64) 15 = (ptsToUninit (a + 17#64) 8 ∗ ptsToUninit (a + 25#64) 7) := by
    simpa [BitVec.add_assoc] using ptsToUninit_add (addr := a + 17#64) (m := 8) (n := 7) (by omega)
  rw [h1, h2]

private theorem ptsToUninit_32_split2 (a : BitVec 64) :
    ptsToUninit a 32 = (ptsToUninit a 24 ∗ ptsToUninit (a + 24#64) 8) :=
  ptsToUninit_add (addr := a) (m := 24) (n := 8) (by decide)

private def selectL2BlkTemplate (k : Nat) : V4Block :=
  let off := BitVec.ofNat 64 k
  let nextOff := BitVec.ofNat 64 (k + 1)
  { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [
      .pure (.const .w64 off) [],
      .pure (.bin .add .w64) [3, 0],
      .load .w8 0,
      .pure (.const .w64 off) [],
      .pure (.bin .add .w64) [7, 0],
      .load .w8 0,
      .pure (.const .w64 nextOff) [],
      .pure (.cmp .eq .w64) [12, 0],
      .pure (.zext .w8 .w32) [5],
      .pure (.trunc .w64 .w32) [10],
      .pure (.bin .and .w32) [1, 0],
      .pure (.zext .w8 .w32) [5],
      .pure (.trunc .w64 .w32) [12],
      .pure (.bin .and .w32) [1, 0],
      .pure (.bin .or .w32) [0, 3],
      .pure (.const .w64 off) [],
      .pure (.bin .add .w64) [20, 0],
      .pure (.trunc .w32 .w8) [2],
      .store .w8 1 0
    ],
    term := .condBr 10 (k + 34) [] (k + 2) [23, 22, 21, 20, 19, 18] }

private theorem mlkemV5CtSelect_l2_blks_all :
    (List.range 29).all (fun i =>
      decide (mlkemV5CtSelect_l2.blocks[i + 2]? = some (selectL2BlkTemplate (i + 1)))) = true := by
  decide +kernel

private theorem mlkemV5CtSelect_l2_blk_eq {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 30) :
    mlkemV5CtSelect_l2.blocks[k + 1]? = some (selectL2BlkTemplate k) := by
  have hall := List.all_eq_true.mp mlkemV5CtSelect_l2_blks_all (k - 1) (List.mem_range.mpr (by omega))
  have h1 : k - 1 + 2 = k + 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at hall
  exact of_decide_eq_true hall

private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  ext i hi; simp

private theorem select_ct_loop_ok {P : MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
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
          wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
            .erased ext cfg mlkemV5CtSelect_l2 ab post tailPost onExit 31
            [.int .w64 32#64, .int .w64 a0, .int .w64 a3, .int .w64 a1,
             .int .w64 ((c - 1#32).zeroExtend 64), .int .w64 ((0#32 - c).zeroExtend 64)])) ⊢
      wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg mlkemV5CtSelect_l2 ab post tailPost onExit (k + 1)
        [.int .w64 32#64, .int .w64 a0, .int .w64 a3, .int .w64 a1,
         .int .w64 ((c - 1#32).zeroExtend 64), .int .w64 ((0#32 - c).zeroExtend 64)] := by
  intro n
  induction n with
  | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
      ipm enter as [hL, hR, hOut, hUn, hCont]
      ipm have hArg := combine [hL, hR, hOut, hUn]
      ipm have hGoal from hyp hCont with [hyp hArg]
      ipm frame!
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
      refine wpBlockTerm_enter_erased_eq
        (A := progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        (mlkemV5CtSelect_l2_blk_eq hk1 hk30) rfl ?_
      dsimp only [selectL2BlkTemplate]
      ipm enter as [hL, hR, hOut, hUn, hCont]
      ipm have [hUn1, hUnRest] consuming hUn by ptsToUninit_split_succ a0 (k := k) (by omega)
      v5_ipm_do prog_steps_block
      have hne : (32#64 == BitVec.ofNat 64 (k + 1)) = false := by
        apply beq_false_of_ne
        intro heq
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
        omega
      ipm exit
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, selectByte32_eq]
      have hbyte : (if a4.truncate 8 == 0#8 then lhs[k]'hkL else rhs[k]'hkR) = res[k]'hkRes := by
        dsimp only [res]; split <;> rfl
      rw [hbyte]
      have hkeq : 30 - n = k + 1 := by omega
      have hih := ih (by omega)
      dsimp only at hih
      rw [hkeq, show k + 1 + 1 = k + 2 by omega] at hih
      refine Entails.trans ?_ hih
      ipm enter as [_hEmp, [[[[hOut1, hUnRest], hCont], hOut], hL], hR]
      ipm have hOut' consuming [hOut, hOut1] by
        ptsTo_take_succ (a := a0) (dq := .full) (bs := res) hkRes (by omega)
      ipm frame!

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

theorem reaches_mono_pre_flip {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre h hreach

private def select32Pre (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [a0, a1, a2, a3, _] =>
      ⌜lhs.length = 32 ∧ rhs.length = 32 ∧ a2 = 32#64⌝ ∗
      ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗ ptsToUninit a0 32
  | _ => ⌜False⌝

private def select32Post (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [a0, a1, _, a3, a4], [] =>
      ptsTo a1 dqL lhs ∗ ptsTo a3 dqR rhs ∗
      ptsTo a0 .full (if a4.truncate 8 == 0#8 then lhs else rhs)
  | _, _ => ⌜False⌝

theorem select_ct_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_sel : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none)
    (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id)
      (SelectCtCtx pl)
      (selectCt32Spec dqL dqR lhs rhs) := by
  haveI : SepPersistent (SelectCtCtx pl) := by unfold SelectCtCtx; infer_instance
  refine abiCallOk_of_midFn_ext (ccTable := mlkemV5CtSelect_ccTable) 1 0 5 0 mlkemV5CtSelect_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
        (fun _ => emp) inzPost (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (is_non_zero_atom_ok onExit pl hven_inz)) ]
    80 (select32Pre dqL dqR lhs rhs) (select32Post dqL dqR lhs rhs)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mlkemV5CtSelect_lowerSoundWith_liveVeneers onExit pl _ envCtx 32 _
        (sepConj_elim_left _ _)
        (Entails.trans (by sep_frame)
          (atomLiveVeneersLoaded_of_single_offset _ mlkemV5CtSelect_hints pl 0x24 hven_sel
            (by decide +kernel)))
        (fun d hd => by
          have hd' := List.mem_singleton.mp hd; subst hd'
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, isNonZeroSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have hd' := List.mem_singleton.mp hd; subst hd'
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3, a4], _ =>
          dsimp only [select32Pre, select32Post]
          ipm enter as [hCtx, pure hpre, hL, hR, hUn]
          ipm exit
          obtain ⟨hlhs, hrhs, ha2⟩ := hpre
          subst ha2
          prog_inline; intro _ _
          prog_steps_block
          prog_ext_call! => r0
          refine pure_sepConj_elim_left fun hr0 => ?_
          rw [ptsToUninit_32_split3 a0]
          prog_steps_block
          ipm enter as [hStore1, _hEmp, [[hCtx, hL], hR], hU1, hU2]
          ipm update hUmid consuming hStore1 by ptsToU64_to_uninit (a0 + 17#64) 0#64
          ipm have hUn consuming [hU1, hUmid, hU2] by Entails.of_eq (ptsToUninit_32_split3 a0).symm
          ipm have [hU24, hU8] consuming hUn by Entails.of_eq (ptsToUninit_32_split2 a0)
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_enter
          ipm update hU8' consuming H by ptsToU64_to_uninit (a0 + 24#64) 0#64
          ipm have hUn consuming [hU24, hU8'] by Entails.of_eq (ptsToUninit_32_split2 a0).symm
          v5_ipm_do prog_steps_block
          ipm exit
          rw [trunc8_zext64_trunc32] at hr0
          subst hr0
          let res := if a4.truncate 8 == 0#8 then lhs else rhs
          have hres_len : res.length = 32 := by dsimp only [res]; split <;> omega
          have hbyte0 :
              BitVec.truncate 8
                (BitVec.zeroExtend 32 (rhs[0]'(by omega)) &&& 0#32 - BitVec.truncate 32 (ctIsNonZero (a4.truncate 8)) |||
                  BitVec.zeroExtend 32 (lhs[0]'(by omega)) &&& BitVec.truncate 32 (ctIsNonZero (a4.truncate 8)) - 1#32) =
              res[0]'(by omega) := by
            rw [selectByte32_eq]; dsimp only [res]; split <;> rfl
          rw [hbyte0]
          have htk0 : ptsTo a0 .full [res[0]'(by omega)] ⊢ ptsTo a0 .full (res.take 1) := by
            have := ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 0) (by omega) (by omega)
            simpa [ptsTo_nil] using this
          refine Entails.trans ?_
            (select_ct_loop_ok (dqL := dqL) (dqR := dqR) hlhs hrhs 29 (Nat.le_refl 29))
          ipm enter as [hCtx, [[hOut0, hUnRest], hL], hR]
          ipm have hOut1 consuming hOut0 by htk0
          ipm frame [hL, hR, hOut1, hUnRest]
          ipm intro [hL, hR, hOut30, hUn2]
          v5_ipm_do prog_steps_block
          v5_ipm_do prog_steps_block
          ipm exit
          dsimp only [matchGprList, select32Post]
          simp only [selectByte32_eq]
          have hbyte30 : (if a4.truncate 8 == 0#8 then lhs[30]'(by omega) else rhs[30]'(by omega)) =
              res[30]'(by omega) := by dsimp only [res]; split <;> rfl
          have hbyte31 : (if a4.truncate 8 == 0#8 then lhs[31]'(by omega) else rhs[31]'(by omega)) =
              res[31]'(by omega) := by dsimp only [res]; split <;> rfl
          rw [hbyte30, hbyte31, show a0 + 30#64 + 1#64 = a0 + 31#64 by rw [BitVec.add_assoc]; rfl]
          ipm enter
          ipm have hOut31' consuming [H11, H12] by
            ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 30) (by omega) (by omega)
          ipm have hOut32 consuming [hOut31', H1] by
            ptsTo_take_succ (a := a0) (dq := .full) (bs := res) (k := 31) (by omega) (by omega)
          ipm exit
          rw [List.take_of_length_le (by omega : res.length ≤ 32)]
          sep_frame)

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
  haveI : SepPersistent (SelectCtCtx pl) := by unfold SelectCtCtx; infer_instance
  haveI : SepPersistent (SelectSharedSecretCtx pl) := by unfold SelectSharedSecretCtx; infer_instance
  refine abiCallOk_of_midFn_ext (ccTable := mlkemV5CtSelectSs_ccTable) 1 0 5 0 mlkemV5CtSelectSs_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 5 0
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id)
        (select32Pre dqL dqR lhs rhs) (select32Post dqL dqR lhs rhs)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (select_ct_atom_ok onExit pl hven_inz hven_sel dqL dqR lhs rhs)) ]
    112 (select32Pre dqL dqR lhs rhs) (select32Post dqL dqR lhs rhs)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mlkemV5CtSelectSs_lowerSoundWith onExit pl _ envCtx 80 _
        (sepConj_elim_left _ _)
        (Entails.trans (by sep_frame)
          (atomVeneersLoaded_of_single_offset _ pl 0x10 hven_ss (by decide +kernel)))
        (fun d hd => by
          have hd' := List.mem_singleton.mp hd; subst hd'
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, selectCt32Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have hd' := List.mem_singleton.mp hd; subst hd'
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3, a4], _ =>
          dsimp only [select32Pre]
          prog_inline; intro _ _; prog_steps
          prog_ext_call! => _
          prog_steps
          dsimp only [matchGprList, select32Post]
          sep_frame)

end LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
