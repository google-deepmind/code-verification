/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stage 5 — Last-Resort Kyber Seed Assembly (`Cli.MainRunKeygenPreludeSeed`)

ProofLib V5 proof of Stage 5 of the `Call::Keygen` prelude (`B169` → `B170` → `B171` → `B172` →
`B173[0..219]`, `cliRunAtom + 0x14c8..+0x197c`): `64 × Coins::next_u32` (advancing `CoinsState`
from byte offset `132` to `388`) and stride-4 byte scatter into `[ab 0 + 5968 .. ab 0 + 6032)` =
`(stride4Bytes64 tape 132).toList`, leaving `env173` positioned right at `Op.call 55`
(`mlkem1024::kyber::generate_key_pair`).

Also exports the reusable V5 inductive `Coins::next_u32` draw and byte-packing helpers shared with
`MainRunKeygenLoopKyber` (`B198`–`B202`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val Op Term envGet envGetList wpOps wpTerm)
open CryptoVerification.SignalSession (stride4Bytes64)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  uninitBytes ptsToUninit_eq_uninitBytes ptsToU8List ptsToU8List_eq_ptsTo
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDrawU32 coinsDw coinsDw_truncate8 coinsTb
  ratchetCoinsNextU32Sym ratchetCoinsNextU32Spec ratchet_coins_next_u32_sym_ok
  tape_take_min_append
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunFnSplit runSymAddr runArch runExtEnv runWpBlock runWpOps RunAbOk runRegsOfGprs
  run_wp_abi_1 run_wpOps_elimBupd_call
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  bupd_elim_l bupd_merge bupd_forget_u32
)

/-! ## 1. Reusable V5 `Coins::next_u32` Draw & Stride-4 Pack Helpers -/

theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

/-- One `Op.call 13 10 []` (`Coins::next_u32`) step in `cliRunFnSplit`, advancing the consumed
    tape prefix by 4 bytes and binding `r0 = (coinsDw tape bOff idx).zeroExtend 64`. -/
theorem run_wp_next_u32
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 112 ≤ maxCallee)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) (bOff idx : Nat) (F : SepProp)
    (hbOff : bOff + 4 * (idx + 1) ≤ 2 ^ 64)
    (hCont :
      (ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * (idx + 1)) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * (idx + 1)) tape.length))
          (tape.drop (bOff + 4 * (idx + 1))) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest
          (Val.int .w64 ((coinsDw tape bOff idx).zeroExtend 64) :: env) k) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * idx) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
        (tape.drop (bOff + 4 * idx)) ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call 13 10 [] :: rest) env k := by
  have hAddr13 : runSymAddr pl 13 = pl.symAddr ratchetCoinsNextU32Sym :=
    AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl _ _
  have hOk := ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
    (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
    (tape.drop (bOff + 4 * idx)) hpl.hrm.coins (hrm_to_coins hctx)
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [])
      (abi := ratchetCoinsNextU32Spec pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
        (tape.drop (bOff + 4 * idx)))
      13 10 0 hStack hOk hAddr13 (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [ratchetCoinsNextU32Spec, runRegsOfGprs, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
          (tape.drop (bOff + 4 * idx)) ∗ _) ?_
  refine sepConj_mono Entails.rfl (AtomSep.sepForall_intro fun r0 => AtomSep.sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜r0 = (coinsDrawU32 (tape.drop (bOff + 4 * idx))).1.zeroExtend 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hr0 => ?_
  have hdw : (coinsDrawU32 (tape.drop (bOff + 4 * idx))).1 = coinsDw tape bOff idx := rfl
  rw [hdw] at hr0
  subst hr0
  have hjoin :
      (ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * idx) tape.length)) ∗
        ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length)) dqTape
          ((tape.drop (bOff + 4 * idx)).take (Nat.min (tape.drop (bOff + 4 * idx)).length 4))) =
      ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * (idx + 1)) tape.length)) := by
    have h1 : (tape.take (Nat.min (bOff + 4 * idx) tape.length)).length =
        Nat.min (bOff + 4 * idx) tape.length := by
      rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
    have hsum : (tape.take (Nat.min (bOff + 4 * idx) tape.length)).length +
        ((tape.drop (bOff + 4 * idx)).take (Nat.min (tape.drop (bOff + 4 * idx)).length 4)).length ≤
        2 ^ 64 := by
      rw [h1, List.length_take]
      have ha : Nat.min (bOff + 4 * idx) tape.length ≤ bOff + 4 * idx := Nat.min_le_left _ _
      have hb : min (Nat.min (tape.drop (bOff + 4 * idx)).length 4) (tape.drop (bOff + 4 * idx)).length ≤ 4 := by
        exact le_trans (min_le_left _ _) (Nat.min_le_right _ _)
      omega
    have happ : tape.take (Nat.min (bOff + 4 * idx) tape.length) ++
        (tape.drop (bOff + 4 * idx)).take (Nat.min (tape.drop (bOff + 4 * idx)).length 4) =
        tape.take (Nat.min (bOff + 4 * (idx + 1)) tape.length) := by
      have h4 : bOff + 4 * idx + 4 = bOff + 4 * (idx + 1) := by omega
      rw [← h4]
      simpa [Nat.min_comm] using tape_take_min_append tape (bOff + 4 * idx) 4
    rw [← happ, ptsTo_append hsum, h1]
  have hoff_add :
      Nat.min (bOff + 4 * idx) tape.length + Nat.min (tape.drop (bOff + 4 * idx)).length 4 =
      Nat.min (bOff + 4 * (idx + 1)) tape.length := by
    rw [List.length_drop]; simp only [Nat.min_def]; split <;> split <;> split <;> omega
  have hdrop :
      (tape.drop (bOff + 4 * idx)).drop (Nat.min (tape.drop (bOff + 4 * idx)).length 4) =
      tape.drop (bOff + 4 * (idx + 1)) := by
    rw [List.drop_drop]; simp only [Nat.min_def]; split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
    · congr 1
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * idx) tape.length)) ∗
          ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length)) dqTape
            ((tape.drop (bOff + 4 * idx)).take (Nat.min (tape.drop (bOff + 4 * idx)).length 4))) ∗ _) ?_
  rw [hjoin, BitVec.add_assoc, ← BitVec.ofNat_add, hoff_add, hdrop]
  exact Entails.trans (by sep_perm) hCont

/-- Op sequence for drawing `offs.length` `u32` words from `Coins::next_u32` and storing them into
    `ab 0 + off` (`6` ops per draw, pushing `5` values onto `env` per draw). `fpIdx0` is the
    De Bruijn index of `fp` in `env` *before* pushing `17#64`. -/
@[expose] def drawU32Ops (fpIdx0 : Nat) : List Nat → List Op
  | [] => []
  | off :: rest =>
    [Op.pure (.const .w64 17#64) [],
     Op.pure (.bin .sub .w64) [fpIdx0 + 1, 0],
     Op.call 13 10 [],
     Op.pure (.allocaAddr 0 (Int.ofNat off)) [],
     Op.pure (.trunc .w64 .w32) [1],
     Op.store .w32 1 0] ++ drawU32Ops (fpIdx0 + 5) rest

@[expose] def u32SlotsUninit (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | off :: rest => ptsToUninit (base + BitVec.ofNat 64 off) 4 ∗ u32SlotsUninit base rest

@[expose] def u32SlotsVal (base : BitVec 64) (tape : List (BitVec 8)) (bOff idx : Nat) :
    List Nat → SepProp
  | [] => emp
  | off :: rest =>
    ptsToU32 (base + BitVec.ofNat 64 off) .full (coinsDw tape bOff idx) ∗
    u32SlotsVal base tape bOff (idx + 1) rest

theorem u32SlotsUninit_append (base : BitVec 64) (xs ys : List Nat) :
    u32SlotsUninit base (xs ++ ys) = (u32SlotsUninit base xs ∗ u32SlotsUninit base ys) := by
  induction xs with
  | nil => simp [u32SlotsUninit, AtomSep.emp_sepConj]
  | cons x xs ih => simp only [List.cons_append, u32SlotsUninit, ih, sepConj_assoc]

theorem u32SlotsVal_append (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (idx : Nat) (xs ys : List Nat),
      u32SlotsVal base tape bOff idx (xs ++ ys) =
        (u32SlotsVal base tape bOff idx xs ∗ u32SlotsVal base tape bOff (idx + xs.length) ys)
  | _, [], ys => by simp [u32SlotsVal, AtomSep.emp_sepConj]
  | idx, x :: xs, ys => by
    simp only [List.cons_append, u32SlotsVal, List.length_cons]
    rw [u32SlotsVal_append base tape bOff (idx + 1) xs ys,
      show idx + 1 + xs.length = idx + (xs.length + 1) by omega, sepConj_assoc]

theorem bupd_forget_u32SlotsVal (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (idx : Nat) (offs : List Nat),
      u32SlotsVal base tape bOff idx offs ⊢ |==> u32SlotsUninit base offs
  | _, [] => AtomSep.bupd_intro emp
  | idx, off :: rest => by
    dsimp only [u32SlotsVal, u32SlotsUninit]
    exact Entails.trans
      (sepConj_mono (bupd_forget_u32 (base + BitVec.ofNat 64 off) (coinsDw tape bOff idx))
        (bupd_forget_u32SlotsVal base tape bOff (idx + 1) rest))
      (bupd_merge _ _)

/-- Descending 4-byte offsets `[start + 4*(k-1), ..., start + 4, start]`. -/
@[expose] def descSlots4 (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (start + 4 * k) :: descSlots4 start k

theorem ptsToUninit_eq_u32SlotsUninit_desc (base : BitVec 64) (start : Nat) :
    ∀ (k : Nat), 4 * k ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 start) (4 * k) =
        u32SlotsUninit base (descSlots4 start k)
  | 0, _ => by rw [Nat.mul_zero, AtomSep.ptsToUninit_zero]; rfl
  | k + 1, hk => by
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4, ptsToUninit_add (addr := base + BitVec.ofNat 64 start) (m := 4 * k) (n := 4) (by omega),
      ptsToUninit_eq_u32SlotsUninit_desc base start k (by omega)]
    dsimp only [descSlots4, u32SlotsUninit]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, AtomSep.sepConj_comm]

theorem envGet_append_right (ext env : List Val) (i : Nat) :
    envGet (ext ++ env) (ext.length + i) = envGet env i := by
  induction ext with
  | nil => simp [envGet]
  | cons v vs ih =>
    simp only [List.cons_append, List.length_cons, Nat.add_right_comm, envGet, List.getD,
      List.getElem?_cons_succ]
    exact ih

private theorem envGet_cons_succ (v : Val) (env : List Val) (i : Nat) :
    envGet (v :: env) (i + 1) = envGet env i := rfl

private theorem run_wp_pure_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {pop : ProofLib.V4.CorePureOp} {args : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCont : P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest
      (ProofLib.V4.evalCorePureOp (runSymAddr pl) ab 0#64 pop (envGetList env args) :: env) k) :
    P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab (.pure pop args :: rest) env k := by
  unfold runWpOps at hCont ⊢
  exact ProofLib.V4.Tactics.wpOps_pure_erased_step
    (runArch (onExit := onExit) pl ctx maxCallee ab)
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab (fun o _ => onExit o) hCont

private theorem ofInt_ofNat64 (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl

private theorem trunc32_zext64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by bv_omega

private theorem trunc8_zext64_of_dw (tape : List (BitVec 8)) (bOff j : Nat) :
    ((coinsDw tape bOff j).zeroExtend 64).truncate 8 = coinsTb tape bOff j := by
  rw [show ((coinsDw tape bOff j).zeroExtend 64).truncate 8 = (coinsDw tape bOff j).truncate 8 by bv_omega]
  exact coinsDw_truncate8 tape bOff j

/-- Inductive V5 stepping lemma for `drawU32Ops`: executes `offs.length` `Coins::next_u32` +
    `str w0, [sp, #off]` sequences, pushing `5 * offs.length` values onto `env`. -/
theorem run_wp_drawU32Ops
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hStack : 112 ≤ maxCallee)
    (nextPtr fp : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (offs : List Nat) (fpIdx0 idx : Nat) (rest : List Op) (env : List Val)
      (k : List Val → SepProp) (F : SepProp),
      bOff + 4 * (idx + offs.length) ≤ 2 ^ 64 →
      envGet env fpIdx0 = Val.int .w64 fp →
      (∀ ext : List Val, ext.length = 5 * offs.length →
        (u32SlotsVal (ab 0) tape bOff idx offs ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * (idx + offs.length)) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * (idx + offs.length)) tape.length))
            (tape.drop (bOff + 4 * (idx + offs.length))) ∗ F) ⊢
          runWpOps (onExit := onExit) pl ctx maxCallee ab rest (ext ++ env) k) →
      (u32SlotsUninit (ab 0) offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * idx) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
          (tape.drop (bOff + 4 * idx)) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab (drawU32Ops fpIdx0 offs ++ rest) env k
  | [], _, idx, rest, env, k, F, _, _, hCont => by
    have h0 := hCont [] rfl
    dsimp only [drawU32Ops, List.nil_append, List.length_nil, Nat.add_zero, u32SlotsUninit,
      u32SlotsVal] at h0 ⊢
    exact h0
  | off :: offs, fpIdx0, idx, rest, env, k, F, hbOff, hFp, hCont => by
    dsimp only [drawU32Ops, List.cons_append, List.nil_append, u32SlotsUninit]
    refine run_wp_pure_step ?_
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
    rw [envGet_cons_succ, hFp]
    dsimp only [ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
    change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab
      (Op.call 13 10 [] :: _) (Val.int .w64 (fp - 17#64) :: Val.int .w64 17#64 :: env) k
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * idx) tape.length)) ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * idx) tape.length))
            (tape.drop (bOff + 4 * idx)) ∗
          (ptsToUninit (ab 0 + BitVec.ofNat 64 off) 4 ∗ u32SlotsUninit (ab 0) offs ∗ F)) ?_
    refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape bOff idx _ (by simp at hbOff; omega) ?_
    refine run_wp_pure_step ?_
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt,
      ProofLib.V4.W.bits, ProofLib.V4.Val.asInt]
    simp only [↓reduceDIte, trunc32_zext64, ofInt_ofNat64]
    dsimp only [runWpOps]; v5_ipm_do prog_store
    change (ptsToU32 (ab 0 + BitVec.ofNat 64 off) .full (coinsDw tape bOff idx) ∗ _) ⊢ _
    let step5 : List Val :=
      [Val.int .w32 (coinsDw tape bOff idx), Val.int .w64 (ab 0 + BitVec.ofNat 64 off),
       Val.int .w64 ((coinsDw tape bOff idx).zeroExtend 64),
       Val.int .w64 (fp - 17#64), Val.int .w64 17#64]
    have hFp' : envGet (step5 ++ env) (fpIdx0 + 5) = Val.int .w64 fp := by
      have h5 : (5 : Nat) = step5.length := rfl
      rw [Nat.add_comm, h5, envGet_append_right]; exact hFp
    change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab
      (drawU32Ops (fpIdx0 + 5) offs ++ rest) (step5 ++ env) k
    refine Entails.trans (by sep_perm :
      _ ⊢ u32SlotsUninit (ab 0) offs ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 4 * (idx + 1)) tape.length)) ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 4 * (idx + 1)) tape.length))
            (tape.drop (bOff + 4 * (idx + 1))) ∗
          (ptsToU32 (ab 0 + BitVec.ofNat 64 off) .full (coinsDw tape bOff idx) ∗ F)) ?_
    refine run_wp_drawU32Ops hpl hctx hStack nextPtr fp dqTape tape bOff offs (fpIdx0 + 5) (idx + 1)
      rest (step5 ++ env) k _ (by simp at hbOff ⊢; omega) hFp' fun ext hext => ?_
    have hidx : idx + 1 + offs.length = idx + (off :: offs).length := by simp; omega
    rw [hidx, ← List.append_assoc]
    refine Entails.trans (by dsimp only [u32SlotsVal]; sep_perm)
      (hCont (ext ++ step5) (by simp [hext, step5]; omega))

/-! ## 2. Reusable V5 Pack-Single & Pack-Pair Helpers -/

/-- Op sequence for single-slot byte scatter (`7` ops per item, pushing `6` values onto `env`).
    `baseIdx0` is the De Bruijn index of `dstBase` in `env` *before* the 4 preceding ops. -/
@[expose] def packSingleOps (baseIdx0 : Nat) : List (Nat × Nat) → List Op
  | [] => []
  | (off, dstOff) :: rest =>
    [Op.pure (.allocaAddr 0 (Int.ofNat off)) [],
     Op.load .w32 0,
     Op.pure (.zext .w32 .w64) [0],
     Op.pure (.const .w64 (BitVec.ofNat 64 dstOff)) [],
     Op.pure (.bin .add .w64) [baseIdx0 + 4, 0],
     Op.pure (.trunc .w64 .w8) [2],
     Op.store .w8 1 0] ++ packSingleOps (baseIdx0 + 6) rest

@[expose] def u8ScatterUninit (dstBase : BitVec 64) : List Nat → SepProp
  | [] => emp
  | d :: rest => ptsToUninit (dstBase + BitVec.ofNat 64 d) 1 ∗ u8ScatterUninit dstBase rest

@[expose] def u8ScatterVal (dstBase : BitVec 64) (tape : List (BitVec 8)) (bOff idx : Nat) :
    List Nat → SepProp
  | [] => emp
  | d :: rest =>
    ptsToU8 (dstBase + BitVec.ofNat 64 d) .full (coinsTb tape bOff idx) ∗
    u8ScatterVal dstBase tape bOff (idx + 1) rest

/-- Inductive V5 stepping lemma for `packSingleOps`: loads `u32` from each `ab 0 + off` and stores
    its low byte `coinsTb tape bOff idx` at `dstBase + dstOff`, pushing `6 * items.length` values. -/
theorem run_wp_packSingleOps
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (dstBase : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (items : List (Nat × Nat)) (baseIdx0 idx : Nat) (rest : List Op) (env : List Val)
      (k : List Val → SepProp) (F : SepProp),
      envGet env baseIdx0 = Val.int .w64 dstBase →
      (∀ ext : List Val, ext.length = 6 * items.length →
        (u32SlotsVal (ab 0) tape bOff idx (items.map Prod.fst) ∗
          u8ScatterVal dstBase tape bOff idx (items.map Prod.snd) ∗ F) ⊢
          runWpOps (onExit := onExit) pl ctx maxCallee ab rest (ext ++ env) k) →
      (u32SlotsVal (ab 0) tape bOff idx (items.map Prod.fst) ∗
        u8ScatterUninit dstBase (items.map Prod.snd) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab (packSingleOps baseIdx0 items ++ rest) env k
  | [], _, _, rest, env, k, F, _, hCont => by
    dsimp only [packSingleOps, List.nil_append, List.map_nil, u32SlotsVal, u8ScatterUninit, u8ScatterVal]
    exact hCont [] rfl
  | (off, dstOff) :: items, baseIdx0, idx, rest, env, k, F, hBase, hCont => by
    dsimp only [packSingleOps, List.cons_append, List.nil_append, List.map, u32SlotsVal, u8ScatterUninit]
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
    rw [ofInt_ofNat64]
    dsimp only [runWpOps]; v5_ipm_do (prog_load; prog_pure; prog_pure)
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map]
    rw [envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, hBase]
    dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
    dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_store)
    rw [trunc8_zext64_of_dw]
    change (ptsToU8 (dstBase + BitVec.ofNat 64 dstOff) .full (coinsTb tape bOff idx) ∗ _) ⊢ _
    let step6 : List Val :=
      [Val.int .w8 (coinsTb tape bOff idx),
       Val.int .w64 (dstBase + BitVec.ofNat 64 dstOff),
       Val.int .w64 (BitVec.ofNat 64 dstOff),
       Val.int .w64 ((coinsDw tape bOff idx).zeroExtend 64),
       Val.int .w32 (coinsDw tape bOff idx),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 off)]
    have hBase' : envGet (step6 ++ env) (baseIdx0 + 6) = Val.int .w64 dstBase := by
      have h6 : (6 : Nat) = step6.length := rfl
      rw [Nat.add_comm, h6, envGet_append_right]; exact hBase
    change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab
      (packSingleOps (baseIdx0 + 6) items ++ rest) (step6 ++ env) k
    refine Entails.trans (by sep_perm :
      _ ⊢ u32SlotsVal (ab 0) tape bOff (idx + 1) (items.map Prod.fst) ∗
          u8ScatterUninit dstBase (items.map Prod.snd) ∗
          (ptsToU32 (ab 0 + BitVec.ofNat 64 off) .full (coinsDw tape bOff idx) ∗
            ptsToU8 (dstBase + BitVec.ofNat 64 dstOff) .full (coinsTb tape bOff idx) ∗ F)) ?_
    refine run_wp_packSingleOps dstBase tape bOff items (baseIdx0 + 6) (idx + 1)
      rest (step6 ++ env) k _ hBase' fun ext hext => ?_
    rw [← List.append_assoc]
    refine Entails.trans (by dsimp only [List.map, u32SlotsVal, u8ScatterVal]; sep_perm)
      (hCont (ext ++ step6) (by simp [hext, step6]; omega))

/-- Op sequence for pair-slot byte scatter (`15` ops per pair `(off, d1, d2)`, pushing `13` values).
    Reads `ab 0 + off` (`idx + 1` → `d2`) and `ab 0 + off + 4` (`idx` → `d1`). -/
@[expose] def packPairOps (baseIdx0 : Nat) : List (Nat × Nat × Nat) → List Op
  | [] => []
  | (off, d1, d2) :: rest =>
    [Op.pure (.allocaAddr 0 (Int.ofNat off)) [],
     Op.load .w32 0,
     Op.pure (.const .w64 4#64) [],
     Op.pure (.bin .add .w64) [2, 0],
     Op.load .w32 0,
     Op.pure (.zext .w32 .w64) [3],
     Op.pure (.zext .w32 .w64) [1],
     Op.pure (.const .w64 (BitVec.ofNat 64 d1)) [],
     Op.pure (.bin .add .w64) [baseIdx0 + 8, 0],
     Op.pure (.trunc .w64 .w8) [2],
     Op.store .w8 1 0,
     Op.pure (.const .w64 (BitVec.ofNat 64 d2)) [],
     Op.pure (.bin .add .w64) [baseIdx0 + 11, 0],
     Op.pure (.trunc .w64 .w8) [6],
     Op.store .w8 1 0] ++ packPairOps (baseIdx0 + 13) rest

@[expose] def packPairSrcOffs : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (off, _, _) :: rest => (off + 4) :: off :: packPairSrcOffs rest

@[expose] def packPairDstOffs : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (_, d1, d2) :: rest => d1 :: d2 :: packPairDstOffs rest

/-- Inductive V5 stepping lemma for `packPairOps`: loads `u32` pairs `(off + 4, off)` and stores
    their low bytes `(coinsTb tape bOff idx, coinsTb tape bOff (idx + 1))` at `(d1, d2)`, pushing
    `13 * items.length` values onto `env`. -/
theorem run_wp_packPairOps
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (dstBase : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (items : List (Nat × Nat × Nat)) (baseIdx0 idx : Nat) (rest : List Op) (env : List Val)
      (k : List Val → SepProp) (F : SepProp),
      envGet env baseIdx0 = Val.int .w64 dstBase →
      (∀ ext : List Val, ext.length = 13 * items.length →
        (u32SlotsVal (ab 0) tape bOff idx (packPairSrcOffs items) ∗
          u8ScatterVal dstBase tape bOff idx (packPairDstOffs items) ∗ F) ⊢
          runWpOps (onExit := onExit) pl ctx maxCallee ab rest (ext ++ env) k) →
      (u32SlotsVal (ab 0) tape bOff idx (packPairSrcOffs items) ∗
        u8ScatterUninit dstBase (packPairDstOffs items) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab (packPairOps baseIdx0 items ++ rest) env k
  | [], _, _, rest, env, k, F, _, hCont => by
    dsimp only [packPairOps, List.nil_append, packPairSrcOffs, packPairDstOffs,
      u32SlotsVal, u8ScatterUninit, u8ScatterVal]
    exact hCont [] rfl
  | (off, d1, d2) :: items, baseIdx0, idx, rest, env, k, F, hBase, hCont => by
    dsimp only [packPairOps, List.cons_append, List.nil_append, packPairSrcOffs, packPairDstOffs]
    dsimp only [u32SlotsVal, u8ScatterUninit]
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
    rw [ofInt_ofNat64]
    dsimp only [runWpOps]; v5_ipm_do (prog_load; prog_pure; prog_pure)
    have hoff4 : ab 0 + BitVec.ofNat 64 off + 4#64 = ab 0 + BitVec.ofNat 64 (off + 4) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hoff4]
    v5_ipm_do (prog_load; prog_pure; prog_pure; prog_pure)
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map]
    rw [envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ,
      envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, hBase]
    dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
    dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_store; prog_pure)
    refine run_wp_pure_step ?_
    dsimp only [envGetList, List.map]
    rw [envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ,
      envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ,
      envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, hBase]
    dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt]
    dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_store)
    rw [trunc8_zext64_of_dw, trunc8_zext64_of_dw]
    let step13 : List Val :=
      [Val.int .w8 (coinsTb tape bOff (idx + 1)),
       Val.int .w64 (dstBase + BitVec.ofNat 64 d2),
       Val.int .w64 (BitVec.ofNat 64 d2),
       Val.int .w8 (coinsTb tape bOff idx),
       Val.int .w64 (dstBase + BitVec.ofNat 64 d1),
       Val.int .w64 (BitVec.ofNat 64 d1),
       Val.int .w64 ((coinsDw tape bOff idx).zeroExtend 64),
       Val.int .w64 ((coinsDw tape bOff (idx + 1)).zeroExtend 64),
       Val.int .w32 (coinsDw tape bOff idx),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (off + 4)),
       Val.int .w64 4#64,
       Val.int .w32 (coinsDw tape bOff (idx + 1)),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 off)]
    have hBase' : envGet (step13 ++ env) (baseIdx0 + 13) = Val.int .w64 dstBase := by
      have h13 : (13 : Nat) = step13.length := rfl
      rw [Nat.add_comm, h13, envGet_append_right]; exact hBase
    change _ ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab
      (packPairOps (baseIdx0 + 13) items ++ rest) (step13 ++ env) k
    refine Entails.trans (by sep_perm :
      _ ⊢ u32SlotsVal (ab 0) tape bOff (idx + 2) (packPairSrcOffs items) ∗
          u8ScatterUninit dstBase (packPairDstOffs items) ∗
          (ptsToU32 (ab 0 + BitVec.ofNat 64 (off + 4)) .full (coinsDw tape bOff idx) ∗
            ptsToU32 (ab 0 + BitVec.ofNat 64 off) .full (coinsDw tape bOff (idx + 1)) ∗
            ptsToU8 (dstBase + BitVec.ofNat 64 d1) .full (coinsTb tape bOff idx) ∗
            ptsToU8 (dstBase + BitVec.ofNat 64 d2) .full (coinsTb tape bOff (idx + 1)) ∗ F)) ?_
    refine run_wp_packPairOps dstBase tape bOff items (baseIdx0 + 13) (idx + 2)
      rest (step13 ++ env) k _ hBase' fun ext hext => ?_
    rw [← List.append_assoc]
    refine Entails.trans (by dsimp only [packPairSrcOffs, packPairDstOffs, u32SlotsVal, u8ScatterVal]; sep_perm)
      (hCont (ext ++ step13) (by simp [hext, step13]; omega))

/-- Contiguous byte scatter `[start, start + 1, ..., start + k - 1]` equals `uninitBytes` / `ptsToU8List`. -/
@[expose] def rangeNats (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => start :: rangeNats (start + 1) k

theorem u8ScatterUninit_rangeNats (dstBase : BitVec 64) :
    ∀ (start k : Nat), k ≤ 2 ^ 64 →
      u8ScatterUninit dstBase (rangeNats start k) =
        ptsToUninit (dstBase + BitVec.ofNat 64 start) k
  | start, 0, _ => by rw [AtomSep.ptsToUninit_zero]; rfl
  | start, k + 1, hk => by
    dsimp only [rangeNats, u8ScatterUninit]
    rw [u8ScatterUninit_rangeNats dstBase (start + 1) k (by omega),
      show k + 1 = 1 + k by omega,
      ptsToUninit_add (addr := dstBase + BitVec.ofNat 64 start) (m := 1) (n := k) (by omega),
      show dstBase + BitVec.ofNat 64 start + 1#64 = dstBase + BitVec.ofNat 64 (start + 1) by bv_omega]

theorem u8ScatterVal_rangeNats (dstBase : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (start k : Nat), k ≤ 2 ^ 64 →
      u8ScatterVal dstBase tape bOff start (rangeNats start k) =
        ptsTo (dstBase + BitVec.ofNat 64 start) .full
          ((List.range k).map fun j => coinsTb tape bOff (start + j))
  | start, 0, _ => by simp [rangeNats, u8ScatterVal, AtomSep.ptsTo_nil]
  | start, k + 1, hk => by
    dsimp only [rangeNats, u8ScatterVal]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : List.map ((fun j => coinsTb tape bOff (start + j)) ∘ Nat.succ) (List.range k) =
        (List.range k).map fun j => coinsTb tape bOff (start + 1 + j) := by
      apply List.map_congr_left; intro j _; dsimp only [Function.comp]; congr 1; omega
    rw [Nat.add_zero, hmap, u8ScatterVal_rangeNats dstBase tape bOff (start + 1) k (by omega),
      show dstBase + BitVec.ofNat 64 (start + 1) = dstBase + BitVec.ofNat 64 start + 1#64 by bv_omega]
    have hcons := ptsTo_append (addr := dstBase + BitVec.ofNat 64 start) (dq := .full)
      (bs1 := [coinsTb tape bOff start])
      (bs2 := (List.range k).map fun j => coinsTb tape bOff (start + 1 + j)) (by simp; omega)
    simpa only [Nat.add_zero, List.singleton_append, List.length_singleton, AtomSep.ptsToU8] using hcons.symm

theorem stride4Bytes64_toList_eq_range (tape : List (BitVec 8)) (bOff : Nat) :
    (stride4Bytes64 tape bOff).toList = (List.range 64).map (coinsTb tape bOff) := by
  apply List.ext_getElem
  · simp [stride4Bytes64]
  · intro i h1 h2
    simp only [stride4Bytes64, coinsTb, List.Vector.toList_ofFn, List.getElem_ofFn,
      List.getElem_map, List.getElem_range]

theorem u8ScatterUninit_append (dstBase : BitVec 64) (xs ys : List Nat) :
    u8ScatterUninit dstBase (xs ++ ys) = (u8ScatterUninit dstBase xs ∗ u8ScatterUninit dstBase ys) := by
  induction xs with
  | nil => simp [u8ScatterUninit, AtomSep.emp_sepConj]
  | cons x xs ih => simp only [List.cons_append, u8ScatterUninit, ih, sepConj_assoc]

theorem u8ScatterVal_append (dstBase : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    ∀ (idx : Nat) (xs ys : List Nat),
      u8ScatterVal dstBase tape bOff idx (xs ++ ys) =
        (u8ScatterVal dstBase tape bOff idx xs ∗
          u8ScatterVal dstBase tape bOff (idx + xs.length) ys)
  | _, [], ys => by simp [u8ScatterVal, AtomSep.emp_sepConj]
  | idx, x :: xs, ys => by
    simp only [List.cons_append, u8ScatterVal, List.length_cons]
    rw [u8ScatterVal_append dstBase tape bOff (idx + 1) xs ys,
      show idx + 1 + xs.length = idx + (xs.length + 1) by omega, sepConj_assoc]

/-! ## 3. Prelude Stage 5 (`B169` → `B170` → `B171` → `B172` → `B173[0..219]`) -/

private def b169Offs : List Nat :=
  [424, 408, 400, 392, 384, 376, 368, 360, 356, 344, 336, 328, 320, 312, 304, 296, 288, 284, 272, 264, 256]

private def b170Offs : List Nat :=
  [240, 232, 228, 224, 220, 216, 212, 208, 204, 200, 196, 192, 188, 184, 180, 176, 172, 168, 164, 160]

private def b171Offs : List Nat :=
  [152, 148, 144, 140, 136, 132, 128, 124, 120, 116, 112, 108, 104, 100, 96, 92]

private def b172Singles : List (Nat × Nat) :=
  [(368, 6), (360, 7), (356, 8), (344, 9), (336, 10), (328, 11), (320, 12), (312, 13),
   (304, 14), (296, 15), (288, 16), (284, 17), (272, 18), (264, 19), (256, 20), (248, 21), (240, 22)]

private def b172Pairs : List (Nat × Nat × Nat) :=
  [(228, 23, 24), (220, 25, 26), (212, 27, 28)]

private def b173Pairs : List (Nat × Nat × Nat) :=
  [(196, 31, 32), (188, 33, 34), (180, 35, 36), (172, 37, 38), (164, 39, 40),
   (156, 41, 42), (148, 43, 44), (140, 45, 46), (132, 47, 48), (124, 49, 50),
   (116, 51, 52), (108, 53, 54), (100, 55, 56), (92, 57, 58)]

/-- Remaining 25 ops of `B173` starting right at `Op.call 55` (`mlkem1024::kyber::generate_key_pair`). -/
@[expose] def b173TailOps : List Op :=
  [Op.call 55 9 [199, 0],
   Op.pure (.allocaAddr 0 (4096)) [],
   Op.pure (.allocaAddr 0 (1232)) [],
   Op.pure (.const .w32 (3168#32)) [],
   Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (1872#64)) [],
   Op.pure (.bin .add .w64) [4, 0],
   Op.call 43 8 [0, 4, 2],
   Op.pure (.allocaAddr 0 (8192)) [],
   Op.pure (.allocaAddr 0 (1232)) [],
   Op.pure (.const .w32 (1568#32)) [],
   Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (944#64)) [],
   Op.pure (.bin .add .w64) [4, 0],
   Op.pure (.const .w64 (3168#64)) [],
   Op.pure (.bin .add .w64) [5, 0],
   Op.call 43 8 [2, 0, 4],
   Op.call 3 3 [],
   Op.pure (.const .w32 (1568#32)) [],
   Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w32 (1#32)) [],
   Op.pure (.zext .w32 .w64) [0],
   Op.call 4 4 [2, 0],
   Op.pure (.const .w64 (0#64)) [],
   Op.pure (.cmp .eq .w64) [1, 0]]

private def b172HeadOps : List Op :=
  [Op.pure (.allocaAddr 0 (424)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (1872#64)) [], Op.pure (.bin .add .w64) [15, 0], Op.pure (.trunc .w64 .w8) [2],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (408)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (63#64)) [], Op.pure (.bin .add .w64) [5, 0], Op.pure (.trunc .w64 .w8) [23],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (4096)) [], Op.pure (.const .w64 (1#64)) [], Op.pure (.bin .add .w64) [9, 0],
   Op.pure (.trunc .w64 .w8) [6], Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (400)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (1872#64)) [], Op.pure (.bin .add .w64) [7, 0], Op.pure (.const .w64 (59#64)) [],
   Op.pure (.bin .add .w64) [17, 0], Op.pure (.trunc .w64 .w8) [29], Op.store .w8 1 0,
   Op.pure (.const .w64 (2#64)) [], Op.pure (.bin .add .w64) [20, 0], Op.pure (.trunc .w64 .w8) [7],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (392)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (60#64)) [], Op.pure (.bin .add .w64) [26, 0], Op.pure (.trunc .w64 .w8) [32],
   Op.store .w8 1 0,
   Op.pure (.const .w64 (3#64)) [], Op.pure (.bin .add .w64) [29, 0], Op.pure (.trunc .w64 .w8) [5],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (384)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (61#64)) [], Op.pure (.bin .add .w64) [35, 0], Op.pure (.trunc .w64 .w8) [48],
   Op.store .w8 1 0,
   Op.pure (.const .w64 (4#64)) [], Op.pure (.bin .add .w64) [38, 0], Op.pure (.trunc .w64 .w8) [5],
   Op.store .w8 1 0,
   Op.pure (.allocaAddr 0 (376)) [], Op.load .w32 0, Op.pure (.zext .w32 .w64) [0],
   Op.pure (.const .w64 (62#64)) [], Op.pure (.bin .add .w64) [44, 0], Op.pure (.trunc .w64 .w8) [55],
   Op.store .w8 1 0,
   Op.pure (.const .w64 (5#64)) [], Op.pure (.bin .add .w64) [47, 0], Op.pure (.trunc .w64 .w8) [5],
   Op.store .w8 1 0]

private def b172TailOps : List Op :=
  [Op.pure (.allocaAddr 0 (204)) [], Op.load .w32 0, Op.pure (.const .w64 (4#64)) [],
   Op.pure (.bin .add .w64) [2, 0], Op.load .w32 0, Op.pure (.zext .w32 .w64) [3],
   Op.pure (.zext .w32 .w64) [1]]

private def b173HeadOps : List Op :=
  [Op.pure (.const .w64 (29#64)) [], Op.pure (.bin .add .w64) [10, 0], Op.pure (.trunc .w64 .w8) [3],
   Op.store .w8 1 0,
   Op.pure (.const .w64 (30#64)) [], Op.pure (.bin .add .w64) [13, 0], Op.pure (.trunc .w64 .w8) [7],
   Op.store .w8 1 0]

private theorem b169_blk :
    cliRunFnSplit.blocks[169]? = some
      { params := List.replicate 7 (.int .w64)
        ops := drawU32Ops 1 b169Offs ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [107, 0]]
        term := Term.br 170 [113, 112, 111, 110, 109, 108, 107] } := by
  decide +kernel

private theorem b170_blk :
    cliRunFnSplit.blocks[170]? = some
      { params := List.replicate 7 (.int .w64)
        ops := [Op.call 13 10 [], Op.pure (.allocaAddr 0 (248)) [], Op.pure (.trunc .w64 .w32) [1],
                Op.store .w32 1 0] ++
          drawU32Ops 4 b170Offs ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [105, 0], Op.call 13 10 []]
        term := Term.br 171 [0, 112, 111, 110, 109, 108, 107, 106] } := by
  decide +kernel

private theorem b171_blk :
    cliRunFnSplit.blocks[171]? = some
      { params := List.replicate 8 (.int .w64)
        ops := [Op.pure (.allocaAddr 0 (156)) [], Op.pure (.trunc .w64 .w32) [8], Op.store .w32 1 0] ++
          drawU32Ops 3 b171Offs ++
          [Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [84, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [91, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [98, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [105, 0], Op.call 13 10 [],
           Op.pure (.const .w32 0#32) [], Op.pure (.trunc .w64 .w32) [1], Op.pure (.bin .or .w32) [1, 0],
           Op.pure (.zext .w32 .w64) [0],
           Op.pure (.const .w64 17#64) [], Op.pure (.bin .sub .w64) [112, 0], Op.call 13 10 [],
           Op.pure (.allocaAddr 0 (4096)) []]
        term := Term.br 172 [1, 0, 120, 119, 118, 11, 25, 4, 117, 116, 115, 114, 18] } := by
  decide +kernel

private theorem b172_blk :
    cliRunFnSplit.blocks[172]? = some
      { params := List.replicate 13 (.int .w64)
        ops := b172HeadOps ++ packSingleOps 49 b172Singles ++ packPairOps 151 b172Pairs ++ b172TailOps
        term := Term.br 173 [181, 197, 212, 211, 210, 206, 205, 204, 1, 0, 203] } := by
  decide +kernel

private theorem b173_blk :
    cliRunFnSplit.blocks[173]? = some
      { params := List.replicate 11 (.int .w64)
        ops := b173HeadOps ++ packPairOps 15 b173Pairs ++ [Op.pure (.allocaAddr 0 (1232)) []] ++ b173TailOps
        term := Term.condBr 0 325 [] 174 [2, 220, 219, 218, 217, 216, 215, 212] } := by
  decide +kernel

private def b169_236_gaps (base : BitVec 64) : SepProp :=
  ptsToUninit (base + 236#64) 4 ∗ ptsToUninit (base + 244#64) 4 ∗ ptsToUninit (base + 252#64) 4 ∗
  ptsToUninit (base + 260#64) 4 ∗ ptsToUninit (base + 268#64) 4 ∗ ptsToUninit (base + 276#64) 8 ∗
  ptsToUninit (base + 292#64) 4 ∗ ptsToUninit (base + 300#64) 4 ∗ ptsToUninit (base + 308#64) 4 ∗
  ptsToUninit (base + 316#64) 4 ∗ ptsToUninit (base + 324#64) 4 ∗ ptsToUninit (base + 332#64) 4 ∗
  ptsToUninit (base + 340#64) 4 ∗ ptsToUninit (base + 348#64) 8 ∗ ptsToUninit (base + 364#64) 4 ∗
  ptsToUninit (base + 372#64) 4 ∗ ptsToUninit (base + 380#64) 4 ∗ ptsToUninit (base + 388#64) 4 ∗
  ptsToUninit (base + 396#64) 4 ∗ ptsToUninit (base + 404#64) 4

private def preludeSeedOffs : List Nat :=
  b169Offs ++ (248 :: b170Offs) ++ (156 :: b171Offs)

private theorem preludeSeed_uninit_eq (base : BitVec 64) :
    (ptsToUninit (base + 0x5c#64) 0x134 ∗ ptsToUninit (base + 0x190#64) 0xc ∗
      ptsToUninit (base + 0x1a8#64) 4) =
    (u32SlotsUninit base preludeSeedOffs ∗ b169_236_gaps base) := by
  have hlo : ptsToUninit (base + 0x5c#64) 0x134 =
      ptsToUninit (base + 92#64) (4 * 36) ∗ ptsToUninit (base + 236#64) 164 := by
    rw [show (0x134 : Nat) = 4 * 36 + 164 by decide,
      ptsToUninit_add (addr := base + 0x5c#64) (m := 4 * 36) (n := 164) (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hhi : ptsToUninit (base + 236#64) 164 =
      UninitSegments (base + 236#64)
        [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8,
         4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] :=
    ptsToUninit_eq_segments
      [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8,
       4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] (base + 236#64) (by decide)
  have h190 : ptsToUninit (base + 0x190#64) 0xc = UninitSegments (base + 0x190#64) [4, 4, 4] :=
    ptsToUninit_eq_segments [4, 4, 4] (base + 0x190#64) (by decide)
  have h36 := ptsToUninit_eq_u32SlotsUninit_desc base 92 36 (by decide)
  have hlist : preludeSeedOffs =
      [424, 408, 400, 392, 384, 376, 368, 360, 356, 344, 336, 328, 320, 312, 304, 296, 288,
       284, 272, 264, 256, 248, 240] ++ descSlots4 92 36 := by decide
  rw [hlo, h36, hhi, h190, hlist, u32SlotsUninit_append]
  dsimp only [UninitSegments, u32SlotsUninit, b169_236_gaps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

/-- Helper: executes the 65 head ops of `B172` (`b172HeadOps`) and abstracts the resulting
    65-element `envHead` so `run_b172_ok` stays O(1) to kernel-check. -/
private theorem run_b172_head_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x23 x24 x29 x28 : BitVec 64)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ envHead : List Val,
      envGet envHead 49 = Val.int .w64 (ab 0 + 5968#64) →
      envGet envHead 33 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList envHead [64, 63, 62, 58, 57, 56, 55] =
        [x19, x20, x21, x23, x24, x29, x28].map (Val.int .w64) →
      (u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 0 [0, 1, 2, 3, 4, 5] ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 59 [59, 60, 61, 62, 63] ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest envHead k) :
    (u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
      u8ScatterUninit (ab 0 + 5968#64) [0, 1, 2, 3, 4, 5] ∗
      u8ScatterUninit (ab 0 + 5968#64) [59, 60, 61, 62, 63] ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (b172HeadOps ++ rest)
        ([(coinsDw tape bOff 63).zeroExtend 64, ab 0 + 4096#64, x19, x20, x21,
          (coinsDw tape bOff 61).zeroExtend 64, (coinsDw tape bOff 59).zeroExtend 64,
          (coinsDw tape bOff 62).zeroExtend 64, x23, x24, x29, x28,
          (coinsDw tape bOff 60).zeroExtend 64].map (Val.int .w64)).reverse k := by
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    u32SlotsVal, u8ScatterUninit, b172HeadOps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  dsimp only [runWpOps]
  v5_ipm_do (prog_steps 32; prog_steps 33)
  simp only [trunc8_zext64_of_dw]
  have hEnc8 : ∀ (p : BitVec 64) (b : BitVec 8),
      ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 b)) = ptsToU8 p .full b := fun _ _ => rfl
  refine Entails.trans ?_ (hCont _ rfl rfl rfl)
  dsimp only [u32SlotsVal, u8ScatterVal]
  simp only [hEnc8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
  sep_perm

/-- Helper: executes `B172` (`0x17c8`, 236 ops) from `b172HeadOps` through `b172TailOps`,
    transitioning directly to `B173`. -/
private theorem run_b172_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x23 x24 x29 x28 : BitVec 64) (F : SepProp)
    (hCont :
      (u32SlotsVal (ab 0) tape bOff 0 preludeSeedOffs ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 29) ∗
        u8ScatterUninit (ab 0 + 5968#64) (rangeNats 29 30) ∗
        u8ScatterVal (ab 0 + 5968#64) tape bOff 59 (rangeNats 59 5) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 173
          ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x23, x24, x29,
            (coinsDw tape bOff 30).zeroExtend 64, (coinsDw tape bOff 29).zeroExtend 64, x28].map
            (Val.int .w64))) :
    (u32SlotsVal (ab 0) tape bOff 0 preludeSeedOffs ∗
      u8ScatterUninit (ab 0 + 5968#64) (rangeNats 0 64) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 172
        ([(coinsDw tape bOff 63).zeroExtend 64, ab 0 + 4096#64, x19, x20, x21,
          (coinsDw tape bOff 61).zeroExtend 64, (coinsDw tape bOff 59).zeroExtend 64,
          (coinsDw tape bOff 62).zeroExtend 64, x23, x24, x29, x28,
          (coinsDw tape bOff 60).zeroExtend 64].map (Val.int .w64)) := by
  -- Split `preludeSeedOffs` into head(6) ++ singles(17) ++ pairs(6) ++ tail(2) ++ b173(28)
  have hoff_split : preludeSeedOffs =
      [424, 408, 400, 392, 384, 376] ++ b172Singles.map Prod.fst ++
      packPairSrcOffs b172Pairs ++ [208, 204] ++ packPairSrcOffs b173Pairs := by decide
  have hdst_split : rangeNats 0 64 =
      [0, 1, 2, 3, 4, 5] ++ b172Singles.map Prod.snd ++ packPairDstOffs b172Pairs ++
      rangeNats 29 30 ++ [59, 60, 61, 62, 63] := by decide
  rw [hoff_split, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append]
  rw [hdst_split, u8ScatterUninit_append, u8ScatterUninit_append, u8ScatterUninit_append, u8ScatterUninit_append]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_append,
    b172Singles, b172Pairs, packPairSrcOffs, packPairDstOffs, Nat.reduceAdd]
  -- Bundle untouched slots for head(65 ops)
  set Frest : SepProp :=
    u32SlotsVal (ab 0) tape bOff 6 (b172Singles.map Prod.fst) ∗
    u32SlotsVal (ab 0) tape bOff 23 (packPairSrcOffs b172Pairs) ∗
    u32SlotsVal (ab 0) tape bOff 29 [208, 204] ∗
    u32SlotsVal (ab 0) tape bOff 31 (packPairSrcOffs b173Pairs) ∗
    u8ScatterUninit (ab 0 + 5968#64) (b172Singles.map Prod.snd) ∗
    u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b172Pairs) ∗
    u8ScatterUninit (ab 0 + 5968#64) (rangeNats 29 30) ∗ F
  refine Entails.trans (by dsimp only [Frest]; sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
        u8ScatterUninit (ab 0 + 5968#64) [0, 1, 2, 3, 4, 5] ∗
        u8ScatterUninit (ab 0 + 5968#64) [59, 60, 61, 62, 63] ∗ Frest) ?_
  rw [MainRun1a.runWpBlock_step b172_blk]
  rw [List.append_assoc, List.append_assoc]
  -- Execute 65 head ops (`b172HeadOps`) into abstract `envHead`
  refine run_b172_head_ok tape bOff x19 x20 x21 x23 x24 x29 x28
    (packSingleOps 49 b172Singles ++ (packPairOps 151 b172Pairs ++ b172TailOps)) _ Frest
    fun envHead hH49 hH33 hHregs => ?_
  -- Execute 17 single-slot scatters (`packSingleOps 49 b172Singles`)
  refine Entails.trans (by dsimp only [Frest]; sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 6 (b172Singles.map Prod.fst) ∗
        u8ScatterUninit (ab 0 + 5968#64) (b172Singles.map Prod.snd) ∗
        (u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
         u8ScatterVal (ab 0 + 5968#64) tape bOff 0 [0, 1, 2, 3, 4, 5] ∗
         u8ScatterVal (ab 0 + 5968#64) tape bOff 59 [59, 60, 61, 62, 63] ∗
         u32SlotsVal (ab 0) tape bOff 23 (packPairSrcOffs b172Pairs) ∗
         u32SlotsVal (ab 0) tape bOff 29 [208, 204] ∗
         u32SlotsVal (ab 0) tape bOff 31 (packPairSrcOffs b173Pairs) ∗
         u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b172Pairs) ∗
         u8ScatterUninit (ab 0 + 5968#64) (rangeNats 29 30) ∗ F)) ?_
  refine run_wp_packSingleOps (ab 0 + 5968#64) tape bOff b172Singles 49 6
    (packPairOps 151 b172Pairs ++ b172TailOps) envHead _ _ hH49 fun ext1 hext1 => ?_
  have hBase151 : envGet (ext1 ++ envHead) 151 = Val.int .w64 (ab 0 + 5968#64) := by
    have h102 : (151 : Nat) = ext1.length + 49 := by simp [hext1, b172Singles]
    rw [h102, envGet_append_right]; exact hH49
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 23 (packPairSrcOffs b172Pairs) ∗
        u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b172Pairs) ∗ _) ?_
  refine run_wp_packPairOps (ab 0 + 5968#64) tape bOff b172Pairs 151 23
    b172TailOps (ext1 ++ envHead) _ _ hBase151 fun ext2 hext2 => ?_
  -- Execute 7 tail ops (`b172TailOps`) + `Term.br 173`
  dsimp only [b172TailOps, u32SlotsVal]
  dsimp only [runWpOps]
  v5_ipm_do (prog_pure; prog_load; prog_pure; prog_pure; prog_load; prog_pure; prog_pure)
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
  -- Simplify the branch arguments to `B173`
  have hE12 : (ext2 ++ ext1).length = 141 := by simp [hext1, hext2, b172Singles, b172Pairs]
  rw [← List.append_assoc]
  dsimp only [envGetList, List.map]
  simp only [envGet_cons_succ]
  have hget : ∀ (n : Nat), envGet ((ext2 ++ ext1) ++ envHead) (141 + n) = envGet envHead n :=
    fun n => by rw [← hE12, envGet_append_right]
  dsimp only [envGetList, List.map] at hHregs
  have hH64 : envGet envHead 64 = Val.int .w64 x19 := by injection hHregs
  have hH63 : envGet envHead 63 = Val.int .w64 x20 := by injection hHregs with _ h; injection h
  have hH62 : envGet envHead 62 = Val.int .w64 x21 := by injection hHregs with _ h; injection h with _ h; injection h
  have hH58 : envGet envHead 58 = Val.int .w64 x23 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h
  have hH57 : envGet envHead 57 = Val.int .w64 x24 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have hH56 : envGet envHead 56 = Val.int .w64 x29 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have hH55 : envGet envHead 55 = Val.int .w64 x28 := by injection hHregs with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
  have h174 : envGet ((ext2 ++ ext1) ++ envHead) 174 = Val.int .w64 (ab 0 + 5968#64) := by rw [hget 33, hH33]
  have h190 : envGet ((ext2 ++ ext1) ++ envHead) 190 = Val.int .w64 (ab 0 + 5968#64) := by rw [hget 49, hH49]
  have h205 : envGet ((ext2 ++ ext1) ++ envHead) 205 = Val.int .w64 x19 := by rw [hget 64, hH64]
  have h204 : envGet ((ext2 ++ ext1) ++ envHead) 204 = Val.int .w64 x20 := by rw [hget 63, hH63]
  have h203 : envGet ((ext2 ++ ext1) ++ envHead) 203 = Val.int .w64 x21 := by rw [hget 62, hH62]
  have h199 : envGet ((ext2 ++ ext1) ++ envHead) 199 = Val.int .w64 x23 := by rw [hget 58, hH58]
  have h198 : envGet ((ext2 ++ ext1) ++ envHead) 198 = Val.int .w64 x24 := by rw [hget 57, hH57]
  have h197 : envGet ((ext2 ++ ext1) ++ envHead) 197 = Val.int .w64 x29 := by rw [hget 56, hH56]
  have h196 : envGet ((ext2 ++ ext1) ++ envHead) 196 = Val.int .w64 x28 := by rw [hget 55, hH55]
  rw [h174, h190, h205, h204, h203, h199, h198, h197, h196]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  dsimp only [List.map] at hCont
  rw [show (29 + 1 : Nat) = 30 from rfl]
  refine Entails.trans ?_ hCont
  have h29 : rangeNats 0 29 = [0, 1, 2, 3, 4, 5] ++ b172Singles.map Prod.snd ++ packPairDstOffs b172Pairs := by
    decide
  have h59 : rangeNats 59 5 = [59, 60, 61, 62, 63] := by decide
  have hLs1 : (b172Singles.map Prod.fst).length = 17 := rfl
  have hLs2 : (b172Singles.map Prod.snd).length = 17 := rfl
  have hLp1 : (packPairSrcOffs b172Pairs).length = 6 := rfl
  rw [hoff_split, h29, h59,
    u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append,
    u8ScatterVal_append, u8ScatterVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLs2, hLp1, Nat.reduceAdd]
  have h6eq : u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] =
      (ptsToU32 (ab 0 + 424#64) .full (coinsDw tape bOff 0) ∗
       ptsToU32 (ab 0 + 408#64) .full (coinsDw tape bOff 1) ∗
       ptsToU32 (ab 0 + 400#64) .full (coinsDw tape bOff 2) ∗
       ptsToU32 (ab 0 + 392#64) .full (coinsDw tape bOff 3) ∗
       ptsToU32 (ab 0 + 384#64) .full (coinsDw tape bOff 4) ∗
       ptsToU32 (ab 0 + 376#64) .full (coinsDw tape bOff 5) ∗ emp) := rfl
  have h2eq : u32SlotsVal (ab 0) tape bOff 29 [208, 204] =
      (ptsToU32 (ab 0 + 208#64) .full (coinsDw tape bOff 29) ∗
       ptsToU32 (ab 0 + 204#64) .full (coinsDw tape bOff 30) ∗ emp) := rfl
  rw [h6eq, h2eq]
  sep_perm

private theorem b173_rejoin_spills (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    (u32SlotsVal base tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
      u32SlotsVal base tape bOff 6 (b172Singles.map Prod.fst) ∗
      u32SlotsVal base tape bOff 23 (packPairSrcOffs b172Pairs) ∗
      u32SlotsVal base tape bOff 29 [208, 204] ∗
      u32SlotsVal base tape bOff 31 (packPairSrcOffs b173Pairs)) =
    u32SlotsVal base tape bOff 0 preludeSeedOffs := by
  have hoff_split173 : preludeSeedOffs =
      [424, 408, 400, 392, 384, 376] ++ b172Singles.map Prod.fst ++
      packPairSrcOffs b172Pairs ++ [208, 204] ++ packPairSrcOffs b173Pairs := rfl
  have hLs1 : (b172Singles.map Prod.fst).length = 17 := rfl
  have hLp1 : (packPairSrcOffs b172Pairs).length = 6 := rfl
  rw [hoff_split173, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLp1, Nat.reduceAdd,
    sepConj_assoc]

private theorem b173_rejoin_seed (base : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) :
    (u8ScatterVal (base + 5968#64) tape bOff 0 (rangeNats 0 29) ∗
      ptsToU8 (base + 5997#64) .full (coinsTb tape bOff 29) ∗
      ptsToU8 (base + 5998#64) .full (coinsTb tape bOff 30) ∗
      u8ScatterVal (base + 5968#64) tape bOff 31 (packPairDstOffs b173Pairs) ∗
      u8ScatterVal (base + 5968#64) tape bOff 59 (rangeNats 59 5)) =
    ptsTo (base + 5968#64) .full (stride4Bytes64 tape bOff).toList := by
  have h64 : rangeNats 0 64 =
      rangeNats 0 29 ++ [29, 30] ++ packPairDstOffs b173Pairs ++ rangeNats 59 5 := rfl
  have hLr29 : (rangeNats 0 29).length = 29 := rfl
  have hLp3 : (packPairDstOffs b173Pairs).length = 28 := rfl
  have hval := u8ScatterVal_rangeNats (base + 5968#64) tape bOff 0 64 (by decide)
  rw [BitVec.add_zero] at hval
  have hpts : ptsTo (base + 5968#64) .full (stride4Bytes64 tape bOff).toList =
      u8ScatterVal (base + 5968#64) tape bOff 0 (rangeNats 0 64) := by
    rw [stride4Bytes64_toList_eq_range, hval]
    simp only [Nat.zero_add]
  rw [hpts, h64, u8ScatterVal_append, u8ScatterVal_append, u8ScatterVal_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLr29, hLp3, Nat.reduceAdd]
  have h2930 : u8ScatterVal (base + 5968#64) tape bOff 29 [29, 30] =
      (ptsToU8 (base + 5997#64) .full (coinsTb tape bOff 29) ∗
       ptsToU8 (base + 5998#64) .full (coinsTb tape bOff 30) ∗ emp) := by
    dsimp only [u8ScatterVal]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  rw [h2930]
  simp only [sepConj_assoc, AtomSep.sepConj_emp]

/-- Helper: executes the 8 head ops of `B173` (`b173HeadOps`) over opaque `rest`/`k`. -/
private theorem run_b173_head8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x23 x24 x29 x28 : BitVec 64)
    (rest : List Op) (k : List Val → SepProp) (F : SepProp)
    (hCont : ∀ env8 : List Val,
      envGet env8 15 = Val.int .w64 (ab 0 + 5968#64) →
      envGet env8 16 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env8 [14, 13, 12, 11, 10, 9, 6] =
        [x19, x20, x21, x23, x24, x29, x28].map (Val.int .w64) →
      (ptsToU8 (ab 0 + 5997#64) .full (coinsTb tape bOff 29) ∗
        ptsToU8 (ab 0 + 5998#64) .full (coinsTb tape bOff 30) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env8 k) :
    (u8ScatterUninit (ab 0 + 5968#64) [29, 30] ∗ F) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (b173HeadOps ++ rest)
        ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x23, x24, x29,
          (coinsDw tape bOff 30).zeroExtend 64, (coinsDw tape bOff 29).zeroExtend 64, x28].map
          (Val.int .w64)).reverse k := by
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append,
    b173HeadOps, u8ScatterUninit, runWpOps]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (prog_steps 8)
  simp only [trunc8_zext64_of_dw]
  have hEnc8 : ∀ (p : BitVec 64) (b : BitVec 8),
      ptsTo p .full (Val.encodeLE .w8 (Val.int .w8 b)) = ptsToU8 p .full b := fun _ _ => rfl
  simp only [hEnc8]
  refine Entails.trans (by sep_perm) (hCont _ rfl rfl rfl)

/-- Helper: executes `B173[0..219]` (storing bytes 29..58, stepping `alloca 1232`, reclaiming all
    59 spill slots, and handing `env173` to `b173TailOps`). -/
private theorem run_b173_head_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (tape : List (BitVec 8)) (bOff : Nat)
    (x19 x20 x21 x23 x24 x29 x28 : BitVec 64) (F : SepProp)
    (hCont : ∀ env173 : List Val,
      envGet env173 0 = Val.int .w64 (ab 0 + 1232#64) →
      envGet env173 199 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env173 [197, 196, 195, 194, 193, 192, 189] =
        [x19, x20, x21, x23, x24, x29, x28].map (Val.int .w64) →
      (ptsToUninit (ab 0 + 0x5c#64) 0x134 ∗
        ptsToUninit (ab 0 + 0x190#64) 0xc ∗
        ptsToUninit (ab 0 + 0x1a8#64) 4 ∗
        ptsTo (ab 0 + 5968#64) .full (stride4Bytes64 tape bOff).toList ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab b173TailOps env173
          (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
            (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 173
            (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
            retPost tailPost
            (Term.condBr 0 325 [] 174 [2, 220, 219, 218, 217, 216, 215, 212]) env')) :
    (u32SlotsVal (ab 0) tape bOff 0 preludeSeedOffs ∗
      u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 29) ∗
      u8ScatterUninit (ab 0 + 5968#64) (rangeNats 29 30) ∗
      u8ScatterVal (ab 0 + 5968#64) tape bOff 59 (rangeNats 59 5) ∗
      b169_236_gaps (ab 0) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 173
        ([ab 0 + 5968#64, ab 0 + 5968#64, x19, x20, x21, x23, x24, x29,
          (coinsDw tape bOff 30).zeroExtend 64, (coinsDw tape bOff 29).zeroExtend 64, x28].map
          (Val.int .w64)) := by
  have hoff_split173 : preludeSeedOffs =
      [424, 408, 400, 392, 384, 376] ++ b172Singles.map Prod.fst ++
      packPairSrcOffs b172Pairs ++ [208, 204] ++ packPairSrcOffs b173Pairs := by decide
  have hdst_split173 : rangeNats 29 30 = [29, 30] ++ packPairDstOffs b173Pairs := by decide
  have hLs1 : (b172Singles.map Prod.fst).length = 17 := rfl
  have hLp1 : (packPairSrcOffs b172Pairs).length = 6 := rfl
  rw [hoff_split173, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append, u32SlotsVal_append]
  rw [hdst_split173, u8ScatterUninit_append]
  simp only [List.length_cons, List.length_nil, List.length_append, hLs1, hLp1, Nat.reduceAdd]
  rw [MainRun1a.runWpBlock_step b173_blk]
  rw [List.append_assoc, List.append_assoc]
  refine Entails.trans (by sep_perm :
    _ ⊢ u8ScatterUninit (ab 0 + 5968#64) [29, 30] ∗ _) ?_
  refine run_b173_head8_ok tape bOff x19 x20 x21 x23 x24 x29 x28
    (packPairOps 15 b173Pairs ++ ([Op.pure (.allocaAddr 0 (1232)) []] ++ b173TailOps)) _ _
    fun env8 h8_15 h8_16 h8_regs => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsVal (ab 0) tape bOff 31 (packPairSrcOffs b173Pairs) ∗
        u8ScatterUninit (ab 0 + 5968#64) (packPairDstOffs b173Pairs) ∗ _) ?_
  refine run_wp_packPairOps (ab 0 + 5968#64) tape bOff b173Pairs 15 31
    ([Op.pure (.allocaAddr 0 (1232)) []] ++ b173TailOps) env8 _ _ h8_15 fun ext173 hext173 => ?_
  dsimp only [List.cons_append, List.nil_append]
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [show BitVec.ofInt 64 1232 = 1232#64 from rfl]
  refine Entails.trans (by sep_perm :
    _ ⊢ (u32SlotsVal (ab 0) tape bOff 0 [424, 408, 400, 392, 384, 376] ∗
          u32SlotsVal (ab 0) tape bOff 6 (b172Singles.map Prod.fst) ∗
          u32SlotsVal (ab 0) tape bOff 23 (packPairSrcOffs b172Pairs) ∗
          u32SlotsVal (ab 0) tape bOff 29 [208, 204] ∗
          u32SlotsVal (ab 0) tape bOff 31 (packPairSrcOffs b173Pairs)) ∗
        (u8ScatterVal (ab 0 + 5968#64) tape bOff 0 (rangeNats 0 29) ∗
          ptsToU8 (ab 0 + 5997#64) .full (coinsTb tape bOff 29) ∗
          ptsToU8 (ab 0 + 5998#64) .full (coinsTb tape bOff 30) ∗
          u8ScatterVal (ab 0 + 5968#64) tape bOff 31 (packPairDstOffs b173Pairs) ∗
          u8ScatterVal (ab 0 + 5968#64) tape bOff 59 (rangeNats 59 5)) ∗ _) ?_
  rw [b173_rejoin_spills (ab 0) tape bOff, b173_rejoin_seed (ab 0) tape bOff]
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32SlotsVal (ab 0) tape bOff 0 preludeSeedOffs)) ?_
  refine @bupd_elim_l _ _ _ (run_wpOps_elimBupd_call (sym := 55) (by decide)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (u32SlotsUninit (ab 0) preludeSeedOffs ∗ b169_236_gaps (ab 0)) ∗ _) ?_
  rw [← preludeSeed_uninit_eq (ab 0)]
  have hLen173 : ext173.length = 182 := by simp [hext173, b173Pairs]
  have h173_get : ∀ n : Nat, envGet (ext173 ++ env8) (182 + n) = envGet env8 n :=
    fun n => by rw [← hLen173, envGet_append_right]
  refine Entails.trans (by sep_perm)
    (hCont _ rfl
      (by rw [envGet_cons_succ, h173_get 16]; exact h8_16)
      (by dsimp only [envGetList, List.map]; simp only [envGet_cons_succ]
          rw [h173_get 14, h173_get 13, h173_get 12, h173_get 11, h173_get 10, h173_get 9, h173_get 6]
          exact h8_regs))

/-- Stage 5 of the `Call::Keygen` prelude (`B169` → `B170` → `B171` → `B172` → `B173[0..219]`,
    `cliRunAtom + 0x14c8..+0x197c`): draws `64 × Coins::next_u32` (byte offset `132 → 388`),
    scatters `(stride4Bytes64 tape 132).toList` into `[ab 0 + 5968 .. ab 0 + 6032)`, reclaims all
    59 spill slots back to uninit, and passes `env173` directly to `b173TailOps` (`Op.call 55`). -/
theorem run_keygen_prelude_seed_b169_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hStack : 112 ≤ maxCallee)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (x19 x20 x21 x23 x24 x29 x28 : BitVec 64) (F : SepProp)
    (hCont : ∀ env173 : List Val,
      envGet env173 0 = Val.int .w64 (ab 0 + 1232#64) →
      envGet env173 199 = Val.int .w64 (ab 0 + 5968#64) →
      envGetList env173 [197, 196, 195, 194, 193, 192, 189] =
        [x19, x20, x21, x23, x24, x29, x28].map (Val.int .w64) →
      (ptsToUninit (ab 0 + 0x5c#64) 0x134 ∗
        ptsToUninit (ab 0 + 0x190#64) 0xc ∗
        ptsToUninit (ab 0 + 0x1a8#64) 4 ∗
        ptsTo (ab 0 + 5968#64) .full (stride4Bytes64 tape 132).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab b173TailOps env173
          (fun env' => wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
            (runExtEnv (onExit := onExit) pl ctx maxCallee ab) 173
            (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
            retPost tailPost
            (Term.condBr 0 325 [] 174 [2, 220, 219, 218, 217, 216, 215, 212]) env')) :
    (ptsToUninit (ab 0 + 0x5c#64) 0x134 ∗
      ptsToUninit (ab 0 + 0x190#64) 0xc ∗
      ptsToUninit (ab 0 + 0x1a8#64) 4 ∗
      ptsToUninit (ab 0 + 5968#64) 64 ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 169
        ([x19, x20, x21, x23, x24, x29, x28].map (Val.int .w64)) := by
  -- Split spill uninit slots into `b169Offs ++ (248 :: b170Offs) ++ (156 :: b171Offs)` + gaps
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 0x5c#64) 0x134 ∗ ptsToUninit (ab 0 + 0x190#64) 0xc ∗
          ptsToUninit (ab 0 + 0x1a8#64) 4) ∗ _) ?_
  rw [preludeSeed_uninit_eq (ab 0)]
  dsimp only [preludeSeedOffs]
  rw [u32SlotsUninit_append, u32SlotsUninit_append]
  -- Enter `B169` (21 draws via `run_wp_drawU32Ops`)
  rw [MainRun1a.runWpBlock_step b169_blk]
  dsimp only [List.map, List.reverse, List.reverseAux, List.nil_append, List.cons_append]
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b169Offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 0) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 0) tape.length)) (tape.drop (132 + 4 * 0)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr x29 dqTape tape 132 b169Offs 1 0 _ _ _ _
    (by decide) rfl fun ext169 hext169 => ?_
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, show (106 : Nat) = ext169.length + 1 by simp [hext169, b169Offs],
    envGet_append_right]
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  have h169_get : ∀ (e : List Val) (n : Nat), envGet (ext169 ++ e) (105 + n) = envGet e n :=
    fun e n => by rw [show (105 : Nat) = ext169.length by simp [hext169, b169Offs], envGet_append_right]
  simp only [envGet_cons_succ]
  rw [h169_get _ 6, h169_get _ 5, h169_get _ 4, h169_get _ 3, h169_get _ 2, h169_get _ 1, h169_get _ 0]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Enter `B170` (1 head draw + 20 draws via `run_wp_drawU32Ops` + 1 tail draw)
  rw [MainRun1a.runWpBlock_step b170_blk]
  rw [List.append_assoc]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, u32SlotsUninit]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 21) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 21) tape.length)) (tape.drop (132 + 4 * 21)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 21 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_pure; prog_store)
  change (ptsToU32 (ab 0 + 248#64) .full (coinsDw tape 132 21) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b170Offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 22) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 22) tape.length)) (tape.drop (132 + 4 * 22)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr x29 dqTape tape 132 b170Offs 4 22 _ _ _ _
    (by decide) rfl fun ext170 hext170 => ?_
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, show (104 : Nat) = ext170.length + 4 by simp [hext170, b170Offs],
    envGet_append_right]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 42) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 42) tape.length)) (tape.drop (132 + 4 * 42)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 42 _ (by decide) ?_
  dsimp only [runWpOps, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  simp only [envGet_cons_succ]
  have h170_get : ∀ (e : List Val) (n : Nat), envGet (ext170 ++ e) (100 + n) = envGet e n :=
    fun e n => by rw [show (100 : Nat) = ext170.length by simp [hext170, b170Offs], envGet_append_right]
  rw [h170_get _ 9, h170_get _ 8, h170_get _ 7, h170_get _ 6, h170_get _ 5, h170_get _ 4, h170_get _ 3]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Enter `B171` (store draw 42 at 156 + 16 draws via `run_wp_drawU32Ops` + 5 register draws)
  rw [MainRun1a.runWpBlock_step b171_blk]
  rw [List.append_assoc]
  dsimp only [List.reverse, List.reverseAux, List.nil_append, List.cons_append, u32SlotsUninit]
  dsimp only [runWpOps]; v5_ipm_do (prog_pure; prog_pure; prog_store)
  change (ptsToU32 (ab 0 + 156#64) .full (coinsDw tape 132 42) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ u32SlotsUninit (ab 0) b171Offs ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 43) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 43) tape.length)) (tape.drop (132 + 4 * 43)) ∗ _) ?_
  refine run_wp_drawU32Ops hpl hctx hStack nextPtr x29 dqTape tape 132 b171Offs 3 43 _ _ _ _
    (by decide) rfl fun ext171 hext171 => ?_
  have h171_get : ∀ (e : List Val) (n : Nat), envGet (ext171 ++ e) (80 + n) = envGet e n :=
    fun e n => by rw [show (80 : Nat) = ext171.length by simp [hext171, b171Offs], envGet_append_right]
  -- 5 register draws (`59, 60, 61, 62, 63`)
  refine run_wp_pure_step ?_
  refine run_wp_pure_step ?_
  dsimp only [envGetList, List.map, ProofLib.V4.evalCorePureOp]
  rw [envGet_cons_succ, show (83 : Nat) = 80 + 3 by decide, h171_get]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 59) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 59) tape.length)) (tape.drop (132 + 4 * 59)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 59 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 60) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 60) tape.length)) (tape.drop (132 + 4 * 60)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 60 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 61) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 61) tape.length)) (tape.drop (132 + 4 * 61)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 61 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 62) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 62) tape.length)) (tape.drop (132 + 4 * 62)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 62 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo nextPtr dqTape (tape.take (Nat.min (132 + 4 * 63) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (132 + 4 * 63) tape.length)) (tape.drop (132 + 4 * 63)) ∗ _) ?_
  refine run_wp_next_u32 hpl hctx hStack nextPtr dqTape tape 132 63 _ (by decide) ?_
  dsimp only [runWpOps]; v5_ipm_do prog_pure
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, envGetList, List.map]
  simp only [envGet_cons_succ]
  rw [h171_get _ 8, h171_get _ 7, h171_get _ 6, h171_get _ 5, h171_get _ 4, h171_get _ 3, h171_get _ 2]
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- Prepare `u32SlotsVal` + `u8ScatterUninit` and run `B172` → `B173[0..219]`
  have hu8_64 : ptsToUninit (ab 0 + 5968#64) 64 = u8ScatterUninit (ab 0 + 5968#64) (rangeNats 0 64) := by
    rw [u8ScatterUninit_rangeNats (ab 0 + 5968#64) 0 64 (by decide), BitVec.add_zero]
  have hL169 : b169Offs.length = 21 := rfl
  have hL170 : b170Offs.length = 20 := rfl
  refine Entails.trans ?_
    (run_b172_ok tape 132 x19 x20 x21 x23 x24 x29 x28
      (b169_236_gaps (ab 0) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗ F)
      (Entails.trans (by sep_perm)
        (run_b173_head_ok tape 132 x19 x20 x21 x23 x24 x29 x28
          (ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
            CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗ F)
          fun env173 h0 h199 hRegs =>
            Entails.trans (by sep_perm) (hCont env173 h0 h199 hRegs))))
  rw [hu8_64]
  dsimp only [preludeSeedOffs]
  rw [u32SlotsVal_append, u32SlotsVal_append]
  simp only [List.length_cons, List.length_append, hL169, hL170, Nat.reduceAdd]
  have h248 : u32SlotsVal (ab 0) tape 132 21 (248 :: b170Offs) =
      (ptsToU32 (ab 0 + 248#64) .full (coinsDw tape 132 21) ∗ u32SlotsVal (ab 0) tape 132 22 b170Offs) := rfl
  have h156 : u32SlotsVal (ab 0) tape 132 42 (156 :: b171Offs) =
      (ptsToU32 (ab 0 + 156#64) .full (coinsDw tape 132 42) ∗ u32SlotsVal (ab 0) tape 132 43 b171Offs) := rfl
  rw [h248, h156]
  sep_perm

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
