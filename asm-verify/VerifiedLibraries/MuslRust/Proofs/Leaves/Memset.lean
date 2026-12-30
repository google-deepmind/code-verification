/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.MemsetV4

/-!
# `memset` (`MuslRust` AArch64 `src/string/aarch64/memset.S` Proof — ProofLib V5)

Verifies `memsetAtom` (`260` B, `stackNeed := 0`) across all size paths (`n = 0`, `1 ≤ n ≤ 3`,
`4 ≤ n ≤ 7`, `8 ≤ n ≤ 15`, `16 ≤ n ≤ 31`, `32 ≤ n ≤ 63`, `64 ≤ n ≤ 96`, and `n ≥ 97` including
both the `val == 0 ∧ n ≥ 160` `DCZID_EL0` guard + `64`-byte `dc zva` loop (on `.b64`) and the
16-byte-aligned `stp q0, q0` fallback loop (on `.b128` or non-zero fill)) against `memsetUninitSpec`
and `memsetSpec` over the kernel-verified ProofLib V5 Tier 0 (`MidProg` / `memset_l2_zva` /
`memset_lower_l2`), and registers `@[fn_spec "memset"]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace VerifiedLibraries.MuslRust.MemsetTac

open Arm64
open AtomSep
open VerifiedLibraries.MuslRust

public section

/-- Destination sub-buffer `[dst, dst + m)` whose first `k` bytes (`k ≤ m`) hold
    `List.replicate k b` and whose remaining `m - k` bytes are `ptsToUninit`. -/
@[expose] def FillPrefix (dst : BitVec 64) (b : BitVec 8) (m k : Nat) : SepProp :=
  ptsTo dst .full (List.replicate k b) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)

theorem fillPrefix_zero (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    ptsToUninit dst m = FillPrefix dst b m 0 := by
  unfold FillPrefix
  simp only [List.replicate_zero, ptsTo_nil, BitVec.add_zero, Nat.sub_zero, emp_sepConj]

theorem fillPrefix_full (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    FillPrefix dst b m m = ptsTo dst .full (List.replicate m b) := by
  unfold FillPrefix
  simp only [Nat.sub_self, ptsToUninit_zero, sepConj_emp]

end -- public section

end VerifiedLibraries.MuslRust.MemsetTac

namespace VerifiedLibraries.MuslRust

open _root_.Arm64
open _root_.Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.MemsetTac
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.V4

/-! ## 1. Pure BitVec & SIMD Bridge Helpers -/

private theorem bv64_add_off (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) :=
  ProofLib.Core.V5.bv64_add_ofNat x a b

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem mapSimdLanes_dup_eq (b : BitVec 8) :
    (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) = dupByte128 b := by
  have h16 : (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) =
      Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
        let outLane := b.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold mapSimdLanes
    simp only [↓reduceIte, Nat.reduceDiv, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]; rfl
  rw [h16]
  exact forall_bv8 (fun x =>
    Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
      let outLane := x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
      Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) = dupByte128 x) (by decide) b

private theorem dupV0_eq (w : BitVec 64) :
    (mapSimdLanes true 8 0#128 fun _ => BitVec.zeroExtend 128 w &&& ((1#128 <<< 8) - 1#128)) =
      dupByte128 (w.truncate 8) := by
  have hmask : ((1#128 <<< 8) - 1#128 : BitVec 128) = 255#128 := by decide
  rw [hmask, zeroExtend128_and_255_eq]
  exact mapSimdLanes_dup_eq (w.truncate 8)

private theorem getSimdLane_dupByte128_0 (b : BitVec 8) :
    (getSimdLane (dupByte128 b) 64 0).truncate 64 = dupByte64 b :=
  forall_bv8 (fun x => (getSimdLane (dupByte128 x) 64 0).truncate 64 = dupByte64 x) (by decide) b

private theorem trunc32_and_ff_eq_zero_iff (c : BitVec 64) :
    ((c.truncate 32 &&& 0xff#32) == 0#32) = true ↔ c.truncate 8 = 0#8 := by
  have h : (c.truncate 32 &&& 0xff#32) = (c.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hff : (0xff#32 : BitVec 32).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hi]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [h8, hff]
    · have hff : (0xff#32 : BitVec 32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp [hi]
        have hpow : 256 ≤ 2 ^ i := by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 255 < 2 ^ i)]
      simp [h8, hff]
  rw [h]
  constructor
  · intro heq
    have h0 : (c.truncate 8).zeroExtend 32 = 0#32 := eq_of_beq heq
    have h1 := congrArg (BitVec.truncate 8) h0
    simpa using h1
  · intro hb
    rw [hb]; decide

private theorem ult_ofNat_iff {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = decide (c < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

private theorem ule_ofNat_iff {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ule (BitVec.ofNat 64 n) = decide (c ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

private theorem bit_and_eq_zero_iff {n k : Nat} (hk : k < 64) :
    ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) == 0#64) = !(BitVec.ofNat 64 n).getLsbD k := by
  have hpow_bit : ∀ i, (BitVec.ofNat 64 (2 ^ k)).getLsbD i = (decide (i < 64) && decide (i = k)) := by
    intro i
    rw [BitVec.getLsbD_ofNat]
    by_cases hi : i < 64
    · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      by_cases hik : k = i <;> simp [hik, eq_comm]
    · simp [hi]
  by_cases hb : (BitVec.ofNat 64 n).getLsbD k = true
  · rw [hb, Bool.not_true]
    cases h0 : ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) == 0#64)
    · rfl
    · have heq := congrArg (fun x : BitVec 64 => x.getLsbD k) (eq_of_beq h0)
      simp only [BitVec.getLsbD_and, hb, hpow_bit, hk, decide_true, Bool.true_and,
        BitVec.getLsbD_zero] at heq
      cases heq
  · have hbf : (BitVec.ofNat 64 n).getLsbD k = false := by
      cases h : (BitVec.ofNat 64 n).getLsbD k <;> simp_all
    rw [hbf, Bool.not_false]
    have h0 : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, hpow_bit, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hbf]
      · simp [hik]
    rw [h0]; rfl

private theorem encodeLE_fill_b8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 ((dupByte64 b).truncate 8)) = List.replicate 1 b :=
  encode_fill_b8 b

private theorem encodeLE_fill_h16 (b : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 ((dupByte64 b).truncate 16)) = List.replicate 2 b :=
  encode_fill_h16 b

private theorem encodeLE_fill_w32 (b : BitVec 8) :
    Val.encodeLE .w32 (.int .w32 ((dupByte64 b).truncate 32)) = List.replicate 4 b :=
  encode_fill_w32 b

private theorem encodeLE_fill_x64 (b : BitVec 8) :
    Val.encodeLE .w64 (.int .w64 (dupByte64 b)) = List.replicate 8 b :=
  encode_fill_x64 b

private theorem encodeLE_fill_q128 (b : BitVec 8) :
    Val.encodeLE .w128 (.v128 (dupByte128 b)) = List.replicate 16 b :=
  encode_fill_q128 b

private theorem encodeLE_fill_zero128 {b : BitVec 8} (hb : b = 0#8) :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 b := by
  subst hb; decide

/-! ## 2. ProofLib V5 `FillPrefix` Store Steppers -/

private theorem splice_replicate {k off len : Nat} {b : BitVec 8} (h : off + len ≤ k) :
    (List.replicate k b).take off ++ List.replicate len b ++ (List.replicate k b).drop (off + len) =
      List.replicate k b := by
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega),
      List.replicate_append_replicate, List.replicate_append_replicate,
      show off + len + (k - (off + len)) = k by omega]

private theorem fillPrefix_shrink_bupd {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat}
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64) (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) :
    FillPrefix dst b m kIdx ⊢ |==> FillPrefix dst b m offSlice := by
  unfold FillPrefix
  have hrep : List.replicate kIdx b =
      List.replicate offSlice b ++ List.replicate (kIdx - offSlice) b := by
    rw [List.replicate_append_replicate, show offSlice + (kIdx - offSlice) = kIdx by omega]
  have hsplit : ptsTo dst .full (List.replicate kIdx b) =
      (ptsTo dst .full (List.replicate offSlice b) ∗
       ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate (kIdx - offSlice) b)) := by
    conv => lhs; rw [hrep]
    rw [ptsTo_append (by simp only [List.length_replicate]; omega), List.length_replicate]
  have hmerge :
      (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
       ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx)) =
      ptsToUninit (dst + BitVec.ofNat 64 offSlice) (m - offSlice) := by
    symm
    conv => lhs; rw [show m - offSlice = (kIdx - offSlice) + (m - kIdx) by omega]
    rw [ptsToUninit_add (by omega), bv64_add_off, show offSlice + (kIdx - offSlice) = kIdx by omega]
  rw [hsplit]
  have hlen : (List.replicate (kIdx - offSlice) b).length = kIdx - offSlice := List.length_replicate
  have hstep :
      (ptsTo dst .full (List.replicate offSlice b) ∗
       ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate (kIdx - offSlice) b) ∗
       ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx)) ⊢
      |==> (ptsTo dst .full (List.replicate offSlice b) ∗
        (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
         ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx))) := by
    conv => rhs; arg 1; arg 2; arg 1; arg 2; rw [← hlen]
    sep_frame
  exact Entails.trans (by sep_perm) (Entails.trans hstep (bupd_mono (by rw [hmerge]; sep_perm)))

section V5FillHelpers

variable {P : MidProg} {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

private theorem wpOps_bupd_store_v5 {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre Q : SepProp}
    (hUpd : Pre ⊢ |==> Q)
    (hCont : Q ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit (.store w addrVar valVar :: rest) env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (@instElimBupdArm64WpOpsStore P envCtx cfg ab onExit w addrVar valVar rest env k).elim_bupd)

/-- Unified ProofLib V5 store step over `FillPrefix dst b m kIdx`:
    uses `wpOps_store_slice_erased` for in-prefix overwrites and
    `wpOps_bupd_store_v5` + `wpOps_store_uninit_exact_pulled_erased` for extensions. -/
private theorem wpOps_store_fillPrefix {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 offSlice)
    (hEnc : Val.encodeLE w (envGet env valVar) = List.replicate w.bytes b)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + w.bytes ≤ m)
    (hCont : (FillPrefix dst b m (max kIdx (offSlice + w.bytes)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit rest env k) :
    (FillPrefix dst b m kIdx ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit (.store w addrVar valVar :: rest) env k := by
  by_cases hinside : offSlice + w.bytes ≤ kIdx
  · have hmax : max kIdx (offSlice + w.bytes) = kIdx := by omega
    refine Entails.trans (Q := ptsTo dst .full (List.replicate kIdx b) ∗
        (ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx) ∗ F))
      (by unfold FillPrefix; sep_perm) ?_
    refine wpOps_store_slice_erased (A := progArch arm64V4Arch .erased P envCtx cfg onExit)
      (newBs := List.replicate w.bytes b) (off := offSlice) (endOff := offSlice + w.bytes)
      hAddr hEnc List.length_replicate (by simp only [List.length_replicate]; omega) rfl ?_
    change (ptsTo dst .full ((List.replicate kIdx b).take offSlice ++
        List.replicate w.bytes b ++ (List.replicate kIdx b).drop (offSlice + w.bytes)) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx) ∗ F)) ⊢ _
    rw [splice_replicate hinside]
    refine Entails.trans ?_ hCont
    rw [hmax]; unfold FillPrefix; sep_perm
  · have hmax : max kIdx (offSlice + w.bytes) = offSlice + w.bytes := by omega
    have hUpd : (FillPrefix dst b m kIdx ∗ F) ⊢
        |==> (ptsToUninit (dst + BitVec.ofNat 64 offSlice) w.bytes ∗
          (ptsTo dst .full (List.replicate offSlice b) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (offSlice + w.bytes)) (m - (offSlice + w.bytes)) ∗ F)) := by
      have hSh := fillPrefix_shrink_bupd (b := b) hdst_bound hk_le hoff_le_k
      refine Entails.trans (sepConj_mono_left F hSh) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      unfold FillPrefix
      have hu : ptsToUninit (dst + BitVec.ofNat 64 offSlice) (m - offSlice) =
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) w.bytes ∗
            ptsToUninit (dst + BitVec.ofNat 64 (offSlice + w.bytes)) (m - (offSlice + w.bytes))) := by
        conv => lhs; rw [show m - offSlice = w.bytes + (m - (offSlice + w.bytes)) by omega]
        rw [ptsToUninit_add (by omega), bv64_add_off]
      rw [hu]
      sep_perm
    refine wpOps_bupd_store_v5 hUpd ?_
    refine wpOps_store_uninit_exact_pulled_erased
      (A := progArch arm64V4Arch .erased P envCtx cfg onExit) rfl hAddr rfl ?_
    change (ptsTo (dst + BitVec.ofNat 64 offSlice) .full (Val.encodeLE w (envGet env valVar)) ∗
      (ptsTo dst .full (List.replicate offSlice b) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (offSlice + w.bytes)) (m - (offSlice + w.bytes)) ∗ F)) ⊢ _
    rw [hEnc]
    have hmerge :
        (ptsTo dst .full (List.replicate offSlice b) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate w.bytes b)) =
        ptsTo dst .full (List.replicate (offSlice + w.bytes) b) := by
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate offSlice b) (bs2 := List.replicate w.bytes b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate] at happ
      exact happ.symm
    refine Entails.trans ?_ hCont
    rw [hmax]; unfold FillPrefix; rw [← hmerge]; sep_perm

private theorem envGet_cons_succ (x : Val) (env : List Val) (i : VarId) :
    envGet (x :: env) (i + 1) = envGet env i := rfl

private theorem wpOps_pure_step {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {v : Val} {k : List Val → SepProp} {Pre : SepProp}
    (hVal : evalCorePureOp
      ((progArch arm64V4Arch .erased P envCtx cfg onExit).symAddr envCtx) ab
      ((progArch arm64V4Arch .erased P envCtx cfg onExit).tlsBase cfg)
      pop (envGetList env argVars) = v)
    (hCont : Pre ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit rest (v :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit (.pure pop argVars :: rest) env k := by
  have heq := wpOp_pure_erased_eq (progArch arm64V4Arch .erased P envCtx cfg onExit)
    envCtx cfg ab onExit pop argVars env
    (fun env' => wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit rest env' k)
  rw [hVal] at heq
  dsimp only [wpOps]
  exact heq.symm ▸ hCont

/-- Compound stepper for `str q0, [base, #offC]` (`3` ops) over `FillPrefix`. -/
private theorem wpOps_str_q0_off_fillPrefix {baseVar v0Var : VarId} {offC : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst base : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hBase : envGet env baseVar = .int .w64 base)
    (hV0 : envGet env v0Var = .v128 (dupByte128 b))
    (hAddr : base + offC = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 16 ≤ m)
    (hCont : (FillPrefix dst b m (max kIdx (offSlice + 16)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (FillPrefix dst b m kIdx ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] ::
         .pure (.bin .add .w64) [baseVar + 1, 0] ::
         .store .w128 0 (v0Var + 2) :: rest) env k := by
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (base + offC))
    (by simp only [evalCorePureOp, envGetList, List.map, envGet_cons_succ, hBase]; rfl) ?_
  exact wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice)
    (by simp [envGet, Val.as64, hAddr])
    (by rw [show v0Var + 2 = (v0Var + 1) + 1 from rfl, envGet_cons_succ, envGet_cons_succ,
            hV0, encodeLE_fill_q128])
    hdst_bound hk_le hoff_le_k hbnd hCont

/-- Compound stepper for `stp q0, q0, [base, #offC]` (`6` ops) over `FillPrefix`. -/
private theorem wpOps_stp_q0_off_fillPrefix {baseVar v0Var : VarId} {offC : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst base : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hBase : envGet env baseVar = .int .w64 base)
    (hV0 : envGet env v0Var = .v128 (dupByte128 b))
    (hAddr : base + offC = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 32 ≤ m)
    (hCont : (FillPrefix dst b m (max kIdx (offSlice + 32)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w64 (base + offC + 16#64) :: .int .w64 16#64 ::
         .int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (FillPrefix dst b m kIdx ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] ::
         .pure (.bin .add .w64) [baseVar + 1, 0] ::
         .store .w128 0 (v0Var + 2) ::
         .pure (.const .w64 16#64) [] ::
         .pure (.bin .add .w64) [1, 0] ::
         .store .w128 0 (v0Var + 4) :: rest) env k := by
  refine wpOps_str_q0_off_fillPrefix hBase hV0 hAddr hdst_bound hk_le hoff_le_k (by omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (base + offC + 16#64)) rfl ?_
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice + 16)
    (by simp [envGet, Val.as64, hAddr, add_off_add_lit (a := offSlice) (b := 16) rfl])
    (by rw [show v0Var + 4 = (((v0Var + 1) + 1) + 1) + 1 from rfl,
            envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, envGet_cons_succ, hV0,
            encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max kIdx (offSlice + 16)) (offSlice + 16 + 16) = max kIdx (offSlice + 32) by omega]
  exact hCont

/-- Compound stepper for `dc zva, x3` (`13` ops, 4 × 16B zero stores) over `FillPrefix`. -/
private theorem wpOps_dczva_fillPrefix {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst : BitVec 64} {b : BitVec 8} {m kIdx offSlice : Nat} {F : SepProp}
    (hb0 : b = 0#8)
    (hAddr : envGet env addrVar = .int .w64 (dst + BitVec.ofNat 64 offSlice))
    (hmod64 : (dst + BitVec.ofNat 64 offSlice).toNat % 64 = 0)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : kIdx ≤ m) (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 64 ≤ m)
    (hCont : (FillPrefix dst b m (max kIdx (offSlice + 64)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w64 (dst + BitVec.ofNat 64 offSlice + 48#64) :: .int .w64 48#64 ::
         .int .w64 (dst + BitVec.ofNat 64 offSlice + 32#64) :: .int .w64 32#64 ::
         .int .w64 (dst + BitVec.ofNat 64 offSlice + 16#64) :: .int .w64 16#64 ::
         .v128 0#128 ::
         .int .w64 (dst + BitVec.ofNat 64 offSlice) ::
         .int .w64 0xffffffffffffffc0#64 :: env) k) :
    (FillPrefix dst b m kIdx ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.pure (.const .w64 0xffffffffffffffc0#64) [] ::
         .pure (.bin .and .w64) [addrVar + 1, 0] ::
         .pure (.const128 0#128) [] ::
         .store .w128 1 0 ::
         .pure (.const .w64 16#64) [] ::
         .pure (.bin .add .w64) [2, 0] ::
         .store .w128 0 2 ::
         .pure (.const .w64 32#64) [] ::
         .pure (.bin .add .w64) [4, 0] ::
         .store .w128 0 4 ::
         .pure (.const .w64 48#64) [] ::
         .pure (.bin .add .w64) [6, 0] ::
         .store .w128 0 6 :: rest) env k := by
  have hal : (dst + BitVec.ofNat 64 offSlice) &&& 0xffffffffffffffc0#64 =
      dst + BitVec.ofNat 64 offSlice := and_not63_eq_self hmod64
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice))
    (by simp only [evalCorePureOp, envGetList, List.map, envGet_cons_succ, hAddr]; dsimp [envGet, evalBinOp, Val.asInt]; rw [hal]) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice)
    (by rfl) (by exact encodeLE_fill_zero128 hb0)
    hdst_bound hk_le hoff_le_k (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 16#64)) rfl ?_
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice + 16)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 16) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 32#64)) rfl ?_
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice + 32)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 32) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_step rfl ?_
  refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 offSlice + 48#64)) rfl ?_
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := offSlice + 48)
    (by simp [envGet, Val.as64, add_off_add_lit (a := offSlice) (b := 48) rfl])
    (by exact encodeLE_fill_zero128 hb0)
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max (max (max kIdx (offSlice + MemW.w128.bytes)) (offSlice + 16 + MemW.w128.bytes))
        (offSlice + 32 + MemW.w128.bytes)) (offSlice + 48 + MemW.w128.bytes) =
        max kIdx (offSlice + 64) by dsimp [MemW.bytes]; omega]
  exact hCont

/-- V5 `memset` return postcondition. -/
private def memsetV5Post (dst : BitVec 64) (b : BitVec 8) (n : Nat) : List Val → SepProp
  | [.int .w64 rv] => ptsTo dst .full (List.replicate n b) ∗ ⌜rv = dst⌝
  | _ => ⌜False⌝

private theorem wpOps_ret_memset {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {tailPost : List Val → SepProp}
    {v : VarId} {env : List Val}
    (hv : envGet env v = .int .w64 dst) :
    (FillPrefix dst b n n ∗ emp) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit [] env
        (fun env' => wpTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx blkId
          jump (memsetV5Post dst b n) tailPost (.ret [v]) env') := by
  prog_term
  change (FillPrefix dst b n n ∗ emp) ⊢ memsetV5Post dst b n [envGet env v]
  simp only [hv, memsetV5Post, fillPrefix_full]
  sep_cancel

private theorem wpOps_isaRaw_det1 {r : RawId} {argVar : VarId} {inVal outVal : Val}
    {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (hTab : arm64RawTable r = some (eff, timing, [retTy]))
    (hArg : envGet env argVar = inVal)
    (hRel : ∀ outs, arm64RawRel cfg r [inVal] outs → outs = [outVal])
    (hCont : Pre ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit rest (outVal :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      ab onExit (.isaRaw r [argVar] :: rest) env k :=
  wpOps_isaRaw_det1_erased (A := progArch arm64V4Arch .erased P envCtx cfg onExit)
    (ins := [inVal]) (out := outVal)
    (by change arm64V4Arch.rawTable r = _; rw [arm64V4Arch_rawTable]; exact hTab)
    (by simp only [envGetList, List.map, hArg])
    (fun outs h => hRel outs (by simpa only [progArch, midArch, arm64V4Arch_rawRel] using h))
    hCont

end V5FillHelpers

/-! ## 3. ProofLib V5 Block & Loop Proofs (`memset_l2_zva`, Blocks `0..22`) -/

section V5Blocks

variable {P : MidProg} {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

/-! ### 3a. Small Sizes (`0..15`, Blocks `9, 8, 7, 6, 5, 4, 3, 2`) -/

private theorem memset_v5_blk9 {dst : BitVec 64} {b : BitVec 8} {n : Nat} :
    (FillPrefix dst b n n ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 9 [.int .w64 dst] := by
  prog_enter
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk8 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 2 ≤ n) (hn_hi : n ≤ 3) :
    (FillPrefix dst b n 1 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 8
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter
  prog_pure; prog_pure; prog_pure
  refine wpOps_store_fillPrefix (w := .w16) (b := b) (offSlice := n - 2)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 2) (negLit := 0xfffffffffffffffe#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_h16])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 1 (n - 2 + MemW.w16.bytes) = n by dsimp [MemW.bytes]; omega]
  prog_term
  exact memset_v5_blk9

private theorem memset_v5_blk7 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 3) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 7
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter
  prog_pure
  refine wpOps_store_fillPrefix (w := .w8) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_b8])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w8.bytes) = 1 from rfl]
  (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [bit_and_eq_zero_iff (k := 1) (by omega)] at hBr
    have hn1 := tbz1_true_eq1 hn_lo hn_hi hBr
    subst hn1
    exact memset_v5_blk9
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    rw [bit_and_eq_zero_iff (k := 1) (by omega)] at hBrF
    have hn2 := tbz1_false_ge2 hn_lo hn_hi hBrF
    exact memset_v5_blk8 hdst_bound hn2 hn_hi

private theorem memset_v5_blk6 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 3) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 6
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter; (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    have hn0 := cbz_true_eq0 hn_hi hBr
    subst hn0
    exact memset_v5_blk9
  · rename_i hBr
    have hn1 := cbz_false_ge1 hn_hi (Bool.eq_false_iff.mpr hBr)
    exact memset_v5_blk7 hdst_bound hn1 hn_hi

private theorem memset_v5_blk5 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 4 ≤ n) (hn_hi : n ≤ 7) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 5
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter
  prog_pure
  refine wpOps_store_fillPrefix (w := .w32) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_w32])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  prog_pure; prog_pure; prog_pure
  refine wpOps_store_fillPrefix (w := .w32) (b := b) (offSlice := n - 4)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 4) (negLit := 0xfffffffffffffffc#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_w32])
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max 0 (0 + MemW.w32.bytes)) (n - 4 + MemW.w32.bytes) = n by dsimp [MemW.bytes]; omega]
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk4 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 7) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 4
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter; (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [bit_and_eq_zero_iff (k := 2) (by omega)] at hBr
    exact memset_v5_blk6 hdst_bound (tbz2_true_le3 hn_hi hBr)
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    rw [bit_and_eq_zero_iff (k := 2) (by omega)] at hBrF
    exact memset_v5_blk5 hdst_bound (tbz2_false_ge4 hn_hi hBrF) hn_hi

private theorem memset_v5_blk3 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 8 ≤ n) (hn_hi : n ≤ 15) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 3
        [.int .w64 dst, .int .w64 (dupByte64 b), .int .w64 (dst + BitVec.ofNat 64 n)] := by
  prog_enter
  refine wpOps_store_fillPrefix (w := .w64) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_x64])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  prog_pure; prog_pure
  refine wpOps_store_fillPrefix (w := .w64) (b := b) (offSlice := n - 8)
    (by simp [envGet, Val.as64,
        add_len_neg_lit (m := 8) (negLit := 0xfffffffffffffff8#64) rfl rfl (by omega) rfl])
    (by simp [envGet, MemW.bytes, encodeLE_fill_x64])
    hdst_bound (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max (max 0 (0 + MemW.w64.bytes)) (n - 8 + MemW.w64.bytes) = n by dsimp [MemW.bytes]; omega]
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk2 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 b)] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 b) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 15) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 2
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine wpOps_isaRaw_det1 (r := 5255) (inVal := .v128 (dupByte128 b))
    (outVal := .int .w64 (dupByte64 b))
    (eff := .pureDet) (timing := .ditSafe) (retTy := .int .w64)
    rfl rfl
    (fun outs hR => by
      rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hR
      rw [hUmov outs hR, getSimdLane_dupByte128_0]) ?_
  (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [bit_and_eq_zero_iff (k := 3) (by omega)] at hBr
    exact memset_v5_blk4 hdst_bound (tbz3_true_le7 hn_hi hBr)
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    rw [bit_and_eq_zero_iff (k := 3) (by omega)] at hBrF
    exact memset_v5_blk3 hdst_bound (tbz3_false_ge8 hn_hi hBrF) hn_hi

/-! ### 3b. Medium Sizes (`16..96`, Blocks `13, 12, 11, 14, 10, 1`) -/

private theorem memset_v5_blk13 {dst : BitVec 64} {b : BitVec 8} {n : Nat} :
    (FillPrefix dst b n n ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 13 [.int .w64 dst] := by
  prog_enter
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk12 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 32 ≤ n) (hn_hi : n ≤ 63) :
    (FillPrefix dst b (n - 16) 16 ∗
      ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 12
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  by_cases hge48 : 48 ≤ n
  · have hdst_sub : dst.toNat + (n - 16) ≤ 2 ^ 64 := by omega
    refine wpOps_str_q0_off_fillPrefix (baseVar := 2) (v0Var := 0) (offC := 16#64)
      (base := dst) (b := b) (offSlice := 16) rfl rfl rfl
      hdst_sub (by omega) (by omega) (by omega) ?_
    refine wpOps_str_q0_off_fillPrefix (baseVar := 3) (v0Var := 2) (offC := 0xffffffffffffffe0#64)
      (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
      (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
      hdst_sub (by omega) (by omega) (by omega) ?_
    rw [show max (max 16 (16 + 16)) (n - 32 + 16) = n - 16 by omega]
    have hcomb :
        (FillPrefix dst b (n - 16) (n - 16) ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) =
        (FillPrefix dst b n n ∗ emp) := by
      rw [fillPrefix_full, fillPrefix_full, sepConj_emp]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate (n - 16) b) (bs2 := List.replicate 16 b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate,
        show (n - 16) + 16 = n by omega] at happ
      exact happ.symm
    rw [hcomb]
    prog_term
    exact memset_v5_blk13
  · have hle47 : n ≤ 47 := by omega
    prog_pure; prog_pure
    have hrep16 : List.replicate 16 b =
        List.replicate (48 - n) b ++ List.replicate (n - 32) b := by
      rw [List.replicate_append_replicate, show (48 - n) + (n - 32) = 16 by omega]
    have hpts_split :
        ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) =
        (ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ∗
         ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
      conv => lhs; rw [hrep16]
      rw [ptsTo_append (by simp only [List.length_replicate]; omega),
          List.length_replicate, bv64_add_off,
          show (n - 16) + (48 - n) = 32 by omega]
    have hBupd :
        (FillPrefix dst b (n - 16) 16 ∗
          ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) ⊢
        |==> (FillPrefix dst b 32 16 ∗
          ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
      rw [hpts_split]
      unfold FillPrefix
      have hu16 : ptsToUninit (dst + BitVec.ofNat 64 16) (32 - 16) =
          (ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
           ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) (48 - n)) := by
        conv => lhs; arg 2; rw [show 32 - 16 = ((n - 16) - 16) + (48 - n) by omega]
        rw [ptsToUninit_add (by omega), bv64_add_off,
            show 16 + ((n - 16) - 16) = n - 16 by omega]
      rw [hu16]
      have hlen_f : (List.replicate (48 - n) b).length = 48 - n := List.length_replicate
      have hstep :
          (ptsTo dst .full (List.replicate 16 b) ∗
           ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
           ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ∗
           ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) ⊢
          |==> (ptsTo dst .full (List.replicate 16 b) ∗
            ptsToUninit (dst + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) (48 - n) ∗
            ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
        conv => rhs; arg 1; arg 2; arg 2; arg 1; arg 2; rw [← hlen_f]
        sep_frame
      exact Entails.trans (by sep_perm) (Entails.trans hstep (bupd_mono (by sep_perm)))
    refine wpOps_bupd_store_v5 hBupd ?_
    refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := 16)
      (by simp [envGet, Val.as64])
      (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
      (by omega) (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
    rw [show max 16 (16 + MemW.w128.bytes) = 32 from rfl]
    have hcomb32 :
        (FillPrefix dst b 32 32 ∗
          ptsTo (dst + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) =
        (FillPrefix dst b n n ∗ emp) := by
      rw [fillPrefix_full, fillPrefix_full, sepConj_emp]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate 32 b) (bs2 := List.replicate (n - 32) b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate,
        show 32 + (n - 32) = n by omega] at happ
      exact happ.symm
    rw [hcomb32]
    refine wpOps_str_q0_off_fillPrefix (baseVar := 3) (v0Var := 2) (offC := 0xffffffffffffffe0#64)
      (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
      (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
      hdst_bound (by omega) (by omega) (by omega) ?_
    rw [show max n (n - 32 + 16) = n by omega]
    prog_term
    exact memset_v5_blk13

private theorem memset_v5_blk11 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 16 ≤ n) (hn_hi : n ≤ 63) :
    (FillPrefix dst b n 16 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 11
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  prog_pure; prog_pure
  have haddr16 : dst + BitVec.ofNat 64 n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n - 16) :=
    add_len_neg_lit (m := 16) (negLit := 0xfffffffffffffff0#64) rfl rfl (by omega) rfl
  by_cases hn31 : n ≤ 31
  · refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := n - 16)
      (by simp [envGet, Val.as64, haddr16])
      (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
      hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
    rw [show max 16 (n - 16 + MemW.w128.bytes) = n by dsimp [MemW.bytes]; omega]
    (repeat prog_pure); prog_term; prog_term
    split
    · exact memset_v5_blk13
    · rename_i hBr
      exfalso
      have hBrF := Bool.eq_false_iff.mpr hBr
      rw [bit_and_eq_zero_iff (k := 5) (by omega)] at hBrF
      have := tbz5_false_ge32 hn_hi hBrF; omega
  · have hge32 : 32 ≤ n := by omega
    have hsplit_tail :
        (FillPrefix dst b n 16 ∗ emp) ⊢
        (ptsToUninit (dst + BitVec.ofNat 64 (n - 16)) 16 ∗ FillPrefix dst b (n - 16) 16) := by
      unfold FillPrefix
      have hrem : n - 16 = (n - 32) + 16 := by omega
      conv => lhs; arg 1; arg 2; rw [hrem, ptsToUninit_add (by omega)]
      rw [bv64_add_off, show 16 + (n - 32) = n - 16 by omega,
          show (n - 16) - 16 = n - 32 by omega]
      sep_perm
    refine Entails.trans hsplit_tail ?_
    refine wpOps_store_uninit_exact_pulled_erased
      (A := progArch arm64V4Arch .erased P envCtx cfg onExit) (w := .w128) rfl
      (by simp [envGet, Val.as64, haddr16]) rfl ?_
    change (ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (Val.encodeLE .w128 (.v128 (dupByte128 b))) ∗
      FillPrefix dst b (n - 16) 16) ⊢ _
    rw [encodeLE_fill_q128]
    refine Entails.trans (by sep_perm :
      (ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) ∗
        FillPrefix dst b (n - 16) 16) ⊢
      (FillPrefix dst b (n - 16) 16 ∗
        ptsTo (dst + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b))) ?_
    (repeat prog_pure); prog_term; prog_term
    split
    · rename_i hBr
      exfalso
      rw [bit_and_eq_zero_iff (k := 5) (by omega)] at hBr
      have := tbz5_true_le31 hn_hi hBr; omega
    · exact memset_v5_blk12 hdst_bound hge32 hn_hi

private theorem memset_v5_blk14 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 64 ≤ n) (hn_hi : n ≤ 96) :
    (FillPrefix dst b n 16 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 14
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine wpOps_str_q0_off_fillPrefix (baseVar := 2) (v0Var := 0) (offC := 16#64)
    (base := dst) (b := b) (offSlice := 16) rfl rfl rfl
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 4) (v0Var := 2) (offC := 32#64)
    (base := dst) (b := b) (offSlice := 32) rfl rfl rfl
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 7) (v0Var := 6) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max (max 16 (16 + 16)) (32 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk10 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 16 ≤ n) (hn_hi : n ≤ 96) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 10
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine wpOps_store_fillPrefix (w := .w128) (b := b) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w128.bytes) = 16 from rfl]
  (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    have hbit : (BitVec.ofNat 64 n).getLsbD 6 = true := by
      have heq : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = false := by
        cases h : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) <;> simp_all [bne]
      rw [bit_and_eq_zero_iff (k := 6) (by omega)] at heq
      cases hb : (BitVec.ofNat 64 n).getLsbD 6 <;> simp_all
    exact memset_v5_blk14 hdst_bound (tbnz6_true_ge64 hn_hi hbit) hn_hi
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    have hbit : (BitVec.ofNat 64 n).getLsbD 6 = false := by
      have heq : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = true := by
        cases h : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) <;> simp_all [bne]
      rw [bit_and_eq_zero_iff (k := 6) (by omega)] at heq
      cases hb : (BitVec.ofNat 64 n).getLsbD 6 <;> simp_all
    exact memset_v5_blk11 hdst_bound hn_lo (tbnz6_false_le63 hn_hi hbit)

private theorem memset_v5_blk1 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 b)] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 b) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_hi : n ≤ 96) :
    (FillPrefix dst b n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 1
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter; (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [ule_ofNat_iff (c := 16) (by omega) (by decide)] at hBr
    exact memset_v5_blk10 hdst_bound (of_decide_eq_true hBr) hn_hi
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    rw [ule_ofNat_iff (c := 16) (by omega) (by decide)] at hBrF
    exact memset_v5_blk2 hUmov hdst_bound (by have := of_decide_eq_false hBrF; omega)

/-! ### 3c. Large Sizes (`97 ≤ n`): `stp q0` Loop & `dc zva` Loop (Blocks `22..15`) -/

private theorem memset_v5_blk22 {dst : BitVec 64} {b : BitVec 8} {k n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hk_le : k ≤ n)
    (h64_le_k : n - 64 ≤ k) (hn_lo : 64 ≤ n) :
    (FillPrefix dst b n k ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 22
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 1) (v0Var := 0) (offC := 0xffffffffffffffc0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 64) rfl rfl
    (add_len_neg_lit (m := 64) (negLit := 0xffffffffffffffc0#64) rfl rfl (by omega) rfl)
    hdst_bound hk_le h64_le_k (by omega) ?_
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 5) (v0Var := 4) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max k (n - 64 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk21 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64)
    (curRem curOff k : Nat)
    (hk_le : k ≤ n) (hcur_le_k : curOff ≤ k) (hsum : curOff + 64 + curRem = n) (hrem_lo : 1 ≤ curRem) :
    (FillPrefix dst b n k ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 21
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 curRem),
         .int .w64 (dst + BitVec.ofNat 64 curOff - 32#64),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  induction curRem using Nat.strongRecOn generalizing curOff k with
  | _ curRem ih =>
    have hcurRem_lt : curRem < 2 ^ 64 := by omega
    prog_enter
    refine wpOps_stp_q0_off_fillPrefix (baseVar := 2) (v0Var := 0) (offC := 32#64)
      (base := dst + BitVec.ofNat 64 curOff - 32#64) (b := b) (offSlice := curOff) rfl rfl
      (add_sub32_add_lit (by omega) (by omega))
      hdst_bound hk_le hcur_le_k (by omega) ?_
    refine wpOps_stp_q0_off_fillPrefix (baseVar := 6) (v0Var := 4) (offC := 64#64)
      (base := dst + BitVec.ofNat 64 curOff - 32#64) (b := b) (offSlice := curOff + 32) rfl rfl
      (add_sub32_add_lit (by omega) (by omega))
      hdst_bound (by omega) (by omega) (by omega) ?_
    (repeat prog_pure); prog_term; prog_term
    split
    · rename_i hBr
      rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
      have hgt : 64 < curRem := of_decide_eq_true hBr
      rw [bv64_ofNat_sub (by omega), x3_step_64_sub32]
      exact ih (curRem - 64) (by omega) (curOff + 64) (max (max k (curOff + 32)) (curOff + 32 + 32))
        (by omega) (by omega) (by omega) (by omega)
    · rename_i hBr
      have hBrF := Bool.eq_false_iff.mpr hBr
      rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBrF
      have hle : curRem ≤ 64 := by have := of_decide_eq_false hBrF; omega
      exact memset_v5_blk22 hdst_bound (by omega) (by omega) (by omega)

private theorem memset_v5_blk20 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64) :
    (FillPrefix dst b n 16 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 20
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  let low16 := dst.toNat % 16
  have hlow_lt : low16 < 16 := Nat.mod_lt _ (by decide)
  have hm_le : n + low16 ≤ 2 ^ 64 := len_add_mod16_le_two_pow_64 hdst_bound
  prog_enter; (repeat prog_pure); prog_term
  rw [end_sub_aligned_sub_const dst (c := 80) (hc := show 80 ≤ n + low16 by omega),
      sub_low16_sub16_eq dst (by omega)]
  exact memset_v5_blk21 hdst_bound hn_lt (n + low16 - 80) (16 - low16) 16
    (by omega) (by omega) (by omega) (by omega)

private theorem memset_v5_blk19 {dst : BitVec 64} {b : BitVec 8} {k n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hk_le : k ≤ n)
    (h64_le_k : n - 64 ≤ k) (hn_lo : 64 ≤ n) :
    (FillPrefix dst b n k ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 19
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 1) (v0Var := 0) (offC := 0xffffffffffffffc0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 64) rfl rfl
    (add_len_neg_lit (m := 64) (negLit := 0xffffffffffffffc0#64) rfl rfl (by omega) rfl)
    hdst_bound hk_le h64_le_k (by omega) ?_
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 5) (v0Var := 4) (offC := 0xffffffffffffffe0#64)
    (base := dst + BitVec.ofNat 64 n) (b := b) (offSlice := n - 32) rfl rfl
    (add_len_neg_lit (m := 32) (negLit := 0xffffffffffffffe0#64) rfl rfl (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  rw [show max (max k (n - 64 + 32)) (n - 32 + 32) = n by omega]
  exact wpOps_ret_memset rfl

private theorem memset_v5_blk18 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8)
    (curRem curOff k : Nat)
    (hk_le : k ≤ n) (hcur_le_k : curOff ≤ k) (hcur_mod : (dst.toNat + curOff) % 64 = 0)
    (hsum : curOff + 64 + curRem = n) (hrem_lo : 1 ≤ curRem) :
    (FillPrefix dst b n k ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 18
        [.int .w64 dst, .int .w64 (BitVec.ofNat 64 curRem),
         .int .w64 (dst + BitVec.ofNat 64 curOff - 64#64),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  induction curRem using Nat.strongRecOn generalizing curOff k with
  | _ curRem ih =>
    have hcurRem_lt : curRem < 2 ^ 64 := by omega
    prog_enter
    refine wpOps_pure_step rfl ?_
    refine wpOps_pure_step (v := .int .w64 (dst + BitVec.ofNat 64 curOff))
      (by simp [evalCorePureOp, envGetList, envGet, evalBinOp, Val.asInt]; dsimp [W.bits]; bv_omega) ?_
    have hmod64 : (dst + BitVec.ofNat 64 curOff).toNat % 64 = 0 :=
      mod64_add_ofNat_of_lt hcur_mod (by omega)
    refine wpOps_dczva_fillPrefix (addrVar := 0) (b := b) (offSlice := curOff)
      hb0 rfl hmod64 hdst_bound hk_le hcur_le_k (by omega) ?_
    (repeat prog_pure); prog_term; prog_term
    split
    · rename_i hBr
      rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBr
      have hgt : 64 < curRem := of_decide_eq_true hBr
      rw [bv64_ofNat_sub (by omega), add_curOff_eq_add64_sub64 dst curOff]
      exact ih (curRem - 64) (by omega) (curOff + 64) (max k (curOff + 64))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · rename_i hBr
      have hBrF := Bool.eq_false_iff.mpr hBr
      rw [ult_ofNat_iff (c := 64) hcurRem_lt (by decide)] at hBrF
      have hle : curRem ≤ 64 := by have := of_decide_eq_false hBrF; omega
      exact memset_v5_blk19 hdst_bound (by omega) (by omega) (by omega)

private theorem memset_v5_blk17 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 160 ≤ n) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8) :
    (FillPrefix dst b n 16 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 17
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  let low16 := dst.toNat % 16
  let low64 := dst.toNat % 64
  have hlow16_lt : low16 < 16 := Nat.mod_lt _ (by decide)
  have hlow64_lt : low64 < 64 := Nat.mod_lt _ (by decide)
  have hlow16_le_64 : low16 ≤ low64 := by
    have : low16 = low64 % 16 := (Nat.mod_mod_of_dvd dst.toNat (by decide)).symm
    rw [this]; exact Nat.mod_le _ _
  have hx3_16 : dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 low16 := by
    rw [and_not15_eq_sub_and15, bv64_eq_ofNat_toNat (dst &&& 15#64), and_15_toNat_eq_mod]
  have hx3_64 : (dst - BitVec.ofNat 64 low16) &&& 0xffffffffffffffc0#64 =
      dst - BitVec.ofNat 64 low64 := by
    rw [← hx3_16, and_not15_and_not63, and_not63_eq_sub_and63,
        bv64_eq_ofNat_toNat (dst &&& 63#64), and_63_toNat_eq_mod]
  have hm64_le : n + low64 ≤ 2 ^ 64 := len_add_mod64_le_two_pow_64 hdst_bound
  prog_enter
  refine wpOps_str_q0_off_fillPrefix (baseVar := 2) (v0Var := 0) (offC := 16#64)
    (base := dst - BitVec.ofNat 64 low16) (b := b) (offSlice := 16 - low16) rfl rfl
    (sub_low_add_lit (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  refine wpOps_stp_q0_off_fillPrefix (baseVar := 4) (v0Var := 2) (offC := 32#64)
    (base := dst - BitVec.ofNat 64 low16) (b := b) (offSlice := 32 - low16) rfl rfl
    (sub_low_add_lit (by omega) rfl)
    hdst_bound (by omega) (by omega) (by omega) ?_
  (repeat prog_pure); prog_term
  rw [hx3_64,
      end_sub_aligned_sub_const dst (c := 128) (hc := show 128 ≤ n + low64 by omega),
      sub_low64_eq_add_sub64 dst (by omega)]
  exact memset_v5_blk18 hdst_bound hn_lt hb0 (n + low64 - 128) (64 - low64)
    (max (max 16 (16 - low16 + 16)) (32 - low16 + 32))
    (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem memset_v5_blk16 {dst : BitVec 64} {b : BitVec 8} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 160 ≤ n) (hn_lt : n < 2 ^ 64) (hb0 : b = 0#8) :
    (FillPrefix dst b n 16 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst b n) tailPost onExit 16
        [.int .w64 dst, .int .w64 (dst - BitVec.ofNat 64 (dst.toNat % 16)),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 b)] := by
  prog_enter
  refine ProofLib.V4.Tactics.wpOps_undef_erased
    (A := progArch arm64V4Arch .erased P envCtx cfg onExit) fun v hv => ?_
  cases v with
  | bool br =>
    dsimp only [List.map, List.length]
    prog_term; prog_term
    cases br
    · exact memset_v5_blk17 hdst_bound hn_lo hn_lt hb0
    · exact memset_v5_blk20 hdst_bound (by omega) hn_lt
  | _ => cases hv

private theorem memset_v5_blk15 {dst c : BitVec 64} {n : Nat}
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64) :
    (FillPrefix dst (c.truncate 8) n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst (c.truncate 8) n) tailPost onExit 15
        [.int .w64 dst, .int .w64 c, .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (dst + BitVec.ofNat 64 n), .v128 (dupByte128 (c.truncate 8))] := by
  have hx3_16 : dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 (dst.toNat % 16) := by
    rw [and_not15_eq_sub_and15, bv64_eq_ofNat_toNat (dst &&& 15#64), and_15_toNat_eq_mod]
  prog_enter
  repeat prog_pure
  refine wpOps_store_fillPrefix (w := .w128) (b := c.truncate 8) (offSlice := 0)
    (by simp [envGet, Val.as64])
    (by simp [envGet, MemW.bytes, encodeLE_fill_q128])
    hdst_bound (by omega) (by omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [show max 0 (0 + MemW.w128.bytes) = 16 from rfl]
  (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [hx3_16]
    rw [ule_ofNat_iff (c := 160) hn_lt (by decide)] at hBr
    have h160 : 160 ≤ n := of_decide_eq_true hBr
    split
    · rename_i hZero
      have hb0 : c.truncate 8 = 0#8 := (trunc32_and_ff_eq_zero_iff c).mp hZero
      exact memset_v5_blk16 hdst_bound h160 hn_lt hb0
    · exact memset_v5_blk20 hdst_bound hn_lo hn_lt
  · rw [hx3_16]
    exact memset_v5_blk20 hdst_bound hn_lo hn_lt

/-! ### 3d. Entry Block (`Block 0`) -/

private theorem memset_v5_blk0 {dst c : BitVec 64} {n : Nat}
    (hDup : ∀ outs, arm64RawSimdRel 5137 [.int .w64 c] outs →
      outs = [.v128 (mapSimdLanes true 8 0#128
        (fun _ => (c.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)))])
    (hUmov : ∀ outs, arm64RawSimdRel 5255 [.v128 (dupByte128 (c.truncate 8))] outs →
      outs = [.int .w64 ((getSimdLane (dupByte128 (c.truncate 8)) 64 0).truncate 64)])
    (hdst_bound : dst.toNat + n ≤ 2 ^ 64) (hn_lt : n < 2 ^ 64) :
    (FillPrefix dst (c.truncate 8) n 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memset_l2_zva ab (memsetV5Post dst (c.truncate 8) n) tailPost onExit 0
        [.int .w64 dst, .int .w64 c, .int .w64 (BitVec.ofNat 64 n)] := by
  prog_enter
  refine wpOps_isaRaw_det1 (r := 5137) (inVal := .int .w64 c)
    (outVal := .v128 (dupByte128 (c.truncate 8)))
    (eff := .pureDet) (timing := .ditSafe) (retTy := .v128)
    rfl rfl
    (fun outs hR => by
      rw [arm64RawRel_of_ge_0x100 cfg (by decide)] at hR
      rw [hDup outs hR, dupV0_eq]) ?_
  (repeat prog_pure); prog_term; prog_term
  split
  · rename_i hBr
    rw [ult_ofNat_iff (c := 96) hn_lt (by decide)] at hBr
    exact memset_v5_blk15 hdst_bound (by have := of_decide_eq_true hBr; omega) hn_lt
  · rename_i hBr
    have hBrF := Bool.eq_false_iff.mpr hBr
    rw [ult_ofNat_iff (c := 96) hn_lt (by decide)] at hBrF
    exact memset_v5_blk1 hUmov hdst_bound (by have := of_decide_eq_false hBrF; omega)

end V5Blocks

/-! ## 4. Top-Level `memset` Contracts & `@[fn_spec]` Registration -/

private def memsetV4Spec : V4CallSpec SepProp where
  cc := 7
  pre
    | [.int .w64 dst, .int .w64 _, .int .w64 nBv] =>
        ⌜dst.toNat + nBv.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst nBv.toNat
    | _ => ⌜False⌝
  post
    | [.int .w64 dst, .int .w64 c, .int .w64 nBv], [.int .w64 rv] =>
        ptsTo dst .full (List.replicate nBv.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝
    | _, _ => ⌜False⌝

private instance sepNoTpidr_memsetV4Spec_pre (args : List Val) :
    SepNoTpidr (memsetV4Spec.pre args) := by
  dsimp only [memsetV4Spec]
  split <;> infer_instance

private instance sepNoTpidr_memsetV4Spec_post (args rets : List Val) :
    SepNoTpidr (memsetV4Spec.post args rets) := by
  dsimp only [memsetV4Spec]
  split <;> infer_instance

/-- Complete, zero-`sorry` V5 proof of `memsetUninitSpec` parameterized by the two
    `Arm64RawSimd` island characterizations (`dup v0.16b, w1` = `5137` and `mov x1, v0.d[0]` = `5255`). -/
private theorem memset_uninit_atom_ok_of_simd (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hDup : ∀ (xn : BitVec 64) (outs : List Val),
      arm64RawSimdRel 5137 [.int .w64 xn] outs →
      outs = [.v128 (mapSimdLanes true 8 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)))])
    (hUmov : ∀ (vn : BitVec 128) (outs : List Val),
      arm64RawSimdRel 5255 [.v128 vn] outs →
      outs = [.int .w64 ((getSimdLane vn 64 0).truncate 64)]) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  let ext : arm64V4Arch.EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr memsetAtom.id) muslCcTable
  let stackOf : SymId → Nat := fun _ => 0
  have hLookup7 : ext.callConvs.lookup 7 = some cc3_1 := rfl
  have hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ CodeAtomLoaded memsetAtom pl) →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr 0) ctx' envCtx cc3_1 (stackOf 0) .sysv
        memset_l2_zva := by
    intro ctx' _ envCtx hCtx _ _ _ _
    exact memset_lower_l2 (onExit := onExit) pl ctx' envCtx hCtx
  refine AbiCallOk.conseq (Nat.le_refl 0)
    (fun rb => by
      simp only [V4CallSpec.toAbiSpec, memsetUninitSpec, memsetV4Spec, readCallConvArgs, cc3_1,
        aapcs64CallConv]
      exact Entails.rfl)
    (fun rb rb' => by
      simp only [V4CallSpec.toAbiSpec, memsetUninitSpec, memsetV4Spec, readCallConvArgs,
        readCallConvRets, cc3_1, aapcs64CallConv]
      exact Entails.rfl)
    (abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := stackOf) (sym := 0) (ccId := 7)
      (fn := memset_l2_zva) (spec := memsetV4Spec)
      (fun _ _ _ _ _ h => False.elim h) hLookup7 (callConvToCallSig?_cc3_1 0) hLower ?_)
  intro tp args
  dsimp only [memsetV4Spec]
  split
  · rename_i dst c nBv
    refine pure_sepConj_elim_left fun hdst_bound => ?_
    have hn_lt : nBv.toNat < 2 ^ 64 := nBv.isLt
    have hn_eq : nBv = BitVec.ofNat 64 nBv.toNat := bv64_eq_ofNat_toNat nBv
    have hPostEq : (fun rets =>
        match [Val.int W.w64 dst, Val.int W.w64 c, Val.int W.w64 nBv], rets with
        | [Val.int W.w64 dst, Val.int W.w64 c, Val.int W.w64 nBv], [Val.int W.w64 rv] =>
            ptsTo dst .full (List.replicate nBv.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝
        | _, _ => ⌜False⌝) = memsetV5Post dst (c.truncate 8) nBv.toNat := by
      funext rets
      unfold memsetV5Post
      cases rets with
      | nil => rfl
      | cons r rs => cases r with
          | int w _ => cases w <;> cases rs <;> rfl
          | _ => cases rs <;> rfl
    rw [hPostEq]
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch)
      (P := MidProg.add MidProg.empty 0 { fn := memset_l2_zva, cc := 7 })
      (mf := { fn := memset_l2_zva, cc := 7 }) rfl rfl rfl fun ab _ => ?_
    refine Entails.trans (Q := FillPrefix dst (c.truncate 8) nBv.toNat 0 ∗ emp)
      (by rw [fillPrefix_zero dst (c.truncate 8) nBv.toNat, sepConj_emp]; exact Entails.rfl) ?_
    change (FillPrefix dst (c.truncate 8) nBv.toNat 0 ∗ emp) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased _ ext { tlsBase := tp } (fun o _ => onExit o))
        .erased ext { tlsBase := tp } memset_l2_zva ab
        (memsetV5Post dst (c.truncate 8) nBv.toNat) _ (fun o _ => onExit o) 0
        [.int .w64 dst, .int .w64 c, .int .w64 nBv]
    conv => rhs; arg 11; rw [hn_eq]
    exact memset_v5_blk0 (hDup c) (hUmov (dupByte128 (c.truncate 8))) hdst_bound hn_lt
  · exact pure_elim False.elim

public section

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec :=
  memset_uninit_atom_ok_of_simd onExit pl
    (fun xn outs h =>
      (arm64RawSimdRel_insDup_dupGpr (q := true) (op := false) (imm5 := 1#5) (imm4 := 1#4)
        rfl xn outs).mp h)
    (fun vn outs h =>
      (arm64RawSimdRel_insDup_umov (q := true) (op := false) (imm5 := 8#5) (imm4 := 7#4)
        rfl vn outs).mp h)

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full oldBs)) := by
    sep_perm
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, hbound⟩ => ?_
  have hupd :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full oldBs) ⊢
      |==> (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (memset_uninit_atom_ok onExit pl rb cap hsp hcap)

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]
  exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]
  exact memset_atom_ok onExit pl oldBs

end -- public section

end VerifiedLibraries.MuslRust
