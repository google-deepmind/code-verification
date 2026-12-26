/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo
public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Proofs.Qsort.PartitionBlockInner
import ProofLib.Arm64.V5

/-!
# Region 4: BlockQuicksort Partition (`VerifiedLibraries.Musl.Proofs.Qsort.PartitionBlock`)

ProofLib V5 Tier 0 (`QsortWpBlk`) proof of Region 4 (BlockQuicksort partition, blocks `125..142`,
`152..186`, and final pivot placement `190..195`, exiting uniformly at post-partition block `196`)
of `qsortBodyFn`.

Exports `qsort_partitionBlock_wp`, a continuation-passing theorem establishing:
- `a ≤ pivotIdx ∧ pivotIdx < b`
- `SlicePerm cur cur' a b`
- `PivotPartitioned E cur' a b pivotIdx`
- `alreadyPartitioned : Bool` matching register `w22` (`1#64` / `0#64`) passed into block `196`
- Full scratch & offset-buffer reclamation (`sp1 + 0xa0` 24B, `sp1 + 0xb8` 8B, `sp1 + 0xc0` 16B,
  `sp1 + 0x900` 256B).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.Musl

open AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Musl.Pure

/-! ## 1. Scratch Spill Ownership & Bitvector Helpers -/

private def SpillSlotsUninit (sp1 : BitVec 64) : SepProp :=
  ptsToUninit (sp1 + 0xa0#64) 24 ∗
    ptsToUninit (sp1 + 0xb8#64) 8 ∗
    ptsToUninit (sp1 + 0xc0#64) 16

private theorem spillSlotsUninit_split (sp1 : BitVec 64) :
    SpillSlotsUninit sp1 =
      (ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
        ptsToUninit (sp1 + 0xb0#64) 8 ∗ ptsToUninit (sp1 + 0xb8#64) 8 ∗
        ptsToUninit (sp1 + 0xc0#64) 8 ∗ ptsToUninit (sp1 + 0xc8#64) 8) := by
  unfold SpillSlotsUninit
  rw [ptsToUninit_a0_split, ptsToUninit_c0_split]
  ac_rfl

private theorem spill_u64s_bupd_uninit (sp1 v0 v1 v2 v3 v4 v5 : BitVec 64) :
    (ptsToU64 (sp1 + 0xa0#64) .full v0 ∗ ptsToU64 (sp1 + 0xa8#64) .full v1 ∗
      ptsToU64 (sp1 + 0xb0#64) .full v2 ∗ ptsToU64 (sp1 + 0xb8#64) .full v3 ∗
      ptsToU64 (sp1 + 0xc0#64) .full v4 ∗ ptsToU64 (sp1 + 0xc8#64) .full v5) ⊢
      |==> SpillSlotsUninit sp1 := by
  rw [spillSlotsUninit_split]
  refine bupd_sep_pair (ptsToU64_bupd_uninit _ _)
    (bupd_sep_pair (ptsToU64_bupd_uninit _ _)
      (bupd_sep_pair (ptsToU64_bupd_uninit _ _)
        (bupd_sep_pair (ptsToU64_bupd_uninit _ _)
          (bupd_sep_pair (ptsToU64_bupd_uninit _ _) (ptsToU64_bupd_uninit _ _)))))

private def opsElimBupd : List Op → Bool
  | .pure _ _ :: rest => opsElimBupd rest
  | .store _ _ _ :: _ => true
  | _ => false

private def blkElimBupd : Option V4Block → Bool
  | some blk => opsElimBupd blk.ops
  | none => false

private theorem elimBupd_of_opsElimBupd {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    ∀ (ops : List Op), opsElimBupd ops = true →
      ∀ (env : List Val) (cont : List Val → Prop_),
        @AtomSep.IPM.ElimBupd Prop_ A.logic (wpOps A .erased envCtx cfg ab onExit ops env cont)
  | .pure pop argVars :: rest, h, env, cont => by
      haveI := elimBupd_of_opsElimBupd A envCtx cfg ab onExit rest h
        (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) :: env) cont
      exact inferInstance
  | .store _ _ _ :: _, _, _, _ => inferInstance

private theorem qsort_elimBupd_blk {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {k : BlockId} {args : List Val}
    (hOk : blkElimBupd qsortBodyFn.blocks[k]? = true) :
    (|==> QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post k args) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post k args := by
  have hStep := wpBlockTerm_eq_step
    (progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun o _ => onExit o)) .erased
    (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
    cfg qsortBodyFn (fun _ => sp1) post post (fun o _ => onExit o) k args
  change |==> wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun o _ => onExit o)) .erased
    (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
    cfg qsortBodyFn (fun _ => sp1) post post (fun o _ => onExit o) k args ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun o _ => onExit o)) .erased
    (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
    cfg qsortBodyFn (fun _ => sp1) post post (fun o _ => onExit o) k args
  rw [hStep]
  dsimp only [wpBlockStep]
  cases hB : qsortBodyFn.blocks[k]? with
  | none => simp [blkElimBupd, hB] at hOk
  | some blk =>
    simp only [blkElimBupd, hB] at hOk
    dsimp only
    rw [V4Arch.emitLeak_erased]
    change |==> (emp ∗ _) ⊢ emp ∗ _
    rw [emp_sepConj]
    exact (elimBupd_of_opsElimBupd
      (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o))
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) blk.ops hOk _ _).elim_bupd

private theorem bupd_elim_blk159 {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {args : List Val} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 159 args) :
    P ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 159 args := by
  refine Entails.trans hUpd (Entails.trans (bupd_mono hCont) ?_)
  exact qsort_elimBupd_blk E (k := 159) (by rw [qsortBodyFn_block_lt (by omega)]; rfl)

private theorem bupd_elim_blk196 {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {args : List Val} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196 args) :
    P ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196 args := by
  refine Entails.trans hUpd (Entails.trans (bupd_mono hCont) ?_)
  exact qsort_elimBupd_blk E (k := 196) (by rw [qsortBodyFn_block_lt (by omega)]; rfl)

private theorem offBufs_bupd_uninit_256 (sp1 : BitVec 64) (valsL valsR : List (BitVec 8))
    (hL : valsL.length ≤ 64) (hR : valsR.length ≤ 64) :
    (OffBufOwn (sp1 + 0x900#64) valsL ∗ OffBufOwn (sp1 + 0x980#64) valsR ∗
      ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64) ⊢
      |==> ptsToUninit (sp1 + 0x900#64) 256 := by
  refine Entails.trans (bupd_sep_pair (offBufOwn_bupd_uninit _ _ hL)
    (bupd_sep_pair (offBufOwn_bupd_uninit _ _ hR) (bupd_intro _))) (bupd_mono ?_)
  rw [ptsToUninit_900_split_64]
  sep_perm

private theorem bv64_not_neg_succ (t : Nat) :
    ~~~ (0#64 - BitVec.ofNat 64 (t + 1)) = BitVec.ofNat 64 t := by
  have h1 : BitVec.ofNat 64 (t + 1) = BitVec.ofNat 64 t + 1#64 := (qsort_bv64_add_one t).symm
  rw [h1]
  bv_omega

private theorem bv64_sub_neg_succ (a t : Nat) :
    BitVec.ofNat 64 a - (0#64 - BitVec.ofNat 64 (t + 1)) = BitVec.ofNat 64 (a + t + 1) := by
  rw [show a + t + 1 = a + (t + 1) by omega, BitVec.ofNat_add]
  bv_omega

private theorem bv64_and_bit31_ne_zero_iff (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) != 0#64) = (ret.truncate 32).slt 0#32 := by
  rw [← bit31_eq_slt_zero]
  have h31 : (ret.truncate 32).getLsbD 31 = ret.getLsbD 31 := by
    simp [BitVec.truncate]
  rw [h31]
  have hbit : (ret &&& 0x80000000#64) = if ret.getLsbD 31 then 0x80000000#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h : i = 31
    · subst h; cases ret.getLsbD 31 <;> decide
    · have hm : (0x80000000#64).getLsbD i = false := by
        rw [show (0x80000000#64) = BitVec.ofNat 64 (2 ^ 31) by decide,
            BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        simp [Ne.symm h]
      cases ret.getLsbD 31 <;> simp [hm]
  rw [hbit]
  cases ret.getLsbD 31 <;> decide

private theorem bv64_ult_ofNat_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x < BitVec.ofNat 64 y) ↔ x < y := by
  simp [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ult_bool_ofNat_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = true) ↔ x < y := by
  rw [BitVec.ult_iff_lt, bv64_ult_ofNat_iff hx hy]

private theorem bv64_ule_ofNat_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x ≤ BitVec.ofNat 64 y) ↔ x ≤ y := by
  simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## 2. Outer Byte-Swap Helpers (`127`, `138`, `154..156`, `190/192..195` → `196`) -/

/-- Block `127`: initial pivot swap `listSwap cur a pivIdx`, exiting to block `128`. -/
private theorem qsort_swap_127_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a pivIdx : Nat}
    (ha : a < cur.length) (hpiv : pivIdx < cur.length)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur a pivIdx)) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 128
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 127
        [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * pivIdx)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  have hs_pos := E.elemSize_pos
  have hLoop : ∀ rem k, rem = E.elemSize - k → k < E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur a pivIdx k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 127
          [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * pivIdx + k)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a + k)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize - k)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero => intro k hrem hk; omega
    | succ r ih =>
      intro k hrem hk
      prog_enter
      have hOffP : E.elemSize * pivIdx + k < (rowsBytesSwapPrefix E cur a pivIdx k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * pivIdx + k < E.elemSize * pivIdx + E.elemSize := by omega
          _ = E.elemSize * (pivIdx + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      have hOffA : E.elemSize * a + k < (rowsBytesSwapPrefix E cur a pivIdx k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * a + k < E.elemSize * a + E.elemSize := by omega
          _ = E.elemSize * (a + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      refine wpOps_load_rows_u8 (off := E.elemSize * pivIdx + k) rfl hOffP (Entails.refl _) ?_
      refine wpOps_load_rows_u8 (off := E.elemSize * a + k) rfl hOffA (Entails.refl _) ?_
      prog_pure_n 4
      refine wpOps_store_rows_u8 (off := E.elemSize * a + k)
        (b := (rowsBytesSwapPrefix E cur a pivIdx k)[E.elemSize * pivIdx + k]'hOffP)
        rfl rfl hOffA (Entails.refl _) ?_
      prog_pure_n 2
      have hOffP' : E.elemSize * pivIdx + k <
          ((rowsBytesSwapPrefix E cur a pivIdx k).set (E.elemSize * a + k)
            ((rowsBytesSwapPrefix E cur a pivIdx k)[E.elemSize * pivIdx + k]'hOffP)).length := by
        simpa using hOffP
      refine wpOps_store_rows_u8 (off := E.elemSize * pivIdx + k)
        (b := (rowsBytesSwapPrefix E cur a pivIdx k)[E.elemSize * a + k]'hOffA)
        rfl rfl hOffP' (Entails.refl _) ?_
      refine Entails.trans (sepConj_mono
        (by rw [ptsTo_swap_byte_step E esPtr cur ha hpiv hk]; exact Entails.refl _)
        (Entails.refl _)) ?_
      prog_steps_block
      cases r with
      | zero =>
        have h1 : BitVec.ofNat 64 (E.elemSize - k) = 1#64 := by
          rw [show E.elemSize - k = 1 by omega]
        simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hk1 : k + 1 = E.elemSize := by omega
        rw [hk1, rowsBytesSwapPrefix_full]
        exact hCont
      | succ r' =>
        have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - k) (by omega) (by omega)
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hSub : BitVec.ofNat 64 (E.elemSize - k) - 1#64 = BitVec.ofNat 64 (E.elemSize - (k + 1)) := by
          rw [qsort_bv64_sub_one (by omega), show E.elemSize - k - 1 = E.elemSize - (k + 1) by omega]
        rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
        exact ih (k + 1) (by omega) (by omega)
  have h0 := hLoop E.elemSize 0 (by omega) hs_pos
  rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
  exact h0

/-- Block `138`: first-pair swap `listSwap cur first last`, exiting to block `139`. -/
private theorem qsort_swap_138_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a first last : Nat} {x19Val : BitVec 64}
    (hf : first < cur.length) (hl : last < cur.length)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur first last)) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 139
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 x19Val,
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 138
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last)),
         .int .w64 0#64,
         .int .w64 x19Val,
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first)),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr] := by
  have hs_pos := E.elemSize_pos
  have hLoop : ∀ rem k, rem = E.elemSize - k → k < E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur first last k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 138
          [.int .w64 (BitVec.ofNat 64 last),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last)),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 x19Val,
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr] := by
    intro rem
    induction rem with
    | zero => intro k hrem hk; omega
    | succ r ih =>
      intro k hrem hk
      prog_enter
      have hOffL : E.elemSize * last + k < (rowsBytesSwapPrefix E cur first last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * last + k < E.elemSize * last + E.elemSize := by omega
          _ = E.elemSize * (last + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      have hOffF : E.elemSize * first + k < (rowsBytesSwapPrefix E cur first last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * first + k < E.elemSize * first + E.elemSize := by omega
          _ = E.elemSize * (first + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      prog_pure_n 1
      refine wpOps_load_rows_u8 (off := E.elemSize * last + k)
        (by exact bv64_elem_byte_addr esPtr E.elemSize last k) hOffL (Entails.refl _) ?_
      prog_pure_n 1
      refine wpOps_load_rows_u8 (off := E.elemSize * first + k)
        (by exact bv64_elem_byte_addr esPtr E.elemSize first k) hOffF (Entails.refl _) ?_
      prog_pure_n 1
      refine wpOps_store_rows_u8 (off := E.elemSize * first + k)
        (b := (rowsBytesSwapPrefix E cur first last k)[E.elemSize * last + k]'hOffL)
        (by exact bv64_elem_byte_addr esPtr E.elemSize first k) rfl hOffF (Entails.refl _) ?_
      prog_pure_n 1
      have hOffL' : E.elemSize * last + k <
          ((rowsBytesSwapPrefix E cur first last k).set (E.elemSize * first + k)
            ((rowsBytesSwapPrefix E cur first last k)[E.elemSize * last + k]'hOffL)).length := by
        simpa using hOffL
      refine wpOps_store_rows_u8 (off := E.elemSize * last + k)
        (b := (rowsBytesSwapPrefix E cur first last k)[E.elemSize * first + k]'hOffF)
        (by exact bv64_elem_byte_addr esPtr E.elemSize last k) rfl hOffL' (Entails.refl _) ?_
      refine Entails.trans (sepConj_mono
        (by rw [ptsTo_swap_byte_step E esPtr cur hf hl hk]; exact Entails.refl _)
        (Entails.refl _)) ?_
      prog_steps_block
      cases r with
      | zero =>
        have hk1 : k + 1 = E.elemSize := by omega
        have heq : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 E.elemSize := by
          rw [qsort_bv64_add_one, hk1]
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hk1, rowsBytesSwapPrefix_full]
        exact hCont
      | succ r' =>
        have hne : BitVec.ofNat 64 E.elemSize ≠ BitVec.ofNat 64 k + 1#64 := by
          rw [qsort_bv64_add_one]
          intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt64,
                Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)] at this
          omega
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        rw [qsort_bv64_add_one]
        exact ih (k + 1) (by omega) (by omega)
  have h0 := hLoop E.elemSize 0 (by omega) hs_pos
  rw [rowsBytesSwapPrefix_zero] at h0
  exact h0

/-- Blocks `154..156`: `alreadyPartitioned = true` final pivot swap `listSwap cur a last`,
    exiting to block `196` with `w22 = 1#64`. -/
private theorem qsort_swap_154_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b last stkLen : Nat} {leftmost : Bool}
    (ha : a < cur.length) (hl : last < cur.length)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur a last)) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 (if leftmost then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 stkLen),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 1#64,
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 154
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 (if leftmost then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 stkLen),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  have hs_pos := E.elemSize_pos
  prog_enter
  prog_pure_n 4
  dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [bv64_mul_ofNat_comm]
  have hLoop : ∀ rem k, rem = E.elemSize - k → k < E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur a last k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 155
          [.int .w64 (BitVec.ofNat 64 last),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last + k)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize - k)),
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 (if leftmost then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 stkLen),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a + k)),
           .int .w64 esPtr,
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero => intro k hrem hk; omega
    | succ r ih =>
      intro k hrem hk
      prog_enter
      have hOffA : E.elemSize * a + k < (rowsBytesSwapPrefix E cur a last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * a + k < E.elemSize * a + E.elemSize := by omega
          _ = E.elemSize * (a + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      have hOffL : E.elemSize * last + k < (rowsBytesSwapPrefix E cur a last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * last + k < E.elemSize * last + E.elemSize := by omega
          _ = E.elemSize * (last + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      refine wpOps_load_rows_u8 (off := E.elemSize * a + k) rfl hOffA (Entails.refl _) ?_
      refine wpOps_load_rows_u8 (off := E.elemSize * last + k) rfl hOffL (Entails.refl _) ?_
      prog_pure_n 4
      refine wpOps_store_rows_u8 (off := E.elemSize * last + k)
        (b := (rowsBytesSwapPrefix E cur a last k)[E.elemSize * a + k]'hOffA)
        rfl rfl hOffL (Entails.refl _) ?_
      prog_pure_n 2
      have hOffA' : E.elemSize * a + k <
          ((rowsBytesSwapPrefix E cur a last k).set (E.elemSize * last + k)
            ((rowsBytesSwapPrefix E cur a last k)[E.elemSize * a + k]'hOffA)).length := by
        simpa using hOffA
      refine wpOps_store_rows_u8 (off := E.elemSize * a + k)
        (b := (rowsBytesSwapPrefix E cur a last k)[E.elemSize * last + k]'hOffL)
        rfl rfl hOffA' (Entails.refl _) ?_
      refine Entails.trans (sepConj_mono
        (by rw [ptsTo_swap_byte_step_ji E esPtr cur ha hl hk]; exact Entails.refl _)
        (Entails.refl _)) ?_
      prog_steps_block
      cases r with
      | zero =>
        have h1 : BitVec.ofNat 64 (E.elemSize - k) = 1#64 := by
          rw [show E.elemSize - k = 1 by omega]
        simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hk1 : k + 1 = E.elemSize := by omega
        rw [hk1, rowsBytesSwapPrefix_full]
        prog_enter
        prog_pure_n 1
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hCont
      | succ r' =>
        have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - k) (by omega) (by omega)
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hSub : BitVec.ofNat 64 (E.elemSize - k) - 1#64 = BitVec.ofNat 64 (E.elemSize - (k + 1)) := by
          rw [qsort_bv64_sub_one (by omega), show E.elemSize - k - 1 = E.elemSize - (k + 1) by omega]
        rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
        exact ih (k + 1) (by omega) (by omega)
  have h0 := hLoop E.elemSize 0 (by omega) hs_pos
  rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
  exact h0

/-- Blocks `192..195`: `alreadyPartitioned = false` final pivot swap `listSwap cur a last`
    (with `last * elemSize` already computed), reloading `stkLen`, `b`, `leftmost` and
    exiting to block `196` with `w22 = 0#64`. -/
private theorem qsort_final_swap_192_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b last stkLen : Nat} {leftmost : Bool}
    (ha : a < cur.length) (hl : last < cur.length)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur a last)) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 (if leftmost then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 stkLen),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 192
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 (E.elemSize * last)),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr] := by
  have hs_pos := E.elemSize_pos
  prog_enter
  prog_pure_n 1; prog_load; prog_pure_n 3
  dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hLoop : ∀ rem k, rem = E.elemSize - k → k < E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur a last k) ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 193
          [.int .w64 (BitVec.ofNat 64 last),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last + k)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize - k)),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a + k)),
           .int .w64 esPtr,
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero => intro k hrem hk; omega
    | succ r ih =>
      intro k hrem hk
      prog_enter
      have hOffA : E.elemSize * a + k < (rowsBytesSwapPrefix E cur a last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * a + k < E.elemSize * a + E.elemSize := by omega
          _ = E.elemSize * (a + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      have hOffL : E.elemSize * last + k < (rowsBytesSwapPrefix E cur a last k).length := by
        rw [rowsBytesSwapPrefix_length]
        calc E.elemSize * last + k < E.elemSize * last + E.elemSize := by omega
          _ = E.elemSize * (last + 1) := (Nat.mul_succ _ _).symm
          _ ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
      refine wpOps_load_rows_u8 (off := E.elemSize * a + k) rfl hOffA (Entails.refl _) ?_
      refine wpOps_load_rows_u8 (off := E.elemSize * last + k) rfl hOffL (Entails.refl _) ?_
      prog_pure_n 4
      refine wpOps_store_rows_u8 (off := E.elemSize * last + k)
        (b := (rowsBytesSwapPrefix E cur a last k)[E.elemSize * a + k]'hOffA)
        rfl rfl hOffL (Entails.refl _) ?_
      prog_pure_n 2
      have hOffA' : E.elemSize * a + k <
          ((rowsBytesSwapPrefix E cur a last k).set (E.elemSize * last + k)
            ((rowsBytesSwapPrefix E cur a last k)[E.elemSize * a + k]'hOffA)).length := by
        simpa using hOffA
      refine wpOps_store_rows_u8 (off := E.elemSize * a + k)
        (b := (rowsBytesSwapPrefix E cur a last k)[E.elemSize * last + k]'hOffL)
        rfl rfl hOffA' (Entails.refl _) ?_
      refine Entails.trans (sepConj_mono
        (by rw [ptsTo_swap_byte_step_ji E esPtr cur ha hl hk]; exact Entails.refl _)
        (Entails.refl _)) ?_
      prog_steps_block
      cases r with
      | zero =>
        have h1 : BitVec.ofNat 64 (E.elemSize - k) = 1#64 := by
          rw [show E.elemSize - k = 1 by omega]
        simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hk1 : k + 1 = E.elemSize := by omega
        rw [hk1, rowsBytesSwapPrefix_full]
        prog_enter
        prog_pure_n 1
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine qsort_enter_blk E (k := 195) (by rw [qsortBodyFn_block_lt (by omega)]; rfl) ?_
        dsimp only [List.reverse]
        prog_pure_n 1; prog_load
        prog_pure_n 1; prog_load
        prog_pure_n 1; prog_load
        prog_pure_n 1
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hLm : (if leftmost then 1#32 else 0#32).zeroExtend 64 =
            (if leftmost then 1#64 else 0#64) := by cases leftmost <;> decide
        rw [hLm]
        exact hCont
      | succ r' =>
        have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - k) (by omega) (by omega)
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hSub : BitVec.ofNat 64 (E.elemSize - k) - 1#64 = BitVec.ofNat 64 (E.elemSize - (k + 1)) := by
          rw [qsort_bv64_sub_one (by omega), show E.elemSize - k - 1 = E.elemSize - (k + 1) by omega]
        rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
        exact ih (k + 1) (by omega) (by omega)
  have h0 := hLoop E.elemSize 0 (by omega) hs_pos
  rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
  exact h0

/-- Blocks `190..195`: `alreadyPartitioned = false` final pivot swap starting at block `190`. -/
private theorem qsort_final_swap_190_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b last stkLen : Nat} {leftmost : Bool}
    (ha : a < cur.length) (hl : last < cur.length)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCont : (ptsTo esPtr .full (E.rowsBytes (listSwap cur a last)) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 (if leftmost then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 stkLen),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 190
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr] := by
  have hs_ne : BitVec.ofNat 64 E.elemSize ≠ 0#64 :=
    qsort_bv64_ofNat_ne_zero E.elemSize_pos hs_lt64
  prog_enter
  prog_steps_block
  simp only [beq_iff_eq, hs_ne, ↓reduceIte]
  prog_enter
  prog_pure_n 1
  dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [bv64_mul_ofNat_comm]
  exact qsort_final_swap_192_wp E ha hl hs_lt64 hCont

/-! ## 3. Main BlockQuicksort Outer Loop (`157..159`, `158` → `172..186` → `190/192` → `196`) -/

/-- Shared post-partition stack & array ownership passed to block `196`. -/
private def PartBlockPostOwn {α : Type} (E : QsortElem α)
    (esPtr cmpAddr sp1 : BitVec 64) (cmpRes : SepProp)
    (cur' : List α) (a b stkLen : Nat) (leftmost : Bool) (F : SepProp) : SepProp :=
  ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
    ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
    ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
    ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
    ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
    ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
    ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
    ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
    ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
    ptsToUninit (sp1 + 0xa0#64) 24 ∗
    ptsToUninit (sp1 + 0xb8#64) 8 ∗
    ptsToUninit (sp1 + 0xc0#64) 16 ∗
    ptsToUninit (sp1 + 0x900#64) 256 ∗ F

private theorem PartBlockPostOwn_nonvacuous {α : Type} (E : QsortElem α)
    (esPtr cmpAddr sp1 : BitVec 64) (cmpRes : SepProp)
    (cur' : List α) (a b stkLen : Nat) (leftmost : Bool) (F : SepProp) :
    (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
      ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
      ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
      ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
      ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
      ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
      ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
      ptsToUninit (sp1 + 0xa0#64) 24 ∗
      ptsToUninit (sp1 + 0xb8#64) 8 ∗
      ptsToUninit (sp1 + 0xc0#64) 16 ∗
      ptsToUninit (sp1 + 0x900#64) 256 ∗ F) ⊢
      PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes cur' a b stkLen leftmost F :=
  Entails.refl _

set_option maxHeartbeats 800000 in
/-- Blocks `159..186` + `190..195`: main BlockQuicksort outer loop (`first ≤ last`),
    terminating by strong induction on `rem = last + 1 - first` and exiting at block `196`
    with `alreadyPartitioned = false`. -/
private theorem qsort_blockLoop_159_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur0 : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b stkLen : Nat} {leftmost : Bool}
    (hb_lt64 : b < 2 ^ 64)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64)
    (hCont196 : ∀ (cur' : List α) (pivotIdx : Nat),
      a ≤ pivotIdx → pivotIdx < b →
      SlicePerm cur0 cur' a b →
      PivotPartitioned E cur' a b pivotIdx →
      PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes cur' a b stkLen leftmost F ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
          [.int .w64 (BitVec.ofNat 64 pivotIdx),
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 (if leftmost then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 stkLen),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 0#64,
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    ∀ (rem : Nat) (cur : List α) (baseL first last baseR sL cntL sR cntR : Nat)
      (valsL valsR : List (BitVec 8)),
      rem = last + 1 - first →
      first ≤ last →
      SlicePerm cur0 cur a b →
      cur.Perm rows →
      (cntL = 0 ∨ cntR = 0) →
      (cntL = 0 → baseL = first ∧ sL = 0 ∧ valsL = []) →
      (cntR = 0 → baseR = last ∧ sR = 0 ∧ valsR = []) →
      BlockPartInv E piv a b cur baseL first last baseR sL cntL sR cntR valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          SpillSlotsUninit sp1 ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗
          ptsToUninit (sp1 + 0x940#64) 64 ∗
          ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 159
          [.int .w64 (BitVec.ofNat 64 last),
           .int .w64 (BitVec.ofNat 64 baseR),
           .int .w64 (BitVec.ofNat 64 baseL),
           .int .w64 (BitVec.ofNat 64 sL),
           .int .w64 (BitVec.ofNat 64 sR),
           .int .w64 (BitVec.ofNat 64 first),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (sp1 + 0x900#64),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 cntR)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro cur baseL first last baseR sL cntL sR cntR valsL valsR
      hrem hfl hSp0 hPerm hOneZ hZL hZR hInv
    have hs_pos := E.elemSize_pos
    have hs_ne : BitVec.ofNat 64 E.elemSize ≠ 0#64 := qsort_bv64_ofNat_ne_zero hs_pos hs_lt64
    have hLenCur : cur.length = rows.length := hPerm.length_eq
    have hbndCur : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLenCur]; exact hbnd
    have hBnds := hInv.bounds
    have hLenB := hInv.len_b
    have hBufL := hInv.bufL_len
    have hBufR := hInv.bufR_len
    -- Compute exact Nat values of `lSize` and `rSize`
    let halfOrFull := if cntR = 0 then rem / 2 else rem
    let lSize := if cntL = 0 then min halfOrFull 64 else 0
    let rSize := if cntR = 0 then min (rem - lSize) 64 else 0
    have hlSize_le : lSize ≤ 64 := by dsimp only [lSize]; split <;> omega
    have hrSize_le : rSize ≤ 64 := by dsimp only [rSize]; split <;> omega
    have hSum_le : lSize + rSize ≤ rem := by
      dsimp only [lSize, rSize, halfOrFull]
      by_cases hl : cntL = 0 <;> by_cases hr : cntR = 0 <;> simp only [hl, hr, ↓reduceIte]
      · have h1 : min (rem / 2) 64 ≤ rem / 2 := Nat.min_le_left _ _
        have h2 : min (rem - min (rem / 2) 64) 64 ≤ rem - min (rem / 2) 64 := Nat.min_le_left _ _
        omega
      · have h1 : min rem 64 ≤ rem := Nat.min_le_left _ _
        omega
      · have h2 : min (rem - 0) 64 ≤ rem - 0 := Nat.min_le_left _ _
        omega
      · omega
    have hSum_pos : 1 ≤ lSize + rSize := by
      have hRemPos : 1 ≤ rem := by omega
      dsimp only [lSize, rSize, halfOrFull]
      rcases hOneZ with h | h
      · by_cases hr : cntR = 0
        · simp only [h, hr, ↓reduceIte]
          have h1 : min (rem / 2) 64 ≤ rem / 2 := Nat.min_le_left _ _
          have h2 : 1 ≤ rem - min (rem / 2) 64 := by omega
          have h3 : 1 ≤ min (rem - min (rem / 2) 64) 64 := Nat.le_min.mpr ⟨h2, by omega⟩
          omega
        · simp only [h, hr, ↓reduceIte]
          have h3 : 1 ≤ min rem 64 := Nat.le_min.mpr ⟨hRemPos, by omega⟩
          omega
      · by_cases hl : cntL = 0
        · simp only [h, hl, ↓reduceIte]
          have h1 : min (rem / 2) 64 ≤ rem / 2 := Nat.min_le_left _ _
          have h2 : 1 ≤ rem - min (rem / 2) 64 := by omega
          have h3 : 1 ≤ min (rem - min (rem / 2) 64) 64 := Nat.le_min.mpr ⟨h2, by omega⟩
          omega
        · simp only [h, hl, ↓reduceIte, Nat.sub_zero, Nat.zero_add]
          exact Nat.le_min.mpr ⟨hRemPos, by omega⟩
    -- Split SpillSlotsUninit into 6 x 8B slots before entering block 159
    refine Entails.trans (show _ ⊢
        ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
        ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
        ptsToUninit (sp1 + 0xa0#64) 8 ∗ ptsToUninit (sp1 + 0xa8#64) 8 ∗
        ptsToUninit (sp1 + 0xb0#64) 8 ∗ ptsToUninit (sp1 + 0xb8#64) 8 ∗
        ptsToUninit (sp1 + 0xc0#64) 8 ∗ ptsToUninit (sp1 + 0xc8#64) 8 ∗
        OffBufOwn (sp1 + 0x900#64) valsL ∗ OffBufOwn (sp1 + 0x980#64) valsR ∗
        ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F by
      rw [spillSlotsUninit_split]; sep_perm) ?_
    prog_enter
    prog_steps_block
    -- Normalize the bitvector expressions for `lSize` and `rSize`
    have hRemBv : BitVec.ofNat 64 last - BitVec.ofNat 64 first + 1#64 = BitVec.ofNat 64 rem := by
      have hSub : BitVec.ofNat 64 last - BitVec.ofNat 64 first = BitVec.ofNat 64 (last - first) := by
        rw [show BitVec.ofNat 64 last = BitVec.ofNat 64 (last - first) + BitVec.ofNat 64 first by
          rw [← BitVec.ofNat_add, Nat.sub_add_cancel hfl]]
        bv_omega
      rw [hSub, qsort_bv64_add_one, show last - first + 1 = rem by omega]
    have hShiftBv : (BitVec.ofNat 64 rem >>>
        ((BitVec.zeroExtend 64 (if (BitVec.ofNat 64 cntR != 0#64) = true then 0#32 else 1#32)).toNat % 64)) =
        BitVec.ofNat 64 halfOrFull := by
      by_cases hcr : cntR = 0
      · subst hcr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, halfOrFull]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show rem / 2 < 2 ^ 64 by omega),
              Nat.shiftRight_eq_div_pow]
      · have hne : BitVec.ofNat 64 cntR ≠ 0#64 := qsort_bv64_ofNat_ne_zero (by omega) (by omega)
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, hcr, halfOrFull]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
    have hLSizeBv :
        (if (BitVec.ofNat 64 cntL == 0#64) = true then
          if (BitVec.ofNat 64 halfOrFull).ult 64#64 = true then BitVec.ofNat 64 halfOrFull else 64#64
        else 0#64) = BitVec.ofNat 64 lSize := by
      by_cases hcl : cntL = 0
      · subst hcl
        simp only [beq_self_eq_true, ↓reduceIte, lSize]
        by_cases h64 : halfOrFull < 64
        · have hlt : (BitVec.ofNat 64 halfOrFull).ult 64#64 = true :=
            (bv64_ult_bool_ofNat_iff (show halfOrFull < 2 ^ 64 by dsimp only [halfOrFull]; split <;> omega)
              (by decide)).mpr h64
          simp [hlt, Nat.min_eq_left (by omega : halfOrFull ≤ 64)]
        · have hnlt : (BitVec.ofNat 64 halfOrFull).ult 64#64 = false := by
            cases h : (BitVec.ofNat 64 halfOrFull).ult 64#64
            · rfl
            · exfalso
              exact h64 ((bv64_ult_bool_ofNat_iff
                (show halfOrFull < 2 ^ 64 by dsimp only [halfOrFull]; split <;> omega) (by decide)).mp h)
          simp [hnlt, Nat.min_eq_right (by omega : 64 ≤ halfOrFull)]
      · have hne : BitVec.ofNat 64 cntL ≠ 0#64 := qsort_bv64_ofNat_ne_zero (by omega) (by omega)
        simp [beq_iff_eq, hne, hcl, lSize]
    have hRSizeBv :
        (if (BitVec.ofNat 64 cntR == 0#64) = true then
          if (BitVec.ofNat 64 rem - BitVec.ofNat 64 lSize).ult 64#64 = true then
            BitVec.ofNat 64 rem - BitVec.ofNat 64 lSize
          else 64#64
        else 0#64) = BitVec.ofNat 64 rSize := by
      have hSub : BitVec.ofNat 64 rem - BitVec.ofNat 64 lSize = BitVec.ofNat 64 (rem - lSize) := by
        rw [show BitVec.ofNat 64 rem = BitVec.ofNat 64 (rem - lSize) + BitVec.ofNat 64 lSize by
          rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]]
        bv_omega
      rw [hSub]
      by_cases hcr : cntR = 0
      · subst hcr
        simp only [beq_self_eq_true, ↓reduceIte, rSize]
        by_cases h64 : rem - lSize < 64
        · have hlt : (BitVec.ofNat 64 (rem - lSize)).ult 64#64 = true :=
            (bv64_ult_bool_ofNat_iff (show rem - lSize < 2 ^ 64 by omega) (by decide)).mpr h64
          simp [hlt, Nat.min_eq_left (by omega : rem - lSize ≤ 64)]
        · have hnlt : (BitVec.ofNat 64 (rem - lSize)).ult 64#64 = false := by
            cases h : (BitVec.ofNat 64 (rem - lSize)).ult 64#64
            · rfl
            · exfalso
              exact h64 ((bv64_ult_bool_ofNat_iff (show rem - lSize < 2 ^ 64 by omega) (by decide)).mp h)
          simp [hnlt, Nat.min_eq_right (by omega : 64 ≤ rem - lSize)]
      · have hne : BitVec.ofNat 64 cntR ≠ 0#64 := qsort_bv64_ofNat_ne_zero (by omega) (by omega)
        simp [beq_iff_eq, hne, hcr, rSize]
    rw [hRemBv, hShiftBv, hLSizeBv, hRSizeBv]
    -- Shared continuation at block 162 (after optional left scan)
    have hAt162 : ∀ (cntL1 : Nat) (valsL1 : List (BitVec 8)),
        cntL1 + sL ≤ valsL1.length → valsL1.length ≤ 64 →
        (cntL1 = 0 → sL = 0) →
        BlockPartInv E piv a b cur baseL (first + lSize) last baseR
          sL cntL1 sR cntR valsL1 valsR →
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
            ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
            ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
            ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
            ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
            ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
            ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
            ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
            ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
            ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
            ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
            ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
            ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
            ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
            OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR ∗
            ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 162
            [.int .w64 (BitVec.ofNat 64 rSize),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 lSize),
             .int .w64 (BitVec.ofNat 64 cntL1),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
             .int .w64 (BitVec.ofNat 64 cntR)] := by
      intro cntL1 valsL1 hCL1_len hVL1_64 hZL1 hInv1
      -- Shared continuation at block 165 (after optional right scan)
      have hAt165 : ∀ (cntR1 : Nat) (valsR1 : List (BitVec 8)),
          cntR1 + sR ≤ valsR1.length → valsR1.length ≤ 64 →
          (cntR1 = 0 → sR = 0) →
          BlockPartInv E piv a b cur baseL (first + lSize) (last - rSize) baseR
            sL cntL1 sR cntR1 valsL1 valsR1 →
          (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
              ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
              ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
              ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
              ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
              ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
              ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
              ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
              ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
              ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
              ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
              ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
              ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
              ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
              ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
              OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
              ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F) ⊢
            QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 165
              [.int .w64 (BitVec.ofNat 64 rSize),
               .int .w64 (BitVec.ofNat 64 lSize),
               .int .w64 (BitVec.ofNat 64 cntL1),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
               .int .w64 (BitVec.ofNat 64 cntR1)] := by
        intro cntR1 valsR1 hCR1_len hVR1_64 hZR1 hInv2
        let num := min cntL1 cntR1
        -- Shared continuation at block 158 (after pair swap or num = 0)
        have hAt158 : ∀ (cur' : List α),
            SlicePerm cur cur' a b →
            BlockPartInv E piv a b cur' baseL (first + lSize) (last - rSize) baseR
              (sL + num) (cntL1 - num) (sR + num) (cntR1 - num) valsL1 valsR1 →
            (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F) ⊢
              QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 158
                [.int .w64 (BitVec.ofNat 64 last),
                 .int .w64 (BitVec.ofNat 64 baseR),
                 .int .w64 (BitVec.ofNat 64 baseL),
                 .int .w64 (BitVec.ofNat 64 num),
                 .int .w64 (BitVec.ofNat 64 sL),
                 .int .w64 (BitVec.ofNat 64 sR),
                 .int .w64 (BitVec.ofNat 64 rSize),
                 .int .w64 (BitVec.ofNat 64 E.elemSize),
                 .int .w64 (BitVec.ofNat 64 lSize),
                 .int .w64 (sp1 + 0x900#64),
                 .int .w64 (BitVec.ofNat 64 cntL1),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
                 .int .w64 esPtr,
                 .int .w64 (BitVec.ofNat 64 cntR1)] := by
          intro cur' hSp hInv3
          have hSp0' : SlicePerm cur0 cur' a b := hSp0.trans hSp
          have hPerm' : cur'.Perm rows := hSp.1.trans hPerm
          prog_enter
          prog_pure_n 1
          prog_load
          prog_steps_block
          -- Normalize all updated indices in block 158
          let first' := first + lSize
          let last' := last - rSize
          let cntL' := cntL1 - num
          let cntR' := cntR1 - num
          let sL' := if cntL' = 0 then 0 else sL + num
          let baseL' := if cntL' = 0 then first' else baseL
          let sR' := if cntR' = 0 then 0 else sR + num
          let baseR' := if cntR' = 0 then last' else baseR
          have hSubCL : BitVec.ofNat 64 cntL1 - BitVec.ofNat 64 num = BitVec.ofNat 64 cntL' := by
            rw [show BitVec.ofNat 64 cntL1 = BitVec.ofNat 64 cntL' + BitVec.ofNat 64 num by
              rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.min_le_left _ _)]]
            bv_omega
          have hSubCR : BitVec.ofNat 64 cntR1 - BitVec.ofNat 64 num = BitVec.ofNat 64 cntR' := by
            rw [show BitVec.ofNat 64 cntR1 = BitVec.ofNat 64 cntR' + BitVec.ofNat 64 num by
              rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.min_le_right _ _)]]
            bv_omega
          have hSubLast : BitVec.ofNat 64 last - BitVec.ofNat 64 rSize = BitVec.ofNat 64 last' := by
            rw [show BitVec.ofNat 64 last = BitVec.ofNat 64 last' + BitVec.ofNat 64 rSize by
              rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]]
            bv_omega
          have hAddFirst : BitVec.ofNat 64 lSize + BitVec.ofNat 64 first = BitVec.ofNat 64 first' := by
            rw [← BitVec.ofNat_add, Nat.add_comm]
          have hAddSL : BitVec.ofNat 64 num + BitVec.ofNat 64 sL = BitVec.ofNat 64 (sL + num) := by
            rw [← BitVec.ofNat_add, Nat.add_comm]
          have hAddSR : BitVec.ofNat 64 num + BitVec.ofNat 64 sR = BitVec.ofNat 64 (sR + num) := by
            rw [← BitVec.ofNat_add, Nat.add_comm]
          have hEqCL : (BitVec.ofNat 64 cntL1 == BitVec.ofNat 64 num) = decide (cntL' = 0) := by
            by_cases hc : cntL' = 0
            · have heq : cntL1 = num := by omega
              simp [hc, heq]
            · simp only [hc, decide_false, beq_eq_false_iff_ne]
              intro heq
              have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cntL1 < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show num < 2 ^ 64 by omega)] at this
              omega
          have hEqCR : (BitVec.ofNat 64 cntR' == 0#64) = decide (cntR' = 0) := by
            by_cases hc : cntR' = 0
            · simp [hc]
            · have hne := qsort_bv64_ofNat_ne_zero (n := cntR') (by omega) (by omega)
              simp [hc, hne]
          have hSL' : (if decide (cntL' = 0) = true then 0#64 else BitVec.ofNat 64 (sL + num)) =
              BitVec.ofNat 64 sL' := by
            dsimp only [sL']; by_cases h : cntL' = 0 <;> simp [h]
          have hBaseL' : (if decide (cntL' = 0) = true then BitVec.ofNat 64 first' else BitVec.ofNat 64 baseL) =
              BitVec.ofNat 64 baseL' := by
            dsimp only [baseL']; by_cases h : cntL' = 0 <;> simp [h]
          have hSR' : (if decide (cntR' = 0) = true then 0#64 else BitVec.ofNat 64 (sR + num)) =
              BitVec.ofNat 64 sR' := by
            dsimp only [sR']; by_cases h : cntR' = 0 <;> simp [h]
          have hBaseR' : (if decide (cntR' = 0) = true then BitVec.ofNat 64 last' else BitVec.ofNat 64 baseR) =
              BitVec.ofNat 64 baseR' := by
            dsimp only [baseR']; by_cases h : cntR' = 0 <;> simp [h]
          rw [hSubCL, hSubCR, hSubLast, hAddFirst, hAddSL, hAddSR, hEqCL, hEqCR,
              hSL', hBaseL', hSR', hBaseR']
          -- Build `BlockPartInv` for both cleanup (keeping `valsL1`, `valsR1`) and loop (resetting empty bufs)
          let valsL' := if cntL' = 0 then [] else valsL1
          let valsR' := if cntR' = 0 then [] else valsR1
          have hInvL : BlockPartInv E piv a b cur' baseL' first' last' baseR
              sL' cntL' (sR + num) cntR' valsL' valsR1 := by
            by_cases hcL : cntL' = 0
            · dsimp only [baseL', sL', valsL']
              simp only [hcL, ↓reduceIte]
              have h3 : BlockPartInv E piv a b cur' baseL first' last' baseR
                  (sL + num) 0 (sR + num) cntR' valsL1 valsR1 := by
                dsimp only [first', last', cntR']
                rw [← hcL]
                exact hInv3
              exact h3.reset_left
            · dsimp only [baseL', sL', valsL']
              simp only [hcL, ↓reduceIte]
              exact hInv3
          have hInvR : BlockPartInv E piv a b cur' baseL' first' last' baseR'
              sL' cntL' sR' cntR' valsL' valsR' := by
            by_cases hcR : cntR' = 0
            · dsimp only [baseR', sR', valsR']
              simp only [hcR, ↓reduceIte]
              have h3 : BlockPartInv E piv a b cur' baseL' first' last' baseR
                  sL' cntL' (sR + num) 0 valsL' valsR1 := by
                rw [← hcR]
                exact hInvL
              exact h3.reset_right
            · dsimp only [baseR', sR', valsR']
              simp only [hcR, ↓reduceIte]
              exact hInvL
          -- Keep `sL + num` / `sR + num` & `valsL1` / `valsR1` intact for cleanup path (`172`),
          -- matching block `158`'s branch to `172` (which passes un-reset `sL + num`, `sR + num`).
          have hInvKeep : BlockPartInv E piv a b cur' baseL' first' last' baseR'
              (sL + num) cntL' (sR + num) cntR' valsL1 valsR1 := {
            len_b := hInvR.len_b
            piv_eq := hInvR.piv_eq
            bounds := hInvR.bounds
            baseL_le := hInvR.baseL_le
            bufL_len := hInv3.bufL_len
            bufR_len := hInv3.bufR_len
            incL := fun u v hu hv huv hvlt => by
              have hcL : cntL' ≠ 0 := by omega
              have hSL_eq : sL' = sL + num := by dsimp only [sL']; simp [hcL]
              have hVL_eq : valsL' = valsL1 := by dsimp only [valsL']; simp [hcL]
              have := hInvR.incL u v (by rw [hSL_eq, hVL_eq]; exact hu)
                (by rw [hSL_eq, hVL_eq]; exact hv) huv hvlt
              simpa [hSL_eq, hVL_eq] using this
            bndL := fun u hu hult => by
              have hcL : cntL' ≠ 0 := by omega
              have hSL_eq : sL' = sL + num := by dsimp only [sL']; simp [hcL]
              have hVL_eq : valsL' = valsL1 := by dsimp only [valsL']; simp [hcL]
              have := hInvR.bndL u (by rw [hSL_eq, hVL_eq]; exact hu) hult
              simpa [hSL_eq, hVL_eq] using this
            incR := fun u v hu hv huv hvlt => by
              have hcR : cntR' ≠ 0 := by omega
              have hSR_eq : sR' = sR + num := by dsimp only [sR']; simp [hcR]
              have hVR_eq : valsR' = valsR1 := by dsimp only [valsR']; simp [hcR]
              have := hInvR.incR u v (by rw [hSR_eq, hVR_eq]; exact hu)
                (by rw [hSR_eq, hVR_eq]; exact hv) huv hvlt
              simpa [hSR_eq, hVR_eq] using this
            bndR := fun u hu hult => by
              have hcR : cntR' ≠ 0 := by omega
              have hSR_eq : sR' = sR + num := by dsimp only [sR']; simp [hcR]
              have hVR_eq : valsR' = valsR1 := by dsimp only [valsR']; simp [hcR]
              have := hInvR.bndR u (by rw [hSR_eq, hVR_eq]; exact hu) hult
              simpa [hSR_eq, hVR_eq] using this
            left_bad := fun u hu hi hult => by
              have hcL : cntL' ≠ 0 := by omega
              have hSL_eq : sL' = sL + num := by dsimp only [sL']; simp [hcL]
              have hVL_eq : valsL' = valsL1 := by dsimp only [valsL']; simp [hcL]
              have := hInvR.left_bad u (by rw [hSL_eq, hVL_eq]; exact hu)
                (by simpa [hSL_eq, hVL_eq] using hi) hult
              simpa [hSL_eq, hVL_eq] using this
            left_good := fun i hi hai hif hne => by
              by_cases hcL : cntL' = 0
              · exact hInvR.left_good i hi hai hif (fun _ _ h => by omega)
              · have hSL_eq : sL' = sL + num := by dsimp only [sL']; simp [hcL]
                have hVL_eq : valsL' = valsL1 := by dsimp only [valsL']; simp [hcL]
                exact hInvR.left_good i hi hai hif (fun u hu hult => by
                  simpa [hSL_eq, hVL_eq] using hne u (by simpa [hSL_eq, hVL_eq] using hu) hult)
            right_bad := fun u hu hj hult => by
              have hcR : cntR' ≠ 0 := by omega
              have hSR_eq : sR' = sR + num := by dsimp only [sR']; simp [hcR]
              have hVR_eq : valsR' = valsR1 := by dsimp only [valsR']; simp [hcR]
              have := hInvR.right_bad u (by rw [hSR_eq, hVR_eq]; exact hu)
                (by simpa [hSR_eq, hVR_eq] using hj) hult
              simpa [hSR_eq, hVR_eq] using this
            right_good := fun j hj hlj hjb hne => by
              by_cases hcR : cntR' = 0
              · exact hInvR.right_good j hj hlj hjb (fun _ _ h => by omega)
              · have hSR_eq : sR' = sR + num := by dsimp only [sR']; simp [hcR]
                have hVR_eq : valsR' = valsR1 := by dsimp only [valsR']; simp [hcR]
                exact hInvR.right_good j hj hlj hjb (fun u hu hult => by
                  simpa [hSR_eq, hVR_eq] using hne u (by simpa [hSR_eq, hVR_eq] using hu) hult)
          }
          -- Branch: `first' > last'` (cleanup at 172) vs `first' ≤ last'` (loop at 159)
          have hF'_lt64 : first' < 2 ^ 64 := by have := hInvR.bounds; omega
          have hL'_lt64 : last' < 2 ^ 64 := by have := hInvR.bounds; omega
          by_cases hGt : last' < first'
          · have hUlt : (BitVec.ofNat 64 last').ult (BitVec.ofNat 64 first') = true :=
              (bv64_ult_bool_ofNat_iff hL'_lt64 hF'_lt64).mpr hGt
            simp only [hUlt, ↓reduceIte]
            have hEqF : first' = last' + 1 := by have := hInvR.bounds; omega
            rw [hEqF]
            have hInvClean : BlockPartInv E piv a b cur' baseL' (last' + 1) last' baseR'
                (sL + num) cntL' (sR + num) cntR' valsL1 valsR1 := by simpa [hEqF] using hInvKeep
            -- Helper: reclaim 6 spill u64s + both OffBufs right at block 196
            have hReclaimAll :
                (ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                 ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                 ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                 ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                 ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                 ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                 OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                 ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64) ⊢
                  |==> (SpillSlotsUninit sp1 ∗ ptsToUninit (sp1 + 0x900#64) 256) := by
              refine Entails.trans (show _ ⊢
                  (ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                   ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                   ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                   ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                   ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                   ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last)) ∗
                  (OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                   ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64) by sep_perm) ?_
              exact bupd_sep_pair (spill_u64s_bupd_uninit _ _ _ _ _ _ _)
                (offBufs_bupd_uninit_256 sp1 valsL1 valsR1 hVL1_64 hVR1_64)
            refine Entails.trans (by sep_perm)
              (qsort_clean_left_172_wp E (cur := cur') (b := b) (valsL := valsL1) (valsR := valsR1)
              (F :=
                cmpRes ∗
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                ptsToUninit (sp1 + 0x940#64) 64 ∗
                ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
              hs_lt64 (by dsimp only [cntL', cntR', num]; omega)
              hInvClean
              (fun cur'' last'' hSp'' hInv'' => by
                have hB'' := hInv''.bounds
                have hL'' := hInv''.len_b
                refine Entails.trans (by sep_perm)
                  (qsort_final_swap_190_wp E (cur := cur'') (stkLen := stkLen) (leftmost := leftmost)
                    (F :=
                    cmpRes ∗
                    ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                    ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                    ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                    ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                    ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                    ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                    ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                    ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                    ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                    ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                    OffBufOwn (sp1 + 0x900#64) valsL1 ∗
                    OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                    ptsToUninit (sp1 + 0x940#64) 64 ∗
                    ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
                    (by omega) (by omega) hs_lt64 ?_)
                refine bupd_elim_blk196 E (Q := PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes
                    (listSwap cur'' a last'') a b stkLen leftmost F)
                  (by
                    refine Entails.trans (show _ ⊢
                        (ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                         ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                         ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                         ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                         ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                         ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                         OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                         ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64) ∗
                        (ptsTo esPtr .full (E.rowsBytes (listSwap cur'' a last'')) ∗ cmpRes ∗
                         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                         ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                         ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                         ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                         ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                         ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                         ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) by sep_perm) ?_
                    refine Entails.trans (sepConj_mono hReclaimAll (Entails.refl _)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    unfold PartBlockPostOwn SpillSlotsUninit; sep_perm) ?_
                exact hCont196 (listSwap cur'' a last'') last'' hB''.1 hB''.2.2.2.1
                  ((hSp0'.trans hSp'').trans (SlicePerm.of_listSwap (Nat.le_refl a) (by omega)
                    hB''.1 hB''.2.2.2.1 hL''))
                  hInv''.finish_pivotPartitioned)
              (fun hCL'0 hCR'pos => by
                have hInvCR0 : BlockPartInv E piv a b cur' baseL' (last' + 1) ((last' + 1) - 1) baseR'
                    (sL + num) 0 (sR + num) cntR' valsL1 valsR1 := by
                  simpa [hCL'0] using hInvClean
                have hInvCR := hInvCR0.reset_left
                refine Entails.trans (by sep_perm)
                  (qsort_clean_right_181_wp E (cur := cur') (b := b)
                  (valsL := []) (valsR := valsR1)
                  (F :=
                    cmpRes ∗
                    ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                    ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                    ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                    ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                    ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                    ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                    ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                    ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                    ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                    ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                    ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                    ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                    ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                    ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                    OffBufOwn (sp1 + 0x900#64) valsL1 ∗
                    ptsToUninit (sp1 + 0x940#64) 64 ∗
                    ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
                  hs_lt64 hCR'pos hInvCR
                  (fun cur'' last'' hSp'' hInv'' => by
                    have hB'' := hInv''.bounds
                    have hL'' := hInv''.len_b
                    refine Entails.trans (by sep_perm)
                      (qsort_final_swap_192_wp E (cur := cur'') (stkLen := stkLen) (leftmost := leftmost)
                        (F :=
                        cmpRes ∗
                        ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                        ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                        ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                        ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                        ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                        ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                        ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                        ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                        ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                        OffBufOwn (sp1 + 0x900#64) valsL1 ∗
                        OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                        ptsToUninit (sp1 + 0x940#64) 64 ∗
                        ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
                        (by omega) (by omega) hs_lt64 ?_)
                    refine bupd_elim_blk196 E (Q := PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes
                        (listSwap cur'' a last'') a b stkLen leftmost F)
                      (by
                        refine Entails.trans (show _ ⊢
                            (ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                             ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                             ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                             ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                             ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                             ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
                             OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1 ∗
                             ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64) ∗
                            (ptsTo esPtr .full (E.rowsBytes (listSwap cur'' a last'')) ∗ cmpRes ∗
                             ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                             ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                             ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                             ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                             ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                             ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                             ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                             ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) by sep_perm) ?_
                        refine Entails.trans (sepConj_mono hReclaimAll (Entails.refl _)) ?_
                        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                        unfold PartBlockPostOwn SpillSlotsUninit; sep_perm) ?_
                    exact hCont196 (listSwap cur'' a last'') last'' hB''.1 hB''.2.2.2.1
                      ((hSp0'.trans hSp'').trans (SlicePerm.of_listSwap (Nat.le_refl a) (by omega)
                        hB''.1 hB''.2.2.2.1 hL''))
                      hInv''.finish_pivotPartitioned))))
          · have hNotUlt : (BitVec.ofNat 64 last').ult (BitVec.ofNat 64 first') = false := by
              cases h : (BitVec.ofNat 64 last').ult (BitVec.ofNat 64 first')
              · rfl
              · exfalso; exact hGt ((bv64_ult_bool_ofNat_iff hL'_lt64 hF'_lt64).mp h)
            simp only [hNotUlt, Bool.false_eq_true, ↓reduceIte]
            have hResetL : OffBufOwn (sp1 + 0x900#64) valsL1 ⊢ |==> OffBufOwn (sp1 + 0x900#64) valsL' := by
              dsimp only [valsL']
              by_cases hcL : cntL' = 0
              · simp only [hcL, ↓reduceIte]; exact offBufOwn_bupd_reset _ _ hVL1_64
              · simp only [hcL, ↓reduceIte]; exact bupd_intro _
            have hResetR : OffBufOwn (sp1 + 0x980#64) valsR1 ⊢ |==> OffBufOwn (sp1 + 0x980#64) valsR' := by
              dsimp only [valsR']
              by_cases hcR : cntR' = 0
              · simp only [hcR, ↓reduceIte]; exact offBufOwn_bupd_reset _ _ hVR1_64
              · simp only [hcR, ↓reduceIte]; exact bupd_intro _
            refine bupd_elim_blk159 E (Q :=
                ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                SpillSlotsUninit sp1 ∗
                OffBufOwn (sp1 + 0x900#64) valsL' ∗ OffBufOwn (sp1 + 0x980#64) valsR' ∗
                ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
              (by
                refine Entails.trans (show _ ⊢
                    ((ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
                      ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
                      ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
                      ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
                      ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
                      ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last)) ∗
                     (OffBufOwn (sp1 + 0x900#64) valsL1 ∗ OffBufOwn (sp1 + 0x980#64) valsR1)) ∗
                    (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
                     ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                     ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                     ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                     ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                     ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                     ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F) by
                  sep_perm) ?_
                refine Entails.trans (sepConj_mono
                  (bupd_sep_pair (spill_u64s_bupd_uninit _ _ _ _ _ _ _)
                    (bupd_sep_pair hResetL hResetR)) (Entails.refl _)) ?_
                refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                sep_perm) ?_
            exact ih (last' + 1 - first') (by dsimp only [first', last']; omega)
              cur' baseL' first' last' baseR' sL' cntL' sR' cntR' valsL' valsR'
              rfl (by omega) hSp0' hPerm'
              (by dsimp only [cntL', cntR', num]; omega)
              (fun h => by dsimp only [baseL', sL', valsL']; simp [h])
              (fun h => by dsimp only [baseR', sR', valsR']; simp [h])
              hInvR
        -- Step block 165 -> 166 -> 167 -> 158
        prog_enter
        prog_pure_n 1; prog_load
        prog_pure_n 2; prog_load
        prog_pure_n 1; prog_load
        prog_pure_n 2; prog_load
        prog_pure_n 2; prog_load
        prog_pure_n 1; prog_load
        prog_pure_n 3; prog_load
        prog_steps_block
        have hMinBv : (if (BitVec.ofNat 64 cntL1).ult (BitVec.ofNat 64 cntR1) = true then
            BitVec.ofNat 64 cntL1 else BitVec.ofNat 64 cntR1) = BitVec.ofNat 64 num := by
          dsimp only [num]
          by_cases hlt : cntL1 < cntR1
          · have h1 : (BitVec.ofNat 64 cntL1).ult (BitVec.ofNat 64 cntR1) = true :=
              (bv64_ult_bool_ofNat_iff (by omega) (by omega)).mpr hlt
            simp [h1, Nat.min_eq_left (by omega : cntL1 ≤ cntR1)]
          · have h1 : (BitVec.ofNat 64 cntL1).ult (BitVec.ofNat 64 cntR1) = false := by
              cases h : (BitVec.ofNat 64 cntL1).ult (BitVec.ofNat 64 cntR1)
              · rfl
              · exfalso; exact hlt ((bv64_ult_bool_ofNat_iff (by omega) (by omega)).mp h)
            simp [h1, Nat.min_eq_right (by omega : cntR1 ≤ cntL1)]
        rw [hMinBv]
        by_cases hNum0 : num = 0
        · simp only [hNum0, beq_self_eq_true, ↓reduceIte]
          have hInv0' : BlockPartInv E piv a b cur baseL (first + lSize) (last - rSize) baseR
              (sL + 0) (cntL1 - 0) (sR + 0) (cntR1 - 0) valsL1 valsR1 := by simpa using hInv2
          simpa [hNum0] using hAt158 cur (SlicePerm.refl cur a b) (by simpa [hNum0] using hInv0')
        · have hneNum : BitVec.ofNat 64 num ≠ 0#64 :=
            qsort_bv64_ofNat_ne_zero (by omega) (by omega)
          simp only [beq_iff_eq, hneNum, ↓reduceIte]
          prog_enter
          prog_steps_block
          simp only [beq_iff_eq, hs_ne, ↓reduceIte]
          refine Entails.trans (by sep_perm)
            (qsort_pair_swap_167_wp E (cur := cur) (valsL := valsL1) (valsR := valsR1) (F :=
              cmpRes ∗
              ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
              ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
              ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
              ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
              ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
              ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
              ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
              ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
              ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
              ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
              ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
              ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
              ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
              ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
              ptsToUninit (sp1 + 0x940#64) 64 ∗
              ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
              hs_lt64 (by omega) (Nat.min_le_left _ _) (Nat.min_le_right _ _) hInv2
              (fun cur' hSp hInv3 =>
                Entails.trans (by sep_perm) (hAt158 cur' hSp hInv3)))
      -- Step block 162 -> optional right scan 163 -> 165
      prog_enter
      prog_steps_block
      by_cases hr0 : rSize = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        have hInv2 : BlockPartInv E piv a b cur baseL (first + lSize) (last - 0) baseR
            sL cntL1 sR cntR valsL1 valsR := by simpa using hInv1
        simpa [hr0] using hAt165 cntR valsR hBufR.1 hBufR.2 (fun h => (hZR h).2.1) (by simpa [hr0] using hInv2)
      · have hneR : BitVec.ofNat 64 rSize ≠ 0#64 :=
          qsort_bv64_ofNat_ne_zero (by omega) (by omega)
        simp only [beq_iff_eq, hneR, ↓reduceIte]
        have hCntR0 : cntR = 0 := by
          cases cntR with
          | zero => rfl
          | succ c => exfalso; apply hr0; dsimp only [rSize]; simp
        obtain ⟨hBaseR_eq, hsR_eq, hValsR_eq⟩ := hZR hCntR0
        subst hCntR0 baseR hsR_eq hValsR_eq
        refine Entails.trans (by sep_perm)
          (qsort_scan_right_163_wp E (F :=
            ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
            ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
            ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
            ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
            ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
            ptsToU64 (sp1 + 0xa0#64) .full 0#64 ∗
            ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 sL) ∗
            ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 baseL) ∗
            ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
            ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 last) ∗
            OffBufOwn (sp1 + 0x900#64) valsL1 ∗
            ptsToUninit (sp1 + 0x940#64) 64 ∗
            ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
            hPerm hbndCur (by omega) hrSize_le (by omega) hInv1
            (fun cntR1 valsR1 _ hLenR1 h64R1 hInv2 =>
              Entails.trans (by sep_perm)
                (hAt165 cntR1 valsR1 (by omega) h64R1 (fun _ => rfl) hInv2)))
    -- Branch at end of block 159: `lSize == 0` -> 162 vs `lSize > 0` -> 160
    by_cases hl0 : lSize = 0
    · simp only [hl0, beq_self_eq_true, ↓reduceIte]
      have hInv1 : BlockPartInv E piv a b cur baseL (first + 0) last baseR
          sL cntL sR cntR valsL valsR := by simpa using hInv
      have hGoal162 := hAt162 cntL valsL hBufL.1 hBufL.2 (fun h => (hZL h).2.1) (by simpa [hl0] using hInv1)
      simp only [hl0] at hGoal162
      exact Entails.trans (by sep_perm) hGoal162
    · have hneL : BitVec.ofNat 64 lSize ≠ 0#64 :=
        qsort_bv64_ofNat_ne_zero (by omega) (by omega)
      simp only [beq_iff_eq, hneL, ↓reduceIte]
      have hCntL0 : cntL = 0 := by
        cases cntL with
        | zero => rfl
        | succ c => exfalso; apply hl0; dsimp only [lSize]; simp
      obtain ⟨hBaseL_eq, hsL_eq, hValsL_eq⟩ := hZL hCntL0
      subst hCntL0 baseL hsL_eq hValsL_eq
      refine Entails.trans (by sep_perm)
        (qsort_scan_left_160_wp E (F :=
          ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 sR) ∗
          ptsToU64 (sp1 + 0xa8#64) .full 0#64 ∗
          ptsToU64 (sp1 + 0xb0#64) .full (BitVec.ofNat 64 first) ∗
          ptsToU64 (sp1 + 0xb8#64) .full (BitVec.ofNat 64 first) ∗
          ptsToU64 (sp1 + 0xc0#64) .full (BitVec.ofNat 64 baseR) ∗
          ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 last) ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗
          ptsToUninit (sp1 + 0x940#64) 64 ∗
          ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
          hPerm hbndCur (by omega) hlSize_le (by omega) hInv
          (fun cntL1 valsL1 _ hLenL1 h64L1 hInv1 =>
            Entails.trans (by sep_perm)
              (hAt162 cntL1 valsL1 (by omega) h64L1 (fun _ => rfl) hInv1)))

/-! ## 4. Top-Level Region 4 Theorem (`qsort_partitionBlock_wp`) -/

set_option maxHeartbeats 800000 in
/-- **Region 4 (BlockQuicksort Partition)**: enters at block `125` (`0x860`) with pivot index
    `pivIdx ∈ [a, b)` and exits uniformly at post-partition block `196` (`0xcf0`) with:
    - `a ≤ pivotIdx ∧ pivotIdx < b`
    - `SlicePerm cur cur' a b`
    - `PivotPartitioned E cur' a b pivotIdx`
    - `alreadyPartitioned : Bool` matching register `w22` (`1#64` / `0#64`)
    - Full reclamation of all scratch & offset-buffer stack slots (`0xa0` 24B, `0xb8` 8B,
      `0xc0` 16B, `0x900` 256B). -/
public theorem qsort_partitionBlock_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b pivIdx stkLen : Nat} {leftmost : Bool}
    (hPerm : cur.Perm rows)
    (haPiv : a ≤ pivIdx) (hPivB : pivIdx < b) (hbLen : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64)
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont196 : ∀ (cur' : List α) (pivotIdx : Nat) (alreadyPartitioned : Bool),
      a ≤ pivotIdx → pivotIdx < b →
      SlicePerm cur cur' a b →
      PivotPartitioned E cur' a b pivotIdx →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
          ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          ptsToUninit (sp1 + 0xa0#64) 24 ∗
          ptsToUninit (sp1 + 0xb8#64) 8 ∗
          ptsToUninit (sp1 + 0xc0#64) 16 ∗
          ptsToUninit (sp1 + 0x900#64) 256 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 196
          [.int .w64 (BitVec.ofNat 64 pivotIdx),
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 (if leftmost then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 stkLen),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (if alreadyPartitioned then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
        ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
        ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
        ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
        ptsToUninit (sp1 + 0xa0#64) 24 ∗
        ptsToUninit (sp1 + 0xb8#64) 8 ∗
        ptsToUninit (sp1 + 0xc0#64) 8 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToUninit (sp1 + 0x900#64) 256 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 125
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 (E.elemSize * pivIdx)),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  have hs_pos := E.elemSize_pos
  have hs_ne : BitVec.ofNat 64 E.elemSize ≠ 0#64 := qsort_bv64_ofNat_ne_zero hs_pos hs_lt64
  have ha_lt : a < cur.length := by omega
  have hpiv_lt : pivIdx < cur.length := by omega
  have hb_lt64 : b < 2 ^ 64 := by omega
  have hbndRows : esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64 := by
    rw [← hPerm.length_eq]; exact hbnd
  -- Step 1: Block 125 -> 126 -> 127 (swap cur[a] and cur[pivIdx]) -> 128
  prog_enter
  prog_steps_block
  simp only [beq_iff_eq, hs_ne, ↓reduceIte]
  rw [bv64_mul_ofNat_comm]
  prog_enter
  prog_pure_n 5
  dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine qsort_swap_127_wp E ha_lt hpiv_lt hs_lt64 ?_
  let cur1 := listSwap cur a pivIdx
  have hLen1 : cur1.length = cur.length := listSwap_length cur a pivIdx
  have hSp1 : SlicePerm cur cur1 a b := SlicePerm.of_listSwap (Nat.le_refl a) (by omega) haPiv hPivB hbLen
  have hPerm1 : cur1.Perm rows := hSp1.1.trans hPerm
  have ha1_lt : a < cur1.length := by omega
  let piv := cur1[a]'ha1_lt
  -- Helper: reclaim `0xc0` (8B uninit) + `0xc8` (u64) into `ptsToUninit (sp1 + 0xc0) 16`
  have hReclaimC8 :
      (ptsToUninit (sp1 + 0xc0#64) 8 ∗
       ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize)) ⊢
        |==> ptsToUninit (sp1 + 0xc0#64) 16 := by
    refine Entails.trans (sepConj_mono (Entails.refl _) (ptsToU64_bupd_uninit _ _)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    rw [ptsToUninit_c0_split]; exact Entails.refl _
  -- Step 2: Block 128 -> initial left scan loop (blocks 129..130)
  prog_enter
  prog_pure_n 3; prog_load; prog_pure_n 8
  dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hBSub1 : BitVec.ofNat 64 b - 1#64 = BitVec.ofNat 64 (b - 1) := qsort_bv64_sub_one (by omega)
  have hA1Ptr : esPtr + (BitVec.ofNat 64 E.elemSize + BitVec.ofNat 64 E.elemSize * BitVec.ofNat 64 a) =
      esPtr + BitVec.ofNat 64 (E.elemSize * (a + 1)) := by
    rw [BitVec.add_comm (BitVec.ofNat 64 E.elemSize), bv64_mul_ofNat, bv64_elem_add_step]
  rw [hBSub1, hA1Ptr]
  -- Initial left scan loop invariant
  have hScanL : ∀ rem t,
      rem = (b - 1) - a - t →
      a + t ≤ b - 1 →
      (∀ i (hi : i < cur1.length), a + 1 ≤ i → i < a + 1 + t → E.le (cur1[i]'hi) piv) →
      (ptsTo esPtr .full (E.rowsBytes cur1) ∗ cmpRes ∗
          ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          ptsToUninit (sp1 + 0xa0#64) 24 ∗
          ptsToUninit (sp1 + 0xb8#64) 8 ∗
          ptsToUninit (sp1 + 0xc0#64) 8 ∗
          ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
          ptsToUninit (sp1 + 0x900#64) 256 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 129
          [.int .w64 (0#64 - BitVec.ofNat 64 t),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + t))),
           .int .w64 (BitVec.ofNat 64 (b - 1 - t)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 1 + t))),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 (b - 1)),
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero =>
      intro t hrem hle hLeftGood
      have hEq : b - 1 - t = a := by omega
      prog_enter
      prog_steps_block
      simp only [hEq, beq_self_eq_true, ↓reduceIte]
      -- Block 141 -> 154 -> 155 -> 156 -> 196 (`alreadyPartitioned = true`, `pivotIdx = b - 1`)
      prog_enter
      prog_steps_block
      simp only [bne_iff_ne, ne_eq, hs_ne, not_false_eq_true, ↓reduceIte]
      have hLm : (if leftmost then 1#32 else 0#32).zeroExtend 64 =
          (if leftmost then 1#64 else 0#64) := by cases leftmost <;> decide
      rw [hLm]
      refine qsort_swap_154_wp E ha1_lt (by omega) hs_lt64 ?_
      refine bupd_elim_blk196 E (Q := PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes
          (listSwap cur1 a (b - 1)) a b stkLen leftmost F)
        (by
          refine Entails.trans (show _ ⊢
              (ptsToUninit (sp1 + 0xc0#64) 8 ∗
               ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize)) ∗
              (ptsTo esPtr .full (E.rowsBytes (listSwap cur1 a (b - 1))) ∗ cmpRes ∗
               ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
               ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
               ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
               ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
               ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
               ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
               ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
               ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
               ptsToUninit (sp1 + 0xa0#64) 24 ∗
               ptsToUninit (sp1 + 0xb8#64) 8 ∗
               ptsToUninit (sp1 + 0x900#64) 256 ∗ F) by sep_perm) ?_
          refine Entails.trans (sepConj_mono hReclaimC8 (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          unfold PartBlockPostOwn; sep_perm) ?_
      have hPart := pivotPartitioned_of_swap_head (E := E) (cur := cur1) (a := a) (b := b) (p := b - 1) (piv := piv)
        (by omega) (by omega) (by omega) (fun _ => rfl)
        (fun i hi hai hil => hLeftGood i hi hai (by omega))
        (fun j _ hlj hjb => by omega)
      have hSpFin : SlicePerm cur (listSwap cur1 a (b - 1)) a b :=
        hSp1.trans (SlicePerm.of_listSwap (Nat.le_refl a) (by omega) (by omega) (by omega) (by omega))
      exact Entails.trans (by unfold PartBlockPostOwn; sep_perm)
        (hCont196 _ (b - 1) true (by omega) (by omega) hSpFin hPart)
    | succ r ih =>
      intro t hrem hle hLeftGood
      have hNe : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (b - 1 - t) := by
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show b - 1 - t < 2 ^ 64 by omega)] at this
        omega
      prog_enter
      prog_steps_block
      simp only [beq_iff_eq, hNe, ↓reduceIte]
      -- Block 130: compare cur1[a + 1 + t] with piv = cur1[a]
      let first := a + 1 + t
      have hFirst_lt : first < cur1.length := by dsimp only [first]; omega
      prog_enter
      prog_pure_n 4
      refine wpOps_qsortCmp E (i := first) (j := a) rfl rfl
        hPerm1 hFirst_lt ha1_lt (by rw [hLen1]; exact hbnd)
        (F := ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
          ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
          ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          ptsToUninit (sp1 + 0xa0#64) 24 ∗
          ptsToUninit (sp1 + 0xb8#64) 8 ∗
          ptsToUninit (sp1 + 0xc0#64) 8 ∗
          ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
          ptsToUninit (sp1 + 0x900#64) 256 ∗ F)
        (by sep_perm) ?_
      intro ret hRet
      prog_steps_block
      have hCond := bv64_and_bit31_ne_zero_iff ret
      rw [hRet] at hCond
      have hNegStep : 0#64 - BitVec.ofNat 64 t - 1#64 = 0#64 - BitVec.ofNat 64 (t + 1) := by
        rw [show BitVec.ofNat 64 (t + 1) = BitVec.ofNat 64 t + 1#64 from (qsort_bv64_add_one t).symm]
        bv_omega
      have hBSubStep : BitVec.ofNat 64 (b - 1 - t) - 1#64 = BitVec.ofNat 64 (b - 1 - (t + 1)) := by
        rw [qsort_bv64_sub_one (by omega), show b - 1 - t - 1 = b - 1 - (t + 1) by omega]
      cases hLt : E.lt (cur1[first]'hFirst_lt) (cur1[a]'ha1_lt)
      · -- `cur1[first] ≥ piv`: exit initial left scan to block 131
        rw [hLt] at hCond
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        have hFirstGe : E.le piv (cur1[first]'hFirst_lt) := E.lt_false_imp_ge hLt
        rw [hNegStep, bv64_elem_ptr_add_step]
        -- Block 131: compute `x22 = first - 1`, check `first - 1 ≥ b - 1` (false since `first < b`)
        prog_enter
        prog_steps_block
        rw [bv64_not_neg_succ]
        have hFMinus1 : BitVec.ofNat 64 t + BitVec.ofNat 64 a = BitVec.ofNat 64 (first - 1) := by
          rw [← BitVec.ofNat_add]; congr 1; dsimp only [first]; omega
        rw [hFMinus1]
        have hNotUge : (BitVec.ofNat 64 (b - 1)).ule (BitVec.ofNat 64 (first - 1)) = false := by
          cases h : (BitVec.ofNat 64 (b - 1)).ule (BitVec.ofNat 64 (first - 1))
          · rfl
          · exfalso
            have hle' : BitVec.ofNat 64 (b - 1) ≤ BitVec.ofNat 64 (first - 1) :=
              BitVec.ule_iff_le.mp h
            rw [bv64_ule_ofNat_iff (by omega) (by dsimp only [first]; omega)] at hle'
            dsimp only [first] at hle'; omega
        simp only [hNotUge, Bool.false_eq_true, ↓reduceIte]
        -- Block 132 -> Initial right scan loop (blocks 133..134)
        prog_enter
        prog_pure_n 2
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [bv64_mul_ofNat]
        have hScanR : ∀ remR last,
            remR = last - (first - 1) →
            first - 1 < last → last < b →
            (∀ j (hj : j < cur1.length), last < j → j < b → E.le piv (cur1[j]'hj)) →
            (ptsTo esPtr .full (E.rowsBytes cur1) ∗ cmpRes ∗
                ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                ptsToUninit (sp1 + 0xa0#64) 24 ∗
                ptsToUninit (sp1 + 0xb8#64) 8 ∗
                ptsToUninit (sp1 + 0xc0#64) 8 ∗
                ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                ptsToUninit (sp1 + 0x900#64) 256 ∗ F) ⊢
              QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 133
                [.int .w64 (BitVec.ofNat 64 last),
                 .int .w64 (0#64 - BitVec.ofNat 64 (t + 1)),
                 .int .w64 (BitVec.ofNat 64 E.elemSize),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first)),
                 .int .w64 (BitVec.ofNat 64 (first - 1)),
                 .int .w64 (BitVec.ofNat 64 a),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last)),
                 .int .w64 esPtr,
                 .int .w64 cmpAddr] := by
          intro remR
          induction remR with
          | zero => intro last hremR hgt; omega
          | succ rR ihR =>
            intro last hremR hgt hlb hRightGood
            have hLast_lt : last < cur1.length := by omega
            prog_enter
            prog_pure_n 6
            refine wpOps_qsortCmp E (i := last) (j := a) rfl rfl
              hPerm1 hLast_lt ha1_lt (by rw [hLen1]; exact hbnd)
              (F := ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                ptsToUninit (sp1 + 0xa0#64) 24 ∗
                ptsToUninit (sp1 + 0xb8#64) 8 ∗
                ptsToUninit (sp1 + 0xc0#64) 8 ∗
                ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                ptsToUninit (sp1 + 0x900#64) 256 ∗ F)
              (by sep_perm) ?_
            intro retR hRetR
            prog_steps_block
            have hCondR := bv64_and_bit31_ne_zero_iff retR
            rw [hRetR] at hCondR
            cases hLtR : E.lt (cur1[last]'hLast_lt) (cur1[a]'ha1_lt)
            · -- `cur1[last] ≥ piv`: go to block 134, decrement `last`
              rw [hLtR] at hCondR
              simp only [hCondR, Bool.false_eq_true, ↓reduceIte]
              have hLastGe : E.le piv (cur1[last]'hLast_lt) := E.lt_false_imp_ge hLtR
              prog_enter
              prog_steps_block
              have hLastSub : BitVec.ofNat 64 last - 1#64 = BitVec.ofNat 64 (last - 1) :=
                qsort_bv64_sub_one (by dsimp only [first] at hgt; omega)
              rw [hLastSub]
              cases rR with
              | zero =>
                -- `last - 1 = first - 1`: exit to block 135 -> 153 -> 154 -> 196 (`alreadyPartitioned = true`)
                have hNotLt : (BitVec.ofNat 64 (first - 1)).ult (BitVec.ofNat 64 (last - 1)) = false := by
                  cases h : (BitVec.ofNat 64 (first - 1)).ult (BitVec.ofNat 64 (last - 1))
                  · rfl
                  · exfalso
                    have hlt := (bv64_ult_bool_ofNat_iff (by dsimp only [first]; omega) (by omega)).mp h
                    omega
                simp only [hNotLt, Bool.false_eq_true, ↓reduceIte]
                prog_enter
                prog_steps_block
                have hUge : (BitVec.ofNat 64 (last - 1)).ule (BitVec.ofNat 64 (first - 1)) = true := by
                  rw [BitVec.ule_iff_le, bv64_ule_ofNat_iff (by omega) (by dsimp only [first]; omega)]
                  omega
                simp only [hUge, ↓reduceIte]
                -- Block 153 -> 154 -> 196
                prog_enter
                prog_steps_block
                simp only [beq_iff_eq, hs_ne, ↓reduceIte]
                have hLm : (if leftmost then 1#32 else 0#32).zeroExtend 64 =
                    (if leftmost then 1#64 else 0#64) := by cases leftmost <;> decide
                rw [hLm]
                refine qsort_swap_154_wp E ha1_lt (by omega) hs_lt64 ?_
                refine bupd_elim_blk196 E (Q := PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes
                    (listSwap cur1 a (last - 1)) a b stkLen leftmost F)
                  (by
                    refine Entails.trans (show _ ⊢
                        (ptsToUninit (sp1 + 0xc0#64) 8 ∗
                         ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize)) ∗
                        (ptsTo esPtr .full (E.rowsBytes (listSwap cur1 a (last - 1))) ∗ cmpRes ∗
                         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                         ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                         ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                         ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                         ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                         ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                         ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                         ptsToUninit (sp1 + 0xa0#64) 24 ∗
                         ptsToUninit (sp1 + 0xb8#64) 8 ∗
                         ptsToUninit (sp1 + 0x900#64) 256 ∗ F) by sep_perm) ?_
                    refine Entails.trans (sepConj_mono hReclaimC8 (Entails.refl _)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    unfold PartBlockPostOwn; sep_perm) ?_
                have hPart := pivotPartitioned_of_swap_head (E := E) (cur := cur1)
                  (a := a) (b := b) (p := last - 1) (piv := piv)
                  (by dsimp only [first] at hremR; omega) (by omega) (by omega) (fun _ => rfl)
                  (fun i hi hai hil => hLeftGood i hi hai (by dsimp only [first] at hremR; omega))
                  (fun j hj hlj hjb => by
                    by_cases hjeq : j = last
                    · subst hjeq; exact hLastGe
                    · exact hRightGood j hj (by omega) hjb)
                have hSpFin : SlicePerm cur (listSwap cur1 a (last - 1)) a b :=
                  hSp1.trans (SlicePerm.of_listSwap (Nat.le_refl a) (by omega)
                    (by dsimp only [first] at hremR; omega) (by omega) (by omega))
                exact Entails.trans (by unfold PartBlockPostOwn; sep_perm)
                  (hCont196 _ (last - 1) true (by dsimp only [first] at hremR; omega)
                    (by omega) hSpFin hPart)
              | succ rR' =>
                have hLt1 : (BitVec.ofNat 64 (first - 1)).ult (BitVec.ofNat 64 (last - 1)) = true :=
                  (bv64_ult_bool_ofNat_iff (by dsimp only [first]; omega) (by omega)).mpr (by omega)
                simp only [hLt1, ↓reduceIte]
                have hPtrStep : (esPtr + BitVec.ofNat 64 (E.elemSize * last)) +
                    (0#64 - BitVec.ofNat 64 E.elemSize) =
                    esPtr + BitVec.ofNat 64 (E.elemSize * (last - 1)) := by
                  rw [qsort_bv64_add_sub_cancel,
                      bv64_elem_ptr_sub_step esPtr E.elemSize last (by dsimp only [first] at hgt; omega)]
                rw [hPtrStep]
                refine Entails.trans (by sep_perm)
                  (ihR (last - 1) (by omega) (by omega) (by omega) (fun j hj hlj hjb => by
                    by_cases hjeq : j = last
                    · subst hjeq; exact hLastGe
                    · exact hRightGood j hj (by omega) hjb))
            · -- `cur1[last] < piv`: go to block 152 -> 136 -> 137 -> 138 (swap first, last) -> 139
              rw [hLtR] at hCondR
              simp only [hCondR, ↓reduceIte]
              have hLastLtPiv : E.le (cur1[last]'hLast_lt) piv := E.lt_imp_le hLtR
              have hFirstNeLast : first ≠ last := by
                intro heq
                subst heq
                rw [hLt] at hLtR
                exact Bool.false_ne_true hLtR
              have hFirstLtLast : first < last := by omega
              -- Block 152
              prog_enter
              prog_steps_block
              have hUlt : (BitVec.ofNat 64 (first - 1)).ult (BitVec.ofNat 64 last) = true :=
                (bv64_ult_bool_ofNat_iff (by dsimp only [first]; omega) (by omega)).mpr hgt
              simp only [hUlt, ↓reduceIte]
              -- Block 136 -> 137 -> 138 (swap cur1[first] and cur1[last]) -> 139
              prog_enter
              prog_steps_block
              simp only [beq_iff_eq, hs_ne, ↓reduceIte]
              prog_enter
              prog_pure_n 3
              dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              rw [bv64_mul_ofNat_comm]
              refine qsort_swap_138_wp E hFirst_lt hLast_lt hs_lt64 ?_
              -- Build `BlockPartInv` for `cur2 = listSwap cur1 first last` at `(first + 1, last - 1)`
              let cur2 := listSwap cur1 first last
              have hLen2 : cur2.length = cur1.length := listSwap_length cur1 first last
              have hSp2 : SlicePerm cur cur2 a b :=
                hSp1.trans (SlicePerm.of_listSwap (by dsimp only [first]; omega)
                  (by dsimp only [first]; omega) (by omega) hlb (by omega))
              have hPerm2 : cur2.Perm rows := hSp2.1.trans hPerm
              have hInv2 : BlockPartInv E piv a b cur2 (first + 1) (first + 1) (last - 1) (last - 1)
                  0 0 0 0 [] [] := {
                len_b := by omega
                piv_eq := fun ha2 => by
                  dsimp only [cur2]
                  rw [listSwap_getElem cur1 hFirst_lt hLast_lt ha1_lt]
                  have h1 : a ≠ last := by dsimp only [first] at hFirstLtLast; omega
                  have h2 : a ≠ first := by dsimp only [first]; omega
                  simp [h1, h2, piv]
                bounds := ⟨by dsimp only [first] at hFirstLtLast; omega,
                           by dsimp only [first]; omega,
                           by omega, by omega, by omega⟩
                baseL_le := ⟨by dsimp only [first]; omega, fun h => nomatch h⟩
                bufL_len := ⟨Nat.le_refl 0, by decide⟩
                bufR_len := ⟨Nat.le_refl 0, by decide⟩
                incL := fun _ _ _ _ _ h => nomatch h
                bndL := fun _ _ h => nomatch h
                incR := fun _ _ _ _ _ h => nomatch h
                bndR := fun _ _ h => nomatch h
                left_bad := fun _ _ _ h => nomatch h
                left_good := fun i hi hai hif _ => by
                  dsimp only [cur2]
                  have hi1 : i < cur1.length := by omega
                  rw [listSwap_getElem cur1 hFirst_lt hLast_lt hi1]
                  have hneL : i ≠ last := by omega
                  simp only [hneL, ↓reduceIte]
                  by_cases hifEq : i = first
                  · subst hifEq; simp [hLastLtPiv]
                  · simp only [hifEq, ↓reduceIte]
                    exact hLeftGood i hi1 hai (by dsimp only [first] at hifEq ⊢; omega)
                right_bad := fun _ _ _ h => nomatch h
                right_good := fun j hj hlj hjb _ => by
                  dsimp only [cur2]
                  have hj1 : j < cur1.length := by omega
                  rw [listSwap_getElem cur1 hFirst_lt hLast_lt hj1]
                  by_cases hjeq : j = last
                  · subst hjeq; simp [hFirstGe]
                  · have hneF : j ≠ first := by omega
                    simp only [hjeq, hneF, ↓reduceIte]
                    exact hRightGood j hj1 (by omega) hjb
              }
              -- Block 139: `first' = first + 1`, `last' = last - 1`, check `first' ≤ last'`
              prog_enter
              prog_steps_block
              have hFirst1 : BitVec.ofNat 64 a - (0#64 - BitVec.ofNat 64 (t + 1)) + 1#64 =
                  BitVec.ofNat 64 (first + 1) := by
                rw [bv64_sub_neg_succ, qsort_bv64_add_one]; congr 1; dsimp only [first]; omega
              have hLast1 : BitVec.ofNat 64 last - 1#64 = BitVec.ofNat 64 (last - 1) :=
                qsort_bv64_sub_one (by dsimp only [first] at hFirstLtLast; omega)
              rw [hFirst1, hLast1]
              by_cases hLoopCond : first + 1 ≤ last - 1
              · have hUle : (BitVec.ofNat 64 (first + 1)).ule (BitVec.ofNat 64 (last - 1)) = true := by
                  rw [BitVec.ule_iff_le, bv64_ule_ofNat_iff (by dsimp only [first]; omega) (by omega)]
                  exact hLoopCond
                simp only [hUle, ↓reduceIte]
                -- Block 157 -> 159 (main BlockQuicksort loop!), reclaiming `0xc8` right at block 159
                prog_enter
                prog_pure_n 8
                dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                refine bupd_elim_blk159 E (Q :=
                    ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
                    ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                    ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                    ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                    ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                    ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                    ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                    ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                    ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                    SpillSlotsUninit sp1 ∗
                    OffBufOwn (sp1 + 0x900#64) [] ∗ OffBufOwn (sp1 + 0x980#64) [] ∗
                    ptsToUninit (sp1 + 0x940#64) 64 ∗ ptsToUninit (sp1 + 0x9c0#64) 64 ∗ F)
                  (by
                    refine Entails.trans (show _ ⊢
                        (ptsToUninit (sp1 + 0xc0#64) 8 ∗
                         ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize)) ∗
                        (ptsTo esPtr .full (E.rowsBytes cur2) ∗ cmpRes ∗
                         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                         ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                         ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                         ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                         ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                         ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                         ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                         ptsToUninit (sp1 + 0xa0#64) 24 ∗
                         ptsToUninit (sp1 + 0xb8#64) 8 ∗
                         ptsToUninit (sp1 + 0x900#64) 256 ∗ F) by sep_perm) ?_
                    refine Entails.trans (sepConj_mono hReclaimC8 (Entails.refl _)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    unfold SpillSlotsUninit
                    rw [ptsToUninit_900_split_64, offBufOwn_empty_eq, offBufOwn_empty_eq]
                    sep_perm) ?_
                exact qsort_blockLoop_159_wp E (cur0 := cur) hb_lt64 hs_lt64 hbndRows
                  (fun cur' piv' ha' hb' hSp' hPart' =>
                    Entails.trans (by unfold PartBlockPostOwn; sep_perm)
                      (hCont196 cur' piv' false ha' hb' hSp' hPart'))
                  ((last - 1) + 1 - (first + 1)) cur2 (first + 1) (first + 1) (last - 1) (last - 1)
                  0 0 0 0 [] [] rfl hLoopCond hSp2 hPerm2 (Or.inl rfl)
                  (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩) hInv2
              · have hNotUle : (BitVec.ofNat 64 (first + 1)).ule (BitVec.ofNat 64 (last - 1)) = false := by
                  cases h : (BitVec.ofNat 64 (first + 1)).ule (BitVec.ofNat 64 (last - 1))
                  · rfl
                  · exfalso
                    rw [BitVec.ule_iff_le, bv64_ule_ofNat_iff (by dsimp only [first]; omega) (by omega)] at h
                    exact hLoopCond h
                simp only [hNotUle, Bool.false_eq_true, ↓reduceIte]
                -- Block 140 -> 190 -> 196 (`alreadyPartitioned = false`, `pivotIdx = last - 1`)
                prog_enter
                prog_pure_n 1; prog_load
                dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                have hInvDone : BlockPartInv E piv a b cur2 (first + 1) ((last - 1) + 1) (last - 1) (last - 1)
                    0 0 0 0 [] [] := by
                  have hEqFL : first + 1 = (last - 1) + 1 := by omega
                  simpa [hEqFL] using hInv2
                refine Entails.trans (by sep_perm)
                  (qsort_final_swap_190_wp E (cur := cur2) (stkLen := stkLen) (leftmost := leftmost)
                    (F :=
                    cmpRes ∗
                    ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                    ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                    ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                    ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                    ptsToUninit (sp1 + 0xa0#64) 24 ∗
                    ptsToUninit (sp1 + 0xb8#64) 8 ∗
                    ptsToUninit (sp1 + 0xc0#64) 8 ∗
                    ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                    ptsToUninit (sp1 + 0x900#64) 256 ∗ F)
                    (by omega) (by omega) hs_lt64 ?_)
                refine bupd_elim_blk196 E (Q := PartBlockPostOwn E esPtr cmpAddr sp1 cmpRes
                    (listSwap cur2 a (last - 1)) a b stkLen leftmost F)
                  (by
                    refine Entails.trans (show _ ⊢
                        (ptsToUninit (sp1 + 0xc0#64) 8 ∗
                         ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize)) ∗
                        (ptsTo esPtr .full (E.rowsBytes (listSwap cur2 a (last - 1))) ∗ cmpRes ∗
                         ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
                         ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
                         ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                         ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 E.elemSize) ∗
                         ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                         ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
                         ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
                         ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                         ptsToUninit (sp1 + 0xa0#64) 24 ∗
                         ptsToUninit (sp1 + 0xb8#64) 8 ∗
                         ptsToUninit (sp1 + 0x900#64) 256 ∗ F) by sep_perm) ?_
                    refine Entails.trans (sepConj_mono hReclaimC8 (Entails.refl _)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    unfold PartBlockPostOwn; sep_perm) ?_
                have hSpFin : SlicePerm cur (listSwap cur2 a (last - 1)) a b :=
                  hSp2.trans (SlicePerm.of_listSwap (Nat.le_refl a) (by omega)
                    (by dsimp only [first] at hFirstLtLast; omega) (by omega) (by omega))
                exact Entails.trans (by unfold PartBlockPostOwn; sep_perm)
                  (hCont196 _ (last - 1) false (by dsimp only [first] at hFirstLtLast; omega)
                    (by omega) hSpFin hInvDone.finish_pivotPartitioned)
        rw [show a + t + 1 = first by dsimp only [first]; omega]
        exact Entails.trans (by sep_perm)
          (hScanR ((b - 1) - (first - 1)) (b - 1) rfl (by dsimp only [first]; omega) (by omega)
            (fun j _ hlj hjb => by omega))
      · -- `cur1[first] < piv`: loop back to block 129 at `t + 1`
        rw [hLt] at hCond
        simp only [hCond, ↓reduceIte]
        have hFirstLe : E.le (cur1[first]'hFirst_lt) piv := E.lt_imp_le hLt
        rw [hNegStep, hBSubStep, bv64_elem_ptr_add_step, bv64_elem_ptr_add_step]
        have hEqA : a + t + 1 = a + (t + 1) := by omega
        have hEqA1 : a + 1 + t + 1 = a + 1 + (t + 1) := by omega
        rw [hEqA, hEqA1]
        exact Entails.trans (by sep_perm)
          (ih (t + 1) (by omega) (by omega) (fun i hi hai hit => by
            by_cases hieq : i = first
            · subst hieq; exact hFirstLe
            · exact hLeftGood i hi hai (by dsimp only [first] at hieq ⊢; omega)))
  have h0 := hScanL ((b - 1) - a) 0 (by omega) (by omega) (fun _ _ _ _ => by omega)
  simpa using h0

end VerifiedLibraries.Musl
