/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
public import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU8Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import ProofLib.Arm64.Sep.Tactics

/-!
# Merge & Collapse-Loop Helpers for `core::slice::sort::stable::drift::sort<u8>`

Internal ProofLib V5 (Tier 0 `MidProg`) module supporting `DriftSortU8.lean`:
1. `u8` / `u64` array split/splice lemmas and 1-step `wpOps` load/store helpers.
2. 704-byte stack-frame predicates (`driftSortU8Pads`, `driftSortU8FixedSlots`,
   `driftSortU8SpillSlots`) and full frame reclamation (`driftSortU8_frame_reclaim`).
3. External-callee hypothesis bundle (`DriftSortU8ExtHyps`).
4. Backward merge (`BLK 32`), forward merge (`BLK 35`), merge body (`BLK 19..36`),
   and powersort collapse loop (`BLK 15..38 → BLK 39`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU8Decomp

/-! ## 1. `u8` / `u64` Array Memory Helpers & `wpOps` Load/Store Steps -/

theorem u64List_of_bytes_u8 : ∀ (n : Nat) (bs : List (BitVec 8)),
    bs.length = 8 * n → ∃ ws : List (BitVec 64), ws.length = n ∧ u64ListBytes ws = bs
  | 0, bs, hLen => ⟨[], rfl, by cases bs <;> simp_all [u64ListBytes]⟩
  | n + 1, bs, hLen => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      have hRestLen : rest.length = 8 * n := by simp at hLen; omega
      obtain ⟨ws, hWsLen, hWsBytes⟩ := u64List_of_bytes_u8 n rest hRestLen
      let w : BitVec 64 := BitVec.ofNat 64
        (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
         2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat)
      have hw : Arm64.leBytes64 w = [b0, b1, b2, b3, b4, b5, b6, b7] := by
        simp only [Arm64.leBytes64, w, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
      refine ⟨w :: ws, by simp [hWsLen], ?_⟩
      simp [u64ListBytes_cons, hw, hWsBytes]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hLen; omega

theorem u8List_split3_seg (ptr : BitVec 64) (xs : List (BitVec 8)) (off n : Nat)
    (hBound : xs.length ≤ 2 ^ 64) (hOff : off + n ≤ xs.length) :
    ptsTo ptr .full (u8ListBytes xs) =
      (ptsTo ptr .full (u8ListBytes (xs.take off)) ∗
       ptsTo (ptr + BitVec.ofNat 64 off) .full (u8ListBytes ((xs.drop off).take n)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (off + n)) .full (u8ListBytes (xs.drop (off + n)))) := by
  have h1 := u8Array_split_at ptr .full xs off (by omega) hBound
  have h2 := u8Array_split_at (ptr + BitVec.ofNat 64 off) .full (xs.drop off) n
    (by simp; omega) (by simp; omega)
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [h1, h2]

theorem u8List_splice_mem (ptr : BitVec 64) (xs seg : List (BitVec 8)) (off n : Nat)
    (hBound : xs.length ≤ 2 ^ 64) (hOff : off + n ≤ xs.length) (hSeg : seg.length = n) :
    (ptsTo ptr .full (u8ListBytes (xs.take off)) ∗
     ptsTo (ptr + BitVec.ofNat 64 off) .full (u8ListBytes seg) ∗
     ptsTo (ptr + BitVec.ofNat 64 (off + n)) .full (u8ListBytes (xs.drop (off + n)))) =
    ptsTo ptr .full (u8ListBytes (xs.take off ++ seg ++ xs.drop (off + n))) := by
  have hlen : (xs.take off ++ seg ++ xs.drop (off + n)).length = xs.length := by
    simp [List.length_take, List.length_drop, hSeg]; omega
  have hsplit := u8List_split3_seg ptr (xs.take off ++ seg ++ xs.drop (off + n)) off n
    (by omega) (by omega)
  have htk : (xs.take off ++ seg ++ xs.drop (off + n)).take off = xs.take off := by
    rw [List.append_assoc, List.take_left' (by simp; omega)]
  have hmd : ((xs.take off ++ seg ++ xs.drop (off + n)).drop off).take n = seg := by
    rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hSeg]
  have hdr : (xs.take off ++ seg ++ xs.drop (off + n)).drop (off + n) = xs.drop (off + n) := by
    have hl : (xs.take off ++ seg).length = off + n := by simp [List.length_take, hSeg]; omega
    rw [List.drop_left' hl]
  rw [htk, hmd, hdr] at hsplit
  exact hsplit.symm

private theorem extract_pure_sep {P F Q : SepProp} {φ : Prop}
    (hPure : P ⊢ ⌜φ⌝) (h : φ → (P ∗ F) ⊢ Q) : (P ∗ F) ⊢ Q := by
  have hDup : P ⊢ ⌜φ⌝ ∗ P :=
    extract_persG (by change (⌜φ⌝ ∧ₛ P) ⊢ (⌜φ⌝ ∗ P); rw [pers_and_eq_sepConj]; exact Entails.rfl) hPure
  refine Entails.trans (sepConj_mono hDup (Entails.refl F)) ?_
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left h

theorem wpOps_load_u64List_u8
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 64)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w64 xs[i] :: env) k) :
    (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  refine extract_pure_sep (ptsTo_u64List_va_bound base dq xs) fun hBound => ?_
  have hSplit := u64Array_split3 base dq xs i hi (by omega)
  have hPerm1 : (ptsTo base dq (u64ListBytes xs) ∗ F) =
      (ptsTo (base + BitVec.ofNat 64 (8 * i)) dq (Arm64.leBytes64 xs[i]) ∗
       (ptsTo base dq (u64ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) dq (u64ListBytes (xs.drop (i + 1))) ∗ F)) := by
    rw [hSplit]; sep_perm
  rw [hPerm1]
  refine wpOps_load_ptsTo_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    hAddr (leBytes64_len xs[i]) ?_
  change (ptsTo (base + BitVec.ofNat 64 (8 * i)) dq (Arm64.leBytes64 xs[i]) ∗
    (ptsTo base dq (u64ListBytes (xs.take i)) ∗
     ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) dq (u64ListBytes (xs.drop (i + 1))) ∗ F)) ⊢ _
  rw [val_decodeLE_w64_leBytes64, ← hPerm1]
  exact hCont

theorem wpOps_store_u64List_u8
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w64 v)
    (hi : i < xs.length)
    (hCont : (ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest env k) :
    (ptsTo base .full (u64ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  refine extract_pure_sep (ptsTo_u64List_va_bound base .full xs) fun hBound => ?_
  have hSplit := u64Array_split3 base .full xs i hi (by omega)
  have hSplitSet := u64Array_split3 base .full (xs.set i v) i (by simp [hi]) (by simp; omega)
  have hTakeSet : (xs.set i v).take i = xs.take i := drift_list_take_set_ge xs i i v (Nat.le_refl _)
  have hDropSet : (xs.set i v).drop (i + 1) = xs.drop (i + 1) :=
    drift_list_drop_set_lt xs i (i + 1) v (by omega)
  have hGetSet : (xs.set i v)[i]'(by simp [hi]) = v := by simp
  rw [hTakeSet, hDropSet, hGetSet] at hSplitSet
  have hPull : (ptsTo base .full (u64ListBytes xs) ∗ F) =
      (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 xs[i]) ∗
       (ptsTo base .full (u64ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F)) := by
    rw [hSplit]; sep_perm
  have hRec : ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 xs[i]) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (8 * i)) 8 := by
    simpa [leBytes64_len] using ptsTo_uninit_of_full (base + BitVec.ofNat 64 (8 * i)) (Arm64.leBytes64 xs[i])
  refine wpOps_store_bupd_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    hPull hAddr hRec ?_
  change (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Val.encodeLE .w64 (envGet env valVar)) ∗ _) ⊢ _
  rw [hVal, val_encodeLE_w64]
  have hJoin : (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (Arm64.leBytes64 v) ∗
      (ptsTo base .full (u64ListBytes (xs.take i)) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (u64ListBytes (xs.drop (i + 1))) ∗ F)) =
      (ptsTo base .full (u64ListBytes (xs.set i v)) ∗ F) := by
    rw [hSplitSet]; sep_perm
  rw [hJoin]
  exact hCont

theorem wpOps_load_u8List_u8
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 i)
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u8ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 xs[i] :: env) k) :
    (ptsTo base dq (u8ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  refine extract_pure_sep (ptsTo_u8List_va_bound base dq xs) fun hBound => ?_
  have hSplit := u8Array_split3 base dq xs i hi (by omega)
  have hPerm1 : (ptsTo base dq (u8ListBytes xs) ∗ F) =
      (ptsTo (base + BitVec.ofNat 64 i) dq [xs[i]] ∗
       (ptsTo base dq (u8ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (i + 1)) dq (u8ListBytes (xs.drop (i + 1))) ∗ F)) := by
    rw [hSplit]; sep_perm
  rw [hPerm1]
  refine wpOps_load_ptsTo_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    hAddr rfl ?_
  change (ptsTo (base + BitVec.ofNat 64 i) dq [xs[i]] ∗
    (ptsTo base dq (u8ListBytes (xs.take i)) ∗
     ptsTo (base + BitVec.ofNat 64 (i + 1)) dq (u8ListBytes (xs.drop (i + 1))) ∗ F)) ⊢ _
  rw [val_decodeLE_w8_singleton, ← hPerm1]
  exact hCont

theorem wpOps_store_u8List_u8
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 8)} {i : Nat} {v : BitVec 8} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 i)
    (hVal : envGet env valVar = .int .w8 v)
    (hi : i < xs.length)
    (hCont : (ptsTo base .full (u8ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest env k) :
    (ptsTo base .full (u8ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.store .w8 addrVar valVar :: rest) env k := by
  refine extract_pure_sep (ptsTo_u8List_va_bound base .full xs) fun hBound => ?_
  have hSplit := u8Array_split3 base .full xs i hi (by omega)
  have hSplitSet := u8Array_split3 base .full (xs.set i v) i (by simp [hi]) (by simp; omega)
  have hTakeSet : (xs.set i v).take i = xs.take i := drift_list_take_set_ge xs i i v (Nat.le_refl _)
  have hDropSet : (xs.set i v).drop (i + 1) = xs.drop (i + 1) :=
    drift_list_drop_set_lt xs i (i + 1) v (by omega)
  have hGetSet : (xs.set i v)[i]'(by simp [hi]) = v := by simp
  rw [hTakeSet, hDropSet, hGetSet] at hSplitSet
  have hPull : (ptsTo base .full (u8ListBytes xs) ∗ F) =
      (ptsTo (base + BitVec.ofNat 64 i) .full [xs[i]] ∗
       (ptsTo base .full (u8ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (i + 1)) .full (u8ListBytes (xs.drop (i + 1))) ∗ F)) := by
    rw [hSplit]; sep_perm
  have hRec : ptsTo (base + BitVec.ofNat 64 i) .full [xs[i]] ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 i) 1 :=
    ptsTo_uninit_of_full (base + BitVec.ofNat 64 i) [xs[i]]
  refine wpOps_store_bupd_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    hPull hAddr hRec ?_
  change (ptsTo (base + BitVec.ofNat 64 i) .full (Val.encodeLE .w8 (envGet env valVar)) ∗ _) ⊢ _
  rw [hVal, val_encodeLE_w8]
  have hJoin : (ptsTo (base + BitVec.ofNat 64 i) .full [v] ∗
      (ptsTo base .full (u8ListBytes (xs.take i)) ∗
       ptsTo (base + BitVec.ofNat 64 (i + 1)) .full (u8ListBytes (xs.drop (i + 1))) ∗ F)) =
      (ptsTo base .full (u8ListBytes (xs.set i v)) ∗ F) := by
    rw [hSplitSet]; sep_perm
  rw [hJoin]
  exact hCont

/-! ## 2. 704-Byte Stack-Frame Layout & Reclamation -/

/-- Untouched padding slices in `drift::sort<u8>`'s 704-byte stack alloca (`ab 0`):
    `[0..4)`, `[624..630)`, and `[696..704)`. -/
@[expose] def driftSortU8Pads (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 4 ∗
  ptsToUninit (ab 0 + 624#64) 6 ∗
  ptsToUninit (ab 0 + 696#64) 8

/-- Encoded 32-bit `eager` flag stored at `[ab 0 + 4..8)`, kept opaque to `if`-matching tactics. -/
@[expose] def eagerWord32 (eager : Bool) : BitVec 32 :=
  if eager then 1#32 else 0#32

/-- Immutable stack slots initialized once in the prologue (`BLK 0..4`):
    `[4..8)` `eager`, `[8..16)` `scale`, `[16..24)` `len`, `[24..32)` `ptr - 1`,
    `[32..40)` `minGood`, `[56..64)` `cmpPtr`, `[72..80)` `scratchPtr`,
    `[80..88)` `ptr`, `[88..96)` `scratchCap`. -/
@[expose] def driftSortU8FixedSlots (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale : BitVec 64) (len scLen minGood : Nat) (eager : Bool) : SepProp :=
  ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
  ptsToU64 (ab 0 + 8#64) .full scale ∗
  ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 len) ∗
  ptsToU64 (ab 0 + 24#64) .full (ptr - 1#64) ∗
  ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
  ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
  ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗
  ptsToU64 (ab 0 + 80#64) .full ptr ∗
  ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen)

/-- Mutable spill slots updated on entry to the collapse loop (`BLK 15`):
    `[40..48)` `s40`, `[48..56)` `s48`, `[64..72)` `s64`. -/
@[expose] def driftSortU8SpillSlots (ab : AllocaId → BitVec 64)
    (s40 s48 s64 : BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 40#64) .full s40 ∗
  ptsToU64 (ab 0 + 48#64) .full s48 ∗
  ptsToU64 (ab 0 + 64#64) .full s64

private theorem bupd_merge_uninit (a : BitVec 64) (m n : Nat)
    {P Q : SepProp}
    (hP : P ⊢ |==> ptsToUninit a m)
    (hQ : Q ⊢ |==> ptsToUninit (a + BitVec.ofNat 64 m) n)
    (hmn : m + n ≤ 2 ^ 64 := by omega) :
    (P ∗ Q) ⊢ |==> ptsToUninit a (m + n) := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hP hQ) (bupd_mono ?_)
  rw [ptsToUninit_split a m n hmn]
  exact Entails.rfl

private theorem ptsToU64_bupd_uninit (a : BitVec 64) (v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  AtomSep.ptsToU64_to_uninit a v

private theorem ptsToU32_bupd_uninit (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 :=
  AtomSep.ptsToU32_to_uninit a v

/-- Reclaim the entire 704-byte stack frame back into `ptsToUninit (ab 0) 704`. -/
theorem driftSortU8_frame_reclaim (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale s40 s48 s64 : BitVec 64)
    (len scLen minGood : Nat) (eager : Bool)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66) :
    (driftSortU8Pads ab ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗
     driftSortU8SpillSlots ab s40 s48 s64 ∗
     ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      |==> ptsToUninit (ab 0) 704 := by
  unfold driftSortU8Pads driftSortU8FixedSlots driftSortU8SpillSlots
  have hRuns : ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ⊢ |==> ptsToUninit (ab 0 + 96#64) 528 := by
    simpa [hRunsLen] using ptsTo_u64List_to_uninit (ab 0 + 96#64) runsMem
  have hPows : ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem) ⊢ |==> ptsToUninit (ab 0 + 630#64) 66 := by
    simpa [hPowLen] using ptsTo_u8List_to_uninit (ab 0 + 630#64) powersMem
  have hStep : ∀ (off m : Nat), (ab 0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 m = ab 0 + BitVec.ofNat 64 (off + m) := by
    intro off m
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0_8 := bupd_merge_uninit (ab 0) 4 4 (bupd_intro _) (ptsToU32_bupd_uninit _ (if eager then 1#32 else 0#32))
  have h8_16 := bupd_merge_uninit (ab 0 + 8#64) 8 8 (ptsToU64_bupd_uninit _ scale)
    (by rw [hStep 8 8]; exact ptsToU64_bupd_uninit _ (BitVec.ofNat 64 len))
  have h24_16 := bupd_merge_uninit (ab 0 + 24#64) 8 8 (ptsToU64_bupd_uninit _ (ptr - 1#64))
    (by rw [hStep 24 8]; exact ptsToU64_bupd_uninit _ (BitVec.ofNat 64 minGood))
  have h40_16 := bupd_merge_uninit (ab 0 + 40#64) 8 8 (ptsToU64_bupd_uninit _ s40)
    (by rw [hStep 40 8]; exact ptsToU64_bupd_uninit _ s48)
  have h56_16 := bupd_merge_uninit (ab 0 + 56#64) 8 8 (ptsToU64_bupd_uninit _ cmpPtr)
    (by rw [hStep 56 8]; exact ptsToU64_bupd_uninit _ s64)
  have h80_16 := bupd_merge_uninit (ab 0 + 80#64) 8 8 (ptsToU64_bupd_uninit _ ptr)
    (by rw [hStep 80 8]; exact ptsToU64_bupd_uninit _ (BitVec.ofNat 64 scLen))
  have h72_24 := bupd_merge_uninit (ab 0 + 72#64) 8 16 (ptsToU64_bupd_uninit _ scratchPtr)
    (by rw [hStep 72 8]; exact h80_16)
  have h96_534 := bupd_merge_uninit (ab 0 + 96#64) 528 6 hRuns
    (by rw [hStep 96 528]; exact bupd_intro _)
  have h630_74 := bupd_merge_uninit (ab 0 + 630#64) 66 8 hPows
    (by rw [hStep 630 66]; exact bupd_intro _)
  have h96_608 := bupd_merge_uninit (ab 0 + 96#64) 534 74 h96_534
    (by rw [hStep 96 534]; exact h630_74)
  have h0_24 := bupd_merge_uninit (ab 0) 8 16 h0_8 h8_16
  have h24_32 := bupd_merge_uninit (ab 0 + 24#64) 16 16 h24_16
    (by rw [hStep 24 16]; exact h40_16)
  have h56_40 := bupd_merge_uninit (ab 0 + 56#64) 16 24 h56_16
    (by rw [hStep 56 16]; exact h72_24)
  have h0_56 := bupd_merge_uninit (ab 0) 24 32 h0_24 h24_32
  have h0_96 := bupd_merge_uninit (ab 0) 56 40 h0_56 h56_40
  have hAll := bupd_merge_uninit (ab 0) 96 608 h0_96 h96_608
  refine Entails.trans ?_ hAll
  sep_perm

/-! ## 3. External Callee Hypothesis Bundle -/

/-- V4 call spec for `core::slice::sort::stable::drift::sqrt_approx`. -/
@[expose] def driftSqrtApproxV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with | [.int .w64 _] => emp | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 rx0] => ⌜rx0 = Pure.sqrtApprox x0⌝
    | _, _ => ⌜False⌝

/-- External call hypotheses for `drift::sort<u8>` inside a `MidProg`.
    - `sym 0`, `cc 1`: `sqrt_approx` (`1 → 1`)
    - `sym 1`, `cc 2`: `stable::quicksort<u8>` (`7 → 0`):
      - when `eager = true`, only `driftQuicksortSmallU8Spec` is ever needed (`len ≤ 32`);
      - when `eager = false`, full `driftQuicksortU8Spec` is needed (`anc = none`, `limit ≤ maxLimit`).
    - `sym 2`, `cc 3`: `memcpy` (`3 → 0`) via `ipnsortMemcpySpec`. -/
structure DriftSortU8ExtHyps (P : MidProg) (ext : Arm64EnvCtx) (eager : Bool)
    (len0 scLen mcs qsortStack : Nat) : Prop where
  hFn0 : P.fns 0 = none
  hFn1 : P.fns 1 = none
  hFn2 : P.fns 2 = none
  hSqrt : ext.calls 0 1 driftSqrtApproxV4Spec
  hQsortSmall : eager = true → ∀ (sub : List (BitVec 8)),
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU8Spec sub scLen))
  hQsortFull : eager = false → ∀ (sub : List (BitVec 8)) (limit : Nat),
    sub.length ≤ len0 → limit ≤ driftsortQsortMaxLimit len0 →
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
      (driftQuicksortU8Spec sub scLen none limit qsortStack))
  hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))

/-! ## 4. Backward Merge (`BLK 32`) & Forward Merge (`BLK 35`) Loops -/

private theorem bv32_zext_w8_toNat (b : BitVec 8) :
    (BitVec.zeroExtend 32 b).toNat = b.toNat := by
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem bv8_trunc_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv64_add_neg1_ofNat {n : Nat} (hn1 : 0 < n) (hn2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = -1#64 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat_ne_of_ne {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro h
  have h0 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have hsub := congrArg (fun x => x - base) h
    simpa [BitVec.add_comm] using hsub
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem bv64_add_ofNat_ne_self {base : BitVec 64} {a : Nat}
    (hpos : 0 < a) (ha : a < 2 ^ 64) : base + BitVec.ofNat 64 a ≠ base := by
  simpa using bv64_add_ofNat_ne_of_ne (base := base) ha (by omega : 0 < 2 ^ 64) (by omega)

/-- Backward merge loop (`BLK 32 → BLK 33`): merges `L` (in `buf[0 .. remL)`) and `R` (in
    `scratchPtr[0 .. rightLen)`) from right to left into `buf[0 .. leftLen + rightLen)`,
    exiting to `BLK 33` with either `remL = 0` or `remR = 0`. -/
theorem driftSortU8_blk32_mergeDown
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {leftPtr scratchPtr : BitVec 64} {L R : List (BitVec 8)} {F : SepProp}
    {q0 q1 q3 q7 q9 : Val}
    (hL : SortedByKey BitVec.toNat L)
    (hR : SortedByKey BitVec.toNat R)
    (hLenBound : L.length + R.length < 2 ^ 30)
    (hBlk33 : ∀ (buf' : List (BitVec 8)) (remL' remR' : Nat),
      buf'.length = L.length + R.length →
      remL' ≤ L.length → remR' ≤ R.length →
      (remL' = 0 ∨ remR' = 0) →
      buf'.take remL' = L.take remL' →
      stableMerge BitVec.toNat (L.take remL') (R.take remR') ++ buf'.drop (remL' + remR') =
        stableMerge BitVec.toNat L R →
      (ptsTo leftPtr .full (u8ListBytes buf') ∗ ptsTo scratchPtr .full (u8ListBytes R) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU8_l2 ab post tailPost onExit 33
          [q0, q1, .int .w64 (leftPtr + BitVec.ofNat 64 remL'), q3,
           .int .w64 scratchPtr, .int .w64 (scratchPtr + BitVec.ofNat 64 remR'), q7, q9]) :
    ∀ (buf : List (BitVec 8)) (remL remR : Nat),
      buf.length = L.length + R.length →
      0 < remL → remL ≤ L.length →
      0 < remR → remR ≤ R.length →
      buf.take remL = L.take remL →
      stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ buf.drop (remL + remR) =
        stableMerge BitVec.toNat L R →
      (ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes R) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU8_l2 ab post tailPost onExit 32
          [q0, q1, .int .w64 (leftPtr + BitVec.ofNat 64 remL), q3,
           .int .w64 scratchPtr, .int .w64 leftPtr,
           .int .w64 (scratchPtr + BitVec.ofNat 64 remR), q7,
           .int .w64 (leftPtr + BitVec.ofNat 64 (remL + remR - 1)), q9] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (buf : List (BitVec 8)) (remL remR : Nat),
      ⌜fuel = remL + remR ∧
        buf.length = L.length + R.length ∧
        0 < remL ∧ remL ≤ L.length ∧
        0 < remR ∧ remR ≤ R.length ∧
        buf.take remL = L.take remL ∧
        stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ buf.drop (remL + remR) =
          stableMerge BitVec.toNat L R ∧
        args = [q0, q1, .int .w64 (leftPtr + BitVec.ofNat 64 remL), q3,
                .int .w64 scratchPtr, .int .w64 leftPtr,
                .int .w64 (scratchPtr + BitVec.ofNat 64 remR), q7,
                .int .w64 (leftPtr + BitVec.ofNat 64 (remL + remR - 1)), q9]⌝ ∗
      ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes R) ∗ F
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 32) inv ?_
  · intro buf remL remR hBufLen hRLpos hRLle hRRpos hRRle hTake hMerge
    refine Entails.trans ?_ (hLoop (remL + remR) _)
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ remL)
    refine Entails.trans ?_ (sepExists_intro _ remR)
    exact pure_sepConj_intro_left ⟨rfl, hBufLen, hRLpos, hRLle, hRRpos, hRRle, hTake, hMerge, rfl⟩
      Entails.rfl
  · intro fuel args ih
    refine sepExists_elim fun buf => sepExists_elim fun remL => sepExists_elim fun remR =>
      pure_sepConj_elim_left fun ⟨hFuel, hBufLen, hRLpos, hRLle, hRRpos, hRRle, hTake, hMerge, hArgs⟩ => ?_
    subst hArgs
    prog_enter
    prog_pure_n 6
    -- Load R[remR - 1] from scratchPtr + (remR - 1)
    have hPermR : (ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes R) ∗ F) =
        (ptsTo scratchPtr .full (u8ListBytes R) ∗ (ptsTo leftPtr .full (u8ListBytes buf) ∗ F)) := by
      sep_perm
    rw [hPermR]
    refine wpOps_load_u8List_u8 (i := remR - 1) ?_ (by omega) ?_
    · change ((scratchPtr + BitVec.ofNat 64 remR) + 0xffffffffffffffff#64) =
          scratchPtr + BitVec.ofNat 64 (remR - 1)
      rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]
    rw [← hPermR]
    prog_pure_n 2
    -- Load buf[remL - 1] = L[remL - 1] from leftPtr + (remL - 1)
    refine wpOps_load_u8List_u8 (i := remL - 1) ?_ (by omega) ?_
    · change ((leftPtr + BitVec.ofNat 64 remL) + 0xffffffffffffffff#64) =
          leftPtr + BitVec.ofNat 64 (remL - 1)
      rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]
    have hBufGetL : buf[remL - 1]'(by omega) = L[remL - 1]'(by omega) := by
      have h1 := congrArg (fun l => l[remL - 1]?) hTake
      simp [show remL - 1 < remL by omega,
        show remL - 1 < buf.length by omega, show remL - 1 < L.length by omega] at h1
      exact h1
    rw [hBufGetL]
    have hStep := stableMerge_take_step hL hR hRLpos hRLle hRRpos hRRle
    generalize hvR : R[remR - 1]'(by omega) = vR at hStep ⊢
    generalize hvL : L[remL - 1]'(by omega) = vL at hStep ⊢
    prog_pure_n 13
    let wVal : BitVec 8 := if vR.toNat < vL.toNat then vL else vR
    have hStoreVal : BitVec.truncate 8
        (if (BitVec.zeroExtend 32 vL).ult (BitVec.zeroExtend 32 vR) = true
         then BitVec.zeroExtend 32 vR else BitVec.zeroExtend 32 vL) = wVal := by
      simp only [BitVec.ult, bv32_zext_w8_toNat, wVal]
      by_cases hlt : vR.toNat < vL.toNat
      · have hnot : ¬ vL.toNat < vR.toNat := by omega
        simp [hlt, hnot]
      · by_cases hgt : vL.toNat < vR.toNat
        · simp [hlt, hgt]
        · have heq : vL = vR := BitVec.eq_of_toNat_eq (by omega)
          simp [heq]
    refine wpOps_store_u8List_u8 (i := remL + remR - 1) (v := wVal) rfl ?_ (by omega) ?_
    · change Val.int .w8 _ = Val.int .w8 wVal
      exact congrArg (Val.int .w8) hStoreVal
    prog_steps_block
    let buf' := buf.set (remL + remR - 1) wVal
    have hBuf'Len : buf'.length = L.length + R.length := by simp [buf', hBufLen]
    have hDrop' : buf'.drop (remL + remR - 1) = wVal :: buf.drop (remL + remR) := by
      have := drift_list_drop_set_eq_cons buf (remL + remR - 1) wVal (by omega)
      simpa [buf', show remL + remR - 1 + 1 = remL + remR by omega] using this
    by_cases hlt : vR.toNat < vL.toNat
    · -- Case vR < vL: take vL, remL' = remL - 1, remR' = remR
      have hwVal : wVal = vL := by simp [wVal, hlt]
      have hTake' : buf'.take (remL - 1) = L.take (remL - 1) := by
        have h1 : buf'.take (remL - 1) = buf.take (remL - 1) :=
          drift_list_take_set_ge buf (remL + remR - 1) (remL - 1) wVal (by omega)
        rw [h1]
        have h2 := congrArg (List.take (remL - 1)) hTake
        simpa [List.take_take, Nat.min_eq_left (by omega : remL - 1 ≤ remL)] using h2
      have hMerge' : stableMerge BitVec.toNat (L.take (remL - 1)) (R.take remR) ++
          buf'.drop (remL - 1 + remR) = stableMerge BitVec.toNat L R := by
        have hIdx : remL - 1 + remR = remL + remR - 1 := by omega
        rw [hIdx, hDrop', hwVal, ← List.singleton_append, ← List.append_assoc]
        simp only [hlt, ↓reduceIte] at hStep
        rw [← hStep]; exact hMerge
      have hpL' : (if (BitVec.zeroExtend 32 vR).ult (BitVec.zeroExtend 32 vL) = true
          then (leftPtr + BitVec.ofNat 64 remL) + 0xffffffffffffffff#64
          else leftPtr + BitVec.ofNat 64 remL) = leftPtr + BitVec.ofNat 64 (remL - 1) := by
        simp only [BitVec.ult, bv32_zext_w8_toNat, hlt, decide_true, ↓reduceIte]
        rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]
      have hpR' : (if (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true
          then (scratchPtr + BitVec.ofNat 64 remR) + 0xffffffffffffffff#64
          else scratchPtr + BitVec.ofNat 64 remR) = scratchPtr + BitVec.ofNat 64 remR := by
        have hfalse : (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = false := by
          simp only [BitVec.ule, bv32_zext_w8_toNat]; exact decide_eq_false (by omega)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hdst' : (leftPtr + BitVec.ofNat 64 (remL + remR - 1)) + 0xffffffffffffffff#64 =
          leftPtr + BitVec.ofNat 64 (remL - 1 + remR - 1) := by
        rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]; congr 2; omega
      rw [hpL', hpR', hdst']
      by_cases hZero : remL - 1 = 0
      · have hpLEq : leftPtr + BitVec.ofNat 64 (remL - 1) = leftPtr := by
          rw [hZero]; simp
        prog_branch_true by
          simp only [hpLEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hBlk33 buf' (remL - 1) remR hBuf'Len (by omega) hRRle (Or.inl hZero) hTake' hMerge'
      · have hpLNe : leftPtr + BitVec.ofNat 64 (remL - 1) ≠ leftPtr :=
          bv64_add_ofNat_ne_self (by omega) (by omega)
        have hpRNe : scratchPtr + BitVec.ofNat 64 remR ≠ scratchPtr :=
          bv64_add_ofNat_ne_self (by omega) (by omega)
        prog_branch_false by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            beq_false_of_ne hpRNe]
        refine Entails.trans ?_ (ih (remL - 1 + remR) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ (remL - 1))
        refine Entails.trans ?_ (sepExists_intro _ remR)
        exact pure_sepConj_intro_left
          ⟨rfl, hBuf'Len, by omega, by omega, hRRpos, hRRle, hTake', hMerge', rfl⟩
          Entails.rfl
    · -- Case vL ≤ vR: take vR, remL' = remL, remR' = remR - 1
      have hwVal : wVal = vR := by simp [wVal, hlt]
      have hTake' : buf'.take remL = L.take remL := by
        rw [drift_list_take_set_ge buf (remL + remR - 1) remL wVal (by omega)]
        exact hTake
      have hMerge' : stableMerge BitVec.toNat (L.take remL) (R.take (remR - 1)) ++
          buf'.drop (remL + (remR - 1)) = stableMerge BitVec.toNat L R := by
        have hIdx : remL + (remR - 1) = remL + remR - 1 := by omega
        rw [hIdx, hDrop', hwVal, ← List.singleton_append, ← List.append_assoc]
        simp only [hlt, ↓reduceIte] at hStep
        rw [← hStep]; exact hMerge
      have hpL' : (if (BitVec.zeroExtend 32 vR).ult (BitVec.zeroExtend 32 vL) = true
          then (leftPtr + BitVec.ofNat 64 remL) + 0xffffffffffffffff#64
          else leftPtr + BitVec.ofNat 64 remL) = leftPtr + BitVec.ofNat 64 remL := by
        simp only [BitVec.ult, bv32_zext_w8_toNat, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hpR' : (if (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true
          then (scratchPtr + BitVec.ofNat 64 remR) + 0xffffffffffffffff#64
          else scratchPtr + BitVec.ofNat 64 remR) = scratchPtr + BitVec.ofNat 64 (remR - 1) := by
        have htrue : (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true := by
          simp only [BitVec.ule, bv32_zext_w8_toNat]; exact decide_eq_true (by omega)
        simp only [htrue, ↓reduceIte]
        rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]
      have hdst' : (leftPtr + BitVec.ofNat 64 (remL + remR - 1)) + 0xffffffffffffffff#64 =
          leftPtr + BitVec.ofNat 64 (remL + (remR - 1) - 1) := by
        rw [BitVec.add_assoc, bv64_add_neg1_ofNat (by omega) (by omega)]; congr 2; omega
      have hpLNe : leftPtr + BitVec.ofNat 64 remL ≠ leftPtr :=
        bv64_add_ofNat_ne_self (by omega) (by omega)
      rw [hpL', hpR', hdst']
      by_cases hZero : remR - 1 = 0
      · have hpREq : scratchPtr + BitVec.ofNat 64 (remR - 1) = scratchPtr := by
          rw [hZero]; simp
        prog_branch_true by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            hpREq, beq_self_eq_true]
        exact hBlk33 buf' remL (remR - 1) hBuf'Len hRLle (by omega) (Or.inr hZero) hTake' hMerge'
      · have hpRNe : scratchPtr + BitVec.ofNat 64 (remR - 1) ≠ scratchPtr :=
          bv64_add_ofNat_ne_self (by omega) (by omega)
        prog_branch_false by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            beq_false_of_ne hpRNe]
        refine Entails.trans ?_ (ih (remL + (remR - 1)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ remL)
        refine Entails.trans ?_ (sepExists_intro _ (remR - 1))
        exact pure_sepConj_intro_left
          ⟨rfl, hBuf'Len, hRLpos, hRLle, by omega, by omega, hTake', hMerge', rfl⟩
          Entails.rfl

/-- Forward merge loop (`BLK 35 → BLK 36`): merges `L` (in `scratchPtr[0 .. leftLen)`) and `R`
    (in `buf[leftLen .. leftLen + rightLen)`) from left to right into `buf[0 .. leftLen + rightLen)`,
    exiting to `BLK 36` with either `iL = L.length` or `iR = R.length`. -/
theorem driftSortU8_blk35_mergeUp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {leftPtr scratchPtr : BitVec 64} {L R : List (BitVec 8)} {F : SepProp}
    {q1 q2 q4 q7 q8 : Val}
    (hLenBound : L.length + R.length < 2 ^ 30)
    (hBlk36 : ∀ (buf' : List (BitVec 8)) (iL' iR' : Nat),
      buf'.length = L.length + R.length →
      iL' ≤ L.length → iR' ≤ R.length →
      (iL' = L.length ∨ iR' = R.length) →
      buf'.drop (L.length + iR') = R.drop iR' →
      buf'.take (iL' + iR') ++ stableMerge BitVec.toNat (L.drop iL') (R.drop iR') =
        stableMerge BitVec.toNat L R →
      (ptsTo leftPtr .full (u8ListBytes buf') ∗ ptsTo scratchPtr .full (u8ListBytes L) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU8_l2 ab post tailPost onExit 36
          [.int .w64 (scratchPtr + BitVec.ofNat 64 iL'), q1, q2, q4,
           .int .w64 (leftPtr + BitVec.ofNat 64 (iL' + iR')),
           .int .w64 (scratchPtr + BitVec.ofNat 64 L.length), q7, q8]) :
    ∀ (buf : List (BitVec 8)) (iL iR : Nat),
      buf.length = L.length + R.length →
      iL < L.length → iR < R.length →
      buf.drop (L.length + iR) = R.drop iR →
      buf.take (iL + iR) ++ stableMerge BitVec.toNat (L.drop iL) (R.drop iR) =
        stableMerge BitVec.toNat L R →
      (ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes L) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU8_l2 ab post tailPost onExit 35
          [.int .w64 (scratchPtr + BitVec.ofNat 64 iL), q1, q2,
           .int .w64 (leftPtr + BitVec.ofNat 64 (L.length + iR)), q4,
           .int .w64 (leftPtr + BitVec.ofNat 64 (iL + iR)),
           .int .w64 (scratchPtr + BitVec.ofNat 64 L.length), q7, q8,
           .int .w64 (leftPtr + BitVec.ofNat 64 (L.length + R.length))] := by
  let inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (buf : List (BitVec 8)) (iL iR : Nat),
      ⌜fuel = (L.length - iL) + (R.length - iR) ∧
        buf.length = L.length + R.length ∧
        iL < L.length ∧ iR < R.length ∧
        buf.drop (L.length + iR) = R.drop iR ∧
        buf.take (iL + iR) ++ stableMerge BitVec.toNat (L.drop iL) (R.drop iR) =
          stableMerge BitVec.toNat L R ∧
        args = [.int .w64 (scratchPtr + BitVec.ofNat 64 iL), q1, q2,
                .int .w64 (leftPtr + BitVec.ofNat 64 (L.length + iR)), q4,
                .int .w64 (leftPtr + BitVec.ofNat 64 (iL + iR)),
                .int .w64 (scratchPtr + BitVec.ofNat 64 L.length), q7, q8,
                .int .w64 (leftPtr + BitVec.ofNat 64 (L.length + R.length))]⌝ ∗
      ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes L) ∗ F
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 35) inv ?_
  · intro buf iL iR hBufLen hiL hiR hDrop hMerge
    refine Entails.trans ?_ (hLoop ((L.length - iL) + (R.length - iR)) _)
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine Entails.trans ?_ (sepExists_intro _ iL)
    refine Entails.trans ?_ (sepExists_intro _ iR)
    exact pure_sepConj_intro_left ⟨rfl, hBufLen, hiL, hiR, hDrop, hMerge, rfl⟩ Entails.rfl
  · intro fuel args ih
    refine sepExists_elim fun buf => sepExists_elim fun iL => sepExists_elim fun iR =>
      pure_sepConj_elim_left fun ⟨hFuel, hBufLen, hiL, hiR, hDrop, hMerge, hArgs⟩ => ?_
    subst hArgs
    prog_enter
    prog_pure_n 6
    -- Load buf[L.length + iR] = R[iR]
    refine wpOps_load_u8List_u8 (i := L.length + iR) rfl (by omega) ?_
    have hBufGetR : buf[L.length + iR]'(by omega) = R[iR]'hiR := by
      have h1 := congrArg (fun l => l[0]?) hDrop
      simp [List.getElem?_drop, show L.length + iR < buf.length by omega, hiR] at h1
      exact h1
    rw [hBufGetR]
    prog_pure_n 2
    -- Load L[iL] from scratchPtr + iL
    have hPermL : (ptsTo leftPtr .full (u8ListBytes buf) ∗ ptsTo scratchPtr .full (u8ListBytes L) ∗ F) =
        (ptsTo scratchPtr .full (u8ListBytes L) ∗ (ptsTo leftPtr .full (u8ListBytes buf) ∗ F)) := by
      sep_perm
    rw [hPermL]
    refine wpOps_load_u8List_u8 (i := iL) rfl hiL ?_
    rw [← hPermL]
    have hStep := stableMerge_drop_step (key := BitVec.toNat) hiL hiR
    generalize hvR : R[iR]'hiR = vR at hStep ⊢
    generalize hvL : L[iL]'hiL = vL at hStep ⊢
    prog_pure_n 13
    let wVal : BitVec 8 := if vR.toNat < vL.toNat then vR else vL
    have hStoreVal : BitVec.truncate 8
        (if (BitVec.zeroExtend 32 vR).ult (BitVec.zeroExtend 32 vL) = true
         then BitVec.zeroExtend 32 vR else BitVec.zeroExtend 32 vL) = wVal := by
      simp only [BitVec.ult, bv32_zext_w8_toNat, wVal]
      by_cases hlt : vR.toNat < vL.toNat <;> simp [hlt]
    refine wpOps_store_u8List_u8 (i := iL + iR) (v := wVal) rfl ?_ (by omega) ?_
    · change Val.int .w8 _ = Val.int .w8 wVal
      exact congrArg (Val.int .w8) hStoreVal
    prog_steps_block
    let buf' := buf.set (iL + iR) wVal
    have hBuf'Len : buf'.length = L.length + R.length := by simp [buf', hBufLen]
    have hTake' : buf'.take (iL + iR + 1) = buf.take (iL + iR) ++ [wVal] :=
      drift_list_take_set_eq_append buf (iL + iR) wVal (by omega)
    have hdst' : (leftPtr + BitVec.ofNat 64 (iL + iR)) + 1#64 =
        leftPtr + BitVec.ofNat 64 (iL + iR + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    by_cases hlt : vR.toNat < vL.toNat
    · -- Case vR < vL: take vR, iL' = iL, iR' = iR + 1
      have hwVal : wVal = vR := by simp [wVal, hlt]
      have hDrop' : buf'.drop (L.length + (iR + 1)) = R.drop (iR + 1) := by
        rw [drift_list_drop_set_lt buf (iL + iR) (L.length + (iR + 1)) wVal (by omega)]
        have h1 := congrArg (List.drop 1) hDrop
        simpa [List.drop_drop, Nat.add_assoc] using h1
      have hMerge' : buf'.take (iL + (iR + 1)) ++
          stableMerge BitVec.toNat (L.drop iL) (R.drop (iR + 1)) =
          stableMerge BitVec.toNat L R := by
        have hIdx : iL + (iR + 1) = iL + iR + 1 := by omega
        rw [hIdx, hTake', hwVal, List.append_assoc, List.singleton_append]
        simp only [hlt, ↓reduceIte] at hStep
        rw [← hStep]; exact hMerge
      have hpL' : (if (BitVec.zeroExtend 32 vR).ult (BitVec.zeroExtend 32 vL) = true
          then scratchPtr + BitVec.ofNat 64 iL
          else (scratchPtr + BitVec.ofNat 64 iL) + 1#64) = scratchPtr + BitVec.ofNat 64 iL := by
        simp only [BitVec.ult, bv32_zext_w8_toNat, decide_eq_true hlt, ↓reduceIte]
      have hpR' : (if (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true
          then leftPtr + BitVec.ofNat 64 (L.length + iR)
          else (leftPtr + BitVec.ofNat 64 (L.length + iR)) + 1#64) =
          leftPtr + BitVec.ofNat 64 (L.length + (iR + 1)) := by
        have hfalse : (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = false := by
          simp only [BitVec.ule, bv32_zext_w8_toNat]; exact decide_eq_false (by omega)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hpLNe : scratchPtr + BitVec.ofNat 64 iL ≠ scratchPtr + BitVec.ofNat 64 L.length :=
        bv64_add_ofNat_ne_of_ne (by omega) (by omega) (by omega)
      rw [hpL', hpR', hdst', show iL + iR + 1 = iL + (iR + 1) by omega]
      by_cases hDone : iR + 1 = R.length
      · prog_branch_true by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            hDone, beq_self_eq_true]
        exact hBlk36 buf' iL (iR + 1) hBuf'Len (by omega) (by omega) (Or.inr hDone) hDrop' hMerge'
      · have hpRNe : leftPtr + BitVec.ofNat 64 (L.length + (iR + 1)) ≠
            leftPtr + BitVec.ofNat 64 (L.length + R.length) :=
          bv64_add_ofNat_ne_of_ne (by omega) (by omega) (by omega)
        prog_branch_false by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            beq_false_of_ne hpRNe]
        refine Entails.trans ?_ (ih ((L.length - iL) + (R.length - (iR + 1))) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ iL)
        refine Entails.trans ?_ (sepExists_intro _ (iR + 1))
        exact pure_sepConj_intro_left
          ⟨rfl, hBuf'Len, hiL, by omega, hDrop', hMerge', rfl⟩ Entails.rfl
    · -- Case vL ≤ vR: take vL, iL' = iL + 1, iR' = iR
      have hwVal : wVal = vL := by simp [wVal, hlt]
      have hDrop' : buf'.drop (L.length + iR) = R.drop iR := by
        rw [drift_list_drop_set_lt buf (iL + iR) (L.length + iR) wVal (by omega)]
        exact hDrop
      have hMerge' : buf'.take (iL + 1 + iR) ++
          stableMerge BitVec.toNat (L.drop (iL + 1)) (R.drop iR) =
          stableMerge BitVec.toNat L R := by
        have hIdx : iL + 1 + iR = iL + iR + 1 := by omega
        rw [hIdx, hTake', hwVal, List.append_assoc, List.singleton_append]
        simp only [hlt, ↓reduceIte] at hStep
        rw [← hStep]; exact hMerge
      have hpL' : (if (BitVec.zeroExtend 32 vR).ult (BitVec.zeroExtend 32 vL) = true
          then scratchPtr + BitVec.ofNat 64 iL
          else (scratchPtr + BitVec.ofNat 64 iL) + 1#64) = scratchPtr + BitVec.ofNat 64 (iL + 1) := by
        simp only [BitVec.ult, bv32_zext_w8_toNat, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hpR' : (if (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true
          then leftPtr + BitVec.ofNat 64 (L.length + iR)
          else (leftPtr + BitVec.ofNat 64 (L.length + iR)) + 1#64) =
          leftPtr + BitVec.ofNat 64 (L.length + iR) := by
        have htrue : (BitVec.zeroExtend 32 vL).ule (BitVec.zeroExtend 32 vR) = true := by
          simp only [BitVec.ule, bv32_zext_w8_toNat]; exact decide_eq_true (by omega)
        simp only [htrue, ↓reduceIte]
      rw [hpL', hpR', hdst', show iL + iR + 1 = iL + 1 + iR by omega]
      by_cases hDone : iL + 1 = L.length
      · prog_branch_true by
          simp only [hDone, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hBlk36 buf' (iL + 1) iR hBuf'Len (by omega) (by omega) (Or.inl hDone) hDrop' hMerge'
      · have hpLNe : scratchPtr + BitVec.ofNat 64 (iL + 1) ≠ scratchPtr + BitVec.ofNat 64 L.length :=
          bv64_add_ofNat_ne_of_ne (by omega) (by omega) (by omega)
        have hpRNe : leftPtr + BitVec.ofNat 64 (L.length + iR) ≠
            leftPtr + BitVec.ofNat 64 (L.length + R.length) :=
          bv64_add_ofNat_ne_of_ne (by omega) (by omega) (by omega)
        prog_branch_false by
          simp only [bne_iff_ne, hpLNe, ne_eq, not_false_eq_true, ↓reduceIte,
            beq_false_of_ne hpRNe]
        refine Entails.trans ?_ (ih ((L.length - (iL + 1)) + (R.length - iR)) _ (by omega))
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ buf')
        refine Entails.trans ?_ (sepExists_intro _ (iL + 1))
        refine Entails.trans ?_ (sepExists_intro _ iR)
        exact pure_sepConj_intro_left
          ⟨rfl, hBuf'Len, by omega, hiR, hDrop', hMerge', rfl⟩ Entails.rfl

/-! ## 5. Sorted Merge (`BLK 28 → BLK 17`) & Collapse Loop (`BLK 15 → BLK 39`) -/

/-- Helper to reclaim `ptsTo scratchPtr .full bs ∗ ptsToUninit (scratchPtr + m) (scLen - m)`
    into `ptsToUninit scratchPtr scLen` before an `Op.load` in `wpOps`. -/
private theorem wpOps_reclaim_scratch_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {scratchPtr : BitVec 64} {bs : List (BitVec 8)} {m scLen : Nat} {F : SepProp}
    (hLen : bs.length = m) (hm : m ≤ scLen) (hsc : scLen ≤ 2 ^ 64)
    (hCont : (ptsToUninit scratchPtr scLen ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :
    (ptsTo scratchPtr .full bs ∗
     ptsToUninit (scratchPtr + BitVec.ofNat 64 m) (scLen - m) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k := by
  have hRec : (ptsTo scratchPtr .full bs ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 m) (scLen - m)) ⊢
        |==> ptsToUninit scratchPtr scLen :=
    ptsToUninit_of_write_head scratchPtr scLen m bs hLen hm hsc
  have hStep : (ptsTo scratchPtr .full bs ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 m) (scLen - m) ∗ F) ⊢
        |==> (ptsToUninit scratchPtr scLen ∗ F) := by
    rw [← sepConj_assoc]
    exact Entails.trans (sepConj_mono hRec (Entails.refl F)) (bupd_frame_r _ _)
  have hElim := (instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k).elim_bupd
  exact Entails.trans hStep (Entails.trans (bupd_mono hCont) hElim)

/-- Helper to materialize `ptsToUninit a len` into `∀ bs, bs.length = len → ptsTo a .full bs`
    before an `Op.load` in `wpOps`. -/
private theorem wpOps_materialize_uninit_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {len : Nat} {F : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k :=
  (instElimUninitWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k).elim_uninit addr len F h

private theorem driftSortU8_blk16_finish
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood : Nat}
    {ptr scratchPtr cmpPtr scale : BitVec 64}
    {leftStart leftLen rightLen copyOff copyLen scUsed : Nat}
    {buf scBuf merged : List (BitVec 8)}
    {idx newPow : Nat} {F : SepProp}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLenHi : len0 < 2 ^ 30)
    (hScHi : scLen ≤ 2 ^ 63)
    (hScUsed : scUsed ≤ scLen)
    (hLeftStart : leftStart + (leftLen + rightLen) ≤ len0)
    (hBufLen : buf.length = leftLen + rightLen)
    (hScBufLen : scBuf.length = scUsed)
    (hCopyOff : copyOff + copyLen ≤ leftLen + rightLen)
    (hCopySc : copyLen ≤ scUsed)
    (hSrcOff : Nat)
    (hSrcBound : hSrcOff + copyLen ≤ scUsed)
    (hMergedEq : buf.take copyOff ++ (scBuf.drop hSrcOff).take copyLen ++ buf.drop (copyOff + copyLen) = merged)
    (hMergedLen : merged.length = leftLen + rightLen)
    (hPtrVa : ptr.toNat + len0 ≤ USER_VA_LIMIT)
    (hScVa : scratchPtr.toNat + scLen ≤ USER_VA_LIMIT)
    (hBlk17 :
      (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes merged) ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 newPow), .int .w64 (BitVec.ofNat 64 (leftLen + rightLen))]) :
    (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes buf) ∗
     ptsTo scratchPtr .full (u8ListBytes scBuf) ∗
     ptsToUninit (scratchPtr + BitVec.ofNat 64 scUsed) (scLen - scUsed) ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 16
        [.int .w64 (scratchPtr + BitVec.ofNat 64 hSrcOff),
         .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (ptr + BitVec.ofNat 64 leftStart + BitVec.ofNat 64 copyOff),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (hSrcOff + copyLen)),
         .int .w64 (BitVec.ofNat 64 newPow),
         .int .w64 (BitVec.ofNat 64 (leftLen + rightLen))] := by
  prog_enter
  prog_pure_n 3
  -- Split buf around [copyOff .. copyOff + copyLen) and scBuf around [hSrcOff .. hSrcOff + copyLen)
  let leftPtr := ptr + BitVec.ofNat 64 leftStart
  have hBufSplit := u8List_split3_seg leftPtr buf copyOff copyLen (by omega) (by omega)
  have hScSplit := u8List_split3_seg scratchPtr scBuf hSrcOff copyLen (by omega) (by omega)
  have hSubEq : (scratchPtr + BitVec.ofNat 64 (hSrcOff + copyLen)) -
      (scratchPtr + BitVec.ofNat 64 hSrcOff) = BitVec.ofNat 64 copyLen := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; bv_omega
  have hDstVa : (leftPtr + BitVec.ofNat 64 copyOff).toNat + copyLen ≤ 2 ^ 64 := by
    have h1 : leftPtr.toNat = ptr.toNat + leftStart := by
      simp only [leftPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hPtrVa; omega
    have h2 : (leftPtr + BitVec.ofNat 64 copyOff).toNat = ptr.toNat + leftStart + copyOff := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hPtrVa; omega
    unfold USER_VA_LIMIT at hPtrVa; omega
  have hSrcVa : (scratchPtr + BitVec.ofNat 64 hSrcOff).toNat + copyLen ≤ 2 ^ 64 := by
    have h1 : (scratchPtr + BitVec.ofNat 64 hSrcOff).toNat = scratchPtr.toNat + hSrcOff := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hScVa; omega
    unfold USER_VA_LIMIT at hScVa; omega
  let dstSeg := (buf.drop copyOff).take copyLen
  let srcSeg := (scBuf.drop hSrcOff).take copyLen
  have hCall := hExt.hMemcpy .full (u8ListBytes dstSeg) (u8ListBytes srcSeg)
  rw [hBufSplit, hScSplit]
  prog_ext_call! hCall => _
  · exact hExt.hFn2
  · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, hSubEq, u8ListBytes_length,
      dstSeg, srcSeg, List.length_take, List.length_drop, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : copyLen < 2 ^ 64)]
    exact ⟨by omega, by omega, hDstVa, hSrcVa⟩
  -- Recombine buf' = merged and scBuf, then reclaim scratchPtr while at `.load .w64 0`
  have hBufJoin : (ptsTo leftPtr .full (u8ListBytes (buf.take copyOff)) ∗
      ptsTo (leftPtr + BitVec.ofNat 64 copyOff) .full (u8ListBytes srcSeg) ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (copyOff + copyLen)) .full (u8ListBytes (buf.drop (copyOff + copyLen)))) =
      ptsTo leftPtr .full (u8ListBytes merged) := by
    rw [u8List_splice_mem leftPtr buf srcSeg copyOff copyLen (by omega) (by omega)
      (by simp [srcSeg]; omega), hMergedEq]
  have hScJoin : (ptsTo scratchPtr .full (u8ListBytes (scBuf.take hSrcOff)) ∗
      ptsTo (scratchPtr + BitVec.ofNat 64 hSrcOff) .full (u8ListBytes srcSeg) ∗
      ptsTo (scratchPtr + BitVec.ofNat 64 (hSrcOff + copyLen)) .full (u8ListBytes (scBuf.drop (hSrcOff + copyLen)))) =
      ptsTo scratchPtr .full (u8ListBytes scBuf) := hScSplit.symm
  have hPermRec : (ptsTo leftPtr .full (u8ListBytes (buf.take copyOff)) ∗
      ptsTo (leftPtr + BitVec.ofNat 64 copyOff) .full (u8ListBytes srcSeg) ∗
      ptsTo (leftPtr + BitVec.ofNat 64 (copyOff + copyLen)) .full (u8ListBytes (buf.drop (copyOff + copyLen))) ∗
      ptsTo scratchPtr .full (u8ListBytes (scBuf.take hSrcOff)) ∗
      ptsTo (scratchPtr + BitVec.ofNat 64 hSrcOff) .full (u8ListBytes srcSeg) ∗
      ptsTo (scratchPtr + BitVec.ofNat 64 (hSrcOff + copyLen)) .full (u8ListBytes (scBuf.drop (hSrcOff + copyLen))) ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 scUsed) (scLen - scUsed) ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) =
      (ptsTo scratchPtr .full (u8ListBytes scBuf) ∗
       ptsToUninit (scratchPtr + BitVec.ofNat 64 scUsed) (scLen - scUsed) ∗
       (ptsTo leftPtr .full (u8ListBytes merged) ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F)) := by
    rw [← hBufJoin, ← hScJoin]; sep_perm
  prog_pure_n 1
  simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
  have hPermRec' :
      ((ptsTo (leftPtr + BitVec.ofNat 64 copyOff) .full (u8ListBytes srcSeg) ∗
        ptsTo (scratchPtr + BitVec.ofNat 64 hSrcOff) .full (u8ListBytes srcSeg)) ∗
       (ptsTo leftPtr .full (u8ListBytes (buf.take copyOff)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (copyOff + copyLen)) .full (u8ListBytes (buf.drop (copyOff + copyLen)))) ∗
       (ptsTo scratchPtr .full (u8ListBytes (scBuf.take hSrcOff)) ∗
        ptsTo (scratchPtr + BitVec.ofNat 64 (hSrcOff + copyLen)) .full (u8ListBytes (scBuf.drop (hSrcOff + copyLen)))) ∗
       ptsToUninit (scratchPtr + BitVec.ofNat 64 scUsed) (scLen - scUsed) ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F) =
      (ptsTo scratchPtr .full (u8ListBytes scBuf) ∗
       ptsToUninit (scratchPtr + BitVec.ofNat 64 scUsed) (scLen - scUsed) ∗
       (ptsTo leftPtr .full (u8ListBytes merged) ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗ F)) := by
    rw [← hPermRec]; sep_perm
  rw [hPermRec']
  refine wpOps_reclaim_scratch_load (by rw [u8ListBytes_length, hScBufLen]) hScUsed (by omega) ?_
  unfold driftSortU8FixedSlots
  prog_steps_block
  refine Entails.trans ?_ hBlk17
  unfold driftSortU8FixedSlots; sep_perm

/-- Sorted merge (`BLK 28 → BLK 17`): merges two adjacent sorted runs `L` (`leftLen ≥ 1`) and
    `R` (`rightLen ≥ 1`) at `ptr + leftStart` using `scratchPtr` (`scLen ≥ min leftLen rightLen`),
    writing `stableMerge BitVec.toNat L R` into `ptr + leftStart` and returning `ptsToUninit scratchPtr scLen`. -/
theorem driftSortU8_blk28_mergeSorted
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood : Nat}
    {ptr scratchPtr cmpPtr scale s48 : BitVec 64}
    {leftStart leftLen rightLen idx newPow : Nat}
    {L R : List (BitVec 8)} {F : SepProp}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLenHi : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : scLen ≤ 2 ^ 63)
    (hLeftPos : 1 ≤ leftLen) (hRightPos : 1 ≤ rightLen)
    (hRange : leftStart + (leftLen + rightLen) ≤ len0)
    (hLLen : L.length = leftLen) (hRLen : R.length = rightLen)
    (hLSort : SortedByKey BitVec.toNat L) (hRSort : SortedByKey BitVec.toNat R)
    (hPtrVa : ptr.toNat + len0 ≤ USER_VA_LIMIT)
    (hBlk17 :
      (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
         (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 scLen), .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 newPow), .int .w64 (BitVec.ofNat 64 (leftLen + rightLen))]) :
    (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (L ++ R)) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
       (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 28
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (ptr + BitVec.ofNat 64 leftStart),
         .int .w64 (BitVec.ofNat 64 newPow),
         .int .w64 (BitVec.ofNat 64 (leftLen + rightLen)),
         .int .w64 (BitVec.ofNat 64 leftLen),
         .int .w64 (BitVec.ofNat 64 rightLen)] := by
  have hScPos : 0 < scLen := by omega
  have hPermSc : (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (L ++ R)) ∗
      ptsToUninit scratchPtr scLen ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
      driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
        (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) =
      (ptsToUninit scratchPtr scLen ∗
       (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (L ++ R)) ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
        driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
          (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by sep_perm
  rw [hPermSc]
  refine extract_pure_sep (ptsToUninit_va_bound hScPos) fun hScVa => ?_
  rw [← hPermSc]
  -- BLK 28: leftLen == 0 is false -> BLK 29
  prog_steps_block
  prog_branch_false by
    have hne : BitVec.ofNat 64 leftLen ≠ 0#64 := by
      intro h; have h1 := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64)] at h1; omega
    exact beq_false_of_ne hne
  -- BLK 29: minLen = min rightLen leftLen; scLen < minLen is false -> BLK 30
  prog_steps_block
  have hMinEq : (if (BitVec.ofNat 64 rightLen).ult (BitVec.ofNat 64 leftLen) = true
      then BitVec.ofNat 64 rightLen else BitVec.ofNat 64 leftLen) =
      BitVec.ofNat 64 (min rightLen leftLen) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64)]
    by_cases h : rightLen < leftLen
    · simp [h, Nat.min_eq_left (by omega : rightLen ≤ leftLen)]
    · simp [h, Nat.min_eq_right (by omega : leftLen ≤ rightLen)]
  rw [hMinEq]
  have hMinLeSc : min rightLen leftLen ≤ scLen := by omega
  prog_branch_false by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : min rightLen leftLen < 2 ^ 64)]
    exact decide_eq_false (by omega)
  -- BLK 30: materialize scratchPtr[0..minLen) before first load, then load scratchPtr, memcpy shorter half
  let leftPtr := ptr + BitVec.ofNat 64 leftStart
  let minLen := min rightLen leftLen
  prog_enter
  prog_pure_n 1
  -- Split scratchPtr into [0 .. minLen) and [minLen .. scLen), materialize [0 .. minLen)
  have hScSplit := ptsToUninit_split scratchPtr minLen (scLen - minLen) (by omega)
  rw [Nat.add_sub_cancel' hMinLeSc] at hScSplit
  have hPermMat : (ptsTo leftPtr .full (u8ListBytes (L ++ R)) ∗ ptsToUninit scratchPtr scLen ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
      driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
        (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) =
      (ptsToUninit scratchPtr minLen ∗
       (ptsTo leftPtr .full (u8ListBytes (L ++ R)) ∗
        ptsToUninit (scratchPtr + BitVec.ofNat 64 minLen) (scLen - minLen) ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
        driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
          (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by
    rw [hScSplit]; sep_perm
  rw [hPermMat]
  refine wpOps_materialize_uninit_load fun scInit hScInitLen => ?_
  unfold driftSortU8FixedSlots
  prog_steps_block
  have hSplitLR : ptsTo leftPtr .full (u8ListBytes (L ++ R)) =
      (ptsTo leftPtr .full (u8ListBytes L) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 leftLen) .full (u8ListBytes R)) := by
    have h := u8Array_split_at leftPtr .full (L ++ R) leftLen (by simp [hLLen]) (by simp [hLLen, hRLen]; omega)
    simpa [List.take_left' hLLen, List.drop_left' hLLen] using h
  have hScVaMin : scratchPtr.toNat + minLen ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hScVa; omega
  have hLeftVa : leftPtr.toNat + leftLen ≤ 2 ^ 64 := by
    have h1 : leftPtr.toNat = ptr.toNat + leftStart := by
      simp only [leftPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hPtrVa; omega
    unfold USER_VA_LIMIT at hPtrVa; omega
  have hMidVa : (leftPtr + BitVec.ofNat 64 leftLen).toNat + rightLen ≤ 2 ^ 64 := by
    have h1 : leftPtr.toNat = ptr.toNat + leftStart := by
      simp only [leftPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hPtrVa; omega
    have h2 : (leftPtr + BitVec.ofNat 64 leftLen).toNat = ptr.toNat + leftStart + leftLen := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]
      unfold USER_VA_LIMIT at hPtrVa; omega
    unfold USER_VA_LIMIT at hPtrVa; omega
  by_cases hGt : rightLen < leftLen
  · -- Case rightLen < leftLen: copy R to scratchPtr, backward merge (BLK 31 -> BLK 32 -> BLK 33 -> BLK 16)
    have hMinR : min rightLen leftLen = rightLen := Nat.min_eq_left (by omega)
    have hCopySrc : (if (BitVec.ofNat 64 rightLen).ult (BitVec.ofNat 64 leftLen) = true
        then leftPtr + BitVec.ofNat 64 leftLen else leftPtr) =
        leftPtr + BitVec.ofNat 64 leftLen := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64), decide_eq_true hGt, ↓reduceIte]
    rw [hCopySrc, hSplitLR]
    have hCall := hExt.hMemcpy .full scInit (u8ListBytes R)
    prog_ext_call! hCall => _
    · exact hExt.hFn2
    · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64,
        hScInitLen, minLen, hMinR, u8ListBytes_length, hRLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]
      exact ⟨trivial, trivial, by omega, hMidVa⟩
    simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
    prog_steps_block
    prog_branch_false by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]
      exact decide_eq_false (by omega)
    -- BLK 31: compute dst = (ptr - 1) + (leftStart + leftLen + rightLen) = leftPtr + (leftLen + rightLen - 1)
    unfold driftSortU8SpillSlots
    prog_steps_block
    have hDstInit : (ptr - 1#64) + BitVec.ofNat 64 (leftStart + leftLen + rightLen) =
        leftPtr + BitVec.ofNat 64 (L.length + R.length - 1) := by
      simp only [leftPtr, hLLen, hRLen]
      have h1 : (ptr - 1#64) + BitVec.ofNat 64 (leftStart + leftLen + rightLen) =
          ptr + (BitVec.ofNat 64 (leftStart + leftLen + rightLen) - 1#64) := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          BitVec.add_comm (-1#64), ← BitVec.add_assoc, BitVec.add_assoc]
      have h2 : BitVec.ofNat 64 (leftStart + leftLen + rightLen) - 1#64 =
          BitVec.ofNat 64 leftStart + BitVec.ofNat 64 (leftLen + rightLen - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [h1, h2, BitVec.add_assoc]
    have hLRJoin : (ptsTo leftPtr .full (u8ListBytes L) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 leftLen) .full (u8ListBytes R)) =
        ptsTo leftPtr .full (u8ListBytes (L ++ R)) := hSplitLR.symm
    rw [hDstInit]
    rw [show BitVec.ofNat 64 (min rightLen leftLen) = BitVec.ofNat 64 R.length by rw [hMinR, hRLen]]
    rw [show BitVec.ofNat 64 leftLen = BitVec.ofNat 64 L.length by rw [hLLen]]
    have hPerm32 :
        ((ptsTo scratchPtr .full (u8ListBytes R) ∗
          ptsTo (leftPtr + BitVec.ofNat 64 L.length) .full (u8ListBytes R)) ∗
         ptsTo leftPtr .full (u8ListBytes L) ∗
         ptsToUninit (scratchPtr + BitVec.ofNat 64 R.length) (scLen - minLen) ∗
         (ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
          ptsToU64 (ab 0 + 8#64) .full scale ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 len0) ∗
          ptsToU64 (ab 0 + 24#64) .full (ptr - 1#64) ∗
          ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
          ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗
          ptsToU64 (ab 0 + 80#64) .full ptr ∗
          ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen)) ∗
         (ptsToU64 (ab 0 + 40#64) .full (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗
          ptsToU64 (ab 0 + 48#64) .full s48 ∗
          ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 (leftStart + leftLen + rightLen))) ∗ F) =
        (ptsTo leftPtr .full (u8ListBytes (L ++ R)) ∗
         ptsTo scratchPtr .full (u8ListBytes R) ∗
         (ptsToUninit (scratchPtr + BitVec.ofNat 64 R.length) (scLen - R.length) ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
            (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by
      have hMinEqR : minLen = R.length := by dsimp only [minLen]; omega
      rw [hMinEqR, ← hLRJoin, hLLen]
      unfold driftSortU8FixedSlots driftSortU8SpillSlots; sep_perm
    rw [hPerm32]
    refine driftSortU8_blk32_mergeDown hLSort hRSort (by omega) ?_
      (L ++ R) L.length R.length (by simp) (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _)
      (by simp) (by simp)
    · intro buf' remL' remR' hBuf'Len hRL'le hRR'le hExit hTake' hMerge'
      -- BLK 33 -> BLK 16
      prog_steps_block
      have hMergedEq : buf'.take remL' ++ (R.drop 0).take remR' ++ buf'.drop (remL' + remR') =
          stableMerge BitVec.toNat L R := by
        rw [List.drop_zero]
        rcases hExit with hL0 | hR0
        · subst hL0
          simp only [List.take_zero, List.nil_append, Nat.zero_add] at hMerge' ⊢
          simpa using hMerge'
        · subst hR0
          simp only [List.take_zero, List.append_nil, Nat.add_zero] at hMerge' ⊢
          rw [hTake']; simpa using hMerge'
      have hMergeLen : (stableMerge BitVec.toNat L R).length = leftLen + rightLen := by
        rw [stableMerge_length, hLLen, hRLen]
      have hArgs16 :
          [Val.int .w64 scratchPtr,
           Val.int .w64 (ab 0 + 704#64),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (leftPtr + BitVec.ofNat 64 remL'),
           Val.int .w64 (scratchPtr + BitVec.ofNat 64 remR'),
           Val.int .w64 (BitVec.ofNat 64 newPow),
           Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen))] =
          [Val.int .w64 (scratchPtr + BitVec.ofNat 64 0),
           Val.int .w64 (ab 0 + 704#64),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (ptr + BitVec.ofNat 64 leftStart + BitVec.ofNat 64 remL'),
           Val.int .w64 (scratchPtr + BitVec.ofNat 64 (0 + remR')),
           Val.int .w64 (BitVec.ofNat 64 newPow),
           Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen))] := by
        simp [leftPtr]
      rw [hArgs16]
      have hPerm16 :
          (ptsTo leftPtr .full (u8ListBytes buf') ∗
           ptsTo scratchPtr .full (u8ListBytes R) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 R.length) (scLen - R.length) ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
           driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
             (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) =
          (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes buf') ∗
           ptsTo scratchPtr .full (u8ListBytes R) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 rightLen) (scLen - rightLen) ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
           (driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
             (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by
        rw [hRLen]
      rw [hPerm16]
      refine driftSortU8_blk16_finish hExt hLenHi hScHi (by omega) hRange
        (by omega) (by omega) (by omega) (by omega) 0 (by omega) hMergedEq hMergeLen hPtrVa hScVa ?_
      refine Entails.trans ?_ hBlk17; sep_perm
  · -- Case leftLen ≤ rightLen: copy L to scratchPtr, forward merge (BLK 34 -> BLK 35 -> BLK 36 -> BLK 16)
    have hMinL : min rightLen leftLen = leftLen := Nat.min_eq_right (by omega)
    have hCopySrc : (if (BitVec.ofNat 64 rightLen).ult (BitVec.ofNat 64 leftLen) = true
        then leftPtr + BitVec.ofNat 64 leftLen else leftPtr) = leftPtr := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64), decide_eq_false hGt, Bool.false_eq_true, ↓reduceIte]
    rw [hCopySrc, hSplitLR]
    have hCall := hExt.hMemcpy .full scInit (u8ListBytes L)
    prog_ext_call! hCall => _
    · exact hExt.hFn2
    · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64,
        hScInitLen, minLen, hMinL, u8ListBytes_length, hLLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64)]
      exact ⟨trivial, trivial, by omega, hLeftVa⟩
    simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
    prog_steps_block
    prog_branch_true by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : leftLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]
      exact decide_eq_true (by omega)
    -- BLK 34: load rightEnd = ptr + (leftStart + leftLen + rightLen), enter BLK 35
    unfold driftSortU8SpillSlots
    prog_steps_block
    have hRightEnd : ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen) =
        leftPtr + BitVec.ofNat 64 (L.length + R.length) := by
      simp only [leftPtr, hLLen, hRLen, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hLRJoin : (ptsTo leftPtr .full (u8ListBytes L) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 leftLen) .full (u8ListBytes R)) =
        ptsTo leftPtr .full (u8ListBytes (L ++ R)) := hSplitLR.symm
    have hArgs35 :
        [Val.int .w64 scratchPtr,
         Val.int .w64 (ab 0 + 704#64),
         Val.int .w64 (BitVec.ofNat 64 idx),
         Val.int .w64 (leftPtr + BitVec.ofNat 64 leftLen),
         Val.int .w64 (BitVec.ofNat 64 idx),
         Val.int .w64 leftPtr,
         Val.int .w64 (scratchPtr + BitVec.ofNat 64 (min rightLen leftLen)),
         Val.int .w64 (BitVec.ofNat 64 newPow),
         Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen)),
         Val.int .w64 (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen))] =
        [Val.int .w64 (scratchPtr + BitVec.ofNat 64 0),
         Val.int .w64 (ab 0 + 704#64),
         Val.int .w64 (BitVec.ofNat 64 idx),
         Val.int .w64 (leftPtr + BitVec.ofNat 64 (L.length + 0)),
         Val.int .w64 (BitVec.ofNat 64 idx),
         Val.int .w64 (leftPtr + BitVec.ofNat 64 (0 + 0)),
         Val.int .w64 (scratchPtr + BitVec.ofNat 64 L.length),
         Val.int .w64 (BitVec.ofNat 64 newPow),
         Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen)),
         Val.int .w64 (leftPtr + BitVec.ofNat 64 (L.length + R.length))] := by
      simp [hRightEnd, hMinL, hLLen]
    rw [hArgs35]
    have hPerm35 :
        ((ptsTo scratchPtr .full (u8ListBytes L) ∗
          ptsTo leftPtr .full (u8ListBytes L)) ∗
         ptsTo (leftPtr + BitVec.ofNat 64 leftLen) .full (u8ListBytes R) ∗
         ptsToUninit (scratchPtr + BitVec.ofNat 64 minLen) (scLen - minLen) ∗
         (ptsToU32 (ab 0 + 4#64) .full (eagerWord32 eager) ∗
          ptsToU64 (ab 0 + 8#64) .full scale ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 len0) ∗
          ptsToU64 (ab 0 + 24#64) .full (ptr - 1#64) ∗
          ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 minGood) ∗
          ptsToU64 (ab 0 + 56#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 72#64) .full scratchPtr ∗
          ptsToU64 (ab 0 + 80#64) .full ptr ∗
          ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 scLen)) ∗
         (ptsToU64 (ab 0 + 40#64) .full (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗
          ptsToU64 (ab 0 + 48#64) .full s48 ∗
          ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 (leftStart + leftLen + rightLen))) ∗ F) =
        (ptsTo leftPtr .full (u8ListBytes (L ++ R)) ∗
         ptsTo scratchPtr .full (u8ListBytes L) ∗
         (ptsToUninit (scratchPtr + BitVec.ofNat 64 L.length) (scLen - L.length) ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
            (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by
      have hMinEqL : minLen = L.length := by dsimp only [minLen]; omega
      rw [hMinEqL, ← hLRJoin]
      unfold driftSortU8FixedSlots driftSortU8SpillSlots; sep_perm
    rw [hPerm35]
    refine driftSortU8_blk35_mergeUp (by omega) ?_
      (L ++ R) 0 0 (by simp) (by omega) (by omega)
      (by simp) (by simp)
    · intro buf' iL' iR' hBuf'Len hiL'le hiR'le hExit hDrop' hMerge'
      -- BLK 36 -> BLK 16
      prog_steps_block
      have hMergedEq : buf'.take (iL' + iR') ++ (L.drop iL').take (L.length - iL') ++
          buf'.drop (iL' + iR' + (L.length - iL')) = stableMerge BitVec.toNat L R := by
        have hDropL : (L.drop iL').take (L.length - iL') = L.drop iL' :=
          List.take_of_length_le (by simp)
        rw [hDropL]
        rcases hExit with hLdone | hRdone
        · subst hLdone
          simp only [Nat.sub_self, Nat.add_zero, List.drop_length, List.append_nil] at hMerge' ⊢
          rw [hDrop']
          simpa using hMerge'
        · subst hRdone
          have hEnd : iL' + R.length + (L.length - iL') = buf'.length := by omega
          rw [hEnd, List.drop_length, List.append_nil]
          simpa [List.drop_length] using hMerge'
      have hMergeLen : (stableMerge BitVec.toNat L R).length = leftLen + rightLen := by
        rw [stableMerge_length, hLLen, hRLen]
      have hArgs16 :
          [Val.int .w64 (scratchPtr + BitVec.ofNat 64 iL'),
           Val.int .w64 (ab 0 + 704#64),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (leftPtr + BitVec.ofNat 64 (iL' + iR')),
           Val.int .w64 (scratchPtr + BitVec.ofNat 64 L.length),
           Val.int .w64 (BitVec.ofNat 64 newPow),
           Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen))] =
          [Val.int .w64 (scratchPtr + BitVec.ofNat 64 iL'),
           Val.int .w64 (ab 0 + 704#64),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (BitVec.ofNat 64 idx),
           Val.int .w64 (ptr + BitVec.ofNat 64 leftStart + BitVec.ofNat 64 (iL' + iR')),
           Val.int .w64 (scratchPtr + BitVec.ofNat 64 (iL' + (L.length - iL'))),
           Val.int .w64 (BitVec.ofNat 64 newPow),
           Val.int .w64 (BitVec.ofNat 64 (leftLen + rightLen))] := by
        have hEq : iL' + (L.length - iL') = L.length := by omega
        simp [leftPtr, hEq]
      rw [hArgs16]
      have hPerm16 :
          (ptsTo leftPtr .full (u8ListBytes buf') ∗
           ptsTo scratchPtr .full (u8ListBytes L) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 L.length) (scLen - L.length) ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
           driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
             (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F) =
          (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes buf') ∗
           ptsTo scratchPtr .full (u8ListBytes L) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 leftLen) (scLen - leftLen) ∗
           driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
           (driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + rightLen)) s48
             (BitVec.ofNat 64 (leftStart + leftLen + rightLen)) ∗ F)) := by
        dsimp only [leftPtr]; rw [hLLen]
      rw [hPerm16]
      refine driftSortU8_blk16_finish hExt hLenHi hScHi (by omega) hRange
        (by omega) (by omega) (by omega) (by omega) iL' (by omega) hMergedEq hMergeLen hPtrVa hScVa ?_
      refine Entails.trans ?_ hBlk17; sep_perm

private theorem list_eq_dropLast_append_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l = l.dropLast ++ [l.getLast h]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: ys, _ => by
    have ih := list_eq_dropLast_append_getLast (y :: ys) (List.cons_ne_nil y ys)
    simpa [List.dropLast, List.getLast] using congrArg (x :: ·) ih

/-- Powersort collapse loop (`BLK 15 → BLK 18 → BLK 19..38 → BLK 39`):
    repeatedly merges the top-of-stack run `curRun` with `runs[top - 1]` while `top ≥ 2` and
    `powers[top - 1] ≥ newPow`, restoring `len` and `nextRun` at `BLK 38` and jumping to `BLK 39`. -/
theorem driftSortU8_blk15_collapse
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 scLen mcs qsortStack minGood : Nat}
    {ptr scratchPtr cmpPtr scale s40 s48 s64 nextRun : BitVec 64}
    {xs0 xs : List (BitVec 8)} {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {below : List (Nat × Bool)} {curLen scanPos top newPow : Nat} {curSorted : Bool}
    (hExt : DriftSortU8ExtHyps P ext eager len0 scLen mcs qsortStack)
    (hLen2 : 2 ≤ len0) (hLenHi : len0 < 2 ^ 30)
    (hXs0Len : xs0.length = len0) (hXsLen : xs.length = len0)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen) (hScHi : scLen ≤ 2 ^ 63)
    (hScanLe : scanPos ≤ len0)
    (hTop2 : 2 ≤ top)
    (hBelowLen : below.length = top - 1)
    (hRunsMatch : DriftRunsMatch id BitVec.toNat xs0 xs scLen eager 0 (below ++ [(curLen, curSorted)]))
    (hTotal : runsTotal (below ++ [(curLen, curSorted)]) = scanPos)
    (hTail : xs.drop scanPos = xs0.drop scanPos)
    (hRunsArr : DriftRunsArrayMatch runsMem below)
    (hPowInv : DriftPowersInv powersMem top)
    (hPowBound : newPow ≤ 63)
    (hBlk39 : ∀ (xs' : List (BitVec 8)) (below' : List (Nat × Bool))
      (curLen' top' : Nat) (curSorted' : Bool) (s40' s48' s64' : BitVec 64),
      xs'.length = len0 →
      xs'.drop scanPos = xs0.drop scanPos →
      1 ≤ top' → top' ≤ top →
      below'.length = top' - 1 →
      DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0 (below' ++ [(curLen', curSorted')]) →
      runsTotal (below' ++ [(curLen', curSorted')]) = scanPos →
      DriftRunsArrayMatch runsMem below' →
      DriftPowersInv powersMem top' →
      (2 ≤ top' → (powersMem.getD (top' - 1) 0#8).toNat < newPow) →
      (ptsTo ptr .full (u8ListBytes xs') ∗
       ptsToUninit scratchPtr scLen ∗
       driftSortU8Pads ab ∗
       driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU8SpillSlots ab s40' s48' s64' ∗
       ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 39
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 704#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 (ab 0 + 96#64),
         .int .w64 (driftRunWord curLen' curSorted'),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (ab 0 + 630#64),
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 nextRun,
         .int .w64 (BitVec.ofNat 64 newPow)]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsToUninit scratchPtr scLen ∗
     driftSortU8Pads ab ∗
     driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU8SpillSlots ab s40 s48 s64 ∗
     ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU8_l2 ab post tailPost onExit 15
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 704#64),
         .int .w64 (ab 0 + 96#64),
         .int .w64 (driftRunWord curLen curSorted),
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 (ab 0 + 630#64),
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 nextRun,
         .int .w64 (BitVec.ofNat 64 newPow)] := by
  -- Extract ptr VA bound once
  have hXsNe : u8ListBytes xs ≠ [] := by
    intro h; have := congrArg List.length h; simp [u8ListBytes_length, hXsLen] at this; omega
  refine extract_pure_sep (ptsTo_va_bound hXsNe) fun hPtrVa => ?_
  rw [u8ListBytes_length, hXsLen] at hPtrVa
  -- BLK 15: spill s48 = nextRun, s64 = scanPos, s40 = ptr + scanPos -> BLK 18
  unfold driftSortU8FixedSlots driftSortU8SpillSlots
  prog_steps_block
  -- Loop invariant at BLK 18 indexed by top' ≥ 2
  let inv : Nat → List Val → SepProp := fun top' args =>
    ∃ₛ (xs' : List (BitVec 8)) (below' : List (Nat × Bool)) (curLen' : Nat) (curSorted' : Bool),
      ⌜xs'.length = len0 ∧
        xs'.drop scanPos = xs0.drop scanPos ∧
        2 ≤ top' ∧ top' ≤ top ∧
        below'.length = top' - 1 ∧
        DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0 (below' ++ [(curLen', curSorted')]) ∧
        runsTotal (below' ++ [(curLen', curSorted')]) = scanPos ∧
        DriftRunsArrayMatch runsMem below' ∧
        DriftPowersInv powersMem top' ∧
        args = [.int .w64 (BitVec.ofNat 64 scLen),
                .int .w64 (ab 0 + 704#64),
                .int .w64 (ab 0 + 96#64),
                .int .w64 (driftRunWord curLen' curSorted'),
                .int .w64 (BitVec.ofNat 64 top'),
                .int .w64 (ab 0 + 630#64),
                .int .w64 (BitVec.ofNat 64 scanPos),
                .int .w64 (BitVec.ofNat 64 newPow)]⌝ ∗
      ptsTo ptr .full (u8ListBytes xs') ∗
      ptsToUninit scratchPtr scLen ∗
      driftSortU8Pads ab ∗
      driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
      driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
      ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
      ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := driftSortU8_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) (loopBlk := 18) inv ?_
  · refine Entails.trans ?_ (hLoop top _)
    dsimp only [inv]
    refine Entails.trans ?_ (sepExists_intro _ xs)
    refine Entails.trans ?_ (sepExists_intro _ below)
    refine Entails.trans ?_ (sepExists_intro _ curLen)
    refine Entails.trans ?_ (sepExists_intro _ curSorted)
    refine pure_sepConj_intro_left
      ⟨hXsLen, hTail, hTop2, Nat.le_refl _, hBelowLen, hRunsMatch, hTotal, hRunsArr, hPowInv, rfl⟩ ?_
    unfold driftSortU8FixedSlots driftSortU8SpillSlots
    sep_perm
  · intro top' args ih
    refine sepExists_elim fun xs' => sepExists_elim fun below' =>
      sepExists_elim fun curLen' => sepExists_elim fun curSorted' =>
      pure_sepConj_elim_left fun ⟨hXs'Len, hTail', hTop'2, hTop'Le, hBelow'Len,
        hRM', hTot', hRA', hPI', hArgs⟩ => ?_
    subst hArgs
    have hTop'Le65 : top' ≤ 65 := hPI'.top_le
    have hPowLen : powersMem.length = 66 := hPI'.1
    have hRunsLen : runsMem.length = 66 := hRA'.1
    let idx := top' - 1
    have hIdxSub : BitVec.ofNat 64 top' - 1#64 = BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    -- BLK 18: load powersMem[top' - 1] and compare < newPow
    prog_enter
    prog_pure_n 3
    have hPermPow : (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
        driftSortU8Pads ab ∗
        driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
        driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
        ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
        ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) =
        (ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem) ∗
         (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
          driftSortU8Pads ab ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
          ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem))) := by sep_perm
    rw [hPermPow]
    refine wpOps_load_u8List_u8 (i := idx)
      (by change ab 0 + 630#64 + (BitVec.ofNat 64 top' - 1#64) = _; rw [hIdxSub]) (by omega) ?_
    rw [← hPermPow]
    prog_steps_block
    have hPowGetD : powersMem.getD idx 0#8 = powersMem[idx]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < powersMem.length)]
    have hNewPow32 : (BitVec.truncate 32 (BitVec.ofNat 64 newPow)).toNat = newPow := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newPow < 2 ^ 32)]
    by_cases hPowLt : (powersMem[idx]'(by omega)).toNat < newPow
    · -- Exit collapse loop to BLK 38 -> BLK 39
      prog_branch_true by
        simp only [BitVec.ult, bv32_zext_w8_toNat, hNewPow32]
        exact decide_eq_true hPowLt
      unfold driftSortU8FixedSlots driftSortU8SpillSlots
      prog_steps_block
      refine Entails.trans ?_ (hBlk39 xs' below' curLen' top' curSorted'
        (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos)
        hXs'Len hTail' (by omega) hTop'Le hBelow'Len hRM' hTot' hRA' hPI'
        (fun _ => by rw [hPowGetD]; exact hPowLt))
      unfold driftSortU8FixedSlots driftSortU8SpillSlots
      sep_perm
    · -- Continue collapse: pop leftRun = runsMem[idx] at BLK 19
      prog_branch_false by
        simp only [BitVec.ult, bv32_zext_w8_toNat, hNewPow32]
        exact decide_eq_false hPowLt
      -- Split below' = below'' ++ [(leftLen, leftSorted)]
      have hBelowNe : below' ≠ [] := by intro h; simp [h] at hBelow'Len; omega
      let below'' := below'.dropLast
      let lastRun := below'.getLast hBelowNe
      have hBelowEq : below' = below'' ++ [lastRun] :=
        list_eq_dropLast_append_getLast below' hBelowNe
      rcases hLastEq : lastRun with ⟨leftLen, leftSorted⟩
      rw [hLastEq] at hBelowEq
      have hBelow''Len : below''.length = idx - 1 := by
        have := congrArg List.length hBelowEq; simp at this; omega
      have hLeftWord : runsMem[idx]'(by omega) = driftRunWord leftLen leftSorted := by
        have h := hRA'.2.2 (idx - 1) (by omega) (by omega)
        have hIdx1 : idx - 1 + 1 = idx := by omega
        have hElem : below'[idx - 1]'(by omega) = (leftLen, leftSorted) := by
          simp [hBelowEq, hBelow''Len]
        simpa [hIdx1, hElem] using h
      have hRA'' : DriftRunsArrayMatch runsMem below'' := by
        refine ⟨hRA'.1, by omega, fun i hi hri => ?_⟩
        have h := hRA'.2.2 i (by omega) hri
        have hElem : below'[i]'(by omega) = below''[i]'hi := by
          simp [hBelowEq, List.getElem_append_left hi]
        simpa [hElem] using h
      have hPI'' : DriftPowersInv powersMem idx := hPI'.shrink (by omega)
      -- Split DriftRunsMatch on below'' ++ [(leftLen, leftSorted), (curLen', curSorted')]
      have hStkAssoc : below' ++ [(curLen', curSorted')] =
          below'' ++ ([(leftLen, leftSorted)] ++ [(curLen', curSorted')]) := by
        rw [hBelowEq, List.append_assoc]
      rw [hStkAssoc] at hRM' hTot'
      obtain ⟨hRM_below'', hRM_pair⟩ := hRM'.split_append
      let leftStart := runsTotal below''
      have hTotEq : leftStart + leftLen + curLen' = scanPos := by
        simp only [runsTotal_append, runsTotal_cons, runsTotal_nil] at hTot'
        dsimp only [leftStart]; omega
      rcases hRM_pair with ⟨hLeftPos, hLeftEag, hLeftSort, hLeftUns, hRM_cur⟩
      rcases hRM_cur with ⟨hCurPos, hCurEag, hCurSort, hCurUns, _⟩
      simp only [Nat.zero_add] at hLeftSort hLeftUns hCurSort hCurUns
      -- BLK 19: load runsMem[idx]
      prog_enter
      prog_pure_n 3
      have hPermRuns : (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
          driftSortU8Pads ab ∗
          driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
          ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
          ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) =
          (ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
           (ptsTo ptr .full (u8ListBytes xs') ∗ ptsToUninit scratchPtr scLen ∗
            driftSortU8Pads ab ∗
            driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
            driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
            ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem))) := by sep_perm
      rw [hPermRuns]
      refine wpOps_load_u64List_u8 (i := idx) ?_ (by omega) ?_
      · change (ab 0 + 96#64) + ((BitVec.ofNat 64 top' - 1#64) <<< 3) =
            (ab 0 + 96#64) + BitVec.ofNat 64 (8 * idx)
        rw [hIdxSub]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      rw [← hPermRuns, hLeftWord]
      prog_steps_block
      have hLsrCur : driftRunWord curLen' curSorted' >>> 1 = BitVec.ofNat 64 curLen' :=
        driftRunWord_lsr1 (by omega)
      have hLsrLeft : driftRunWord leftLen leftSorted >>> 1 = BitVec.ofNat 64 leftLen :=
        driftRunWord_lsr1 (by omega)
      have hOrrAnd : (BitVec.zeroExtend 64 ((driftRunWord leftLen leftSorted).truncate 32 |||
          (driftRunWord curLen' curSorted').truncate 32) &&& 1#64) =
          if (leftSorted || curSorted') then 1#64 else 0#64 :=
        driftRunWord_orr_and1
      have hAddLen : BitVec.ofNat 64 leftLen + BitVec.ofNat 64 curLen' =
          BitVec.ofNat 64 (leftLen + curLen') := (BitVec.ofNat_add leftLen curLen').symm
      rw [hLsrCur, hLsrLeft, hOrrAnd, hAddLen, hIdxSub]
      by_cases hLazyMerge : leftLen + curLen' ≤ scLen ∧ leftSorted = false ∧ curSorted' = false
      · -- Case 1: both unsorted & merged length ≤ scLen -> BLK 24 (lazy merge)
        rcases hLazyMerge with ⟨hSumLe, hLS_f, hCS_f⟩
        prog_branch_true by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : leftLen + curLen' < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64),
            decide_eq_true hSumLe, ↓reduceIte, hLS_f, hCS_f, Bool.or_false,
            Bool.false_eq_true, beq_self_eq_true]
        -- BLK 24: newCurRun = driftRunWord (leftLen + curLen') false
        prog_steps_block
        have hNewWord : BitVec.ofNat 64 (leftLen + curLen') <<< 1 =
            driftRunWord (leftLen + curLen') false := driftRunWord_make_false (by omega)
        rw [hNewWord]
        have hRM_new : DriftRunsMatch id BitVec.toNat xs0 xs' scLen eager 0
            (below'' ++ [(leftLen + curLen', false)]) := by
          refine hRM_below''.append ?_
          rw [Nat.zero_add]
          refine ⟨by omega, fun he => by cases eager <;> simp_all, fun hf => Bool.noConfusion hf,
            fun _ => ⟨hSumLe, ?_⟩, trivial⟩
          rw [drift_list_drop_take_split xs' leftStart leftLen curLen',
              drift_list_drop_take_split xs0 leftStart leftLen curLen',
              (hLeftUns hLS_f).2, (hCurUns hCS_f).2]
        have hTot_new : runsTotal (below'' ++ [(leftLen + curLen', false)]) = scanPos := by
          simp only [runsTotal_append, runsTotal_cons, runsTotal_nil]; omega
        by_cases hIdxGt1 : 1 < idx
        · prog_branch_true by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
            exact decide_eq_true hIdxGt1
          refine Entails.trans ?_ (ih idx _ (by omega))
          dsimp only [inv]
          refine Entails.trans ?_ (sepExists_intro _ xs')
          refine Entails.trans ?_ (sepExists_intro _ below'')
          refine Entails.trans ?_ (sepExists_intro _ (leftLen + curLen'))
          refine Entails.trans ?_ (sepExists_intro _ false)
          exact pure_sepConj_intro_left
            ⟨hXs'Len, hTail', by omega, by omega, hBelow''Len, hRM_new, hTot_new, hRA'', hPI'', rfl⟩
            Entails.rfl
        · -- idx = 1 -> BLK 25 -> BLK 37 -> BLK 38 -> BLK 39
          have hIdx1 : idx = 1 := by omega
          prog_branch_false by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
            exact decide_eq_false hIdxGt1
          unfold driftSortU8FixedSlots driftSortU8SpillSlots
          prog_steps_block
          prog_steps_block
          prog_steps_block
          refine Entails.trans ?_ (hBlk39 xs' below'' (leftLen + curLen') 1 false
            (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos)
            hXs'Len hTail' (Nat.le_refl _) (by omega) (by omega) hRM_new hTot_new hRA''
            (hPI''.shrink (by omega)) (fun h => by omega))
          unfold driftSortU8FixedSlots driftSortU8SpillSlots
          sep_perm
      · -- Case 2: at least one sorted OR merged length > scLen -> BLK 20
        prog_branch_false by
          by_cases hSumLe : leftLen + curLen' ≤ scLen
          · have hOr : (leftSorted || curSorted') = true := by
              cases leftSorted <;> cases curSorted' <;> simp_all
            simp only [BitVec.ule, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : leftLen + curLen' < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64),
              decide_eq_true hSumLe, ↓reduceIte, hOr]
            decide
          · simp only [BitVec.ule, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : leftLen + curLen' < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64),
              decide_eq_false hSumLe, Bool.false_eq_true, ↓reduceIte]
        -- BLK 20: compute leftPtr = ptr + (scanPos - (leftLen + curLen')) = ptr + leftStart
        unfold driftSortU8FixedSlots
        prog_steps_block
        have hSubStart : BitVec.ofNat 64 scanPos - BitVec.ofNat 64 (leftLen + curLen') =
            BitVec.ofNat 64 leftStart := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [hSubStart]
        have hBit0Left : ((driftRunWord leftLen leftSorted &&& 1#64) == 0#64) = !leftSorted := by
          simpa using driftRunWord_bit0 (rLen := leftLen) (rSorted := leftSorted)
        have hBit0Cur : ((driftRunWord curLen' curSorted' &&& 1#64) == 0#64) = !curSorted' := by
          simpa using driftRunWord_bit0 (rLen := curLen') (rSorted := curSorted')
        -- Continuation at BLK 22/28 once both L and R are sorted!
        have hAfterBothSorted : ∀ (xs2 : List (BitVec 8)),
            xs2.length = len0 →
            xs2.take leftStart = xs'.take leftStart →
            xs2.drop scanPos = xs0.drop scanPos →
            StableSortedByKey BitVec.toNat
              ((xs0.drop leftStart).take leftLen) ((xs2.drop leftStart).take leftLen) →
            StableSortedByKey BitVec.toNat
              ((xs0.drop (leftStart + leftLen)).take curLen')
              ((xs2.drop (leftStart + leftLen)).take curLen') →
            (ptsTo ptr .full (u8ListBytes xs2) ∗
             ptsToUninit scratchPtr scLen ∗
             driftSortU8Pads ab ∗
             driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
             driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
             ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
             ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
              driftSortU8_l2 ab post tailPost onExit 28
              [.int .w64 (BitVec.ofNat 64 scLen),
               .int .w64 (ab 0 + 704#64),
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (ptr + BitVec.ofNat 64 leftStart),
               .int .w64 (BitVec.ofNat 64 newPow),
               .int .w64 (BitVec.ofNat 64 (leftLen + curLen')),
               .int .w64 (BitVec.ofNat 64 leftLen),
               .int .w64 (BitVec.ofNat 64 curLen')] := by
          intro xs2 hXs2Len hTake2 hDrop2 hLS2 hRS2
          let L := (xs2.drop leftStart).take leftLen
          let R := (xs2.drop (leftStart + leftLen)).take curLen'
          have hLR : (xs2.drop leftStart).take (leftLen + curLen') = L ++ R :=
            drift_list_drop_take_split xs2 leftStart leftLen curLen'
          have hSplitXs2 := u8List_split3_seg ptr xs2 leftStart (leftLen + curLen')
            (by omega) (by omega)
          rw [hLR] at hSplitXs2
          rw [hSplitXs2]
          rw [show scanPos = leftStart + leftLen + curLen' by omega]
          have hPerm28 :
              ((ptsTo ptr .full (u8ListBytes (xs2.take leftStart)) ∗
                ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (L ++ R)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + (leftLen + curLen'))) .full
                  (u8ListBytes (xs2.drop (leftStart + (leftLen + curLen'))))) ∗
               ptsToUninit scratchPtr scLen ∗
               driftSortU8Pads ab ∗
               driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
               driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + curLen')) nextRun
                 (BitVec.ofNat 64 (leftStart + leftLen + curLen')) ∗
               ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
               ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) =
              (ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes (L ++ R)) ∗
               ptsToUninit scratchPtr scLen ∗
               driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
               driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 (leftStart + leftLen + curLen')) nextRun
                 (BitVec.ofNat 64 (leftStart + leftLen + curLen')) ∗
               (ptsTo ptr .full (u8ListBytes (xs2.take leftStart)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + (leftLen + curLen'))) .full
                  (u8ListBytes (xs2.drop (leftStart + (leftLen + curLen')))) ∗
                driftSortU8Pads ab ∗
                ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
                ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem))) := by sep_perm
          rw [hPerm28]
          refine driftSortU8_blk28_mergeSorted hExt hLenHi hScLo hScHi
            hLeftPos hCurPos (by omega)
            (by dsimp only [L]; rw [List.length_take, List.length_drop]; omega)
            (by dsimp only [R]; rw [List.length_take, List.length_drop]; omega)
            hLS2.2.1 hRS2.2.1 hPtrVa ?_
          · -- BLK 17: splice merged back into xs3, update curRun = driftRunWord (leftLen + curLen') true
            let merged := stableMerge BitVec.toNat L R
            let xs3 := xs2.take leftStart ++ merged ++ xs2.drop (leftStart + (leftLen + curLen'))
            have hMergedLen : merged.length = leftLen + curLen' := by
              rw [stableMerge_length]; simp [L, R]; omega
            have hXs3Join : (ptsTo ptr .full (u8ListBytes (xs2.take leftStart)) ∗
                ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes merged) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + (leftLen + curLen'))) .full
                  (u8ListBytes (xs2.drop (leftStart + (leftLen + curLen'))))) =
                ptsTo ptr .full (u8ListBytes xs3) :=
              u8List_splice_mem ptr xs2 merged leftStart (leftLen + curLen')
                (by omega) (by omega) hMergedLen
            have hXs3Len : xs3.length = len0 := by
              simp [xs3, List.length_take, List.length_drop, hMergedLen]; omega
            have hXs3Take : xs3.take leftStart = xs'.take leftStart := by
              rw [← hTake2]; dsimp only [xs3]
              rw [List.append_assoc, List.take_left' (by simp; omega)]
            have hXs3Drop : xs3.drop scanPos = xs0.drop scanPos := by
              rw [← hDrop2]; dsimp only [xs3]
              have h1 : (xs2.take leftStart ++ merged).length = scanPos := by
                simp [List.length_take, hMergedLen]; omega
              rw [List.drop_left' h1, show leftStart + (leftLen + curLen') = scanPos by omega]
            have hXs3Seg : (xs3.drop leftStart).take (leftLen + curLen') = merged := by
              dsimp only [xs3]
              rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hMergedLen]
            have hMergedStable : StableSortedByKey BitVec.toNat
                ((xs0.drop leftStart).take (leftLen + curLen')) merged := by
              rw [drift_list_drop_take_split xs0 leftStart leftLen curLen']
              exact StableSortedByKey.of_stableMerge hLS2 hRS2
            have hRM3 : DriftRunsMatch id BitVec.toNat xs0 xs3 scLen eager 0
                (below'' ++ [(leftLen + curLen', true)]) := by
              refine (hRM_below''.congr_prefix (by simpa [leftStart] using hXs3Take)).append ?_
              rw [Nat.zero_add]
              refine ⟨by omega, fun _ => rfl, fun _ => ?_, fun hf => Bool.noConfusion hf, trivial⟩
              simpa [List.map_id, hXs3Seg, leftStart] using hMergedStable
            have hTot3 : runsTotal (below'' ++ [(leftLen + curLen', true)]) = scanPos := by
              simp only [runsTotal_append, runsTotal_cons, runsTotal_nil]; omega
            unfold driftSortU8SpillSlots
            prog_steps_block
            have hNewWord : 1#64 ||| (BitVec.ofNat 64 (leftLen + curLen') <<< 1) =
                driftRunWord (leftLen + curLen') true := driftRunWord_make_true (by omega)
            rw [hNewWord, show leftStart + leftLen + curLen' = scanPos by omega]
            by_cases hIdxLe1 : idx ≤ 1
            · -- Exit to BLK 37 -> BLK 38 -> BLK 39
              prog_branch_true by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
                exact decide_eq_true hIdxLe1
              unfold driftSortU8FixedSlots
              prog_steps_block
              prog_steps_block
              refine Entails.trans ?_ (hBlk39 xs3 below'' (leftLen + curLen') 1 true
                (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos)
                hXs3Len hXs3Drop (Nat.le_refl _) (by omega) (by omega) hRM3 hTot3 hRA''
                (hPI''.shrink (by omega)) (fun h => by omega))
              unfold driftSortU8FixedSlots driftSortU8SpillSlots
              rw [← hXs3Join]; sep_perm
            · -- Loop back to BLK 18 with top := idx ≥ 2
              prog_branch_false by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
                exact decide_eq_false hIdxLe1
              refine Entails.trans ?_ (ih idx _ (by omega))
              dsimp only [inv]
              refine Entails.trans ?_ (sepExists_intro _ xs3)
              refine Entails.trans ?_ (sepExists_intro _ below'')
              refine Entails.trans ?_ (sepExists_intro _ (leftLen + curLen'))
              refine Entails.trans ?_ (sepExists_intro _ true)
              refine pure_sepConj_intro_left
                ⟨hXs3Len, hXs3Drop, by omega, by omega, hBelow''Len, hRM3, hTot3, hRA'', hPI'', rfl⟩ ?_
              unfold driftSortU8SpillSlots
              rw [← hXs3Join]; sep_perm
        -- Helper for BLK 27 (sort right run when curSorted' = false) -> BLK 28
        have hBlk27 : ∀ (xs1 : List (BitVec 8)),
            curSorted' = false →
            xs1.length = len0 →
            xs1.take leftStart = xs'.take leftStart →
            xs1.drop (leftStart + leftLen) = xs'.drop (leftStart + leftLen) →
            StableSortedByKey BitVec.toNat
              ((xs0.drop leftStart).take leftLen) ((xs1.drop leftStart).take leftLen) →
            (ptsTo ptr .full (u8ListBytes xs1) ∗
             ptsToUninit scratchPtr scLen ∗
             driftSortU8Pads ab ∗
             driftSortU8FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
             driftSortU8SpillSlots ab (ptr + BitVec.ofNat 64 scanPos) nextRun (BitVec.ofNat 64 scanPos) ∗
             ptsTo (ab 0 + 96#64) .full (u64ListBytes runsMem) ∗
             ptsTo (ab 0 + 630#64) .full (u8ListBytes powersMem)) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
              driftSortU8_l2 ab post tailPost onExit 27
              [.int .w64 (ab 0 + 704#64),
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (ptr + BitVec.ofNat 64 leftStart),
               .int .w64 (BitVec.ofNat 64 newPow),
               .int .w64 (BitVec.ofNat 64 (leftLen + curLen')),
               .int .w64 (BitVec.ofNat 64 leftLen),
               .int .w64 (BitVec.ofNat 64 curLen')] := by
          intro xs1 hCS_f hXs1Len hTake1 hDrop1 hLS1
          have hEagF : eager = false := by
            cases hE : eager with
            | false => rfl
            | true => exact absurd (hCurEag hE) (by rw [hCS_f]; decide)
          have hCurLeSc : curLen' ≤ scLen := (hCurUns hCS_f).1
          have hCurOrig : (xs1.drop (leftStart + leftLen)).take curLen' =
              (xs0.drop (leftStart + leftLen)).take curLen' := by
            rw [hDrop1]; exact (hCurUns hCS_f).2
          let subR := (xs1.drop (leftStart + leftLen)).take curLen'
          have hSubRLen : subR.length = curLen' := by simp [subR]; omega
          have hSplit1 := u8List_split3_seg ptr xs1 (leftStart + leftLen) curLen'
            (by omega) (by omega)
          rw [hSplit1]
          unfold driftSortU8FixedSlots
          prog_enter
          prog_steps_block
          have hClzEq : BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 curLen' ||| 1#64)) =
              (BitVec.ofNat 64 curLen' ||| 1#64).clz := by
            apply BitVec.eq_of_toNat_eq; simp [bvClz64_eq_clz_toNat]
          have hLim := driftsort_clz_limit_bv32 (n := curLen')
          have hLimLe : driftsortQsortMaxLimit curLen' ≤ driftsortQsortMaxLimit len0 :=
            driftsortQsortMaxLimit_mono (by omega) (by omega)
          have hCall := hExt.hQsortFull hEagF subR (driftsortQsortMaxLimit curLen')
            (by omega) hLimLe
          have hAddrR : (ptr + BitVec.ofNat 64 leftStart) + BitVec.ofNat 64 leftLen =
              ptr + BitVec.ofNat 64 (leftStart + leftLen) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [hAddrR, hClzEq]
          prog_ext_call! hCall => _
          · exact hExt.hFn1
          · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, hSubRLen]
            refine ⟨trivial, trivial, ?_, ?_, by omega, by omega, hScHi⟩
            · rw [← hLim]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
            · rw [driftsortQsortLimit_eq_two_mul_log2 hCurPos (by omega)]
              have : Nat.log2 curLen' < 64 := (Nat.log2_lt (by omega : curLen' ≠ 0)).mpr (by omega)
              omega
          · refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl)
              (sepExists_elim fun ysR => ?_)
            refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl)
              (pure_sepConj_elim_left fun hYS => ?_)
            simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, ancPivotU8Res]
            have hYsRLen : ysR.length = curLen' := by rw [hYS.length_eq, hSubRLen]
            let xs2 := xs1.take (leftStart + leftLen) ++ ysR ++ xs1.drop (leftStart + leftLen + curLen')
            have hXs2Join : (ptsTo ptr .full (u8ListBytes (xs1.take (leftStart + leftLen))) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + leftLen)) .full (u8ListBytes ysR) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + leftLen + curLen')) .full
                  (u8ListBytes (xs1.drop (leftStart + leftLen + curLen')))) =
                ptsTo ptr .full (u8ListBytes xs2) :=
              u8List_splice_mem ptr xs1 ysR (leftStart + leftLen) curLen'
                (by omega) (by omega) hYsRLen
            have hXs2Len : xs2.length = len0 := by
              simp [xs2, List.length_take, List.length_drop, hYsRLen]; omega
            have hXs2Take : xs2.take leftStart = xs'.take leftStart := by
              rw [← hTake1]; dsimp only [xs2]
              have h1 : (xs1.take (leftStart + leftLen) ++
                  (ysR ++ xs1.drop (leftStart + leftLen + curLen'))).take (leftStart + leftLen) =
                  xs1.take (leftStart + leftLen) :=
                List.take_left' (by rw [List.length_take]; omega)
              rw [List.append_assoc]
              have h2 := congrArg (List.take leftStart) h1
              simpa [List.take_take, Nat.min_eq_left (by omega : leftStart ≤ leftStart + leftLen)] using h2
            have hXs2Drop : xs2.drop scanPos = xs0.drop scanPos := by
              have h1 : (xs1.take (leftStart + leftLen) ++ ysR).length = scanPos := by
                simp [List.length_take, hYsRLen]; omega
              dsimp only [xs2]
              rw [List.drop_left' h1, show leftStart + leftLen + curLen' = scanPos by omega]
              have h2 := congrArg (List.drop curLen') hDrop1
              rw [List.drop_drop, List.drop_drop, hTotEq] at h2
              exact h2.trans hTail'
            have hLS2 : StableSortedByKey BitVec.toNat
                ((xs0.drop leftStart).take leftLen) ((xs2.drop leftStart).take leftLen) := by
              have hEqL : (xs2.drop leftStart).take leftLen = (xs1.drop leftStart).take leftLen := by
                have h1 : xs2.take (leftStart + leftLen) = xs1.take (leftStart + leftLen) := by
                  dsimp only [xs2]; rw [List.append_assoc, List.take_left' (by simp; omega)]
                have := congrArg (List.drop leftStart) h1
                simpa [List.drop_take] using this
              rw [hEqL]; exact hLS1
            have hRS2 : StableSortedByKey BitVec.toNat
                ((xs0.drop (leftStart + leftLen)).take curLen')
                ((xs2.drop (leftStart + leftLen)).take curLen') := by
              have hEqR : (xs2.drop (leftStart + leftLen)).take curLen' = ysR := by
                dsimp only [xs2]
                rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hYsRLen]
              rw [hEqR, ← hCurOrig]; exact hYS
            prog_steps_block
            prog_branch_false by
              apply beq_false_of_ne
              intro h; have h1 := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curLen' < 2 ^ 64)] at h1; omega
            refine Entails.trans ?_ (hAfterBothSorted xs2 hXs2Len hXs2Take hXs2Drop hLS2 hRS2)
            unfold driftSortU8FixedSlots
            rw [← hXs2Join]; sep_perm
        -- Now dispatch on leftSorted at BLK 20!
        cases hLS : leftSorted with
        | true =>
          prog_branch_false by
            simpa only [hLS, Bool.not_true] using hBit0Left
          -- BLK 21: check curSorted'
          prog_steps_block
          cases hCS : curSorted' with
          | true =>
            prog_branch_false by
              simpa only [hCS, Bool.not_true] using hBit0Cur
            -- BLK 22: curLen' != 0 is true -> BLK 28
            prog_steps_block
            prog_branch_true by
              simp only [bne_iff_ne, ne_eq]
              intro h; have h1 := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curLen' < 2 ^ 64)] at h1; omega
            refine Entails.trans ?_ (hAfterBothSorted xs' hXs'Len rfl hTail'
              (by simpa [List.map_id] using hLeftSort hLS)
              (by simpa [List.map_id] using hCurSort hCS))
            unfold driftSortU8FixedSlots; sep_perm
          | false =>
            prog_branch_true by
              simpa only [hCS, Bool.not_false] using hBit0Cur
            refine Entails.trans ?_ (hBlk27 xs' hCS hXs'Len rfl rfl
              (by simpa [List.map_id] using hLeftSort hLS))
            unfold driftSortU8FixedSlots; sep_perm
        | false =>
          prog_branch_true by
            simpa only [hLS, Bool.not_false] using hBit0Left
          -- BLK 26: sort left run via quicksort
          have hEagF : eager = false := by
            cases hE : eager with
            | false => rfl
            | true => exact absurd (hLeftEag hE) (by rw [hLS]; decide)
          have hLeftLeSc : leftLen ≤ scLen := (hLeftUns hLS).1
          have hLeftOrig : (xs'.drop leftStart).take leftLen = (xs0.drop leftStart).take leftLen :=
            (hLeftUns hLS).2
          let subL := (xs'.drop leftStart).take leftLen
          have hSubLLen : subL.length = leftLen := by simp [subL]; omega
          have hSplitL := u8List_split3_seg ptr xs' leftStart leftLen (by omega) (by omega)
          rw [hSplitL]
          prog_enter
          prog_steps_block
          have hClzEq : BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 leftLen ||| 1#64)) =
              (BitVec.ofNat 64 leftLen ||| 1#64).clz := by
            apply BitVec.eq_of_toNat_eq; simp [bvClz64_eq_clz_toNat]
          have hLim := driftsort_clz_limit_bv32 (n := leftLen)
          have hLimLe : driftsortQsortMaxLimit leftLen ≤ driftsortQsortMaxLimit len0 :=
            driftsortQsortMaxLimit_mono (by omega) (by omega)
          have hCall := hExt.hQsortFull hEagF subL (driftsortQsortMaxLimit leftLen)
            (by omega) hLimLe
          rw [hClzEq]
          prog_ext_call! hCall => _
          · exact hExt.hFn1
          · simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, hSubLLen]
            refine ⟨trivial, trivial, ?_, ?_, by omega, by omega, hScHi⟩
            · rw [← hLim]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
            · rw [driftsortQsortLimit_eq_two_mul_log2 hLeftPos (by omega)]
              have : Nat.log2 leftLen < 64 := (Nat.log2_lt (by omega : leftLen ≠ 0)).mpr (by omega)
              omega
          · refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl)
              (sepExists_elim fun ysL => ?_)
            refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl)
              (pure_sepConj_elim_left fun hYSL => ?_)
            simp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, ancPivotU8Res]
            have hYsLLen : ysL.length = leftLen := by rw [hYSL.length_eq, hSubLLen]
            let xs1 := xs'.take leftStart ++ ysL ++ xs'.drop (leftStart + leftLen)
            have hXs1Join : (ptsTo ptr .full (u8ListBytes (xs'.take leftStart)) ∗
                ptsTo (ptr + BitVec.ofNat 64 leftStart) .full (u8ListBytes ysL) ∗
                ptsTo (ptr + BitVec.ofNat 64 (leftStart + leftLen)) .full
                  (u8ListBytes (xs'.drop (leftStart + leftLen)))) =
                ptsTo ptr .full (u8ListBytes xs1) :=
              u8List_splice_mem ptr xs' ysL leftStart leftLen (by omega) (by omega) hYsLLen
            have hXs1Len : xs1.length = len0 := by
              simp [xs1, List.length_take, List.length_drop, hYsLLen]; omega
            have hXs1Take : xs1.take leftStart = xs'.take leftStart := by
              dsimp only [xs1]; rw [List.append_assoc, List.take_left' (by simp; omega)]
            have hXs1Drop : xs1.drop (leftStart + leftLen) = xs'.drop (leftStart + leftLen) := by
              dsimp only [xs1]
              have h1 : (xs'.take leftStart ++ ysL).length = leftStart + leftLen := by
                simp [List.length_take, hYsLLen]; omega
              rw [List.drop_left' h1]
            have hLS1 : StableSortedByKey BitVec.toNat
                ((xs0.drop leftStart).take leftLen) ((xs1.drop leftStart).take leftLen) := by
              have hEqL : (xs1.drop leftStart).take leftLen = ysL := by
                dsimp only [xs1]
                rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hYsLLen]
              rw [hEqL, ← hLeftOrig]; exact hYSL
            prog_steps_block
            cases hCS : curSorted' with
            | true =>
              prog_branch_true by
                have h1 : (driftRunWord curLen' true &&& 1#64) ≠ 0#64 := by
                  intro hz
                  have hb := driftRunWord_bit0 (rLen := curLen') (rSorted := true)
                  simp [hz] at hb
                simp [bne_iff_ne, h1]
              -- BLK 22: curLen' != 0 is true -> BLK 28
              prog_steps_block
              prog_branch_true by
                simp only [bne_iff_ne, ne_eq]
                intro h; have h1 := congrArg BitVec.toNat h
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curLen' < 2 ^ 64)] at h1; omega
              have hXs1DropScan : xs1.drop scanPos = xs0.drop scanPos := by
                have h2 := congrArg (List.drop curLen') hXs1Drop
                rw [List.drop_drop, List.drop_drop, hTotEq] at h2
                exact h2.trans hTail'
              have hRS1 : StableSortedByKey BitVec.toNat
                  ((xs0.drop (leftStart + leftLen)).take curLen')
                  ((xs1.drop (leftStart + leftLen)).take curLen') := by
                rw [hXs1Drop]; simpa [List.map_id] using hCurSort hCS
              refine Entails.trans ?_ (hAfterBothSorted xs1 hXs1Len hXs1Take hXs1DropScan hLS1 hRS1)
              unfold driftSortU8FixedSlots
              rw [← hXs1Join]; sep_perm
            | false =>
              prog_branch_false by
                have h1 : (driftRunWord curLen' false &&& 1#64) = 0#64 := by
                  have hb := driftRunWord_bit0 (rLen := curLen') (rSorted := false)
                  simpa using hb
                simp [h1]
              refine Entails.trans ?_ (hBlk27 xs1 hCS hXs1Len hXs1Take hXs1Drop hLS1)
              unfold driftSortU8FixedSlots
              rw [← hXs1Join]; sep_perm

end VerifiedLibraries.RustStd.Sort

end
