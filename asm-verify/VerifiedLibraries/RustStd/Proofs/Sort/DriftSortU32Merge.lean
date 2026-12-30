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
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
public import VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox
public import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU32Decomp
import ProofLib.Arm64.Sep.Tactics

/-!
# Merge & Collapse Sub-Proofs for `core::slice::sort::stable::drift::sort::<u32>` (`DriftSortU32Merge`)

Contains the `u32`/stack array memory helpers, 720-byte stack frame layout & reclamation,
external-call hypothesis bundle, backward/forward merge loops (`B30..B36`), and powersort
run-stack collapse loop (`B15..B38 -> B39`) for `driftSortU32_l2`.

Imported **privately** by `DriftSortU32.lean` so `ProofLib.Arm64.V5` and generated IR stay
out of downstream public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU32Decomp

/-! ## 1. `u32` Array & Stack-Array Separation-Logic / `wpOps` Helpers -/

theorem u32List_of_bytes : ∀ (n : Nat) (bs : List (BitVec 8)),
    bs.length = 4 * n → ∃ ws : List (BitVec 32), ws.length = n ∧ u32ListBytes ws = bs
  | 0, bs, hLen => ⟨[], rfl, by cases bs <;> simp_all [u32ListBytes]⟩
  | n + 1, bs, hLen => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      have hRestLen : rest.length = 4 * n := by simp at hLen; omega
      obtain ⟨ws, hWsLen, hWsBytes⟩ := u32List_of_bytes n rest hRestLen
      let v : BitVec 32 := Arm64.word32OfBytesLE [b0, b1, b2, b3] 0
      have hv : Arm64.leBytes32 v = [b0, b1, b2, b3] :=
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
      exact ⟨v :: ws, by simp only [List.length_cons, hWsLen],
        by simp only [u32ListBytes, hv, hWsBytes, List.cons_append, List.nil_append]⟩
    | [] => simp at hLen
    | [_] => simp at hLen; omega
    | [_, _] => simp at hLen; omega
    | [_, _, _] => simp at hLen; omega

theorem u32List_splice_mem (ptr : BitVec 64) (xs seg : List (BitVec 32)) (off n : Nat)
    (hBound : 4 * xs.length ≤ 2 ^ 64) (hOff : off + n ≤ xs.length) (hSeg : seg.length = n) :
    (ptsTo ptr .full (u32ListBytes (xs.take off)) ∗
     ptsTo (ptr + BitVec.ofNat 64 (4 * off)) .full (u32ListBytes seg) ∗
     ptsTo (ptr + BitVec.ofNat 64 (4 * (off + n))) .full (u32ListBytes (xs.drop (off + n)))) =
      ptsTo ptr .full (u32ListBytes (xs.take off ++ seg ++ xs.drop (off + n))) := by
  let ys := xs.take off ++ seg ++ xs.drop (off + n)
  have hYsLen : ys.length = xs.length := by
    simp only [ys, List.length_append, List.length_take, List.length_drop, hSeg]; omega
  have h1 := u32Array_split_at ptr .full ys off (by omega) (by omega)
  have hTake1 : ys.take off = xs.take off := by
    simp only [ys, List.append_assoc]
    rw [List.take_left' (by rw [List.length_take]; omega)]
  have hDrop1 : ys.drop off = seg ++ xs.drop (off + n) := by
    simp only [ys, List.append_assoc]
    rw [List.drop_left' (by rw [List.length_take]; omega)]
  rw [hTake1, hDrop1] at h1
  have h2 := u32Array_split_at (ptr + BitVec.ofNat 64 (4 * off)) .full
    (seg ++ xs.drop (off + n)) n (by simp [hSeg]) (by simp [hSeg]; omega)
  rw [List.take_left' hSeg, List.drop_left' hSeg] at h2
  have hAddr : ptr + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * n) =
      ptr + BitVec.ofNat 64 (4 * (off + n)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [hAddr] at h2
  rw [h1, h2]

theorem u32List_split3_seg (ptr : BitVec 64) (xs : List (BitVec 32)) (off n : Nat)
    (hBound : 4 * xs.length ≤ 2 ^ 64) (hOff : off + n ≤ xs.length) :
    ptsTo ptr .full (u32ListBytes xs) =
      (ptsTo ptr .full (u32ListBytes (xs.take off)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * off)) .full (u32ListBytes ((xs.drop off).take n)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (off + n))) .full (u32ListBytes (xs.drop (off + n)))) := by
  have h1 := u32List_splice_mem ptr xs ((xs.drop off).take n) off n hBound hOff
    (by simp; omega)
  have hEq : xs.take off ++ (xs.drop off).take n ++ xs.drop (off + n) = xs := by
    have hD : (xs.drop off).take n ++ (xs.drop off).drop n = xs.drop off :=
      List.take_append_drop n (xs.drop off)
    rw [List.drop_drop] at hD
    rw [List.append_assoc, hD, List.take_append_drop]
  rw [hEq] at h1
  exact h1.symm

theorem wpOps_load_u32List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 32)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (4 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w32 xs[i] :: env) k) :
    (ptsTo base dq (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w32 addrVar :: rest) env k := by
  refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 4 * i) rfl hAddr (by simp only [MemW.bytes, u32ListBytes_length]; omega) ?_
  have hDec : Val.decodeLE .w32 (((u32ListBytes xs).drop (4 * i)).take MemW.w32.bytes) =
      .int .w32 xs[i] := by
    change Val.decodeLE .w32 (((u32ListBytes xs).drop (4 * i)).take 4) = .int .w32 xs[i]
    rw [u32ListBytes_drop_take_four xs hi, val_decodeLE_w32_leBytes32]
  rw [hDec]
  exact hCont

theorem wpOps_store_u32List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {v : BitVec 32} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (4 * i))
    (hVal : envGet env valVar = .int .w32 v)
    (hi : i < xs.length)
    (hCont : (ptsTo base .full (u32ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest env k) :
    (ptsTo base .full (u32ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.store .w32 addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 4 * i) (endOff := 4 * i + 4) (newBs := Arm64.leBytes32 v)
    hAddr (by rw [hVal]; exact val_encodeLE_w32 v)
    (by exact leBytes32_len v)
    (by simp only [MemW.bytes, u32ListBytes_length]; omega) rfl ?_
  have hUpd : (u32ListBytes xs).take (4 * i) ++ Arm64.leBytes32 v ++
      (u32ListBytes xs).drop (4 * i + 4) = u32ListBytes (xs.set i v) := by
    have h := updateBytes_u32ListBytes xs hi v
    unfold updateBytes at h
    simpa only [leBytes32_len] using h
  rw [hUpd]
  exact hCont

theorem ds32_wpOps_load_u64List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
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
  refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 8 * i) rfl hAddr (by simp only [MemW.bytes, u64ListBytes_length]; omega) ?_
  have hDec : Val.decodeLE .w64 (((u64ListBytes xs).drop (8 * i)).take MemW.w64.bytes) =
      .int .w64 xs[i] := by
    change Val.decodeLE .w64 (((u64ListBytes xs).drop (8 * i)).take 8) = .int .w64 xs[i]
    rw [u64ListBytes_drop_take_eight xs hi, val_decodeLE_w64_leBytes64]
  rw [hDec]
  exact hCont

theorem ds32_wpOps_store_u64List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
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
  refine wpOps_store_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 8 * i) (endOff := 8 * i + 8) (newBs := Arm64.leBytes64 v)
    hAddr (by rw [hVal]; exact val_encodeLE_w64 v)
    (by exact leBytes64_len v)
    (by simp only [MemW.bytes, u64ListBytes_length]; omega) rfl ?_
  have hUpd : (u64ListBytes xs).take (8 * i) ++ Arm64.leBytes64 v ++
      (u64ListBytes xs).drop (8 * i + 8) = u64ListBytes (xs.set i v) := by
    have h := updateBytes_u64ListBytes xs hi v
    unfold updateBytes at h
    simpa only [leBytes64_len] using h
  rw [hUpd]
  exact hCont

theorem ds32_wpOps_load_u8List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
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
  refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := i) rfl hAddr (by simp only [MemW.bytes, u8ListBytes_length]; omega) ?_
  have hDec : Val.decodeLE .w8 (((u8ListBytes xs).drop i).take MemW.w8.bytes) =
      .int .w8 xs[i] := by
    change Val.decodeLE .w8 (((u8ListBytes xs).drop i).take 1) = .int .w8 xs[i]
    rw [u8ListBytes_drop_take_one xs hi, val_decodeLE_w8_singleton]
  rw [hDec]
  exact hCont

theorem ds32_wpOps_store_u8List {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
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
  refine wpOps_store_slice_u8_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := i) (b := v) hAddr (by rw [hVal]; exact val_encodeLE_w8 v)
    (by rw [u8ListBytes_length]; omega) ?_
  exact hCont

/-! ## 2. 720-Byte Stack Frame Predicates & Reclamation -/

@[expose] def driftSortU32Pads (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 12 ∗
  ptsToUninit (ab 0 + 640#64) 6 ∗
  ptsToUninit (ab 0 + 712#64) 8

@[expose] def driftSortU32FixedSlots (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale : BitVec 64) (len scLen minGood : Nat) (eager : Bool) : SepProp :=
  ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
  ptsToU64 (ab 0 + 16#64) .full scale ∗
  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len) ∗
  ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
  ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
  ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
  ptsToU64 (ab 0 + 80#64) .full ptr ∗
  ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
  ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen)

@[expose] def driftSortU32SpillSlots (ab : AllocaId → BitVec 64)
    (s48 s56 s72 s96 : BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 48#64) .full s48 ∗
  ptsToU64 (ab 0 + 56#64) .full s56 ∗
  ptsToU64 (ab 0 + 72#64) .full s72 ∗
  ptsToU64 (ab 0 + 96#64) .full s96

private theorem bupd_merge_uninit {a : BitVec 64} {n m : Nat} (h : n + m ≤ 2 ^ 64) :
    (ptsToUninit a n ∗ ptsToUninit (a + BitVec.ofNat 64 n) m) ⊢ ptsToUninit a (n + m) := by
  rw [ptsToUninit_split a n m h]; exact Entails.rfl

private theorem ptsToU64_uninit_8 (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
  simpa only [ptsToU64, leBytes64_len] using ptsTo_uninit_of_full a (Arm64.leBytes64 v)

private theorem ptsToU32_uninit_4 (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := by
  simpa only [ptsToU32, leBytes32_len] using ptsTo_uninit_of_full a (Arm64.leBytes32 v)

theorem driftSortU32_frame_reclaim (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64)
    (len scLen minGood : Nat) (eager : Bool)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66) :
    (driftSortU32Pads ab ∗
     driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
      |==> ptsToUninit (ab 0) 720 := by
  unfold driftSortU32Pads driftSortU32FixedSlots driftSortU32SpillSlots
  have hR : ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ⊢
      |==> ptsToUninit (ab 0 + 112#64) 528 := by
    have h := ptsTo_u64List_to_uninit (ab 0 + 112#64) runsMem
    simpa only [hRunsLen] using h
  have hP : ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ⊢
      |==> ptsToUninit (ab 0 + 646#64) 66 := by
    have h := ptsTo_u8List_to_uninit (ab 0 + 646#64) powersMem
    simpa only [hPowLen] using h
  have hAll :
      (ptsToUninit (ab 0) 12 ∗
       ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
       ptsToU64 (ab 0 + 16#64) .full scale ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len) ∗
       ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
       ptsToU64 (ab 0 + 48#64) .full s48 ∗
       ptsToU64 (ab 0 + 56#64) .full s56 ∗
       ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
       ptsToU64 (ab 0 + 72#64) .full s72 ∗
       ptsToU64 (ab 0 + 80#64) .full ptr ∗
       ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
       ptsToU64 (ab 0 + 96#64) .full s96 ∗
       ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsToUninit (ab 0 + 640#64) 6 ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
       ptsToUninit (ab 0 + 712#64) 8) ⊢
      |==> ptsToUninit (ab 0) 720 := by
    have hstep :
        (ptsToUninit (ab 0) 12 ∗
         ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
         ptsToU64 (ab 0 + 16#64) .full scale ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len) ∗
         ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
         ptsToU64 (ab 0 + 48#64) .full s48 ∗
         ptsToU64 (ab 0 + 56#64) .full s56 ∗
         ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 72#64) .full s72 ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 96#64) .full s96 ∗
         ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsToUninit (ab 0 + 640#64) 6 ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
         ptsToUninit (ab 0 + 712#64) 8) ⊢
        |==> (ptsToUninit (ab 0) 12 ∗
         ptsToUninit (ab 0 + 12#64) 4 ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsToUninit (ab 0 + 48#64) 8 ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToUninit (ab 0 + 64#64) 8 ∗
         ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsToUninit (ab 0 + 88#64) 8 ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToUninit (ab 0 + 104#64) 8 ∗
         ptsToUninit (ab 0 + 112#64) 528 ∗
         ptsToUninit (ab 0 + 640#64) 6 ∗
         ptsToUninit (ab 0 + 646#64) 66 ∗
         ptsToUninit (ab 0 + 712#64) 8) := by
      refine bupd_pair (bupd_intro _) (bupd_pair (ptsToU32_uninit_4 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair (ptsToU64_uninit_8 _ _) (bupd_pair (ptsToU64_uninit_8 _ _)
        (bupd_pair hR (bupd_pair (bupd_intro _) (bupd_pair hP (bupd_intro _)))))))))))))))))
    refine Entails.trans hstep (bupd_mono ?_)
    have hsplit : ptsToUninit (ab 0) 720 =
        (ptsToUninit (ab 0) 12 ∗
         ptsToUninit (ab 0 + 12#64) 4 ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsToUninit (ab 0 + 48#64) 8 ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToUninit (ab 0 + 64#64) 8 ∗
         ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsToUninit (ab 0 + 88#64) 8 ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToUninit (ab 0 + 104#64) 8 ∗
         ptsToUninit (ab 0 + 112#64) 528 ∗
         ptsToUninit (ab 0 + 640#64) 6 ∗
         ptsToUninit (ab 0 + 646#64) 66 ∗
         ptsToUninit (ab 0 + 712#64) 8) := by
      have s1 := ptsToUninit_split (ab 0) 12 708 (by omega)
      have s2 := ptsToUninit_split (ab 0 + 12#64) 4 704 (by omega)
      have s3 := ptsToUninit_split (ab 0 + 16#64) 8 696 (by omega)
      have s4 := ptsToUninit_split (ab 0 + 24#64) 8 688 (by omega)
      have s5 := ptsToUninit_split (ab 0 + 32#64) 8 680 (by omega)
      have s6 := ptsToUninit_split (ab 0 + 40#64) 8 672 (by omega)
      have s7 := ptsToUninit_split (ab 0 + 48#64) 8 664 (by omega)
      have s8 := ptsToUninit_split (ab 0 + 56#64) 8 656 (by omega)
      have s9 := ptsToUninit_split (ab 0 + 64#64) 8 648 (by omega)
      have s10 := ptsToUninit_split (ab 0 + 72#64) 8 640 (by omega)
      have s11 := ptsToUninit_split (ab 0 + 80#64) 8 632 (by omega)
      have s12 := ptsToUninit_split (ab 0 + 88#64) 8 624 (by omega)
      have s13 := ptsToUninit_split (ab 0 + 96#64) 8 616 (by omega)
      have s14 := ptsToUninit_split (ab 0 + 104#64) 8 608 (by omega)
      have s15 := ptsToUninit_split (ab 0 + 112#64) 528 80 (by omega)
      have s16 := ptsToUninit_split (ab 0 + 640#64) 6 74 (by omega)
      have s17 := ptsToUninit_split (ab 0 + 646#64) 66 8 (by omega)
      simp only [BitVec.add_assoc] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
      change ptsToUninit (ab 0) (12 + 708) = _
      rw [s1]; change _ ∗ ptsToUninit (ab 0 + 12#64) (4 + 704) = _
      rw [s2]; change _ ∗ _ ∗ ptsToUninit (ab 0 + 16#64) (8 + 696) = _
      rw [s3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 24#64) (8 + 688) = _
      rw [s4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 32#64) (8 + 680) = _
      rw [s5]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 40#64) (8 + 672) = _
      rw [s6]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 48#64) (8 + 664) = _
      rw [s7]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 56#64) (8 + 656) = _
      rw [s8]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 64#64) (8 + 648) = _
      rw [s9]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 72#64) (8 + 640) = _
      rw [s10]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 80#64) (8 + 632) = _
      rw [s11]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 88#64) (8 + 624) = _
      rw [s12]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 96#64) (8 + 616) = _
      rw [s13]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 104#64) (8 + 608) = _
      rw [s14]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 112#64) (528 + 80) = _
      rw [s15]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 640#64) (6 + 74) = _
      rw [s16]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 646#64) (66 + 8) = _
      rw [s17]; rfl
    rw [hsplit]
    exact Entails.rfl
  refine Entails.trans ?_ hAll
  sep_perm

/-! ## 3. External-Call Hypothesis Bundle -/

/-- External callee assumptions needed inside `driftSortU32_l2` (`MidProg` Tier 0). -/
structure DriftSortU32ExtHyps (P : MidProg) (ext : Arm64EnvCtx)
    (eager : Bool) (len0 mcs qsortStack : Nat) : Prop where
  hNone0 : P.fns 0 = none
  hNone1 : P.fns 1 = none
  hNone2 : P.fns 2 = none
  hSqrt : ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 1 1
    (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec))
  hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
    ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
      (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
  hQsortFull : eager = false → ∀ (ys : List (BitVec 32)) (sc limit : Nat),
    ys.length ≤ len0 → limit ≤ driftsortQsortMaxLimit len0 →
    ys.length < 2 ^ 30 → max ys.length 48 ≤ sc → 4 * sc ≤ 2 ^ 63 →
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
      (driftQuicksortU32Spec ys sc none limit qsortStack))
  hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))

/-! ## 4. Bitvector & List Arithmetic Helpers for Merge / Collapse -/

theorem bv64_add_sub4 (a : BitVec 64) {k : Nat} (hk : 1 ≤ k) (hBound : 4 * k < 2 ^ 64) :
    (a + BitVec.ofNat 64 (4 * k)) + 0xfffffffffffffffc#64 = a + BitVec.ofNat 64 (4 * (k - 1)) := by
  have hkEq : BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k - 1)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change 4 * k % 2 ^ 64 = (4 * (k - 1) % 2 ^ 64 + 4) % 2 ^ 64
    omega
  have hZero : (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 := by decide
  rw [hkEq, BitVec.add_assoc, BitVec.add_assoc, hZero, BitVec.add_zero]

theorem bv64_add_4 (a : BitVec 64) {k : Nat} (_hBound : 4 * (k + 1) < 2 ^ 64) :
    (a + BitVec.ofNat 64 (4 * k)) + 4#64 = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (4 * k % 2 ^ 64 + 4) % 2 ^ 64 = 4 * (k + 1) % 2 ^ 64
  omega

private theorem bv64_sub_stride4_eq (a : BitVec 64) {n m : Nat}
    (hle : m ≤ n) (hBound : 4 * n < 2 ^ 64) :
    (a + BitVec.ofNat 64 (4 * n)) - (a + BitVec.ofNat 64 (4 * m)) =
      BitVec.ofNat 64 (4 * (n - m)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (a + BitVec.ofNat 64 (4 * n)) - (a + BitVec.ofNat 64 (4 * m)) =
      BitVec.ofNat 64 (4 * n) - BitVec.ofNat 64 (4 * m) := by
    bv_omega
  rw [h1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hBound, Nat.mod_eq_of_lt (by omega : 4 * m < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * (n - m) < 2 ^ 64)]
  omega

private theorem bv64_add_stride4_eq_iff (a : BitVec 64) {i j : Nat}
    (hi : 4 * i < 2 ^ 64) (hj : 4 * j < 2 ^ 64) :
    (a + BitVec.ofNat 64 (4 * i) == a + BitVec.ofNat 64 (4 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have h2 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * j) := by bv_omega
    have h3 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
    omega

private theorem bv64_add_stride4_ne_iff (a : BitVec 64) {i j : Nat}
    (hi : 4 * i < 2 ^ 64) (hj : 4 * j < 2 ^ 64) :
    (a + BitVec.ofNat 64 (4 * i) != a + BitVec.ofNat 64 (4 * j)) = decide (i ≠ j) := by
  simp only [bne, bv64_add_stride4_eq_iff a hi hj]
  by_cases h : i = j <;> simp [h]

private theorem ptsTo_addr_add_le_pow64 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k ≤ bs.length) :
    ptsTo base dq bs ⊢ ⌜(base + BitVec.ofNat 64 k).toNat + (bs.length - k) ≤ 2 ^ 64⌝ := by
  cases hbs : bs with
  | nil =>
    simp only [hbs, List.length_nil] at hk ⊢
    have hk0 : k = 0 := by omega
    subst hk0
    refine Entails.trans (affine_elim _) (pure_intro ?_)
    simp; omega
  | cons b rest =>
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
    rw [← hbs] at h ⊢
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [hlim] at h
    have h1 : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    omega

private theorem entails_with_pure {P F Q : SepProp} {φ : Prop}
    (hPure : P ⊢ ⌜φ⌝) (h : φ → (P ∗ F) ⊢ Q) : (P ∗ F) ⊢ Q := by
  by_cases hφ : φ
  · exact h hφ
  · refine Entails.trans (sepConj_mono hPure (affine_elim F)) ?_
    rw [sepConj_emp]
    exact pure_elim fun hf => (hφ hf).elim

theorem wpTerm_condBr_true_arm64 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : VarId} {tVars fVars : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cVar).asBool = true)
    (h : Pre ⊢ jump tTgt (envGetList env tVars)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env :=
  wpTerm_condBr_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (by simp only [hCond, ↓reduceIte]; exact h)

theorem wpTerm_condBr_false_arm64 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : VarId} {tVars fVars : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cVar).asBool = false)
    (h : Pre ⊢ jump fTgt (envGetList env fVars)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env :=
  wpTerm_condBr_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (by simp only [hCond, Bool.false_eq_true, ↓reduceIte]; exact h)

theorem wpTerm_br_arm64 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId}
    {env : List Val} {Pre : SepProp}
    (h : Pre ⊢ jump tgt (envGetList env argVars)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.br tgt argVars) env :=
  wpTerm_br_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) h

/-! ## 5. Tail `memcpy` (`B16 -> B17`), Backward Merge (`B32`), Forward Merge (`B35`), & Dispatch (`B30`) -/

/-- `B16 -> B17`: copies `copyLen` `u32` elements from `scratchPtr + 4 * srcOff` to
    `base + 4 * dstOff` via `memcpy`, reloads `newPow`, `scLen`, `cmpPtr`, and enters `B17`. -/
private theorem driftSortU32_b16
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 : BitVec 64)
    (scLen minGood newPow newTop totalLen : Nat)
    (base scanEndPtr : BitVec 64)
    (seg sc : List (BitVec 32))
    (dstOff srcOff copyLen : Nat)
    (hSegLen : seg.length = totalLen)
    (hScLen : sc.length = scLen)
    (hTotalBound : 4 * totalLen < 2 ^ 64)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (hDstFit : dstOff + copyLen ≤ totalLen)
    (hSrcFit : srcOff + copyLen ≤ scLen)
    (F : SepProp)
    (hCont :
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes
         (seg.take dstOff ++ (sc.drop srcOff).take copyLen ++ seg.drop (dstOff + copyLen))) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 totalLen),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 scanEndPtr,
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
     ptsTo base .full (u32ListBytes seg) ∗
     ptsTo scratchPtr .full (u32ListBytes sc) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 16
        [.int .w64 (scratchPtr + BitVec.ofNat 64 (4 * srcOff)),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (base + BitVec.ofNat 64 (4 * dstOff)),
         .int .w64 (BitVec.ofNat 64 totalLen),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 scanEndPtr,
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (4 * (srcOff + copyLen)))] := by
  -- Extract VA bounds before splitting `seg` and `sc`
  have hDstVa : ptsTo base .full (u32ListBytes seg) ⊢
      ⌜(base + BitVec.ofNat 64 (4 * dstOff)).toNat + 4 * copyLen ≤ 2 ^ 64⌝ := by
    refine Entails.trans (ptsTo_addr_add_le_pow64 (k := 4 * dstOff)
      (by rw [u32ListBytes_length, hSegLen]; omega)) (pure_elim fun h => pure_intro ?_)
    rw [u32ListBytes_length, hSegLen] at h; omega
  have hSrcVa : ptsTo scratchPtr .full (u32ListBytes sc) ⊢
      ⌜(scratchPtr + BitVec.ofNat 64 (4 * srcOff)).toNat + 4 * copyLen ≤ 2 ^ 64⌝ := by
    refine Entails.trans (ptsTo_addr_add_le_pow64 (k := 4 * srcOff)
      (by rw [u32ListBytes_length, hScLen]; omega)) (pure_elim fun h => pure_intro ?_)
    rw [u32ListBytes_length, hScLen] at h; omega
  have hCopyLen : (scratchPtr + BitVec.ofNat 64 (4 * (srcOff + copyLen))) -
      (scratchPtr + BitVec.ofNat 64 (4 * srcOff)) = BitVec.ofNat 64 (4 * copyLen) := by
    have h := bv64_sub_stride4_eq scratchPtr (n := srcOff + copyLen) (m := srcOff)
      (by omega) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  -- Pull both pure VA bounds into Lean context
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes seg) ∗ _) ?_
  refine entails_with_pure hDstVa fun hDstBnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo scratchPtr .full (u32ListBytes sc) ∗ _) ?_
  refine entails_with_pure hSrcVa fun hSrcBnd => ?_
  -- Enter B16 and step to memcpy
  prog_enter
  prog_pure_n 3
  -- Split `seg` and `sc` into 3 segments for `memcpy`
  let dstMid := u32ListBytes ((seg.drop dstOff).take copyLen)
  let srcMid := u32ListBytes ((sc.drop srcOff).take copyLen)
  have hSegSplit := u32List_split3_seg base seg dstOff copyLen (by omega) (by omega)
  have hScSplit := u32List_split3_seg scratchPtr sc srcOff copyLen (by omega) (by omega)
  have hCallSpec := hExt.hMemcpy .full dstMid srcMid
  refine wpProgOps_call_ext_gpr0 hExt.hNone2 hCallSpec
    (xs := [base + BitVec.ofNat 64 (4 * dstOff),
            scratchPtr + BitVec.ofNat 64 (4 * srcOff),
            BitVec.ofNat 64 (4 * copyLen)])
    (F := driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
          ptsTo base .full (u32ListBytes (seg.take dstOff)) ∗
          ptsTo (base + BitVec.ofNat 64 (4 * (dstOff + copyLen))) .full
            (u32ListBytes (seg.drop (dstOff + copyLen))) ∗
          ptsTo scratchPtr .full (u32ListBytes (sc.take srcOff)) ∗
          ptsTo (scratchPtr + BitVec.ofNat 64 (4 * (srcOff + copyLen))) .full
            (u32ListBytes (sc.drop (srcOff + copyLen))) ∗
          F)
    (by simp [envGetList, envGet, hCopyLen]) rfl ?_ ?_
  · simp only [ipnsortMemcpySpec, CallSpec.fn3_void]
    have hDlen : dstMid.length = (BitVec.ofNat 64 (4 * copyLen)).toNat := by
      simp only [dstMid, u32ListBytes_length, List.length_take, List.length_drop,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * copyLen < 2 ^ 64)]
      omega
    have hSlen : srcMid.length = (BitVec.ofNat 64 (4 * copyLen)).toNat := by
      simp only [srcMid, u32ListBytes_length, List.length_take, List.length_drop,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * copyLen < 2 ^ 64)]
      omega
    have hPure : dstMid.length = (BitVec.ofNat 64 (4 * copyLen)).toNat ∧
        srcMid.length = (BitVec.ofNat 64 (4 * copyLen)).toNat ∧
        (base + BitVec.ofNat 64 (4 * dstOff)).toNat + (BitVec.ofNat 64 (4 * copyLen)).toNat ≤ 2 ^ 64 ∧
        (scratchPtr + BitVec.ofNat 64 (4 * srcOff)).toNat +
          (BitVec.ofNat 64 (4 * copyLen)).toNat ≤ 2 ^ 64 := by
      have hMod : (BitVec.ofNat 64 (4 * copyLen)).toNat = 4 * copyLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hDlen, hSlen, by rw [hMod]; exact hDstBnd, by rw [hMod]; exact hSrcBnd⟩
    rw [hSegSplit, hScSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (base + BitVec.ofNat 64 (4 * dstOff)) .full dstMid ∗
       ptsTo (scratchPtr + BitVec.ofNat 64 (4 * srcOff)) .full srcMid) ∗
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (seg.take dstOff)) ∗
       ptsTo (base + BitVec.ofNat 64 (4 * (dstOff + copyLen))) .full
         (u32ListBytes (seg.drop (dstOff + copyLen))) ∗
       ptsTo scratchPtr .full (u32ListBytes (sc.take srcOff)) ∗
       ptsTo (scratchPtr + BitVec.ofNat 64 (4 * (srcOff + copyLen))) .full
         (u32ListBytes (sc.drop (srcOff + copyLen))) ∗
       F)) ?_
    refine sepConj_mono ?_ (Entails.refl _)
    exact pure_sepConj_intro_left hPure (Entails.refl _)
  · simp only [ipnsortMemcpySpec, CallSpec.fn3_void]
    -- Reassemble `seg'` and `sc`
    have hSegJoin := u32List_splice_mem base seg ((sc.drop srcOff).take copyLen) dstOff copyLen
      (by omega) (by omega) (by simp [hScLen]; omega)
    -- Step the 3 loads from FixedSlots / SpillSlots and branch to B17
    unfold driftSortU32FixedSlots driftSortU32SpillSlots
    prog_steps_block
    refine Entails.trans ?_ hCont
    unfold driftSortU32FixedSlots driftSortU32SpillSlots
    rw [← hSegJoin, hScSplit]
    sep_perm

/-- Backward merge loop `B32 -> B33 -> B16 -> B17`: merges sorted `L` (in-place prefix of `seg`)
    and sorted `R` (copied into prefix of `sc`) backwards into `seg`, ending at `B17` with
    `stableMerge BitVec.toNat L R`. -/
theorem driftSortU32_b32_loop
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 : BitVec 64)
    (scLen minGood newPow newTop : Nat)
    (base scanEndPtr : BitVec 64)
    (L R : List (BitVec 32))
    (hLSort : SortedByKey BitVec.toNat L)
    (hRSort : SortedByKey BitVec.toNat R)
    (hScLenGe : R.length ≤ scLen)
    (hTotalBound : 4 * (L.length + R.length) < 2 ^ 64)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (sc : List (BitVec 32))
    (hScLen : sc.length = scLen)
    (hScPref : sc.take R.length = R)
    (F : SepProp)
    (hCont :
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 scanEndPtr,
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    ∀ (remL remR : Nat) (seg : List (BitVec 32)),
      1 ≤ remL → remL ≤ L.length →
      1 ≤ remR → remR ≤ R.length →
      seg.length = L.length + R.length →
      seg.take remL = L.take remL →
      stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ seg.drop (remL + remR) =
        stableMerge BitVec.toNat L R →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes seg) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 32
          [.int .w64 (ab 0 + 720#64),
           .int .w64 base,
           .int .w64 (base + BitVec.ofNat 64 (4 * remL)),
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (base + BitVec.ofNat 64 (4 * (remL + remR - 1))),
           .int .w64 scanEndPtr,
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (4 * remR)),
           .int .w64 scratchPtr] := by
  intro remL remR seg hRL1 hRLle hRR1 hRRle hSegLen hTakeL hMergeEq
  suffices hGen : ∀ (n remL remR : Nat) (seg : List (BitVec 32)),
      remL + remR = n →
      1 ≤ remL → remL ≤ L.length →
      1 ≤ remR → remR ≤ R.length →
      seg.length = L.length + R.length →
      seg.take remL = L.take remL →
      stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ seg.drop (remL + remR) =
        stableMerge BitVec.toNat L R →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes seg) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 32
          [.int .w64 (ab 0 + 720#64),
           .int .w64 base,
           .int .w64 (base + BitVec.ofNat 64 (4 * remL)),
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (base + BitVec.ofNat 64 (4 * (remL + remR - 1))),
           .int .w64 scanEndPtr,
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (4 * remR)),
           .int .w64 scratchPtr] from
    hGen (remL + remR) remL remR seg rfl hRL1 hRLle hRR1 hRRle hSegLen hTakeL hMergeEq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro remL remR seg hSum hRL1 hRLle hRR1 hRRle hSegLen hTakeL hMergeEq
    have hScGet : sc[remR - 1]'(by omega) = R[remR - 1]'(by omega) := by
      have h1 : (sc.take R.length)[remR - 1]'(by simp [hScLen]; omega) = R[remR - 1]'(by omega) := by
        simp [hScPref]
      simpa [List.getElem_take] using h1
    have hSegGet : seg[remL - 1]'(by omega) = L[remL - 1]'(by omega) := by
      have h1 : (seg.take remL)[remL - 1]'(by simp [hSegLen]; omega) =
          (L.take remL)[remL - 1]'(by simp; omega) := by simp [hTakeL]
      simpa [List.getElem_take] using h1
    prog_enter
    prog_pure_n 2
    -- Load `rVal = sc[remR - 1]` from `scratchPtr + 4 * (remR - 1)`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo scratchPtr .full (u32ListBytes sc) ∗ _) ?_
    refine wpOps_load_u32List (i := remR - 1)
      (by simp [envGet, bv64_add_sub4 scratchPtr hRR1 (by omega)])
      (by omega) ?_
    prog_pure_n 2
    -- Load `lVal = seg[remL - 1]` from `base + 4 * (remL - 1)`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes seg) ∗ _) ?_
    refine wpOps_load_u32List (i := remL - 1)
      (by simp [envGet, bv64_add_sub4 base hRL1 (by omega)])
      (by omega) ?_
    rw [hScGet, hSegGet]
    prog_pure_n 20
    -- Store `outVal` at `base + 4 * (remL + remR - 1)`
    let rVal := R[remR - 1]'(by omega)
    let lVal := L[remL - 1]'(by omega)
    let outVal : BitVec 32 := if lVal.ult rVal = true then rVal else lVal
    refine wpOps_store_u32List (i := remL + remR - 1) (v := outVal)
      (by simp [envGet])
      (by rfl)
      (by omega) ?_
    prog_pure_n 4
    let seg' := seg.set (remL + remR - 1) outVal
    have hSeg'Len : seg'.length = L.length + R.length := by simp [seg', hSegLen]
    have hTakeL_same : seg'.take remL = L.take remL := by
      have h1 := drift_list_take_set_ge seg (remL + remR - 1) remL outVal (by omega)
      rw [h1, hTakeL]
    have hDrop_step : seg'.drop (remL + remR - 1) = outVal :: seg.drop (remL + remR) := by
      have h1 := drift_list_drop_set_eq_cons seg (remL + remR - 1) outVal (by omega)
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ remL + remR)] using h1
    have hStepEq := stableMerge_take_step (key := BitVec.toNat) hLSort hRSort hRL1 hRLle hRR1 hRRle
    -- Split on `rVal.toNat < lVal.toNat` (taking from L vs taking from R)
    by_cases hCmp : rVal.toNat < lVal.toNat
    · -- `rVal < lVal`: `outVal = lVal`, `remL' = remL - 1`, `remR' = remR`
      dsimp only [rVal, lVal] at hCmp
      have hUltRL : R[remR - 1].ult L[remL - 1] = true := by
        simp [BitVec.ult]; exact hCmp
      have hUleLR : L[remL - 1].ule R[remR - 1] = false := by
        simp [BitVec.ule]; omega
      have hOutEq : outVal = lVal := by
        simp only [outVal, lVal, rVal, BitVec.ult, decide_eq_true_eq]
        simp [show ¬(L[remL - 1].toNat < R[remR - 1].toNat) by omega]
      have hRemLAddr :
          base + BitVec.ofNat 64 (4 * remL) + 18446744073709551612#64 +
            BitVec.zeroExtend 64 0#32 <<< 2 =
          base + BitVec.ofNat 64 (4 * (remL - 1)) := by
        have h0 : BitVec.zeroExtend 64 0#32 <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero]
        exact bv64_add_sub4 base hRL1 (by omega)
      have hRemRAddr :
          scratchPtr + BitVec.ofNat 64 (4 * remR) + 18446744073709551612#64 +
            BitVec.zeroExtend 64 1#32 <<< 2 =
          scratchPtr + BitVec.ofNat 64 (4 * remR) := by
        have h4 : BitVec.zeroExtend 64 1#32 <<< 2 = 4#64 := by decide
        rw [h4, bv64_add_sub4 scratchPtr hRR1 (by omega), bv64_add_4 scratchPtr (by omega),
            Nat.sub_add_cancel hRR1]
      have hMerge' : stableMerge BitVec.toNat (L.take (remL - 1)) (R.take remR) ++
          seg'.drop (remL - 1 + remR) = stableMerge BitVec.toNat L R := by
        have hidx : remL - 1 + remR = remL + remR - 1 := by omega
        rw [hidx, hDrop_step, hOutEq]
        rw [← hMergeEq, hStepEq]
        simp [lVal, hCmp]
      simp only [hUltRL, hUleLR, ↓reduceIte, Bool.false_eq_true, hRemLAddr, hRemRAddr]
      -- Branch on exit (`remL - 1 = 0`) vs continue (`remL - 1 ≥ 1`)
      by_cases hExit : remL = 1
      · -- Exit to B33 -> B16 -> B17 (`remL' = 0`)
        have hExitEq : base + BitVec.ofNat 64 (4 * (remL - 1)) = base := by
          rw [hExit]; simp
        simp only [hExitEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 4
        dsimp only [wpOps]
        refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hGoalB16 := driftSortU32_b16 hExt ptr scratchPtr cmpPtr scale
          s48 s56 s72 scLen minGood newPow newTop (L.length + R.length) base scanEndPtr
          seg' sc 0 0 remR hSeg'Len hScLen hTotalBound hScBound (by omega) (by omega) F (by
            have hResEq : seg'.take 0 ++ (sc.drop 0).take remR ++ seg'.drop (0 + remR) =
                stableMerge BitVec.toNat L R := by
              have hScTake : (sc.drop 0).take remR = R.take remR := by
                simp only [List.drop_zero]
                have h1 : (sc.take R.length).take remR = R.take remR := by rw [hScPref]
                simpa [List.take_take, Nat.min_eq_left hRRle] using h1
              simp only [List.take_zero, List.nil_append, Nat.zero_add, hScTake]
              have h1 := hMerge'
              rw [hExit] at h1
              simpa only [Nat.sub_self, List.take_zero, stableMerge_nil_left, Nat.zero_add] using h1
            rw [hResEq]; exact hCont)
        simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at hGoalB16
        refine Entails.trans (by sep_perm) hGoalB16
      · -- Continue B32 with `(remL - 1, remR)`
        have hNeL : (base + BitVec.ofNat 64 (4 * (remL - 1)) != base) = true := by
          have h := bv64_add_stride4_ne_iff base (i := remL - 1) (j := 0) (by omega) (by omega)
          simp only [Nat.mul_zero, BitVec.add_zero] at h
          rw [h]; exact decide_eq_true (by omega)
        have hNeR : (scratchPtr + BitVec.ofNat 64 (4 * remR) == scratchPtr) = false := by
          have h := bv64_add_stride4_eq_iff scratchPtr (i := remR) (j := 0) (by omega) (by omega)
          simp only [Nat.mul_zero, BitVec.add_zero] at h
          rw [h]; exact decide_eq_false (by omega)
        simp only [hNeL, ↓reduceIte, hNeR]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hOutNext :
            base + BitVec.ofNat 64 (4 * (remL + remR - 1)) + 18446744073709551612#64 =
            base + BitVec.ofNat 64 (4 * ((remL - 1) + remR - 1)) := by
          have h1 := bv64_add_sub4 base (k := remL + remR - 1) (by omega) (by omega)
          simpa only [show remL + remR - 1 - 1 = remL - 1 + remR - 1 by omega] using h1
        have hTakeL' : seg'.take (remL - 1) = L.take (remL - 1) := by
          have h1 := drift_list_take_set_ge seg (remL + remR - 1) (remL - 1) outVal (by omega)
          rw [h1]
          have h2 := congrArg (List.take (remL - 1)) hTakeL
          simpa [List.take_take, Nat.min_eq_left (by omega : remL - 1 ≤ remL)] using h2
        rw [hOutNext]
        refine Entails.trans (by sep_perm) (ih (remL - 1 + remR) (by omega) (remL - 1) remR seg'
          rfl (by omega) (by omega) hRR1 hRRle hSeg'Len hTakeL' hMerge')
    · -- `lVal ≤ rVal`: `outVal = rVal` (equal when `lVal = rVal`), `remL' = remL`, `remR' = remR - 1`
      dsimp only [rVal, lVal] at hCmp
      have hUltRL : R[remR - 1].ult L[remL - 1] = false := by
        simp [BitVec.ult]; omega
      have hUleLR : L[remL - 1].ule R[remR - 1] = true := by
        simp [BitVec.ule]; omega
      have hOutEq : outVal = rVal := by
        simp only [outVal, lVal, rVal, BitVec.ult, decide_eq_true_eq]
        by_cases hlt : L[remL - 1].toNat < R[remR - 1].toNat
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          exact BitVec.eq_of_toNat_eq (by omega)
      have hRemLAddr :
          base + BitVec.ofNat 64 (4 * remL) + 18446744073709551612#64 +
            BitVec.zeroExtend 64 1#32 <<< 2 =
          base + BitVec.ofNat 64 (4 * remL) := by
        have h4 : BitVec.zeroExtend 64 1#32 <<< 2 = 4#64 := by decide
        rw [h4, bv64_add_sub4 base hRL1 (by omega), bv64_add_4 base (by omega),
            Nat.sub_add_cancel hRL1]
      have hRemRAddr :
          scratchPtr + BitVec.ofNat 64 (4 * remR) + 18446744073709551612#64 +
            BitVec.zeroExtend 64 0#32 <<< 2 =
          scratchPtr + BitVec.ofNat 64 (4 * (remR - 1)) := by
        have h0 : BitVec.zeroExtend 64 0#32 <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero]
        exact bv64_add_sub4 scratchPtr hRR1 (by omega)
      have hMerge' : stableMerge BitVec.toNat (L.take remL) (R.take (remR - 1)) ++
          seg'.drop (remL + (remR - 1)) = stableMerge BitVec.toNat L R := by
        have hidx : remL + (remR - 1) = remL + remR - 1 := by omega
        rw [hidx, hDrop_step, hOutEq]
        rw [← hMergeEq, hStepEq]
        simp [rVal, hCmp]
      simp only [hUltRL, hUleLR, ↓reduceIte, Bool.false_eq_true, hRemLAddr, hRemRAddr]
      have hNeL : (base + BitVec.ofNat 64 (4 * remL) != base) = true := by
        have h := bv64_add_stride4_ne_iff base (i := remL) (j := 0) (by omega) (by omega)
        simp only [Nat.mul_zero, BitVec.add_zero] at h
        rw [h]; exact decide_eq_true (by omega)
      simp only [hNeL, ↓reduceIte]
      by_cases hExit : remR = 1
      · -- Exit to B33 -> B16 -> B17 (`remR' = 0`, 0-byte memcpy)
        have hExitEq : scratchPtr + BitVec.ofNat 64 (4 * (remR - 1)) = scratchPtr := by
          rw [hExit]; simp
        simp only [hExitEq, beq_self_eq_true]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 4
        dsimp only [wpOps]
        refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hGoalB16 := driftSortU32_b16 hExt ptr scratchPtr cmpPtr scale
          s48 s56 s72 scLen minGood newPow newTop (L.length + R.length) base scanEndPtr
          seg' sc remL 0 0 hSeg'Len hScLen hTotalBound hScBound (by omega) (by omega) F (by
            have hResEq : seg'.take remL ++ (sc.drop 0).take 0 ++ seg'.drop (remL + 0) =
                stableMerge BitVec.toNat L R := by
              simp only [List.take_zero, List.append_nil, Nat.add_zero]
              have h1 := hMerge'
              rw [hExit] at h1
              simpa only [Nat.sub_self, List.take_zero, stableMerge_nil_right, Nat.add_zero,
                hTakeL_same] using h1
            rw [hResEq]; exact hCont)
        simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at hGoalB16
        refine Entails.trans (by sep_perm) hGoalB16
      · -- Continue B32 with `(remL, remR - 1)`
        have hNeR : (scratchPtr + BitVec.ofNat 64 (4 * (remR - 1)) == scratchPtr) = false := by
          have h := bv64_add_stride4_eq_iff scratchPtr (i := remR - 1) (j := 0) (by omega) (by omega)
          simp only [Nat.mul_zero, BitVec.add_zero] at h
          rw [h]; exact decide_eq_false (by omega)
        simp only [hNeR]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hOutNext :
            base + BitVec.ofNat 64 (4 * (remL + remR - 1)) + 18446744073709551612#64 =
            base + BitVec.ofNat 64 (4 * (remL + (remR - 1) - 1)) := by
          have h1 := bv64_add_sub4 base (k := remL + remR - 1) (by omega) (by omega)
          simpa only [show remL + remR - 1 - 1 = remL + (remR - 1) - 1 by omega] using h1
        rw [hOutNext]
        refine Entails.trans (by sep_perm) (ih (remL + (remR - 1)) (by omega) remL (remR - 1) seg'
          rfl hRL1 hRLle (by omega) (by omega) hSeg'Len hTakeL_same hMerge')

/-- Materialize `ptsToUninit base (4 * n)` into a typed `List (BitVec 32)` under any `ElimUninit` goal. -/
theorem ds32_ptsToUninit_elim_u32List {base : BitVec 64} {n : Nat} {F Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (h : ∀ sc : List (BitVec 32), sc.length = n →
      (ptsTo base .full (u32ListBytes sc) ∗ F) ⊢ Q) :
    (ptsToUninit base (4 * n) ∗ F) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit base (4 * n) F fun bs hLen => ?_
  obtain ⟨sc, hScLen, hScBytes⟩ := u32List_of_bytes n bs hLen
  rw [← hScBytes]
  exact h sc hScLen

/-- Forward merge loop `B35 -> B36 -> B16 -> B17`: merges sorted `L` (copied into prefix of `sc`)
    and sorted `R` (in-place suffix of `seg`) forwards into `seg`, ending at `B17` with
    `stableMerge BitVec.toNat L R`. -/
theorem driftSortU32_b35_loop
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 : BitVec 64)
    (scLen minGood newPow newTop : Nat)
    (base : BitVec 64)
    (L R : List (BitVec 32))
    (hScLenGe : L.length ≤ scLen)
    (hTotalBound : 4 * (L.length + R.length) < 2 ^ 64)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (sc : List (BitVec 32))
    (hScLen : sc.length = scLen)
    (hScPref : sc.take L.length = L)
    (F : SepProp)
    (hCont :
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + R.length))),
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    ∀ (iL iR : Nat) (seg : List (BitVec 32)),
      iL < L.length → iR < R.length →
      seg.length = L.length + R.length →
      seg.drop (L.length + iR) = R.drop iR →
      seg.take (iL + iR) ++ stableMerge BitVec.toNat (L.drop iL) (R.drop iR) =
        stableMerge BitVec.toNat L R →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes seg) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 35
          [.int .w64 (scratchPtr + BitVec.ofNat 64 (4 * iL)),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (base + BitVec.ofNat 64 (4 * (iL + iR))),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + iR))),
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + R.length))),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (4 * L.length))] := by
  intro iL iR seg hiL hiR hSegLen hDropR hMergeEq
  suffices hGen : ∀ (n iL iR : Nat) (seg : List (BitVec 32)),
      (L.length - iL) + (R.length - iR) = n →
      iL < L.length → iR < R.length →
      seg.length = L.length + R.length →
      seg.drop (L.length + iR) = R.drop iR →
      seg.take (iL + iR) ++ stableMerge BitVec.toNat (L.drop iL) (R.drop iR) =
        stableMerge BitVec.toNat L R →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes seg) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 35
          [.int .w64 (scratchPtr + BitVec.ofNat 64 (4 * iL)),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (base + BitVec.ofNat 64 (4 * (iL + iR))),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + iR))),
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + R.length))),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (4 * L.length))] from
    hGen ((L.length - iL) + (R.length - iR)) iL iR seg rfl hiL hiR hSegLen hDropR hMergeEq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro iL iR seg hSum hiL hiR hSegLen hDropR hMergeEq
    have hScGet : sc[iL]'(by omega) = L[iL]'hiL := by
      have h1 : (sc.take L.length)[iL]'(by simp [hScLen]; omega) = L[iL]'hiL := by
        simp [hScPref]
      simpa [List.getElem_take] using h1
    have hSegGet : seg[L.length + iR]'(by omega) = R[iR]'hiR := by
      have h1 : (seg.drop (L.length + iR))[0]'(by simp [hSegLen]; omega) =
          (R.drop iR)[0]'(by simp; omega) := by simp [hDropR]
      simpa [List.getElem_drop] using h1
    prog_enter
    -- [0] load w32 from `rightPtr = base + 4 * (L.length + iR)`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes seg) ∗ _) ?_
    refine wpOps_load_u32List (i := L.length + iR) (by simp [envGet]) (by omega) ?_
    -- [1] load w32 from `scCurPtr = scratchPtr + 4 * iL`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo scratchPtr .full (u32ListBytes sc) ∗ _) ?_
    refine wpOps_load_u32List (i := iL) (by simp [envGet]) (by omega) ?_
    rw [hScGet, hSegGet]
    prog_pure_n 20
    let rVal := R[iR]'hiR
    let lVal := L[iL]'hiL
    let outVal : BitVec 32 := if rVal.ult lVal = true then rVal else lVal
    -- [22] store `outVal` at `base + 4 * (iL + iR)`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes seg) ∗ _) ?_
    refine wpOps_store_u32List (i := iL + iR) (v := outVal)
      (by simp [envGet]) (by rfl) (by omega) ?_
    prog_pure_n 4
    let seg' := seg.set (iL + iR) outVal
    have hSeg'Len : seg'.length = L.length + R.length := by simp [seg', hSegLen]
    have hDropR_same : seg'.drop (L.length + iR) = R.drop iR := by
      have h1 := drift_list_drop_set_lt seg (iL + iR) (L.length + iR) outVal (by omega)
      rw [h1, hDropR]
    have hTake_step : seg'.take (iL + iR + 1) = seg.take (iL + iR) ++ [outVal] :=
      drift_list_take_set_eq_append seg (iL + iR) outVal (by omega)
    have hStepEq := stableMerge_drop_step (key := BitVec.toNat) hiL hiR
    have hOutNext : base + BitVec.ofNat 64 (4 * (iL + iR)) + 4#64 =
        base + BitVec.ofNat 64 (4 * (iL + iR + 1)) :=
      bv64_add_4 base (by omega)
    by_cases hCmp : rVal.toNat < lVal.toNat
    · -- `rVal < lVal`: `outVal = rVal`, `iL' = iL`, `iR' = iR + 1`
      dsimp only [rVal, lVal] at hCmp
      have hUltRL : R[iR].ult L[iL] = true := by simp [BitVec.ult]; exact hCmp
      have hUleLR : L[iL].ule R[iR] = false := by simp [BitVec.ule]; omega
      have hOutEq : outVal = rVal := by simp [outVal, rVal, lVal, hUltRL]
      have hScAddr : scratchPtr + BitVec.ofNat 64 (4 * iL) +
          BitVec.zeroExtend 64 0#32 <<< 2 = scratchPtr + BitVec.ofNat 64 (4 * iL) := by
        have h0 : BitVec.zeroExtend 64 0#32 <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero]
      have hRightAddr : base + BitVec.ofNat 64 (4 * (L.length + iR)) +
          BitVec.zeroExtend 64 1#32 <<< 2 = base + BitVec.ofNat 64 (4 * (L.length + (iR + 1))) := by
        have h4 : BitVec.zeroExtend 64 1#32 <<< 2 = 4#64 := by decide
        rw [h4, bv64_add_4 base (by omega), Nat.add_assoc]
      have hMerge' : seg'.take (iL + (iR + 1)) ++
          stableMerge BitVec.toNat (L.drop iL) (R.drop (iR + 1)) =
          stableMerge BitVec.toNat L R := by
        have hidx : iL + (iR + 1) = iL + iR + 1 := by omega
        rw [hidx, hTake_step, hOutEq, List.append_assoc, List.singleton_append]
        rw [← hMergeEq, hStepEq]
        simp [rVal, hCmp]
      simp only [hUltRL, hUleLR, ↓reduceIte, Bool.false_eq_true, hScAddr, hRightAddr, hOutNext]
      have hNeL : (scratchPtr + BitVec.ofNat 64 (4 * iL) !=
          scratchPtr + BitVec.ofNat 64 (4 * L.length)) = true := by
        rw [bv64_add_stride4_ne_iff scratchPtr (by omega) (by omega)]
        exact decide_eq_true (by omega)
      simp only [hNeL, ↓reduceIte]
      by_cases hExit : iR + 1 = R.length
      · -- Exit to B36 -> B16 -> B17 (`iR' = R.length`, copy `L.drop iL`)
        have hEqR : (base + BitVec.ofNat 64 (4 * (L.length + (iR + 1))) ==
            base + BitVec.ofNat 64 (4 * (L.length + R.length))) = true := by
          rw [hExit]; simp
        simp only [hEqR]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter
        dsimp only [wpOps]
        refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hCopyEnd : L.length = iL + (L.length - iL) := by omega
        have hGoalB16 := driftSortU32_b16 hExt ptr scratchPtr cmpPtr scale
          s48 s56 s72 scLen minGood newPow newTop (L.length + R.length) base
          (base + BitVec.ofNat 64 (4 * (L.length + R.length)))
          seg' sc (iL + iR + 1) iL (L.length - iL) hSeg'Len hScLen hTotalBound hScBound
          (by omega) (by omega) F (by
            have hResEq : seg'.take (iL + iR + 1) ++ (sc.drop iL).take (L.length - iL) ++
                seg'.drop (iL + iR + 1 + (L.length - iL)) =
                stableMerge BitVec.toNat L R := by
              have hDropEnd : seg'.drop (iL + iR + 1 + (L.length - iL)) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              have hScSeg : (sc.drop iL).take (L.length - iL) = L.drop iL := by
                have h1 : (sc.take L.length).drop iL = L.drop iL := by rw [hScPref]
                rw [List.drop_take] at h1
                exact h1
              rw [hDropEnd, List.append_nil, hScSeg]
              have h1 := hMerge'
              rw [hExit, List.drop_length, stableMerge_nil_right] at h1
              simpa only [show iL + R.length = iL + iR + 1 by omega] using h1
            rw [hResEq]; exact hCont)
        rw [← hCopyEnd] at hGoalB16
        refine Entails.trans (by sep_perm) hGoalB16
      · -- Continue B35 with `(iL, iR + 1)`
        have hNeR : (base + BitVec.ofNat 64 (4 * (L.length + (iR + 1))) ==
            base + BitVec.ofNat 64 (4 * (L.length + R.length))) = false := by
          rw [bv64_add_stride4_eq_iff base (by omega) (by omega)]
          exact decide_eq_false (by omega)
        simp only [hNeR]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hDropR' : seg'.drop (L.length + (iR + 1)) = R.drop (iR + 1) := by
          have h1 := congrArg (List.drop 1) hDropR_same
          simp only [List.drop_drop] at h1
          simpa only [show L.length + iR + 1 = L.length + (iR + 1) by omega] using h1
        have hIdxEq : iL + iR + 1 = iL + (iR + 1) := by omega
        rw [hIdxEq]
        refine Entails.trans (by sep_perm) (ih ((L.length - iL) + (R.length - (iR + 1)))
          (by omega) iL (iR + 1) seg' rfl hiL (by omega) hSeg'Len hDropR' hMerge')
    · -- `lVal ≤ rVal`: `outVal = lVal`, `iL' = iL + 1`, `iR' = iR`
      dsimp only [rVal, lVal] at hCmp
      have hUltRL : R[iR].ult L[iL] = false := by simp [BitVec.ult]; omega
      have hUleLR : L[iL].ule R[iR] = true := by simp [BitVec.ule]; omega
      have hOutEq : outVal = lVal := by simp [outVal, rVal, lVal, hUltRL]
      have hScAddr : scratchPtr + BitVec.ofNat 64 (4 * iL) +
          BitVec.zeroExtend 64 1#32 <<< 2 = scratchPtr + BitVec.ofNat 64 (4 * (iL + 1)) := by
        have h4 : BitVec.zeroExtend 64 1#32 <<< 2 = 4#64 := by decide
        rw [h4, bv64_add_4 scratchPtr (by omega)]
      have hRightAddr : base + BitVec.ofNat 64 (4 * (L.length + iR)) +
          BitVec.zeroExtend 64 0#32 <<< 2 = base + BitVec.ofNat 64 (4 * (L.length + iR)) := by
        have h0 : BitVec.zeroExtend 64 0#32 <<< 2 = 0#64 := by decide
        rw [h0, BitVec.add_zero]
      have hMerge' : seg'.take (iL + 1 + iR) ++
          stableMerge BitVec.toNat (L.drop (iL + 1)) (R.drop iR) =
          stableMerge BitVec.toNat L R := by
        have hidx : iL + 1 + iR = iL + iR + 1 := by omega
        rw [hidx, hTake_step, hOutEq, List.append_assoc, List.singleton_append]
        rw [← hMergeEq, hStepEq]
        simp [lVal, hCmp]
      simp only [hUltRL, hUleLR, ↓reduceIte, Bool.false_eq_true, hScAddr, hRightAddr, hOutNext]
      by_cases hExit : iL + 1 = L.length
      · -- Exit to B36 -> B16 -> B17 (`iL' = L.length`, 0-byte memcpy)
        have hEqL : (scratchPtr + BitVec.ofNat 64 (4 * (iL + 1)) !=
            scratchPtr + BitVec.ofNat 64 (4 * L.length)) = false := by
          rw [hExit]; simp
        simp only [hEqL, Bool.false_eq_true, ↓reduceIte]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter
        dsimp only [wpOps]
        refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hGoalB16 := driftSortU32_b16 hExt ptr scratchPtr cmpPtr scale
          s48 s56 s72 scLen minGood newPow newTop (L.length + R.length) base
          (base + BitVec.ofNat 64 (4 * (L.length + R.length)))
          seg' sc (iL + iR + 1) L.length 0 hSeg'Len hScLen hTotalBound hScBound
          (by omega) (by omega) F (by
            have hResEq : seg'.take (iL + iR + 1) ++ (sc.drop L.length).take 0 ++
                seg'.drop (iL + iR + 1 + 0) =
                stableMerge BitVec.toNat L R := by
              simp only [List.take_zero, List.append_nil, Nat.add_zero]
              have h1 := hMerge'
              rw [hExit, List.drop_length, stableMerge_nil_left] at h1
              have hIdx : iL + iR + 1 = L.length + iR := by omega
              rw [hIdx, hDropR_same]
              exact h1
            rw [hResEq]; exact hCont)
        simp only [Nat.add_zero] at hGoalB16
        rw [hExit]
        refine Entails.trans (by sep_perm) hGoalB16
      · -- Continue B35 with `(iL + 1, iR)`
        have hNeL : (scratchPtr + BitVec.ofNat 64 (4 * (iL + 1)) !=
            scratchPtr + BitVec.ofNat 64 (4 * L.length)) = true := by
          rw [bv64_add_stride4_ne_iff scratchPtr (by omega) (by omega)]
          exact decide_eq_true (by omega)
        have hNeR : (base + BitVec.ofNat 64 (4 * (L.length + iR)) ==
            base + BitVec.ofNat 64 (4 * (L.length + R.length))) = false := by
          rw [bv64_add_stride4_eq_iff base (by omega) (by omega)]
          exact decide_eq_false (by omega)
        simp only [hNeL, ↓reduceIte, hNeR]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hIdxEq : iL + iR + 1 = iL + 1 + iR := by omega
        rw [hIdxEq]
        refine Entails.trans (by sep_perm) (ih ((L.length - (iL + 1)) + (R.length - iR))
          (by omega) (iL + 1) iR seg' rfl (by omega) hiR hSeg'Len hDropR_same hMerge')

/-- Merge dispatch `B30 -> memcpy -> (B34 -> B35 | B31 -> B32) -> B16 -> B17`. -/
theorem driftSortU32_merge_b30
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s56 s72 : BitVec 64)
    (scLen minGood newPow newTop : Nat)
    (base : BitVec 64)
    (L R : List (BitVec 32))
    (hLPos : 1 ≤ L.length) (hRPos : 1 ≤ R.length)
    (hLSort : SortedByKey BitVec.toNat L)
    (hRSort : SortedByKey BitVec.toNat R)
    (hMinLe : min R.length L.length ≤ scLen)
    (hTotalBound : 4 * (L.length + R.length) < 2 ^ 64)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (F : SepProp)
    (hCont : ∀ (sc : List (BitVec 32)), sc.length = scLen →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab (base + BitVec.ofNat 64 (4 * (L.length + R.length - 1)))
         s56 s72 (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + R.length))),
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab (base + BitVec.ofNat 64 (4 * (L.length + R.length - 1)))
       s56 s72 (BitVec.ofNat 64 newPow) ∗
     ptsTo base .full (u32ListBytes (L ++ R)) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 30
        [.int .w64 (ab 0 + 720#64),
         .int .w64 base,
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (base + BitVec.ofNat 64 (4 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (BitVec.ofNat 64 (min R.length L.length)),
         .int .w64 (BitVec.ofNat 64 L.length),
         .int .w64 (BitVec.ofNat 64 R.length)] := by
  let s48 := base + BitVec.ofNat 64 (4 * (L.length + R.length - 1))
  let scanEndPtr := base + BitVec.ofNat 64 (4 * (L.length + R.length))
  prog_enter
  prog_pure_n 6
  -- Load `scratchPtr` from `a88` inside `driftSortU32FixedSlots`
  unfold driftSortU32FixedSlots
  prog_load
  prog_pure_n 13
  -- Materialize `ptsToUninit scratchPtr (4 * scLen)` right at the `memcpy` call!
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit scratchPtr (4 * scLen) ∗ _) ?_
  refine @ds32_ptsToUninit_elim_u32List _ _ _ _
    (instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab (fun o _ => onExit o)
      2 3 [13, 4, 15] _ _ _) fun sc hScLen => ?_
  -- Extract VA bounds for `base` and `scratchPtr`
  have hSegVa : ptsTo base .full (u32ListBytes (L ++ R)) ⊢
      ⌜base.toNat + 4 * (L.length + R.length) ≤ 2 ^ 64 ∧
        (base + BitVec.ofNat 64 (4 * L.length)).toNat + 4 * R.length ≤ 2 ^ 64⌝ := by
    refine Entails.trans (ptsTo_va_bound (by
      intro h; have := congrArg List.length h
      simp [u32ListBytes_length] at this; omega)) (pure_elim fun h => pure_intro ?_)
    rw [u32ListBytes_length, List.length_append] at h
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [hlim] at h
    have h1 : (base + BitVec.ofNat 64 (4 * L.length)).toNat = base.toNat + 4 * L.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    omega
  have hScVa : ptsTo scratchPtr .full (u32ListBytes sc) ⊢
      ⌜scratchPtr.toNat + 4 * scLen ≤ 2 ^ 64⌝ := by
    refine Entails.trans (ptsTo_addr_add_le_pow64 (k := 0) (by simp)) (pure_elim fun h => pure_intro ?_)
    simp only [BitVec.add_zero, u32ListBytes_length, hScLen, Nat.sub_zero] at h
    exact h
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes (L ++ R)) ∗ _) ?_
  refine entails_with_pure hSegVa fun ⟨hBaseVa, hRightVa⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo scratchPtr .full (u32ListBytes sc) ∗ _) ?_
  refine entails_with_pure hScVa fun hScBnd => ?_
  have hShlL : BitVec.ofNat 64 L.length <<< 2 = BitVec.ofNat 64 (4 * L.length) :=
    bv64_ofNat_shl2 (by omega)
  have hShlR : BitVec.ofNat 64 R.length <<< 2 = BitVec.ofNat 64 (4 * R.length) :=
    bv64_ofNat_shl2 (by omega)
  -- Split `L.length ≤ R.length` (forward merge) vs `R.length < L.length` (backward merge)
  by_cases hLe : L.length ≤ R.length
  · -- Forward merge: copy `L` (`4 * L.length` bytes) from `base` into `scratchPtr`
    have hMinEq : min R.length L.length = L.length := Nat.min_eq_right hLe
    have hUgtFalse : ((BitVec.ofNat 64 R.length).ult (BitVec.ofNat 64 L.length)) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]
      omega
    have hUleTrue : ((BitVec.ofNat 64 L.length).ule (BitVec.ofNat 64 R.length)) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]
      omega
    have hSplitLR : ptsTo base .full (u32ListBytes (L ++ R)) =
        (ptsTo base .full (u32ListBytes L) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes R)) := by
      have h := u32Array_split_at base .full (L ++ R) L.length (by simp) (by simp; omega)
      simpa [List.take_left, List.drop_left] using h
    have hSplitSc := u32Array_split_at scratchPtr .full sc L.length (by omega) (by omega)
    let dstBs := u32ListBytes (sc.take L.length)
    let srcBs := u32ListBytes L
    have hCallSpec := hExt.hMemcpy .full dstBs srcBs
    refine wpProgOps_call_ext_gpr0 hExt.hNone2 hCallSpec
      (xs := [scratchPtr, base, BitVec.ofNat 64 (4 * L.length)])
      (F := ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes R) ∗
            ptsTo (scratchPtr + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes (sc.drop L.length)) ∗
            ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗ F)
      (by simp [envGetList, envGet, hMinEq, hShlL, hUgtFalse]) rfl ?_ ?_
    · simp only [ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64, List.map]
      have hMod : (BitVec.ofNat 64 (4 * L.length)).toNat = 4 * L.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hPure : dstBs.length = (BitVec.ofNat 64 (4 * L.length)).toNat ∧
          srcBs.length = (BitVec.ofNat 64 (4 * L.length)).toNat ∧
          scratchPtr.toNat + (BitVec.ofNat 64 (4 * L.length)).toNat ≤ 2 ^ 64 ∧
          base.toNat + (BitVec.ofNat 64 (4 * L.length)).toNat ≤ 2 ^ 64 := by
        rw [hMod]
        refine ⟨by simp [dstBs, u32ListBytes_length, hScLen]; omega,
                by simp [srcBs, u32ListBytes_length], by omega, by omega⟩
      rw [hSplitLR, hSplitSc]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo scratchPtr .full dstBs ∗
        ptsTo base .full srcBs) ∗ _) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPure (Entails.refl _)) (by sep_perm)
    · simp only [ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64,
        AbiVal.as64, List.map]
      prog_pure_n 2
      simp only [hUleTrue, hMinEq, hShlL]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Step B34 -> B35
      prog_enter; prog_pure_n 2
      dsimp only [wpOps]
      refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      let sc' := L ++ sc.drop L.length
      have hSc'Len : sc'.length = scLen := by simp [sc', hScLen]; omega
      have hSc'Pref : sc'.take L.length = L := by simp [sc']
      have hJoinSc' : (ptsTo scratchPtr .full (u32ListBytes L) ∗
          ptsTo (scratchPtr + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes (sc.drop L.length))) =
          ptsTo scratchPtr .full (u32ListBytes sc') := by
        have h := u32Array_split_at scratchPtr .full sc' L.length (by omega) (by omega)
        simpa [sc', List.take_left, List.drop_left] using h.symm
      have hB35 := driftSortU32_b35_loop hExt ptr scratchPtr cmpPtr scale s48 s56 s72
        scLen minGood newPow newTop base L R (by omega) hTotalBound hScBound sc' hSc'Len hSc'Pref F
        (hCont sc' hSc'Len) 0 0 (L ++ R) (by omega) (by omega) (by simp)
        (by simp) (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at hB35
      dsimp only [srcBs]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo base .full (u32ListBytes L) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes R)) ∗
        (ptsTo scratchPtr .full (u32ListBytes L) ∗
         ptsTo (scratchPtr + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes (sc.drop L.length))) ∗
        (ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
         ptsToU64 (ab 0 + 16#64) .full scale ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
         ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
         ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
         driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗ F)) ?_
      rw [← hSplitLR, hJoinSc']
      refine Entails.trans ?_ hB35
      unfold driftSortU32FixedSlots
      sep_perm
  · -- Backward merge (`R.length < L.length`): copy `R` (`4 * R.length` bytes) from `base + 4*L.length` into `scratchPtr`
    have hMinEq : min R.length L.length = R.length := Nat.min_eq_left (by omega)
    have hUgtTrue : ((BitVec.ofNat 64 R.length).ult (BitVec.ofNat 64 L.length)) = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]
      omega
    have hUleFalse : ((BitVec.ofNat 64 L.length).ule (BitVec.ofNat 64 R.length)) = false := by
      simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]
      omega
    have hSplitLR : ptsTo base .full (u32ListBytes (L ++ R)) =
        (ptsTo base .full (u32ListBytes L) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes R)) := by
      have h := u32Array_split_at base .full (L ++ R) L.length (by simp) (by simp; omega)
      simpa [List.take_left, List.drop_left] using h
    have hSplitSc := u32Array_split_at scratchPtr .full sc R.length (by omega) (by omega)
    let dstBs := u32ListBytes (sc.take R.length)
    let srcBs := u32ListBytes R
    have hCallSpec := hExt.hMemcpy .full dstBs srcBs
    refine wpProgOps_call_ext_gpr0 hExt.hNone2 hCallSpec
      (xs := [scratchPtr, base + BitVec.ofNat 64 (4 * L.length), BitVec.ofNat 64 (4 * R.length)])
      (F := ptsTo base .full (u32ListBytes L) ∗
            ptsTo (scratchPtr + BitVec.ofNat 64 (4 * R.length)) .full (u32ListBytes (sc.drop R.length)) ∗
            ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            driftSortU32SpillSlots ab s48 s56 s72 (BitVec.ofNat 64 newPow) ∗ F)
      (by simp [envGetList, envGet, hMinEq, hShlL, hShlR, hUgtTrue]) rfl ?_ ?_
    · simp only [ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64, List.map]
      have hMod : (BitVec.ofNat 64 (4 * R.length)).toNat = 4 * R.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hPure : dstBs.length = (BitVec.ofNat 64 (4 * R.length)).toNat ∧
          srcBs.length = (BitVec.ofNat 64 (4 * R.length)).toNat ∧
          scratchPtr.toNat + (BitVec.ofNat 64 (4 * R.length)).toNat ≤ 2 ^ 64 ∧
          (base + BitVec.ofNat 64 (4 * L.length)).toNat +
            (BitVec.ofNat 64 (4 * R.length)).toNat ≤ 2 ^ 64 := by
        rw [hMod]
        refine ⟨by simp [dstBs, u32ListBytes_length, hScLen]; omega,
                by simp [srcBs, u32ListBytes_length], by omega, by omega⟩
      rw [hSplitLR, hSplitSc]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo scratchPtr .full dstBs ∗
        ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full srcBs) ∗ _) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPure (Entails.refl _)) (by sep_perm)
    · simp only [ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64,
        AbiVal.as64, List.map]
      prog_pure_n 2
      simp only [hUleFalse, hMinEq, hShlL, hShlR]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Step B31 (load `s48` from `a48`) -> B32
      prog_enter; prog_pure_n 1
      unfold driftSortU32SpillSlots
      prog_load
      dsimp only [wpOps]
      refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      let sc' := R ++ sc.drop R.length
      have hSc'Len : sc'.length = scLen := by simp [sc', hScLen]; omega
      have hSc'Pref : sc'.take R.length = R := by simp [sc']
      have hJoinSc' : (ptsTo scratchPtr .full (u32ListBytes R) ∗
          ptsTo (scratchPtr + BitVec.ofNat 64 (4 * R.length)) .full (u32ListBytes (sc.drop R.length))) =
          ptsTo scratchPtr .full (u32ListBytes sc') := by
        have h := u32Array_split_at scratchPtr .full sc' R.length (by omega) (by omega)
        simpa [sc', List.take_left, List.drop_left] using h.symm
      have hB32 := driftSortU32_b32_loop hExt ptr scratchPtr cmpPtr scale s48 s56 s72
        scLen minGood newPow newTop base scanEndPtr L R hLSort hRSort (by omega) hTotalBound hScBound
        sc' hSc'Len hSc'Pref F (hCont sc' hSc'Len) L.length R.length (L ++ R) hLPos (Nat.le_refl _)
        hRPos (Nat.le_refl _) (by simp) (by simp)
        (by
          have hDrop : (L ++ R).drop (L.length + R.length) = [] := by
            rw [List.drop_eq_nil_iff]; simp
          simp [hDrop])
      dsimp only [srcBs]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo base .full (u32ListBytes L) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * L.length)) .full (u32ListBytes R)) ∗
        (ptsTo scratchPtr .full (u32ListBytes R) ∗
         ptsTo (scratchPtr + BitVec.ofNat 64 (4 * R.length)) .full (u32ListBytes (sc.drop R.length))) ∗
        (ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
         ptsToU64 (ab 0 + 16#64) .full scale ∗
         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
         ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
         ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
         ptsToU64 (ab 0 + 48#64) .full s48 ∗
         ptsToU64 (ab 0 + 56#64) .full s56 ∗
         ptsToU64 (ab 0 + 72#64) .full s72 ∗
         ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newPow) ∗ F)) ?_
      rw [← hSplitLR, hJoinSc']
      refine Entails.trans ?_ hB32
      unfold driftSortU32FixedSlots driftSortU32SpillSlots
      sep_perm

/-! ## 6. Collapse Loop (`B15 -> B18..B38 -> B39`) -/

theorem pure_sep_elim {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : (⌜φ⌝ ∗ P) ⊢ Q := by
  by_cases hφ : φ
  · exact Entails.trans (sepConj_mono (affine_elim _) Entails.rfl) (by rw [emp_sepConj]; exact h hφ)
  · exact Entails.trans (sepConj_mono Entails.rfl (affine_elim _))
      (by rw [sepConj_emp]; exact pure_elim fun hf => (hφ hf).elim)

private theorem wpOps_load_elim_bupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab
      onExit (.load w addrVar :: rest) env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab
      onExit (.load w addrVar :: rest) env k :=
  Entails.trans h (@AtomSep.IPM.ElimBupd.elim_bupd _ _ _
    (instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k))

private theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] → ∃ r x, l = r ++ [x]
  | [], h => (h rfl).elim
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨r, x, hx⟩ := list_split_last (b :: rest) (List.cons_ne_nil _ _)
    exact ⟨a :: r, x, by simp [hx]⟩

theorem clz_limit_bv64_to_32 {n : Nat} :
    (BitVec.zeroExtend 64
      (((BitVec.truncate 32 (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64))) <<< 1#32) ^^^
        0x7e#32))).truncate 32 = BitVec.ofNat 32 (driftsortQsortMaxLimit n) := by
  have hId : ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x := fun x => by bv_omega
  rw [hId, bvClz64_eq_clz_toNat]
  have h1 : BitVec.ofNat 64 (BitVec.ofNat 64 n ||| 1#64).clz.toNat =
      (BitVec.ofNat 64 n ||| 1#64).clz := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [h1]
  have hShl : ∀ a : BitVec 32, a <<< 1#32 = a <<< 1 := fun _ => rfl
  rw [hShl]
  exact driftsort_clz_limit_bv32 (n := n)

theorem bv64_ptr_sub4_add (ptr : BitVec 64) {k : Nat} (hk : 1 ≤ k) (hBound : 4 * k < 2 ^ 64) :
    (ptr - 4#64) + BitVec.ofNat 64 (4 * k) = ptr + BitVec.ofNat 64 (4 * (k - 1)) := by
  have hkEq : BitVec.ofNat 64 (4 * k) = 4#64 + BitVec.ofNat 64 (4 * (k - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change 4 * k % 2 ^ 64 = (4 + 4 * (k - 1) % 2 ^ 64) % 2 ^ 64
    omega
  rw [hkEq, ← BitVec.add_assoc]
  have hSub : (ptr - 4#64) + 4#64 = ptr := by bv_omega
  rw [hSub]

/-- Helper: step `B38 -> B39` (reloading `len0`, `scanPos`, `nextRunWord` from stack). -/
private theorem driftSortU32_b38_to_b39
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr scale s48 nextRunWord curRunWord : BitVec 64)
    (len0 scLen minGood scanPos newPow topVal : Nat) (eager : Bool) (F : SepProp)
    (hCont :
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 39
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 nextRunWord]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
     |==> F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 38
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 topVal),
         .int .w64 (BitVec.ofNat 64 newPow)] := by
  prog_enter; prog_pure_n 1
  -- Absorb `|==> F` at B38's first `.load`
  refine wpOps_load_elim_bupd ?_
  refine Entails.trans (by sep_perm : _ ⊢ |==> F ∗ _) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  unfold driftSortU32FixedSlots driftSortU32SpillSlots
  prog_steps_block
  refine Entails.trans ?_ hCont
  unfold driftSortU32FixedSlots driftSortU32SpillSlots
  sep_perm

/-- Helper: step `B28 -> B29 -> B30 -> B17` once both `leftSorted` and `curSorted` are sorted,
    merging them in-place and returning at `B17` with `ptsTo scratchPtr .full (u32ListBytes sc)`. -/
private theorem driftSortU32_b28_to_b17
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale nextRunWord : BitVec 64)
    (scLen minGood scanPos newPow newTop segOff : Nat)
    (L R : List (BitVec 32))
    (hLPos : 1 ≤ L.length) (hRPos : 1 ≤ R.length)
    (hLSort : SortedByKey BitVec.toNat L)
    (hRSort : SortedByKey BitVec.toNat R)
    (hScanEq : segOff + (L.length + R.length) = scanPos)
    (hScanLe : scanPos ≤ len0)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (F : SepProp)
    (hCont : ∀ (sc : List (BitVec 32)), sc.length = scLen →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * segOff)) .full (u32ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
       nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
     ptsTo (ptr + BitVec.ofNat 64 (4 * segOff)) .full (u32ListBytes (L ++ R)) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 28
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * segOff)),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (BitVec.ofNat 64 newPow),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (BitVec.ofNat 64 L.length),
         .int .w64 (BitVec.ofNat 64 R.length)] := by
  let base := ptr + BitVec.ofNat 64 (4 * segOff)
  have hScanEndEq : ptr + BitVec.ofNat 64 (4 * scanPos) =
      base + BitVec.ofNat 64 (4 * (L.length + R.length)) := by
    simp only [base, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hS48Eq : (ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos) =
      base + BitVec.ofNat 64 (4 * (L.length + R.length - 1)) := by
    rw [bv64_ptr_sub4_add ptr (by omega) (by omega)]
    simp only [base, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hMinLe : min R.length L.length ≤ scLen := by
    have h1 : min R.length L.length ≤ (L.length + R.length) / 2 := by
      simp only [Nat.min_def]; split <;> omega
    have h2 : len0 - len0 / 2 ≤ scLen := Nat.le_trans (Nat.le_max_left _ _) hScLo
    omega
  -- B28: check `L.length == 0` -> false -> B29
  prog_enter; prog_pure_n 2
  have hLNe0 : (BitVec.ofNat 64 L.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)] at h1
    change L.length = 0 at h1; omega
  simp only [hLNe0]
  dsimp only [wpOps]
  refine wpTerm_condBr_false_arm64 rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- B29: compute `min R.length L.length`, check `scLen < min` -> false -> B30
  prog_enter; prog_pure_n 3
  have hMinSel : (if (BitVec.ofNat 64 R.length).ult (BitVec.ofNat 64 L.length) = true
      then BitVec.ofNat 64 R.length else BitVec.ofNat 64 L.length) =
      BitVec.ofNat 64 (min R.length L.length) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]
    by_cases h : R.length < L.length
    · simp [h, Nat.min_eq_left (by omega : R.length ≤ L.length)]
    · simp [h, Nat.min_eq_right (by omega : L.length ≤ R.length)]
  have hScNotLt : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 (min R.length L.length)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : min R.length L.length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  simp only [hMinSel, hScNotLt]
  dsimp only [wpOps]
  refine wpTerm_condBr_false_arm64 rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Dispatch to `driftSortU32_merge_b30`
  rw [hS48Eq, hScanEndEq]
  exact driftSortU32_merge_b30 hExt ptr scratchPtr cmpPtr scale nextRunWord
    (BitVec.ofNat 64 scanPos) scLen minGood newPow newTop base L R hLPos hRPos hLSort hRSort
    hMinLe (by omega) hScHi F (fun sc hScLen => by
      have hC := hCont sc hScLen
      rw [hS48Eq, hScanEndEq] at hC
      exact hC)

/-- Helper: step `B20 -> (B26?) -> (B21 -> B27? | B22) -> B28 -> B29 -> B30 -> B17`,
    sorting any unsorted left/right run via `quicksort` (dead when `eager = true`) and merging. -/
private theorem driftSortU32_b20_to_b17
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale nextRunWord : BitVec 64)
    (scLen minGood scanPos newPow newTop segOff : Nat)
    (leftRun curRun : DriftStackRun (BitVec 32))
    (hLeftValid : DriftStackRunValid BitVec.toNat eager scLen leftRun)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hScanEq : segOff + (leftRun.orig.length + curRun.orig.length) = scanPos)
    (hScanLe : scanPos ≤ len0)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (F : SepProp)
    (hCont : ∀ (merged : List (BitVec 32)) (sc : List (BitVec 32)),
      StableSortedByKey BitVec.toNat (leftRun.orig ++ curRun.orig) merged →
      sc.length = scLen →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * segOff)) .full (u32ListBytes merged) ∗
       ptsTo scratchPtr .full (u32ListBytes sc) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 newTop)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
       nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
     ptsTo (ptr + BitVec.ofNat 64 (4 * segOff)) .full (u32ListBytes (leftRun.cur ++ curRun.cur)) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 20
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)),
         .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
         .int .w64 (BitVec.ofNat 64 newTop),
         .int .w64 (driftRunWord leftRun.orig.length leftRun.sorted),
         .int .w64 (BitVec.ofNat 64 leftRun.orig.length),
         .int .w64 (BitVec.ofNat 64 curRun.orig.length)] := by
  have hLLen : leftRun.cur.length = leftRun.orig.length := hLeftValid.cur_length
  have hRLen : curRun.cur.length = curRun.orig.length := hCurValid.cur_length
  have hLPos : 1 ≤ leftRun.orig.length := hLeftValid.1
  have hRPos : 1 ≤ curRun.orig.length := hCurValid.1
  let base := ptr + BitVec.ofNat 64 (4 * segOff)
  have hBaseCalc : ptr + (BitVec.ofNat 64 scanPos -
      BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)) <<< 2 = base := by
    have hSub : BitVec.ofNat 64 scanPos -
        BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length) = BitVec.ofNat 64 segOff := by
      have h1 : BitVec.ofNat 64 scanPos =
          BitVec.ofNat 64 segOff + BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length) := by
        rw [← BitVec.ofNat_add, hScanEq]
      rw [h1]; bv_omega
    rw [hSub, bv64_ofNat_shl2 (by omega)]
  have hRightBase : base + BitVec.ofNat 64 leftRun.orig.length <<< 2 =
      base + BitVec.ofNat 64 (4 * leftRun.orig.length) := by
    rw [bv64_ofNat_shl2 (by omega)]
  have hRNe0 : (BitVec.ofNat 64 curRun.orig.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curRun.orig.length < 2 ^ 64)] at h1
    change curRun.orig.length = 0 at h1; omega
  have hRNe0' : (BitVec.ofNat 64 curRun.orig.length != 0#64) = true := by
    simp [bne, hRNe0]
  -- Shared continuation at B22 (`leftSorted` and `curSorted` both sorted)
  have hB22 : ∀ (L R : List (BitVec 32)),
      StableSortedByKey BitVec.toNat leftRun.orig L →
      StableSortedByKey BitVec.toNat curRun.orig R →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (L ++ R)) ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 22
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 base,
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 leftRun.orig.length),
           .int .w64 (BitVec.ofNat 64 curRun.orig.length)] := by
    intro L R hLs hRs
    have hLeq : L.length = leftRun.orig.length := hLs.length_eq
    have hReq : R.length = curRun.orig.length := hRs.length_eq
    prog_enter; prog_pure_n 1
    unfold driftSortU32SpillSlots
    prog_load
    prog_pure_n 2
    simp only [hRNe0']
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have h28 := driftSortU32_b28_to_b17 hExt ptr scratchPtr cmpPtr scale nextRunWord
      scLen minGood scanPos newPow newTop segOff L R (by omega) (by omega) hLs.2.1 hRs.2.1
      (by omega) hScanLe hLen0 hScLo hScHi F (fun sc hScLen => by
        have hM := StableSortedByKey.of_stableMerge hLs hRs
        have hC := hCont (stableMerge BitVec.toNat L R) sc hM hScLen
        rw [hLeq, hReq]
        exact hC)
    rw [hLeq, hReq] at h28
    refine Entails.trans ?_ h28
    unfold driftSortU32SpillSlots; sep_perm
  -- Shared continuation at B27 (`leftSorted` already sorted, `!curRun.sorted` so sort right via quicksort)
  have hB27 : curRun.sorted = false → ∀ (L : List (BitVec 32)),
      StableSortedByKey BitVec.toNat leftRun.orig L →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo base .full (u32ListBytes (L ++ curRun.cur)) ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 27
          [.int .w64 (ab 0 + 720#64),
           .int .w64 base,
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 newTop),
           .int .w64 (BitVec.ofNat 64 leftRun.orig.length),
           .int .w64 (BitVec.ofNat 64 curRun.orig.length)] := by
    intro hCurUnsort L hLs
    obtain ⟨hEagerFalse, hCurEqOrig, hCurLeSc⟩ := hCurValid.2.2 hCurUnsort
    have hLeq : L.length = leftRun.orig.length := hLs.length_eq
    prog_enter; prog_pure_n 6
    unfold driftSortU32FixedSlots
    prog_load; prog_pure_n 2; prog_load; prog_pure_n 15
    -- Call `quicksort` on right segment `curRun.cur`
    let lim := driftsortQsortMaxLimit curRun.orig.length
    have hLimLe : lim ≤ driftsortQsortMaxLimit len0 :=
      driftsortQsortMaxLimit_mono (by omega) (by omega)
    have hLimLt : lim < 2 ^ 32 := by
      have h1 := driftsortQsortLimit_eq_two_mul_log2 hRPos (by omega)
      have h2 : Nat.log2 curRun.orig.length < 30 := Nat.log2_lt (by omega) |>.mpr (by omega)
      dsimp only [lim]; omega
    have hCallSpec := hExt.hQsortFull hEagerFalse curRun.cur scLen lim
      (by omega) hLimLe (by omega) (by omega) hScHi
    have hSplitLR : ptsTo base .full (u32ListBytes (L ++ curRun.cur)) =
        (ptsTo base .full (u32ListBytes L) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes curRun.cur)) := by
      have h := u32Array_split_at base .full (L ++ curRun.cur) leftRun.orig.length
        (by simp [hLeq]) (by simp [hLeq, hRLen]; omega)
      simpa [hLeq, List.take_left, List.drop_left] using h
    refine wpProgOps_call_ext_gpr0 hExt.hNone1 hCallSpec
      (xs := [base + BitVec.ofNat 64 (4 * leftRun.orig.length),
              BitVec.ofNat 64 curRun.orig.length,
              scratchPtr,
              BitVec.ofNat 64 scLen,
              BitVec.zeroExtend 64
                ((BitVec.truncate 32
                  (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 curRun.orig.length ||| 1#64))) <<<
                  1#32) ^^^ 0x7e#32),
              0#64, cmpPtr])
      (F := ptsTo base .full (u32ListBytes L) ∗
            ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
              nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗ F)
      (by simp [envGetList, envGet, hRightBase]) rfl ?_ ?_
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
        AbiVal.as64, List.map, ancPivotU32Res]
      have hPure : BitVec.ofNat 64 curRun.orig.length = BitVec.ofNat 64 curRun.cur.length ∧
          True ∧
          (BitVec.zeroExtend 64
            ((BitVec.truncate 32
              (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 curRun.orig.length ||| 1#64))) <<<
              1#32) ^^^ 0x7e#32)).truncate 32 = BitVec.ofNat 32 lim ∧
          lim < 2 ^ 32 ∧ curRun.cur.length < 2 ^ 30 ∧
          max curRun.cur.length 48 ≤ scLen ∧ 4 * scLen ≤ 2 ^ 63 :=
        ⟨by rw [hRLen], trivial, clz_limit_bv64_to_32, hLimLt, by omega, by omega, hScHi⟩
      rw [hSplitLR]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes curRun.cur) ∗
         ptsToUninit scratchPtr (4 * scLen)) ∗ _) ?_
      refine sepConj_mono ?_ (by sep_perm)
      refine pure_sepConj_intro_left hPure ?_
      refine Entails.trans (by rw [← sepConj_emp (ptsTo _ _ _ ∗ _)]; exact Entails.rfl) ?_
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (pure_intro trivial))
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
        AbiVal.as64, List.map, ancPivotU32Res]
      refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun R => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜StableSortedByKey BitVec.toNat curRun.cur R⌝ ∗ _) ?_
      refine pure_sep_elim fun hRSort' => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sep_elim fun _ => ?_)
      have hRStable : StableSortedByKey BitVec.toNat curRun.orig R := by
        rw [← hCurEqOrig]; exact hRSort'
      have hReq : R.length = curRun.orig.length := hRStable.length_eq
      unfold driftSortU32SpillSlots
      prog_pure_n 1; prog_load; prog_pure_n 1; prog_load; prog_pure_n 2
      simp only [hRNe0]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hJoinLR : (ptsTo base .full (u32ListBytes L) ∗
          ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes R)) =
          ptsTo base .full (u32ListBytes (L ++ R)) := by
        have h := u32Array_split_at base .full (L ++ R) leftRun.orig.length
          (by simp [hLeq]) (by simp [hLeq, hReq]; omega)
        simpa [hLeq, List.take_left, List.drop_left] using h.symm
      have h28 := driftSortU32_b28_to_b17 hExt ptr scratchPtr cmpPtr scale nextRunWord
        scLen minGood scanPos newPow newTop segOff L R (by omega) (by omega) hLs.2.1 hRStable.2.1
        (by omega) hScanLe hLen0 hScLo hScHi F (fun sc hScLen => by
          have hM := StableSortedByKey.of_stableMerge hLs hRStable
          have hC := hCont (stableMerge BitVec.toNat L R) sc hM hScLen
          rw [hLeq, hReq]
          exact hC)
      rw [hLeq, hReq] at h28
      refine Entails.trans ?_ h28
      unfold driftSortU32FixedSlots driftSortU32SpillSlots
      rw [← hJoinLR]
      sep_perm
  -- Enter B20: load `scanPos` (`a72`) and `ptr` (`a80`), compute `base`, check `leftRun.sorted`
  prog_enter
  unfold driftSortU32FixedSlots driftSortU32SpillSlots
  prog_pure_n 1; prog_load; prog_pure_n 2; prog_load; prog_pure_n 8
  have hLeftBit : (driftRunWord leftRun.orig.length leftRun.sorted &&& 1#64 == 0#64) = !leftRun.sorted := by
    simpa only [BitVec.ushiftRight_zero] using
      driftRunWord_bit0 (rLen := leftRun.orig.length) (rSorted := leftRun.sorted)
  have hCurBit : (driftRunWord curRun.orig.length curRun.sorted &&& 1#64 == 0#64) = !curRun.sorted := by
    simpa only [BitVec.ushiftRight_zero] using
      driftRunWord_bit0 (rLen := curRun.orig.length) (rSorted := curRun.sorted)
  have hCurBitNe : (driftRunWord curRun.orig.length curRun.sorted &&& 1#64 != 0#64) = curRun.sorted := by
    simp only [bne, hCurBit, Bool.not_not]
  simp only [hBaseCalc, hLeftBit]
  cases hLS : leftRun.sorted with
  | true =>
    -- `leftRun` is already stably sorted -> B21
    have hLeftStable : StableSortedByKey BitVec.toNat leftRun.orig leftRun.cur := hLeftValid.2.1 hLS
    simp only [Bool.not_true]
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; prog_pure_n 4
    simp only [hCurBit]
    cases hCS : curRun.sorted with
    | true =>
      -- Both sorted -> B22
      have hCurStable : StableSortedByKey BitVec.toNat curRun.orig curRun.cur := hCurValid.2.1 hCS
      simp only [Bool.not_true]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (hB22 leftRun.cur curRun.cur hLeftStable hCurStable)
      unfold driftSortU32FixedSlots driftSortU32SpillSlots; sep_perm
    | false =>
      -- Left sorted, right unsorted -> B27
      simp only [Bool.not_false]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (hB27 hCS leftRun.cur hLeftStable)
      unfold driftSortU32FixedSlots driftSortU32SpillSlots; sep_perm
  | false =>
    -- `leftRun` is unsorted (`eager = false`!) -> B26
    obtain ⟨hEagerFalse, hLeftEqOrig, hLeftLeSc⟩ := hLeftValid.2.2 hLS
    simp only [Bool.not_false]
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; prog_pure_n 3; prog_load; prog_pure_n 1; prog_load; prog_pure_n 19
    let lim := driftsortQsortMaxLimit leftRun.orig.length
    have hLimLe : lim ≤ driftsortQsortMaxLimit len0 :=
      driftsortQsortMaxLimit_mono (by omega) (by omega)
    have hLimLt : lim < 2 ^ 32 := by
      have h1 := driftsortQsortLimit_eq_two_mul_log2 hLPos (by omega)
      have h2 : Nat.log2 leftRun.orig.length < 30 := Nat.log2_lt (by omega) |>.mpr (by omega)
      dsimp only [lim]; omega
    have hCallSpec := hExt.hQsortFull hEagerFalse leftRun.cur scLen lim
      (by omega) hLimLe (by omega) (by omega) hScHi
    have hSplitLR : ptsTo base .full (u32ListBytes (leftRun.cur ++ curRun.cur)) =
        (ptsTo base .full (u32ListBytes leftRun.cur) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes curRun.cur)) := by
      have h := u32Array_split_at base .full (leftRun.cur ++ curRun.cur) leftRun.orig.length
        (by simp [hLLen]) (by simp [hLLen, hRLen]; omega)
      simpa [hLLen, List.take_left, List.drop_left] using h
    refine wpProgOps_call_ext_gpr0 hExt.hNone1 hCallSpec
      (xs := [base,
              BitVec.ofNat 64 leftRun.orig.length,
              scratchPtr,
              BitVec.ofNat 64 scLen,
              BitVec.zeroExtend 64
                ((BitVec.truncate 32
                  (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 leftRun.orig.length ||| 1#64))) <<<
                  1#32) ^^^ 0x7e#32),
              0#64, cmpPtr])
      (F := ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes curRun.cur) ∗
            ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            ptsToU64 (ab 0 + 48#64) .full ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos)) ∗
            ptsToU64 (ab 0 + 56#64) .full nextRunWord ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 scanPos) ∗
            ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newPow) ∗ F)
      (by simp [envGetList, envGet]) rfl ?_ ?_
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
        AbiVal.as64, List.map, ancPivotU32Res]
      have hPure : BitVec.ofNat 64 leftRun.orig.length = BitVec.ofNat 64 leftRun.cur.length ∧
          True ∧
          (BitVec.zeroExtend 64
            ((BitVec.truncate 32
              (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 leftRun.orig.length ||| 1#64))) <<<
              1#32) ^^^ 0x7e#32)).truncate 32 = BitVec.ofNat 32 lim ∧
          lim < 2 ^ 32 ∧ leftRun.cur.length < 2 ^ 30 ∧
          max leftRun.cur.length 48 ≤ scLen ∧ 4 * scLen ≤ 2 ^ 63 :=
        ⟨by rw [hLLen], trivial, clz_limit_bv64_to_32, hLimLt, by omega, by omega, hScHi⟩
      rw [hSplitLR]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo base .full (u32ListBytes leftRun.cur) ∗ ptsToUninit scratchPtr (4 * scLen)) ∗ _) ?_
      refine sepConj_mono ?_ (by sep_perm)
      refine pure_sepConj_intro_left hPure ?_
      refine Entails.trans (by rw [← sepConj_emp (ptsTo _ _ _ ∗ _)]; exact Entails.rfl) ?_
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (pure_intro trivial))
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64,
        AbiVal.as64, List.map, ancPivotU32Res]
      refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun L => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜StableSortedByKey BitVec.toNat leftRun.cur L⌝ ∗ _) ?_
      refine pure_sep_elim fun hLSort' => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sep_elim fun _ => ?_)
      have hLStable : StableSortedByKey BitVec.toNat leftRun.orig L := by
        rw [← hLeftEqOrig]; exact hLSort'
      have hLeq : L.length = leftRun.orig.length := hLStable.length_eq
      have hJoinLR : (ptsTo base .full (u32ListBytes L) ∗
          ptsTo (base + BitVec.ofNat 64 (4 * leftRun.orig.length)) .full (u32ListBytes curRun.cur)) =
          ptsTo base .full (u32ListBytes (L ++ curRun.cur)) := by
        have h := u32Array_split_at base .full (L ++ curRun.cur) leftRun.orig.length
          (by simp [hLeq]) (by simp [hLeq, hRLen]; omega)
        simpa [hLeq, List.take_left, List.drop_left] using h.symm
      prog_pure_n 1; prog_load; prog_pure_n 4
      simp only [hCurBitNe]
      cases hCS : curRun.sorted with
      | true =>
        have hCurStable : StableSortedByKey BitVec.toNat curRun.orig curRun.cur := hCurValid.2.1 hCS
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans ?_ (hB22 L curRun.cur hLStable hCurStable)
        unfold driftSortU32FixedSlots driftSortU32SpillSlots
        rw [← hJoinLR]; sep_perm
      | false =>
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans ?_ (hB27 hCS L hLStable)
        unfold driftSortU32FixedSlots driftSortU32SpillSlots
        rw [← hJoinLR]; sep_perm

/-- Powersort run-stack collapse loop `B15 -> B18..B38 -> B39`.
    Pops runs from `st` while their power is `≥ newPow`, merging or lazily coalescing them into
    `curRun`, and enters `B39` with all remaining stack powers strictly `< newPow`. -/
theorem driftSortU32_collapse_b15
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 nextRunWord : BitVec 64)
    (scLen minGood scanPos newPow : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (st : List (DriftStackRun (BitVec 32) × Nat))
    (curRun : DriftStackRun (BitVec 32))
    (ws : List (BitVec 32))
    (hStNe : 1 ≤ st.length)
    (hInv : DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st)
    (hCur : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hScanEq : (driftStackRunsOrig st).length + curRun.orig.length = scanPos)
    (hScanLe : scanPos ≤ len0)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hPowLe : newPow ≤ 63)
    (hWsLen : ws.length = len0)
    (hWsPref : ws.take scanPos = driftStackRunsCur st ++ curRun.cur)
    (F : SepProp)
    (hCont : ∀ (st' : List (DriftStackRun (BitVec 32) × Nat))
      (curRun' : DriftStackRun (BitVec 32)) (ws' : List (BitVec 32)),
      DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st' →
      DriftStackRunValid BitVec.toNat eager scLen curRun' →
      (∀ i (hi : i < st'.length), (st'[i]'hi).2 < newPow) →
      driftStackRunsOrig st' ++ curRun'.orig = driftStackRunsOrig st ++ curRun.orig →
      ws'.length = len0 →
      ws'.take scanPos = driftStackRunsCur st' ++ curRun'.cur →
      ws'.drop scanPos = ws.drop scanPos →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
       ptsTo ptr .full (u32ListBytes ws') ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 39
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 (driftRunWord curRun'.orig.length curRun'.sorted),
           .int .w64 (BitVec.ofNat 64 (st'.length + 1)),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 nextRunWord]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 15
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
         .int .w64 (BitVec.ofNat 64 (st.length + 1)),
         .int .w64 (BitVec.ofNat 64 newPow),
         .int .w64 nextRunWord] := by
  -- Step B15 -> B18 (storing spill slots `s72 = scanPos`, `s96 = newPow`, `s48 = (ptr-4) + 4*scanPos`, `s56 = nextRunWord`)
  prog_enter
  unfold driftSortU32FixedSlots driftSortU32SpillSlots
  prog_steps_block
  have hShlScan : BitVec.ofNat 64 scanPos <<< 2 = BitVec.ofNat 64 (4 * scanPos) :=
    bv64_ofNat_shl2 (by omega)
  simp only [hShlScan]
  -- Now prove the `B18` collapse loop by strong induction on `st.length`
  suffices hB18 : ∀ (n : Nat)
      (st : List (DriftStackRun (BitVec 32) × Nat))
      (curRun : DriftStackRun (BitVec 32))
      (ws : List (BitVec 32)),
      st.length = n → 1 ≤ st.length →
      DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st →
      DriftStackRunValid BitVec.toNat eager scLen curRun →
      (driftStackRunsOrig st).length + curRun.orig.length = scanPos →
      ws.length = len0 →
      ws.take scanPos = driftStackRunsCur st ++ curRun.cur →
      (∀ (st' : List (DriftStackRun (BitVec 32) × Nat))
        (curRun' : DriftStackRun (BitVec 32)) (ws' : List (BitVec 32)),
        DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st' →
        DriftStackRunValid BitVec.toNat eager scLen curRun' →
        (∀ i (hi : i < st'.length), (st'[i]'hi).2 < newPow) →
        driftStackRunsOrig st' ++ curRun'.orig = driftStackRunsOrig st ++ curRun.orig →
        ws'.length = len0 →
        ws'.take scanPos = driftStackRunsCur st' ++ curRun'.cur →
        ws'.drop scanPos = ws.drop scanPos →
        (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
           nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
         ptsTo ptr .full (u32ListBytes ws') ∗
         ptsToUninit scratchPtr (4 * scLen) ∗
         F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
            ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 39
            [.int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 (BitVec.ofNat 64 len0),
             .int .w64 cmpPtr,
             .int .w64 (BitVec.ofNat 64 scanPos),
             .int .w64 (driftRunWord curRun'.orig.length curRun'.sorted),
             .int .w64 (BitVec.ofNat 64 (st'.length + 1)),
             .int .w64 (BitVec.ofNat 64 newPow),
             .int .w64 nextRunWord]) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
         nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       (|==> ptsToUninit scratchPtr (4 * scLen)) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 18
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
           .int .w64 (BitVec.ofNat 64 (st.length + 1)),
           .int .w64 (BitVec.ofNat 64 newPow),
           .int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos))] by
    refine Entails.trans ?_ (hB18 st.length st curRun ws rfl hStNe hInv hCur hScanEq hWsLen hWsPref hCont)
    unfold driftSortU32FixedSlots driftSortU32SpillSlots
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit scratchPtr (4 * scLen) ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) (by sep_perm)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st curRun ws hN hStNe hInv hCur hScanEq hWsLen hWsPref hC
    -- Decompose `st = rest ++ [(leftRun, leftPow)]`
    have hStNonEmpty : st ≠ [] := by intro h; simp [h] at hStNe
    obtain ⟨rest, lastPair, hStEq⟩ := list_split_last st hStNonEmpty
    rcases lastPair with ⟨leftRun, leftPow⟩
    have hRestLen : st.length = rest.length + 1 := by
      have := congrArg List.length hStEq; simp at this; exact this
    have hStLe63 : st.length ≤ 63 := hInv.length_le_63
    have hPop := DriftRunStackInv.pop (hStEq ▸ hInv)
    obtain ⟨hRestInv, hLeftValid, hLPow1, hLPow63, hRunsGet, hPowGet⟩ := hPop
    have hIdxSub : BitVec.ofNat 64 (st.length + 1) - 1#64 = BitVec.ofNat 64 (rest.length + 1) := by
      have h1 : BitVec.ofNat 64 (st.length + 1) = BitVec.ofNat 64 (rest.length + 1) + 1#64 := by
        rw [hRestLen, ← BitVec.ofNat_add]
      rw [h1]; bv_omega
    have hPowBase : (ab 0 + 720#64) - 0x4a#64 = ab 0 + 646#64 := by bv_omega
    -- Enter B18, absorb `|==> ptsToUninit scratchPtr (4 * scLen)` at B18's `.load`, and load `powersMem[rest.length + 1]`
    prog_enter; prog_pure_n 5
    refine wpOps_load_elim_bupd ?_
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit scratchPtr (4 * scLen)) ∗ _) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _) ?_
    refine ds32_wpOps_load_u8List (i := rest.length + 1)
      (by simp [envGet, hIdxSub]) (by rw [hInv.hpow_len]; omega) ?_
    rw [hPowGet]
    prog_pure_n 3
    have hCmpPow : ((BitVec.zeroExtend 32 (BitVec.ofNat 8 leftPow)).ult
        (BitVec.truncate 32 (BitVec.ofNat 64 newPow))) = decide (leftPow < newPow) := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : leftPow < 2 ^ 8),
          Nat.mod_eq_of_lt (by omega : leftPow < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : newPow < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newPow < 2 ^ 32)]
    simp only [hCmpPow]
    by_cases hPowLt : leftPow < newPow
    · -- `leftPow < newPow`: stop collapsing -> B38 -> B39!
      simp only [hPowLt, decide_true]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hAllLt : ∀ i (hi : i < st.length), (st[i]'hi).2 < newPow := by
        intro i hi
        by_cases hlast : i = rest.length
        · have h1 : (st[i]'hi) = (leftRun, leftPow) := by
            subst hlast
            have h2 := congrArg (fun l => l[rest.length]?) hStEq
            simp [List.getElem?_eq_getElem hi] at h2
            exact h2
          rw [h1]; exact hPowLt
        · have hlt := hInv.hpow_inc i rest.length hi (by omega) (by omega)
          have h1 : (st[rest.length]'(by omega)) = (leftRun, leftPow) := by
            have h2 := congrArg (fun l => l[rest.length]?) hStEq
            simp [List.getElem?_eq_getElem (by omega : rest.length < st.length)] at h2
            exact h2
          rw [h1] at hlt; omega
      refine Entails.trans ?_ (driftSortU32_b38_to_b39 ptr scratchPtr cmpPtr scale
        ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos)) nextRunWord
        (driftRunWord curRun.orig.length curRun.sorted)
        len0 scLen minGood scanPos newPow (st.length + 1) eager
        (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
         ptsTo ptr .full (u32ListBytes ws) ∗
         ptsToUninit scratchPtr (4 * scLen) ∗ F) ?_)
      · refine Entails.trans (by sep_perm : _ ⊢
          driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
          driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
            nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
          (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
           ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
           ptsTo ptr .full (u32ListBytes ws) ∗
           ptsToUninit scratchPtr (4 * scLen) ∗ F)) ?_
        exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_intro _))
      · refine Entails.trans (by sep_perm) (hC st curRun ws hInv hCur hAllLt rfl hWsLen hWsPref rfl)
    · -- `newPow ≤ leftPow`: pop `leftRun` in B19!
      simp only [hPowLt, decide_false]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      simp only [hIdxSub]
      -- B19: load `runsMem[rest.length + 1]`
      prog_enter; prog_pure_n 8
      have hShlIdx : BitVec.ofNat 64 (rest.length + 1) <<< 3 = BitVec.ofNat 64 (8 * (rest.length + 1)) :=
        bv64_ofNat_shl3 (by omega)
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _) ?_
      refine ds32_wpOps_load_u64List (i := rest.length + 1)
        (by simp [envGet, hShlIdx]) (by rw [hInv.hruns_len]; omega) ?_
      rw [hRunsGet]
      prog_pure_n 14
      have hOrigSplit : driftStackRunsOrig st = driftStackRunsOrig rest ++ leftRun.orig := by
        rw [hStEq, driftStackRunsOrig_append_singleton]
      have hCurSplit : driftStackRunsCur st = driftStackRunsCur rest ++ leftRun.cur := by
        rw [hStEq, driftStackRunsCur_append_singleton]
      have hTotalLenLe : leftRun.orig.length + curRun.orig.length ≤ scanPos := by
        rw [hOrigSplit, List.length_append] at hScanEq; omega
      have hLsrL : driftRunWord leftRun.orig.length leftRun.sorted >>> 1 =
          BitVec.ofNat 64 leftRun.orig.length := driftRunWord_lsr1 (by omega)
      have hLsrR : driftRunWord curRun.orig.length curRun.sorted >>> 1 =
          BitVec.ofNat 64 curRun.orig.length := driftRunWord_lsr1 (by omega)
      have hAddLen : BitVec.ofNat 64 leftRun.orig.length + BitVec.ofNat 64 curRun.orig.length =
          BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length) := by
        rw [← BitVec.ofNat_add]
      have hOrrAnd1 : (BitVec.zeroExtend 64
          ((driftRunWord leftRun.orig.length leftRun.sorted).truncate 32 |||
           (driftRunWord curRun.orig.length curRun.sorted).truncate 32) &&& 1#64) =
          if (leftRun.sorted || curRun.sorted) then 1#64 else 0#64 :=
        driftRunWord_orr_and1
      have hLeSc : (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length)).ule
          (BitVec.ofNat 64 scLen) = decide (leftRun.orig.length + curRun.orig.length ≤ scLen) := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : leftRun.orig.length + curRun.orig.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64)]
      simp only [hLsrL, hLsrR, hAddLen, hOrrAnd1, hLeSc]
      -- Split on lazy coalesce (`leftLen + curLen ≤ scLen ∧ !leftRun.sorted ∧ !curRun.sorted`)
      by_cases hCoal : leftRun.orig.length + curRun.orig.length ≤ scLen ∧
          (leftRun.sorted || curRun.sorted) = false
      · -- Lazy coalesce (`B24`)!
        obtain ⟨hTotSc, hBothUnsort⟩ := hCoal
        have hLS : leftRun.sorted = false := by cases h1 : leftRun.sorted <;> simp_all
        have hCS : curRun.sorted = false := by cases h1 : curRun.sorted <;> simp_all
        obtain ⟨hEagerFalse, hLeftEq, _⟩ := hLeftValid.2.2 hLS
        obtain ⟨_, hCurEq, _⟩ := hCur.2.2 hCS
        let mergedRun : DriftStackRun (BitVec 32) :=
          { orig := leftRun.orig ++ curRun.orig, cur := leftRun.cur ++ curRun.cur, sorted := false }
        have hMergedValid : DriftStackRunValid BitVec.toNat eager scLen mergedRun := by
          refine ⟨by simp [mergedRun]; have := hLeftValid.1; omega,
                  fun h => Bool.noConfusion h,
                  fun _ => ⟨hEagerFalse, by simp [mergedRun, hLeftEq, hCurEq], by simp [mergedRun]; omega⟩⟩
        have hWordFalse : BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length) <<< 1 =
            driftRunWord mergedRun.orig.length mergedRun.sorted := by
          simpa [mergedRun, List.length_append] using
            driftRunWord_make_false (rLen := leftRun.orig.length + curRun.orig.length) (by omega)
        simp only [hTotSc, decide_true, hBothUnsort, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 4
        simp only [hWordFalse]
        have hRestCmp : (BitVec.ofNat 64 1).ult (BitVec.ofNat 64 (rest.length + 1)) =
            decide (1 < rest.length + 1) := by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)]
        simp only [hRestCmp]
        by_cases hRestPos : 1 ≤ rest.length
        · -- Loop back to B18 with `rest` and `mergedRun`
          simp only [show 1 < rest.length + 1 by omega, decide_true]
          dsimp only [wpOps]
          refine wpTerm_condBr_true_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          refine Entails.trans ?_ (ih rest.length (by omega) rest mergedRun ws
            rfl hRestPos hRestInv hMergedValid
            (by rw [hOrigSplit, List.length_append] at hScanEq; simp [mergedRun]; omega)
            hWsLen (by rw [hCurSplit, List.append_assoc] at hWsPref; exact hWsPref)
            (fun st' curRun' ws' h1 h2 h3 h4 h5 h6 h7 =>
              hC st' curRun' ws' h1 h2 h3
                (by rw [h4, hOrigSplit, List.append_assoc]) h5 h6 h7))
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit scratchPtr (4 * scLen) ∗ _) ?_
          refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) (by sep_perm)
        · -- `rest = []`: B25 -> B37 -> B38 -> B39!
          have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp only [show ¬(1 < rest.length + 1) by omega, decide_false]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 1; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          refine Entails.trans ?_ (driftSortU32_b38_to_b39 ptr scratchPtr cmpPtr scale
            ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos)) nextRunWord
            (driftRunWord mergedRun.orig.length mergedRun.sorted)
            len0 scLen minGood scanPos newPow 1 eager
            (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
             ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
             ptsTo ptr .full (u32ListBytes ws) ∗
             ptsToUninit scratchPtr (4 * scLen) ∗ F) ?_)
          · refine Entails.trans (by sep_perm : _ ⊢
              driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
              driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
                nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
              (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
               ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
               ptsTo ptr .full (u32ListBytes ws) ∗
               ptsToUninit scratchPtr (4 * scLen) ∗ F)) ?_
            exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_intro _))
          · have hOne : (1 : Nat) = ([] : List (DriftStackRun (BitVec 32) × Nat)).length + 1 := rfl
            rw [hOne]
            refine Entails.trans (by sep_perm) (hC [] mergedRun ws (hRestNil ▸ hRestInv) hMergedValid
              (fun _ hi => by simp at hi)
              (by rw [hOrigSplit, hRestNil]; simp [mergedRun])
              hWsLen
              (by rw [hCurSplit, hRestNil] at hWsPref; simpa [mergedRun] using hWsPref) rfl)
      · -- Sort & merge (`B20 -> ... -> B17`)!
        have hCondFalse :
            (if decide (leftRun.orig.length + curRun.orig.length ≤ scLen) = true then
              (if (leftRun.sorted || curRun.sorted) = true then 1#64 else 0#64) == 0#64
            else false) = false := by
          by_cases h1 : leftRun.orig.length + curRun.orig.length ≤ scLen
          · have h2 : (leftRun.sorted || curRun.sorted) = true := by
              cases h3 : (leftRun.sorted || curRun.sorted)
              · exact (hCoal ⟨h1, h3⟩).elim
              · rfl
            simp [h1, h2]
          · simp [h1]
        simp only [hCondFalse]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- Split `ws` into `[0..segOff)`, `[segOff..scanPos)`, `[scanPos..len0)`
        let segOff := (driftStackRunsOrig rest).length
        have hSegOffEq : segOff + (leftRun.orig.length + curRun.orig.length) = scanPos := by
          rw [hOrigSplit, List.length_append] at hScanEq; omega
        have hRestCurLen : (driftStackRunsCur rest).length = segOff := hRestInv.cur_length_eq_orig
        have hLeftCurLen : leftRun.cur.length = leftRun.orig.length := hLeftValid.cur_length
        have hCurCurLen : curRun.cur.length = curRun.orig.length := hCur.cur_length
        have hWsSplit := u32List_split3_seg ptr ws segOff (leftRun.orig.length + curRun.orig.length)
          (by omega) (by omega)
        have hMidSeg : (ws.drop segOff).take (leftRun.orig.length + curRun.orig.length) =
            leftRun.cur ++ curRun.cur := by
          have h1 : (ws.take scanPos).drop segOff = leftRun.cur ++ curRun.cur := by
            rw [hWsPref, hCurSplit, List.append_assoc, List.drop_left' hRestCurLen]
          rw [List.drop_take] at h1
          simpa only [show scanPos - segOff = leftRun.orig.length + curRun.orig.length by omega] using h1
        rw [hMidSeg] at hWsSplit
        refine Entails.trans (by rw [hWsSplit]; sep_perm)
          (driftSortU32_b20_to_b17 hExt ptr scratchPtr cmpPtr scale nextRunWord
            scLen minGood scanPos newPow (rest.length + 1) segOff leftRun curRun
            hLeftValid hCur hSegOffEq hScanLe hLen0 hScLo hScHi _ ?_)
        intro merged sc hMergedStable hScLen
        have hMergedLen : merged.length = leftRun.orig.length + curRun.orig.length := by
          simpa [List.length_append] using hMergedStable.length_eq
        let ws' := ws.take segOff ++ merged ++ ws.drop (segOff + (leftRun.orig.length + curRun.orig.length))
        have hWs'Len : ws'.length = len0 := by
          simp [ws', hWsLen, hMergedLen]; omega
        have hWs'Pref : ws'.take scanPos = driftStackRunsCur rest ++ merged := by
          have hTakeRest : ws.take segOff = driftStackRunsCur rest := by
            have h1 := congrArg (List.take segOff) hWsPref
            rw [List.take_take, Nat.min_eq_left (by omega : segOff ≤ scanPos),
                hCurSplit, List.append_assoc, List.take_left' hRestCurLen] at h1
            exact h1
          simp only [ws', hTakeRest, List.append_assoc]
          have hLenPref : (driftStackRunsCur rest ++ merged).length = scanPos := by
            rw [List.length_append, hRestCurLen, hMergedLen]; exact hSegOffEq
          rw [← List.append_assoc, List.take_left' hLenPref]
        have hWs'Drop : ws'.drop scanPos = ws.drop scanPos := by
          simp only [ws', hSegOffEq]
          have hLenPref : (ws.take segOff ++ merged).length = scanPos := by
            rw [List.length_append, List.length_take, hWsLen, hMergedLen]; omega
          rw [List.drop_left' hLenPref]
        have hWs'Join := u32List_splice_mem ptr ws merged segOff
          (leftRun.orig.length + curRun.orig.length) (by omega) (by omega) hMergedLen
        let mergedRun : DriftStackRun (BitVec 32) :=
          { orig := leftRun.orig ++ curRun.orig, cur := merged, sorted := true }
        have hMergedValid : DriftStackRunValid BitVec.toNat eager scLen mergedRun :=
          ⟨by simp [mergedRun]; have := hLeftValid.1; omega,
           fun _ => hMergedStable,
           fun h => Bool.noConfusion h⟩
        have hWordTrue : (1#64 ||| (BitVec.ofNat 64 (leftRun.orig.length + curRun.orig.length) <<< 1)) =
            driftRunWord mergedRun.orig.length mergedRun.sorted := by
          simpa [mergedRun, List.length_append] using
            driftRunWord_make_true (rLen := leftRun.orig.length + curRun.orig.length) (by omega)
        -- Step B17: form `curRunWord' = driftRunWord totalLen true`, branch on `rest.length + 1 ≤ 1`
        prog_enter; prog_pure_n 6
        simp only [hWordTrue]
        have hIdxLe1 : (BitVec.ofNat 64 (rest.length + 1)).ule 1#64 = decide (rest.length = 0) := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64)]
          change decide (rest.length + 1 ≤ 1) = decide (rest.length = 0)
          by_cases h : rest.length = 0
          · simp [h]
          · simp [h]
        simp only [hIdxLe1]
        by_cases hRest0 : rest.length = 0
        · -- `rest = []`: B17 -> B37 -> B38 (reclaim `sc` to `ptsToUninit`!) -> B39!
          have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero hRest0
          simp only [hRest0, decide_true]
          dsimp only [wpOps]
          refine wpTerm_condBr_true_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 1; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hReclaimSc : ptsTo scratchPtr .full (u32ListBytes sc) ⊢
              |==> ptsToUninit scratchPtr (4 * scLen) := by
            simpa only [hScLen] using ptsTo_u32List_to_uninit scratchPtr sc
          refine Entails.trans ?_ (driftSortU32_b38_to_b39 ptr scratchPtr cmpPtr scale
            ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos)) nextRunWord
            (driftRunWord mergedRun.orig.length mergedRun.sorted)
            len0 scLen minGood scanPos newPow 1 eager
            (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
             ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
             ptsTo ptr .full (u32ListBytes ws') ∗
             ptsToUninit scratchPtr (4 * scLen) ∗ F) ?_)
          · refine Entails.trans (by rw [← hWs'Join]; sep_perm : _ ⊢
              driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
              driftSortU32SpillSlots ab ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
                nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow) ∗
              (ptsTo scratchPtr .full (u32ListBytes sc) ∗
               (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
                ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
                ptsTo ptr .full (u32ListBytes ws') ∗ F))) ?_
            refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
            refine Entails.trans (sepConj_mono hReclaimSc (bupd_intro _)) ?_
            refine Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
          · have hOne : (1 : Nat) = ([] : List (DriftStackRun (BitVec 32) × Nat)).length + 1 := rfl
            rw [hOne]
            refine Entails.trans (by sep_perm) (hC [] mergedRun ws' (hRestNil ▸ hRestInv) hMergedValid
              (fun _ hi => by simp at hi)
              (by rw [hOrigSplit, hRestNil]; simp [mergedRun])
              hWs'Len
              (by rw [hRestNil] at hWs'Pref; simpa [mergedRun] using hWs'Pref) hWs'Drop)
        · -- `1 ≤ rest.length`: B17 -> B18 (reclaim `sc` into `|==> ptsToUninit`!) -> `ih`!
          simp only [hRest0, decide_false]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hReclaimSc : ptsTo scratchPtr .full (u32ListBytes sc) ⊢
              |==> ptsToUninit scratchPtr (4 * scLen) := by
            simpa only [hScLen] using ptsTo_u32List_to_uninit scratchPtr sc
          refine Entails.trans ?_ (ih rest.length (by omega) rest mergedRun ws'
            rfl (by omega) hRestInv hMergedValid
            (by rw [hOrigSplit, List.length_append] at hScanEq; simp [mergedRun]; omega)
            hWs'Len (by simpa [mergedRun] using hWs'Pref)
            (fun st' curRun' ws'' h1 h2 h3 h4 h5 h6 h7 =>
              hC st' curRun' ws'' h1 h2 h3
                (by rw [h4, hOrigSplit, List.append_assoc]) h5 h6 (h7.trans hWs'Drop)))
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo scratchPtr .full (u32ListBytes sc) ∗ _) ?_
          refine Entails.trans (sepConj_mono hReclaimSc (Entails.refl _)) ?_
          rw [← hWs'Join]; sep_perm

end VerifiedLibraries.RustStd.Sort

end
