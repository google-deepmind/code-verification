/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# `core::slice::sort::stable::drift::sort<u64/usize>` — Inlined Merge & Run-Stack Collapse

Proves the inlined branchless merge (`blocks 29..36 → 16 → 17`) and powersort run-stack
collapse loop (`blocks 15, 17..38 → 39`) of `driftSortU64_l2` on ProofLib V5 (Tier 0 `MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp

public section

/-! ## 1. Shared Array & Byte-Slice Helpers -/

theorem u64List_of_bytes :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
      ∃ ws : List (BitVec 64), ws.length = n ∧ u64ListBytes ws = bs
  | 0, bs, hLen => ⟨[], rfl, by cases bs <;> simp_all [u64ListBytes]⟩
  | n + 1, bs, hLen => by
      have h8 : 8 ≤ bs.length := by omega
      have hDrop : (bs.drop 8).length = 8 * n := by simp; omega
      obtain ⟨ws, hwsLen, hwsEq⟩ := u64List_of_bytes n (bs.drop 8) hDrop
      let w : BitVec 64 := AsmCore.word64OfBytesLE bs 0
      refine ⟨w :: ws, by simp [hwsLen], ?_⟩
      rw [u64ListBytes_cons, hwsEq]
      have hw : Arm64.leBytes64 w = bs.take 8 := by
        simpa [w, List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
      rw [hw, List.take_append_drop]

theorem u64List_splice_mem (ptr : BitVec 64) (xs seg : List (BitVec 64))
    (off n : Nat) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hOff : off + n ≤ xs.length) (hSeg : seg.length = n) :
    (ptsTo ptr .full (u64ListBytes (xs.take off)) ∗
     ptsTo (ptr + BitVec.ofNat 64 (8 * off)) .full (u64ListBytes seg) ∗
     ptsTo (ptr + BitVec.ofNat 64 (8 * (off + n))) .full (u64ListBytes (xs.drop (off + n)))) =
      ptsTo ptr .full (u64ListBytes (xs.take off ++ seg ++ xs.drop (off + n))) := by
  have h1 : (xs.take off ++ seg ++ xs.drop (off + n)).length = xs.length := by
    simp [hSeg]; omega
  have h2 := u64Array_split_at ptr .full (xs.take off ++ seg ++ xs.drop (off + n)) off
    (by omega) (by omega)
  have htake1 : (xs.take off ++ seg ++ xs.drop (off + n)).take off = xs.take off := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
      Nat.min_self]
  have hdrop1 : (xs.take off ++ seg ++ xs.drop (off + n)).drop off = seg ++ xs.drop (off + n) := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
    simp
  rw [htake1, hdrop1] at h2
  have h3 := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * off)) .full
    (seg ++ xs.drop (off + n)) n (by simp [hSeg]) (by simp; omega)
  have htake2 : (seg ++ xs.drop (off + n)).take n = seg := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop2 : (seg ++ xs.drop (off + n)).drop n = xs.drop (off + n) := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [htake2, hdrop2] at h3
  have haddr : (ptr + BitVec.ofNat 64 (8 * off)) + BitVec.ofNat 64 (8 * n) =
      ptr + BitVec.ofNat 64 (8 * (off + n)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr] at h3
  rw [h2, h3]

theorem u64List_split3_seg (ptr : BitVec 64) (xs : List (BitVec 64))
    (off n : Nat) (hBound : 8 * xs.length ≤ 2 ^ 64) (hOff : off + n ≤ xs.length) :
    ptsTo ptr .full (u64ListBytes xs) =
      (ptsTo ptr .full (u64ListBytes (xs.take off)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * off)) .full (u64ListBytes ((xs.drop off).take n)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * (off + n))) .full (u64ListBytes (xs.drop (off + n)))) := by
  have hEq : xs = xs.take off ++ (xs.drop off).take n ++ xs.drop (off + n) := by
    have h1 := (List.take_append_drop off xs).symm
    have h2 := (List.take_append_drop n (xs.drop off)).symm
    rw [List.drop_drop] at h2
    rw [h2, ← List.append_assoc] at h1
    exact h1
  have hSegLen : ((xs.drop off).take n).length = n := by simp; omega
  have hSplice := u64List_splice_mem ptr xs ((xs.drop off).take n) off n hBound hOff hSegLen
  rw [← hEq] at hSplice
  exact hSplice.symm

theorem wpOps_load_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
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
  refine wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 8 * i) hAddr (by rw [u64ListBytes_length]; simp [MemW.bytes]; omega) ?_
  change (ptsTo base dq (u64ListBytes xs) ∗ F) ⊢
    wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      rest (Val.decodeLE .w64 (((u64ListBytes xs).drop (8 * i)).take 8) :: env) k
  rw [u64ListBytes_drop_take_eight xs hi, val_decodeLE_w64_leBytes64]
  exact hCont

theorem wpOps_store_u64List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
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
    hAddr (by rw [hVal, val_encodeLE_w64]) (leBytes64_len v)
    (by rw [u64ListBytes_length]; simp [MemW.bytes]; omega) rfl ?_
  have hUpd : (u64ListBytes xs).take (8 * i) ++ Arm64.leBytes64 v ++ (u64ListBytes xs).drop (8 * i + 8) =
      u64ListBytes (xs.set i v) := by
    have := updateBytes_u64ListBytes xs hi v
    simpa [updateBytes, leBytes64_len] using this
  change (ptsTo base .full ((u64ListBytes xs).take (8 * i) ++ Arm64.leBytes64 v ++
    (u64ListBytes xs).drop (8 * i + 8)) ∗ F) ⊢ _
  rw [hUpd]
  exact hCont

theorem wpOps_load_u8List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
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
  refine wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := i) hAddr (by rw [u8ListBytes_length]; simp [MemW.bytes]; omega) ?_
  change (ptsTo base dq (u8ListBytes xs) ∗ F) ⊢
    wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      rest (Val.decodeLE .w8 (((u8ListBytes xs).drop i).take 1) :: env) k
  rw [u8ListBytes_drop_take_one xs hi, val_decodeLE_w8_singleton]
  exact hCont

theorem wpOps_store_u8List
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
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
    (off := i) (b := v) hAddr (by rw [hVal, val_encodeLE_w8])
    (by rw [u8ListBytes_length]; omega) ?_
  exact hCont

/-! ## 2. Frame Layout & Callee Context -/

/-- Padding slices inside the 720-byte local stack frame (`ab 0`) that are never accessed. -/
@[expose] def driftSortU64Pads (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 12 ∗
  ptsToUninit (ab 0 + 640#64) 6 ∗
  ptsToUninit (ab 0 + 712#64) 8

/-- Immutable scalar stack slots written during prologue (`B0..B4`) and read throughout the loops. -/
@[expose] def driftSortU64FixedSlots (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale : BitVec 64) (len scLen minGood : Nat) (eager : Bool) : SepProp :=
  ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
  ptsToU64 (ab 0 + 16#64) .full scale ∗
  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len) ∗
  ptsToU64 (ab 0 + 32#64) .full (ptr - 8#64) ∗
  ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
  ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
  ptsToU64 (ab 0 + 80#64) .full ptr ∗
  ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
  ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen)

/-- Mutable collapse-spill scalar stack slots (`+48`, `+56`, `+72`, `+96`). -/
@[expose] def driftSortU64SpillSlots (ab : AllocaId → BitVec 64)
    (s48 s56 s72 s96 : BitVec 64) : SepProp :=
  ptsToU64 (ab 0 + 48#64) .full s48 ∗
  ptsToU64 (ab 0 + 56#64) .full s56 ∗
  ptsToU64 (ab 0 + 72#64) .full s72 ∗
  ptsToU64 (ab 0 + 96#64) .full s96

/-- Reclaim the full 720-byte local stack frame back into `midAllocaRes`. -/
theorem driftSortU64_frame_reclaim (ab : AllocaId → BitVec 64)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64)
    (len scLen minGood : Nat) (eager : Bool)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66) :
    (driftSortU64Pads ab ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale len scLen minGood eager ∗
     driftSortU64SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
      |==> ptsToUninit (ab 0) 720 := by
  simp only [driftSortU64Pads, driftSortU64FixedSlots, driftSortU64SpillSlots]
  have h12 := ProofLib.Arm64.V5.ptsToU32_to_uninit (ab 0 + 12#64) (if eager then 1#32 else 0#32)
  have h16 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 16#64) scale
  have h24 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 24#64) (BitVec.ofNat 64 len)
  have h32 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 32#64) (ptr - 8#64)
  have h40 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 40#64) (BitVec.ofNat 64 minGood)
  have h48 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 48#64) s48
  have h56 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 56#64) s56
  have h64 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 64#64) cmpPtr
  have h72 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 72#64) s72
  have h80 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 80#64) ptr
  have h88 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 88#64) scratchPtr
  have h96 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 96#64) s96
  have h104 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 104#64) (BitVec.ofNat 64 scLen)
  have hRuns := ptsTo_u64List_to_uninit (ab 0 + 112#64) runsMem
  rw [hRunsLen] at hRuns
  have hPows := ptsTo_u8List_to_uninit (ab 0 + 646#64) powersMem
  rw [hPowLen] at hPows
  ipm enter as [[hp0, hp1, hp2], [hS12, hS16, hS24, hS32, hS40, hS64, hS80, hS88, hS104],
    [hS48, hS56, hS72, hS96], hR, hP]
  ipm update hS12 by h12
  ipm update hS16 by h16
  ipm update hS24 by h24
  ipm update hS32 by h32
  ipm update hS40 by h40
  ipm update hS48 by h48
  ipm update hS56 by h56
  ipm update hS64 by h64
  ipm update hS72 by h72
  ipm update hS80 by h80
  ipm update hS88 by h88
  ipm update hS96 by h96
  ipm update hS104 by h104
  ipm update hR by hRuns
  ipm update hP by hPows
  have hm : ∀ (a : BitVec 64) (m n : Nat), m ≤ n → n ≤ 2 ^ 64 →
      (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) (n - m)) ⊢ ptsToUninit a n :=
    fun a m n hmn hn => ptsToUninit_merge_ent a m n hmn hn
  ipm have hM1 consuming [hp0, hS12] by hm (ab 0) 12 16 (by omega) (by omega)
  ipm have hM2 consuming [hM1, hS16] by hm (ab 0) 16 24 (by omega) (by omega)
  ipm have hM3 consuming [hM2, hS24] by hm (ab 0) 24 32 (by omega) (by omega)
  ipm have hM4 consuming [hM3, hS32] by hm (ab 0) 32 40 (by omega) (by omega)
  ipm have hM5 consuming [hM4, hS40] by hm (ab 0) 40 48 (by omega) (by omega)
  ipm have hM6 consuming [hM5, hS48] by hm (ab 0) 48 56 (by omega) (by omega)
  ipm have hM7 consuming [hM6, hS56] by hm (ab 0) 56 64 (by omega) (by omega)
  ipm have hM8 consuming [hM7, hS64] by hm (ab 0) 64 72 (by omega) (by omega)
  ipm have hM9 consuming [hM8, hS72] by hm (ab 0) 72 80 (by omega) (by omega)
  ipm have hM10 consuming [hM9, hS80] by hm (ab 0) 80 88 (by omega) (by omega)
  ipm have hM11 consuming [hM10, hS88] by hm (ab 0) 88 96 (by omega) (by omega)
  ipm have hM12 consuming [hM11, hS96] by hm (ab 0) 96 104 (by omega) (by omega)
  ipm have hM13 consuming [hM12, hS104] by hm (ab 0) 104 112 (by omega) (by omega)
  ipm have hM14 consuming [hM13, hR] by hm (ab 0) 112 640 (by omega) (by omega)
  ipm have hM15 consuming [hM14, hp1] by hm (ab 0) 640 646 (by omega) (by omega)
  ipm have hM16 consuming [hM15, hP] by hm (ab 0) 646 712 (by omega) (by omega)
  ipm have hM17 consuming [hM16, hp2] by hm (ab 0) 712 720 (by omega) (by omega)
  ipm frame!

/-- Bundled hypotheses on the external callees of `driftSortU64_l2`:
    - `sym 2, ccId 3`: `memcpy` (`ipnsortMemcpySpec`)
    - `sym 1, ccId 2` (when `eager = false`): general `quicksort` (`driftQuicksortU64Spec`) -/
structure DriftSortMergeExtHyps (P : MidProg) (ext : Arm64EnvCtx) (eager : Bool)
    (len0 mcs qsortStack : Nat) : Prop where
  hP1 : P.fns 1 = none
  hP2 : P.fns 2 = none
  hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))
  hQsortLazy : eager = false →
    ∀ (ys : List (BitVec 64)) (scLen limit : Nat),
      ys.length ≤ len0 → limit ≤ driftsortQsortMaxLimit len0 →
      ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
        (driftQuicksortU64Spec ys scLen none limit qsortStack))

/-! ## 3. Inlined Branchless Merge (`B16`, `B32`, `B35`, `B30`) -/

/-- `B16 → B17`: copy remaining `remCount` elements from `srcBase + 8 * srcOff` to
    `dstBase + 8 * dstOff`, then reload `power`, `scLen`, `cmpPtr` and jump to `B17`. -/
theorem wpOps_load_elim_bupd
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {R : SepProp}
    (h : R ⊢ |==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k) :
    R ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k :=
  Entails.trans h (instElimBupdWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k).elim_bupd

theorem wpOps_load_elim_uninit
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {len : Nat} {R : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k :=
  (instElimUninitWpOpsLoad (progArch arm64V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addrVar rest env k).elim_uninit addr len R h

private theorem driftSortU64_blk16_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortMergeExtHyps P ext eager len0 mcs qsortStack)
    {dstBase srcBase cmpPtr : BitVec 64}
    {seg srcArr : List (BitVec 64)}
    {dstOff srcOff remCount totalLen top' scLen power : Nat}
    {F : SepProp}
    (hDstBound : 8 * seg.length < 2 ^ 64)
    (hSrcBound : 8 * srcArr.length < 2 ^ 64)
    (hDstOff : dstOff + remCount ≤ seg.length)
    (hSrcOff : srcOff + remCount ≤ srcArr.length)
    (hDstVa : (dstBase + BitVec.ofNat 64 (8 * dstOff)).toNat + 8 * remCount ≤ 2 ^ 64)
    (hSrcVa : (srcBase + BitVec.ofNat 64 (8 * srcOff)).toNat + 8 * remCount ≤ 2 ^ 64)
    (hScLe : srcArr.length ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 64)
    (hCont :
      (ptsTo dstBase .full (u64ListBytes
          (seg.take dstOff ++ (srcArr.drop srcOff).take remCount ++ seg.drop (dstOff + remCount))) ∗
       ptsToUninit srcBase (8 * scLen) ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
       ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
       ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 totalLen),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (BitVec.ofNat 64 power),
         .int .w64 (dstBase + BitVec.ofNat 64 (8 * totalLen)),
         .int .w64 (BitVec.ofNat 64 top')]) :
    (ptsTo dstBase .full (u64ListBytes seg) ∗
     ptsTo srcBase .full (u64ListBytes srcArr) ∗
     ptsToUninit (srcBase + BitVec.ofNat 64 (8 * srcArr.length)) (8 * (scLen - srcArr.length)) ∗
     ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
     ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
     ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 16
      [.int .w64 (srcBase + BitVec.ofNat 64 (8 * srcOff)),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (dstBase + BitVec.ofNat 64 (8 * dstOff)),
       .int .w64 (BitVec.ofNat 64 totalLen),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (dstBase + BitVec.ofNat 64 (8 * totalLen)),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (srcBase + BitVec.ofNat 64 (8 * (srcOff + remCount)))] := by
  prog_enter
  prog_pure_n 3
  refine Entails.trans (by
    rw [u64List_split3_seg dstBase seg dstOff remCount (by omega) hDstOff,
        u64List_split3_seg srcBase srcArr srcOff remCount (by omega) hSrcOff]
    exact Entails.refl _) ?_
  have hDiff : (srcBase + BitVec.ofNat 64 (8 * (srcOff + remCount))) -
      (srcBase + BitVec.ofNat 64 (8 * srcOff)) = BitVec.ofNat 64 (8 * remCount) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hMc := hExt.hMemcpy .full
    (u64ListBytes ((seg.drop dstOff).take remCount))
    (u64ListBytes ((srcArr.drop srcOff).take remCount))
  prog_ext_call! hMc => _
  · exact hExt.hP2
  · rw [hDiff, u64ListBytes_length, u64ListBytes_length]
    dsimp only [ABI.V2.CallSpec.a64, List.map, List.getD]
    simp only [List.length_take, List.length_drop, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * remCount < 2 ^ 64)]
    refine ⟨by omega, by omega, hDstVa, hSrcVa⟩
  · prog_pure_n 1
    have hSrcM := u64List_split3_seg srcBase srcArr srcOff remCount (by omega) hSrcOff
    have hSpl := u64List_splice_mem dstBase seg ((srcArr.drop srcOff).take remCount)
      dstOff remCount (by omega) hDstOff (by simp; omega)
    have hRecl : (ptsTo srcBase .full (u64ListBytes srcArr) ∗
        ptsToUninit (srcBase + BitVec.ofNat 64 (8 * srcArr.length)) (8 * (scLen - srcArr.length))) ⊢
        |==> ptsToUninit srcBase (8 * scLen) := by
      have hSub : 8 * scLen - 8 * srcArr.length = 8 * (scLen - srcArr.length) := by omega
      rw [← hSub]
      exact ptsToUninit_of_write_head srcBase (8 * scLen) (8 * srcArr.length)
        (u64ListBytes srcArr) (u64ListBytes_length srcArr) (by omega) hScBound
    refine wpOps_load_elim_bupd ?_
    refine Entails.trans ?_ (bupd_mono (P := ptsToUninit srcBase (8 * scLen) ∗
        ptsTo dstBase .full (u64ListBytes
          (seg.take dstOff ++ (srcArr.drop srcOff).take remCount ++ seg.drop (dstOff + remCount))) ∗
        ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
        ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗ F) ?_)
    · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
      rw [← hSpl]
      rw [hSrcM] at hRecl
      refine Entails.trans ?_ (bupd_mono (by rw [sepConj_comm]; exact Entails.refl _))
      refine Entails.trans ?_ (bupd_frame_l (L := arm64V4Arch.logic) _ _)
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _) hRecl)
      sep_perm
    · prog_steps_block
      refine Entails.trans ?_ hCont
      sep_perm

/-- Lift any call-free pure `BufReaches` proof (under `Mem2RegPlan.empty`, zero promoted slots)
    directly into Tier-0 `MidProg` `wpBlockTerm` with an arbitrary SL frame `F`. -/
private theorem planFieldsRes_empty {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) (r : RegEnv) :
    planFieldsRes L allocas Mem2RegPlan.empty ab r = L.emp := by
  unfold planFieldsRes
  have hSlot : ∀ (s : AllocaId) (ps : List SlotPiece),
      (∀ sp ∈ ps, match sp with | .field _ _ _ => False | _ => True) →
      slotFieldsRes L (ab s) r ps = L.emp := by
    intro s ps
    induction ps with
    | nil => intro _; rfl
    | cons sp rest ihsp =>
      intro hP
      have hSp := hP sp List.mem_cons_self
      cases sp with
      | field _ _ _ => exact hSp.elim
      | pad _ _ => exact ihsp (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      | kept _ _ => exact ihsp (fun x hx => hP x (List.mem_cons_of_mem _ hx))
  have hAux : ∀ (l : List (AllocaId × List SlotPiece)),
      (∀ p ∈ l, ∀ sp ∈ p.2, match sp with | .field _ _ _ => False | _ => True) →
      l.foldr (fun (s, ps) acc => L.sepConj (slotFieldsRes L (ab s) r ps) acc) L.emp = L.emp := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hAll
      have hHd := hSlot hd.1 hd.2 (hAll hd List.mem_cons_self)
      have hTl := ih (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
      simp only [List.foldr_cons, hHd, hTl, L.sepConj_emp]
  refine hAux _ ?_
  intro p hp sp hsp
  simp only [allSlotPartitions, Mem2RegPlan.empty, List.mem_map] at hp
  rcases hp with ⟨⟨slot, idx⟩, _, rfl⟩
  simp only [buildSlotPartition, collectSlotPieces, List.zipIdx_nil, List.filterMap_nil,
    List.nil_append, sortPiecesByOff, fillGaps, Nat.zero_le, ↓reduceIte, Option.getD_some] at hsp
  split at hsp
  · simp at hsp; rcases hsp with rfl; trivial
  · simp at hsp

private theorem ds64_wpBlockTerm_of_bufReaches_empty_gen
    {Prop_ : Type} (A : V4Arch Prop_) [hSys : HasSyscallFrame A .erased]
    {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → Prop_}
    {Stop : StepOutcome → BufMem → Prop} {F : Prop_}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hRs : RegEnvWf Mem2RegPlan.empty.fields rs)
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) (A.symAddr ext) ab (A.tlsBase cfg) Stop b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit nb nvs))
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F) (post vals)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit b vs) := by
  let L := A.logic
  have hValid := checkMem2Reg_empty fn
  have hFields : ∀ r : RegEnv, planFieldsRes L fn.allocas Mem2RegPlan.empty ab r = L.emp :=
    planFieldsRes_empty L fn.allocas ab
  revert hRs
  induction hReach with
  | done b0 vs0 rs0 m0 hStop =>
    intro _
    exact hJump b0 vs0 rs0 m0 hStop
  | stepMid b0 vs0 rs0 m0 _ hStep hRetStop _ ih =>
    intro hRs0
    let K : StepOutcome → Prop_ := fun out =>
      match out with
      | .jump nb nvs nrs =>
        L.sepImp (L.pure (RegEnvWf Mem2RegPlan.empty.fields nrs))
          (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit nb nvs)
      | .ret vals _ => post vals
    have hStepWp : L.Entails (L.sepConj (interpBufMem L m0) F)
        (wpFuncM A ext cfg onExit K tailPost
          (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) (A.symAddr ext) ab (A.tlsBase cfg) b0 vs0 rs0)) :=
      wpFuncM_of_bufFuncMReaches A ext cfg onExit hStep (by
        rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₁ hM
        · exact L.sepImp_intro (L.entails_trans (by rw [L.sepConj_comm]; exact L.entails_refl _)
            (L.pure_sepConj_elim_left fun hNrs => ih nb nvs nrs m₁ hM hNrs))
        · exact hRet vals nrs m₁ (hRetStop vals nrs m₁ hM))
    have hBlk := mem2reg_blockStep_sound A ext cfg ab onExit (hSys.frame_l cfg onExit) fn Mem2RegPlan.empty hValid
      (wpBlockTerm A .erased ext cfg fn ab post tailPost onExit) post tailPost
      b0 vs0 rs0 hRs0 (by simpa [Mem2RegPlan.empty, entryAbsAt] using absEnvMatches_nil ab vs0.reverse)
    have hUnf := wpBlockTerm_unfold A .erased ext cfg fn ab post tailPost onExit b0 vs0
    rw [hFields rs0, L.sepConj_comm, L.sepConj_emp] at hBlk
    refine L.entails_trans hStepWp (L.entails_trans ?_ (L.entails_trans hBlk hUnf))
    refine wpFuncM_mono A ext cfg onExit ?_ ?_ _
    · rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩)
      · exact L.sepImp_intro (L.entails_trans (by rw [L.sepConj_comm]; exact L.entails_refl _)
          (L.pure_sepConj_elim_left fun hPair =>
            L.sepImp_intro (by
              rw [hFields]
              exact L.entails_trans (L.sepConj_mono (L.entails_refl _) (L.pure_intro hPair.1))
                (L.sepImp_mp _ _))))
      · exact L.sepImp_intro (by rw [hFields, L.sepConj_emp]; exact L.entails_refl _)
    · intro vals
      exact L.sepForallT_intro fun nrs => L.sepImp_intro (by rw [hFields, L.sepConj_emp]; exact L.entails_refl _)

theorem ds64_wpBlockTerm_of_bufReaches_empty
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit b vs :=
  @ds64_wpBlockTerm_of_bufReaches_empty_gen SepProp (progArch arm64V4Arch .erased P ext cfg onExit)
    (instHasSyscallFrameArm64ProgArch .erased .erased P ext cfg onExit)
    ext cfg onExit fn ab post tailPost Stop F b vs [] m (regEnvWf_init Mem2RegPlan.empty) hReach hJump hRet

private theorem bv64_add_m8_of_mul8 (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have hEq : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 1)) + 8#64 := by
    have hk' : 8 * k = 8 * (k - 1) + 8 := by omega
    rw [hk', BitVec.ofNat_add]
  rw [hEq, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_add_m8_add8 (base : BitVec 64) (off : BitVec 64) :
    (base + off) + 0xfffffffffffffff8#64 + (1#64 <<< 3) = base + off := by
  rw [BitVec.add_assoc]
  have h0 : (0xfffffffffffffff8#64 : BitVec 64) + (1#64 <<< 3) = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_add_shl0 (a : BitVec 64) : a + (0#64 <<< 3) = a := by
  have h0 : (0#64 : BitVec 64) <<< 3 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_add_mul8_ne_self (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) (hBound : 8 * k < 2 ^ 64) :
    base + BitVec.ofNat 64 (8 * k) ≠ base := by
  intro hEq
  have h0 : BitVec.ofNat 64 (8 * k) = 0#64 := by
    have h1 := congrArg (fun x => x - base) hEq
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at h1
    exact h1
  have h2 := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound] at h2
  omega

/-- Pure `BufReaches` proof for backward merge loop (`B32 → B33 → B16`). -/
private theorem driftSortU64_bwd_merge_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (leftPtr scratchPtr : BitVec 64) (L R : List (BitVec 64)) (top' : Nat)
    (hLSorted : SortedByKey BitVec.toNat L) (hRSorted : SortedByKey BitVec.toNat R)
    (hTotBound : 8 * (L.length + R.length) ≤ 2 ^ 48) :
    ∀ (remL remR : Nat) (seg : List (BitVec 64)),
      1 ≤ remL → remL ≤ L.length → 1 ≤ remR → remR ≤ R.length →
      seg.length = L.length + R.length →
      seg.take remL = L.take remL →
      stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ seg.drop (remL + remR) =
        stableMerge BitVec.toNat L R →
      BufReaches (promoteFn driftSortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          ∃ (dstOff remCount : Nat) (seg' : List (BitVec 64)),
            seg'.length = L.length + R.length ∧
            dstOff + remCount ≤ seg'.length ∧
            remCount ≤ R.length ∧
            seg'.take dstOff ++ R.take remCount ++ seg'.drop (dstOff + remCount) =
              stableMerge BitVec.toNat L R ∧
            out = .jump 16
              [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * 0)),
               .int .w64 (ab 0 + 720#64),
               .int .w64 (leftPtr + BitVec.ofNat 64 (8 * dstOff)),
               .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
               .int .w64 (BitVec.ofNat 64 top'),
               .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
               .int .w64 (BitVec.ofNat 64 top'),
               .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (0 + remCount)))] [] ∧
            m' = [BufCell.init leftPtr .full (u64ListBytes seg'),
                  BufCell.init scratchPtr .full (u64ListBytes R)])
        32
        [.int .w64 (ab 0 + 720#64),
         .int .w64 leftPtr,
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * remL)),
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (remL + remR - 1))),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * remR)),
         .int .w64 scratchPtr]
        []
        [BufCell.init leftPtr .full (u64ListBytes seg),
         BufCell.init scratchPtr .full (u64ListBytes R)] := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun n vs rs m =>
    ∃ (remL remR : Nat) (seg : List (BitVec 64)),
      n = remL + remR ∧ 1 ≤ remL ∧ remL ≤ L.length ∧ 1 ≤ remR ∧ remR ≤ R.length ∧
      seg.length = L.length + R.length ∧
      seg.take remL = L.take remL ∧
      stableMerge BitVec.toNat (L.take remL) (R.take remR) ++ seg.drop (remL + remR) =
        stableMerge BitVec.toNat L R ∧
      vs = [.int .w64 (ab 0 + 720#64),
            .int .w64 leftPtr,
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * remL)),
            .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
            .int .w64 (BitVec.ofNat 64 top'),
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (remL + remR - 1))),
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
            .int .w64 (BitVec.ofNat 64 top'),
            .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * remR)),
            .int .w64 scratchPtr] ∧
      rs = [] ∧
      m = [BufCell.init leftPtr .full (u64ListBytes seg),
           BufCell.init scratchPtr .full (u64ListBytes R)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (dstOff remCount : Nat) (seg' : List (BitVec 64)),
      seg'.length = L.length + R.length ∧
      dstOff + remCount ≤ seg'.length ∧
      remCount ≤ R.length ∧
      seg'.take dstOff ++ R.take remCount ++ seg'.drop (dstOff + remCount) =
        stableMerge BitVec.toNat L R ∧
      out = .jump 16
        [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * 0)),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * dstOff)),
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (0 + remCount)))] [] ∧
      m' = [BufCell.init leftPtr .full (u64ListBytes seg'),
            BufCell.init scratchPtr .full (u64ListBytes R)]
  have hLoop := BufReaches.loop_nat (raw := BufRawSem.empty)
    (pfn := promoteFn driftSortU64_l2 Mem2RegPlan.empty)
    (symAddr := symAddr) (ab := ab) (tls := tls) 32 Inv Stop (by
    intro n vs rs m ih ⟨remL, remR, seg, hn, hremL1, hremL_le, hremR1, hremR_le, hSegLen,
      hTake, hMergeEq, hVs, hRs, hM⟩
    subst hVs hRs hM
    buf_enter
    buf_pure 2
    have hAddrR := bv64_add_m8_of_mul8 scratchPtr hremR1
    buf_load 1
    · exact bufCell_read_u64List_addr scratchPtr _ .full R hAddrR (by omega) (by omega)
    buf_pure 2
    have hAddrL := bv64_add_m8_of_mul8 leftPtr hremL1
    buf_load 0
    · exact bufCell_read_u64List_addr leftPtr _ .full seg hAddrL (by omega) (by omega)
    have hSegL : seg[remL - 1]'(by omega) = L[remL - 1]'(by omega) := by
      have h1 : (seg.take remL)[remL - 1]'(by simp; omega) = (L.take remL)[remL - 1]'(by simp; omega) := by
        simp [hTake]
      simpa using h1
    buf_pure 2
    have hStep := stableMerge_take_step (key := BitVec.toNat) hLSorted hRSorted
      (by omega : 0 < remL) hremL_le (by omega : 0 < remR) hremR_le
    by_cases hRLt : (R[remR - 1]'(by omega)).toNat < (L[remL - 1]'(by omega)).toNat
    · have hUltT : (R[remR - 1]'(by omega)).ult (seg[remL - 1]'(by omega)) = true := by
        rw [hSegL]; simp [BitVec.ult, hRLt]
      have hUleF : (seg[remL - 1]'(by omega)).ule (R[remR - 1]'(by omega)) = false := by
        rw [hSegL]; simp [BitVec.ule]; omega
      have hLUltRF : (seg[remL - 1]'(by omega)).ult (R[remR - 1]'(by omega)) = false := by
        rw [hSegL]; simp [BitVec.ult]; omega
      rw [hUltT, hUleF]
      buf_pure 9
      rw [hLUltRF]
      buf_pure 9
      buf_store 0
      · exact bufCell_write_u64List_addr leftPtr _ seg (seg[remL - 1]'(by omega)) (by rfl) (by omega) (by omega)
      buf_pure 4
      let seg' := seg.set (remL + remR - 1) (seg[remL - 1]'(by omega))
      have hTake' : seg'.take (remL - 1) = L.take (remL - 1) := by
        dsimp only [seg']
        rw [drift_list_take_set_ge seg (remL + remR - 1) (remL - 1) _ (by omega)]
        have := congrArg (List.take (remL - 1)) hTake
        simpa [List.take_take, Nat.min_eq_left (by omega : remL - 1 ≤ remL)] using this
      have hDrop' : seg'.drop (remL - 1 + remR) = L[remL - 1]'(by omega) :: seg.drop (remL + remR) := by
        dsimp only [seg']
        have hi : remL - 1 + remR = remL + remR - 1 := by omega
        rw [hi, drift_list_drop_set_eq_cons seg (remL + remR - 1) _ (by omega), hSegL]
        congr 1; congr 1; omega
      have hMerge' : stableMerge BitVec.toNat (L.take (remL - 1)) (R.take remR) ++
          seg'.drop (remL - 1 + remR) = stableMerge BitVec.toNat L R := by
        rw [hDrop', ← List.singleton_append, ← List.append_assoc]
        rw [ite_eq_left_iff.mpr (fun h => (h hRLt).elim)] at hStep
        rw [← hStep]; exact hMergeEq
      have hCurL : leftPtr + BitVec.ofNat 64 (8 * remL) + 0xfffffffffffffff8#64 + (0#64 <<< 3) =
          leftPtr + BitVec.ofNat 64 (8 * (remL - 1)) := by
        rw [bv64_add_shl0]; exact hAddrL
      have hCurR : scratchPtr + BitVec.ofNat 64 (8 * remR) + 0xfffffffffffffff8#64 + (1#64 <<< 3) =
          scratchPtr + BitVec.ofNat 64 (8 * remR) := bv64_add_m8_add8 scratchPtr _
      rw [hCurL, hCurR]
      by_cases hRemL1 : remL = 1
      · subst hRemL1
        have hEqL : (leftPtr + BitVec.ofNat 64 (8 * (1 - 1)) != leftPtr) = false := by simp
        rw [hEqL]
        simp only [Bool.false_eq_true, ↓reduceIte]
        buf_branch
        · buf_enter; buf_pure 4; buf_br
          refine BufReaches.done _ _ _ _ ⟨0, remR, seg', by simp [seg', hSegLen], by simp [seg', hSegLen]; omega,
            hremR_le, by simpa using hMerge', by simp, rfl⟩
        · rename_i hCond; exact absurd rfl hCond
      · have hNeL : (leftPtr + BitVec.ofNat 64 (8 * (remL - 1)) != leftPtr) = true :=
          bne_iff_ne.mpr (bv64_add_mul8_ne_self leftPtr (k := remL - 1) (by omega) (by omega))
        have hNeR : (scratchPtr + BitVec.ofNat 64 (8 * remR) == scratchPtr) = false :=
          beq_eq_false_iff_ne.mpr (bv64_add_mul8_ne_self scratchPtr (k := remR) (by omega) (by omega))
        rw [hNeL, hNeR]
        simp only [↓reduceIte]
        buf_branch
        · rename_i hCond; exact Bool.noConfusion hCond
        · have hDest' := bv64_add_m8_of_mul8 leftPtr (k := remL + remR - 1) (by omega)
          exact ih (remL - 1 + remR) (by omega) _ _ _ ⟨remL - 1, remR, seg', rfl, by omega, by omega,
            hremR1, hremR_le, by simp [seg', hSegLen], hTake', hMerge', by
              have hd : remL + remR - 1 - 1 = remL - 1 + remR - 1 := by omega
              rw [hDest', hd], rfl, rfl⟩
    · have hUltF : (R[remR - 1]'(by omega)).ult (seg[remL - 1]'(by omega)) = false := by
        rw [hSegL]; simp [BitVec.ult]; omega
      have hUleT : (seg[remL - 1]'(by omega)).ule (R[remR - 1]'(by omega)) = true := by
        rw [hSegL]; simp [BitVec.ule]; omega
      have hChosenR : (if (seg[remL - 1]'(by omega)).ult (R[remR - 1]'(by omega)) = true
          then R[remR - 1]'(by omega) else seg[remL - 1]'(by omega)) = R[remR - 1]'(by omega) := by
        rw [hSegL]
        by_cases hLt : (L[remL - 1]'(by omega)).toNat < (R[remR - 1]'(by omega)).toNat
        · have h1 : (L[remL - 1]'(by omega)).ult (R[remR - 1]'(by omega)) = true := by
            simp [BitVec.ult, hLt]
          rw [h1]; rfl
        · have h1 : (L[remL - 1]'(by omega)).ult (R[remR - 1]'(by omega)) = false := by
            simp [BitVec.ult]; omega
          rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact BitVec.eq_of_toNat_eq (by omega)
      rw [hUltF, hUleT]
      buf_pure 10
      rw [hChosenR]
      buf_pure 8
      buf_store 0
      · exact bufCell_write_u64List_addr leftPtr _ seg (R[remR - 1]'(by omega)) (by rfl) (by omega) (by omega)
      buf_pure 4
      let seg' := seg.set (remL + remR - 1) (R[remR - 1]'(by omega))
      have hTake' : seg'.take remL = L.take remL := by
        dsimp only [seg']
        rw [drift_list_take_set_ge seg (remL + remR - 1) remL _ (by omega)]
        exact hTake
      have hDrop' : seg'.drop (remL + (remR - 1)) = R[remR - 1]'(by omega) :: seg.drop (remL + remR) := by
        dsimp only [seg']
        have hi : remL + (remR - 1) = remL + remR - 1 := by omega
        rw [hi, drift_list_drop_set_eq_cons seg (remL + remR - 1) _ (by omega)]
        congr 1; congr 1; omega
      have hMerge' : stableMerge BitVec.toNat (L.take remL) (R.take (remR - 1)) ++
          seg'.drop (remL + (remR - 1)) = stableMerge BitVec.toNat L R := by
        rw [hDrop', ← List.singleton_append, ← List.append_assoc]
        rw [ite_eq_right_iff.mpr (fun h => (hRLt h).elim)] at hStep
        rw [← hStep]; exact hMergeEq
      have hCurL : leftPtr + BitVec.ofNat 64 (8 * remL) + 0xfffffffffffffff8#64 + (1#64 <<< 3) =
          leftPtr + BitVec.ofNat 64 (8 * remL) := bv64_add_m8_add8 leftPtr _
      have hCurR : scratchPtr + BitVec.ofNat 64 (8 * remR) + 0xfffffffffffffff8#64 + (0#64 <<< 3) =
          scratchPtr + BitVec.ofNat 64 (8 * (remR - 1)) := by
        rw [bv64_add_shl0]; exact hAddrR
      rw [hCurL, hCurR]
      by_cases hRemR1 : remR = 1
      · subst hRemR1
        have hEqR : (scratchPtr + BitVec.ofNat 64 (8 * (1 - 1)) == scratchPtr) = true := by simp
        rw [hEqR]
        have hIteT : (if (leftPtr + BitVec.ofNat 64 (8 * remL) != leftPtr) = true then true else true) = true := by
          split <;> rfl
        rw [hIteT]
        buf_branch
        · buf_enter; buf_pure 4; buf_br
          refine BufReaches.done _ _ _ _ ⟨remL, 0, seg', by simp [seg', hSegLen], by simp [seg', hSegLen]; omega,
            by omega, by simp only [List.take_zero, List.append_nil, Nat.add_zero]; simpa [hTake'] using hMerge',
            by simp, rfl⟩
        · rename_i hCond; exact absurd rfl hCond
      · have hNeL : (leftPtr + BitVec.ofNat 64 (8 * remL) != leftPtr) = true :=
          bne_iff_ne.mpr (bv64_add_mul8_ne_self leftPtr (k := remL) (by omega) (by omega))
        have hNeR : (scratchPtr + BitVec.ofNat 64 (8 * (remR - 1)) == scratchPtr) = false :=
          beq_eq_false_iff_ne.mpr (bv64_add_mul8_ne_self scratchPtr (k := remR - 1) (by omega) (by omega))
        rw [hNeL, hNeR]
        simp only [↓reduceIte]
        buf_branch
        · rename_i hCond; exact Bool.noConfusion hCond
        · have hDest' := bv64_add_m8_of_mul8 leftPtr (k := remL + remR - 1) (by omega)
          exact ih (remL + (remR - 1)) (by omega) _ _ _ ⟨remL, remR - 1, seg', rfl, hremL1, hremL_le,
            by omega, by omega, by simp [seg', hSegLen], hTake', hMerge', by
              have hd : remL + remR - 1 - 1 = remL + (remR - 1) - 1 := by omega
              rw [hDest', hd], rfl, rfl⟩)
  intro remL remR seg h1 h2 h3 h4 h5 h6 h7
  exact hLoop (remL + remR) _ _ _ ⟨remL, remR, seg, rfl, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl⟩

private theorem bv64_add_p8_of_mul8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (8 * k)) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  have hk : 8 * (k + 1) = 8 * k + 8 := by omega
  rw [hk, BitVec.ofNat_add]

private theorem bv64_add_shl1_of_mul8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (8 * k)) + (1#64 <<< 3) = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  have h8 : (1#64 : BitVec 64) <<< 3 = 8#64 := by decide
  rw [h8]; exact bv64_add_p8_of_mul8 base k

private theorem bv64_add_mul8_ne_of_lt (base : BitVec 64) {a b : Nat} (hab : a < b) (hBound : 8 * b < 2 ^ 64) :
    base + BitVec.ofNat 64 (8 * a) ≠ base + BitVec.ofNat 64 (8 * b) := by
  intro hEq
  have h0 : BitVec.ofNat 64 (8 * a) = BitVec.ofNat 64 (8 * b) := by
    have h1 := congrArg (fun x => x - base) hEq
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at h1
    exact h1
  have h2 := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * a < 2 ^ 64),
    Nat.mod_eq_of_lt hBound] at h2
  omega

/-- Pure `BufReaches` proof for forward merge loop (`B35 → B36 → B16`). -/
private theorem driftSortU64_fwd_merge_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (leftPtr scratchPtr : BitVec 64) (L R : List (BitVec 64)) (top' : Nat)
    (hTotBound : 8 * (L.length + R.length) ≤ 2 ^ 48) :
    ∀ (i j : Nat) (seg : List (BitVec 64)),
      i < L.length → j < R.length →
      seg.length = L.length + R.length →
      seg.drop (L.length + j) = R.drop j →
      seg.take (i + j) ++ stableMerge BitVec.toNat (L.drop i) (R.drop j) =
        stableMerge BitVec.toNat L R →
      BufReaches (promoteFn driftSortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          ∃ (srcOff dstOff remCount : Nat) (seg' : List (BitVec 64)),
            seg'.length = L.length + R.length ∧
            dstOff + remCount ≤ seg'.length ∧
            srcOff + remCount = L.length ∧
            seg'.take dstOff ++ (L.drop srcOff).take remCount ++ seg'.drop (dstOff + remCount) =
              stableMerge BitVec.toNat L R ∧
            out = .jump 16
              [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * srcOff)),
               .int .w64 (ab 0 + 720#64),
               .int .w64 (leftPtr + BitVec.ofNat 64 (8 * dstOff)),
               .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
               .int .w64 (BitVec.ofNat 64 top'),
               .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
               .int .w64 (BitVec.ofNat 64 top'),
               .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (srcOff + remCount)))] [] ∧
            m' = [BufCell.init leftPtr .full (u64ListBytes seg'),
                  BufCell.init scratchPtr .full (u64ListBytes L)])
        35
        [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * i)),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (i + j))),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + j))),
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * L.length))]
        []
        [BufCell.init leftPtr .full (u64ListBytes seg),
         BufCell.init scratchPtr .full (u64ListBytes L)] := by
  let Inv : Nat → List Val → RegEnv → BufMem → Prop := fun n vs rs m =>
    ∃ (i j : Nat) (seg : List (BitVec 64)),
      n = (L.length - i) + (R.length - j) ∧ i < L.length ∧ j < R.length ∧
      seg.length = L.length + R.length ∧
      seg.drop (L.length + j) = R.drop j ∧
      seg.take (i + j) ++ stableMerge BitVec.toNat (L.drop i) (R.drop j) =
        stableMerge BitVec.toNat L R ∧
      vs = [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * i)),
            .int .w64 (ab 0 + 720#64),
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (i + j))),
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + j))),
            .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
            .int .w64 (BitVec.ofNat 64 top'),
            .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
            .int .w64 (BitVec.ofNat 64 top'),
            .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * L.length))] ∧
      rs = [] ∧
      m = [BufCell.init leftPtr .full (u64ListBytes seg),
           BufCell.init scratchPtr .full (u64ListBytes L)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (srcOff dstOff remCount : Nat) (seg' : List (BitVec 64)),
      seg'.length = L.length + R.length ∧
      dstOff + remCount ≤ seg'.length ∧
      srcOff + remCount = L.length ∧
      seg'.take dstOff ++ (L.drop srcOff).take remCount ++ seg'.drop (dstOff + remCount) =
        stableMerge BitVec.toNat L R ∧
      out = .jump 16
        [.int .w64 (scratchPtr + BitVec.ofNat 64 (8 * srcOff)),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * dstOff)),
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (srcOff + remCount)))] [] ∧
      m' = [BufCell.init leftPtr .full (u64ListBytes seg'),
            BufCell.init scratchPtr .full (u64ListBytes L)]
  have hLoop := BufReaches.loop_nat (raw := BufRawSem.empty)
    (pfn := promoteFn driftSortU64_l2 Mem2RegPlan.empty)
    (symAddr := symAddr) (ab := ab) (tls := tls) 35 Inv Stop (by
    intro n vs rs m ih ⟨i, j, seg, hn, hi, hj, hSegLen, hDrop, hMergeEq, hVs, hRs, hM⟩
    subst hVs hRs hM
    buf_enter
    buf_load 0
    · exact bufCell_read_u64List_addr leftPtr _ .full seg rfl (by omega) (by omega)
    buf_load 1
    · exact bufCell_read_u64List_addr scratchPtr _ .full L rfl (by omega) (by omega)
    have hSegR : seg[L.length + j]'(by omega) = R[j]'hj := by
      have h1 : (seg.drop (L.length + j))[0]'(by simp; omega) = (R.drop j)[0]'(by simp; omega) := by
        simp [hDrop]
      simpa using h1
    buf_pure 2
    have hStep := stableMerge_drop_step (key := BitVec.toNat) hi hj
    by_cases hRLt : (R[j]'hj).toNat < (L[i]'hi).toNat
    · have hUleF : (L[i]'hi).ule (seg[L.length + j]'(by omega)) = false := by
        rw [hSegR]; simp [BitVec.ule]; omega
      have hUltT : (seg[L.length + j]'(by omega)).ult (L[i]'hi) = true := by
        rw [hSegR]; simp [BitVec.ult, hRLt]
      rw [hUleF, hUltT]
      buf_pure 7
      rw [hUltT]
      buf_pure 11
      buf_store 0
      · exact bufCell_write_u64List_addr leftPtr _ seg (seg[L.length + j]'(by omega)) rfl (by omega) (by omega)
      buf_pure 4
      let seg' := seg.set (i + j) (seg[L.length + j]'(by omega))
      have hTake' : seg'.take (i + (j + 1)) = seg.take (i + j) ++ [R[j]'hj] := by
        dsimp only [seg']
        have hidx : i + (j + 1) = (i + j) + 1 := by omega
        rw [hidx, drift_list_take_set_eq_append seg (i + j) _ (by omega), hSegR]
      have hDrop' : seg'.drop (L.length + (j + 1)) = R.drop (j + 1) := by
        dsimp only [seg']
        rw [drift_list_drop_set_lt seg (i + j) (L.length + (j + 1)) _ (by omega)]
        have h1 := congrArg (List.drop 1) hDrop
        simpa [List.drop_drop, Nat.add_assoc] using h1
      have hMerge' : seg'.take (i + (j + 1)) ++ stableMerge BitVec.toNat (L.drop i) (R.drop (j + 1)) =
          stableMerge BitVec.toNat L R := by
        rw [hTake', List.append_assoc, List.singleton_append]
        rw [ite_eq_left_iff.mpr (fun h => (h hRLt).elim)] at hStep
        rw [← hStep]; exact hMergeEq
      have hCurL : scratchPtr + BitVec.ofNat 64 (8 * i) + (0#64 <<< 3) =
          scratchPtr + BitVec.ofNat 64 (8 * i) := bv64_add_shl0 _
      have hCurR : leftPtr + BitVec.ofNat 64 (8 * (L.length + j)) + (1#64 <<< 3) =
          leftPtr + BitVec.ofNat 64 (8 * (L.length + (j + 1))) := by
        rw [bv64_add_shl1_of_mul8, Nat.add_assoc]
      have hDest' : leftPtr + BitVec.ofNat 64 (8 * (i + j)) + 8#64 =
          leftPtr + BitVec.ofNat 64 (8 * (i + (j + 1))) := by
        rw [bv64_add_p8_of_mul8, Nat.add_assoc]
      rw [hCurL, hCurR, hDest']
      by_cases hJEnd : j + 1 = R.length
      · have hEqR : (leftPtr + BitVec.ofNat 64 (8 * (L.length + (j + 1))) ==
            leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))) = true := by
          rw [hJEnd]; exact beq_self_eq_true _
        rw [hEqR]
        have hIteT : (if (scratchPtr + BitVec.ofNat 64 (8 * i) !=
            scratchPtr + BitVec.ofNat 64 (8 * L.length)) = true then true else true) = true := by
          split <;> rfl
        rw [hIteT]
        buf_branch
        · buf_enter; buf_br
          refine BufReaches.done _ _ _ _ ⟨i, i + (j + 1), L.length - i, seg',
            by simp [seg', hSegLen], by simp [seg', hSegLen]; omega, by omega, ?_, by
              have hlen : i + (L.length - i) = L.length := by omega
              simp [hlen], rfl⟩
          have hDropNil : seg'.drop (i + (j + 1) + (L.length - i)) = [] := by
            rw [List.drop_eq_nil_iff]; simp [seg', hSegLen]; omega
          have hTakeL : (L.drop i).take (L.length - i) = L.drop i := by
            rw [List.take_of_length_le]; simp
          rw [hDropNil, List.append_nil, hTakeL]
          have hRNil : R.drop (j + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
          simpa [hRNil, stableMerge_nil_right] using hMerge'
        · rename_i hCond; exact absurd rfl hCond
      · have hNeL : (scratchPtr + BitVec.ofNat 64 (8 * i) !=
            scratchPtr + BitVec.ofNat 64 (8 * L.length)) = true :=
          bne_iff_ne.mpr (bv64_add_mul8_ne_of_lt scratchPtr hi (by omega))
        have hNeR : (leftPtr + BitVec.ofNat 64 (8 * (L.length + (j + 1))) ==
            leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))) = false :=
          beq_eq_false_iff_ne.mpr (bv64_add_mul8_ne_of_lt leftPtr (by omega) (by omega))
        rw [hNeL, hNeR]
        simp only [↓reduceIte]
        buf_branch
        · rename_i hCond; exact Bool.noConfusion hCond
        · exact ih ((L.length - i) + (R.length - (j + 1))) (by omega) _ _ _
            ⟨i, j + 1, seg', rfl, hi, by omega, by simp [seg', hSegLen], hDrop', hMerge', rfl, rfl, rfl⟩
    · have hUleT : (L[i]'hi).ule (seg[L.length + j]'(by omega)) = true := by
        rw [hSegR]; simp [BitVec.ule]; omega
      have hUltF : (seg[L.length + j]'(by omega)).ult (L[i]'hi) = false := by
        rw [hSegR]; simp [BitVec.ult]; omega
      rw [hUleT, hUltF]
      buf_pure 7
      rw [hUltF]
      buf_pure 11
      buf_store 0
      · exact bufCell_write_u64List_addr leftPtr _ seg (L[i]'hi) rfl (by omega) (by omega)
      buf_pure 4
      let seg' := seg.set (i + j) (L[i]'hi)
      have hTake' : seg'.take (i + 1 + j) = seg.take (i + j) ++ [L[i]'hi] := by
        dsimp only [seg']
        have hidx : i + 1 + j = (i + j) + 1 := by omega
        rw [hidx, drift_list_take_set_eq_append seg (i + j) _ (by omega)]
      have hDrop' : seg'.drop (L.length + j) = R.drop j := by
        dsimp only [seg']
        rw [drift_list_drop_set_lt seg (i + j) (L.length + j) _ (by omega)]
        exact hDrop
      have hMerge' : seg'.take (i + 1 + j) ++ stableMerge BitVec.toNat (L.drop (i + 1)) (R.drop j) =
          stableMerge BitVec.toNat L R := by
        rw [hTake', List.append_assoc, List.singleton_append]
        rw [ite_eq_right_iff.mpr (fun h => (hRLt h).elim)] at hStep
        rw [← hStep]; exact hMergeEq
      have hCurL : scratchPtr + BitVec.ofNat 64 (8 * i) + (1#64 <<< 3) =
          scratchPtr + BitVec.ofNat 64 (8 * (i + 1)) := bv64_add_shl1_of_mul8 scratchPtr i
      have hCurR : leftPtr + BitVec.ofNat 64 (8 * (L.length + j)) + (0#64 <<< 3) =
          leftPtr + BitVec.ofNat 64 (8 * (L.length + j)) := bv64_add_shl0 _
      have hDest' : leftPtr + BitVec.ofNat 64 (8 * (i + j)) + 8#64 =
          leftPtr + BitVec.ofNat 64 (8 * (i + 1 + j)) := by
        rw [bv64_add_p8_of_mul8]; congr 2; omega
      rw [hCurL, hCurR, hDest']
      by_cases hIEnd : i + 1 = L.length
      · have hEqL : (scratchPtr + BitVec.ofNat 64 (8 * (i + 1)) !=
            scratchPtr + BitVec.ofNat 64 (8 * L.length)) = false := by
          rw [hIEnd]; exact bne_self_eq_false _
        rw [hEqL]
        simp only [Bool.false_eq_true, ↓reduceIte]
        buf_branch
        · buf_enter; buf_br
          refine BufReaches.done _ _ _ _ ⟨L.length, L.length + j, 0, seg',
            by simp [seg', hSegLen], by simp [seg', hSegLen]; omega, by omega, ?_, by
              simp [hIEnd], rfl⟩
          have hLNil : L.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
          simp only [List.take_zero, List.append_nil, Nat.add_zero]
          rw [hDrop']
          simpa [hIEnd, hLNil, stableMerge_nil_left] using hMerge'
        · rename_i hCond; exact absurd rfl hCond
      · have hNeL : (scratchPtr + BitVec.ofNat 64 (8 * (i + 1)) !=
            scratchPtr + BitVec.ofNat 64 (8 * L.length)) = true :=
          bne_iff_ne.mpr (bv64_add_mul8_ne_of_lt scratchPtr (by omega) (by omega))
        have hNeR : (leftPtr + BitVec.ofNat 64 (8 * (L.length + j)) ==
            leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))) = false :=
          beq_eq_false_iff_ne.mpr (bv64_add_mul8_ne_of_lt leftPtr (by omega) (by omega))
        rw [hNeL, hNeR]
        simp only [↓reduceIte]
        buf_branch
        · rename_i hCond; exact Bool.noConfusion hCond
        · exact ih ((L.length - (i + 1)) + (R.length - j)) (by omega) _ _ _
            ⟨i + 1, j, seg', rfl, by omega, hj, by simp [seg', hSegLen], hDrop', hMerge', rfl, rfl, rfl⟩)
  intro i j seg h1 h2 h3 h4 h5
  exact hLoop ((L.length - i) + (R.length - j)) _ _ _
    ⟨i, j, seg, rfl, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩

/-- Complete inlined `merge::merge` proof (`B30 → B31/B34 → B32/B35 → B33/B36 → B16 → B17`). -/
theorem driftSortU64_merge_blk30_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortMergeExtHyps P ext eager len0 mcs qsortStack)
    {leftPtr scratchPtr cmpPtr : BitVec 64}
    {L R : List (BitVec 64)}
    {top' scLen power : Nat}
    {F : SepProp}
    (hLPos : 0 < L.length) (hRPos : 0 < R.length)
    (hLSorted : SortedByKey BitVec.toNat L) (hRSorted : SortedByKey BitVec.toNat R)
    (hTotBound : 8 * (L.length + R.length) ≤ 2 ^ 48)
    (hMinSc : min L.length R.length ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 64)
    (hCont17 :
      (ptsTo leftPtr .full (u64ListBytes (stableMerge BitVec.toNat L R)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
       ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
       ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
       ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (BitVec.ofNat 64 power),
         .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
         .int .w64 (BitVec.ofNat 64 top')]) :
    (ptsTo leftPtr .full (u64ListBytes (L ++ R)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
     ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
     ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
     ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 30
      [.int .w64 (ab 0 + 720#64),
       .int .w64 leftPtr,
       .int .w64 (BitVec.ofNat 64 (L.length + R.length)),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length))),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (BitVec.ofNat 64 (if R.length < L.length then R.length else L.length)),
       .int .w64 (BitVec.ofNat 64 L.length),
       .int .w64 (BitVec.ofNat 64 R.length)] := by
  have hLeftVa : ptsTo leftPtr .full (u64ListBytes (L ++ R)) ⊢
      ⌜leftPtr.toNat + 8 * (L.length + R.length) ≤ USER_VA_LIMIT⌝ ∗
      ptsTo leftPtr .full (u64ListBytes (L ++ R)) := by
    have hNe : u64ListBytes (L ++ R) ≠ [] := by
      intro h; have hL := congrArg List.length h; simp [u64ListBytes_length] at hL; omega
    have h := AtomSep.ptsTo_va_bound (addr := leftPtr) (dq := .full) hNe
    have hLen : (u64ListBytes (L ++ R)).length = 8 * (L.length + R.length) := by
      rw [u64ListBytes_length, List.length_append]
    rw [hLen] at h
    exact assert_pure_left h
  refine Entails.trans (sepConj_mono hLeftVa (Entails.refl _)) ?_
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
  refine pure_sepConj_elim_left fun hLVa => ?_
  prog_enter
  prog_pure_n 6
  let mLen : Nat := if R.length < L.length then R.length else L.length
  have hmLe : mLen ≤ scLen := by dsimp only [mLen]; split <;> omega
  have hScSplit : ptsToUninit scratchPtr (8 * scLen) ⊢
      ptsToUninit scratchPtr (8 * mLen) ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * mLen)) (8 * (scLen - mLen)) := by
    have hSub : 8 * scLen - 8 * mLen = 8 * (scLen - mLen) := by omega
    rw [← hSub]
    exact ptsToUninit_split_ent scratchPtr (8 * mLen) (8 * scLen) (by omega) hScBound
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hScSplit (Entails.refl _))) ?_
  refine Entails.trans ?_ (wpOps_load_elim_uninit (addr := scratchPtr) (len := 8 * mLen)
    (R := ptsTo leftPtr .full (u64ListBytes (L ++ R)) ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * mLen)) (8 * (scLen - mLen)) ∗
      ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
      ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
      ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
      ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
      ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) fun oldBs hOldLen => ?_)
  · sep_perm
  have hScVaH : ptsTo scratchPtr .full oldBs ⊢
      ⌜scratchPtr.toNat + 8 * mLen ≤ USER_VA_LIMIT⌝ ∗ ptsTo scratchPtr .full oldBs := by
    have hNe : oldBs ≠ [] := by
      intro h; subst h; simp only [List.length_nil] at hOldLen
      dsimp only [mLen] at hOldLen; split at hOldLen <;> omega
    have h := AtomSep.ptsTo_va_bound (addr := scratchPtr) (dq := .full) hNe
    rw [hOldLen] at h
    exact assert_pure_left h
  refine Entails.trans (sepConj_mono hScVaH (Entails.refl _)) ?_
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
  refine pure_sepConj_elim_left fun hScVa => ?_
  have hUva : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
  prog_load
  prog_pure_n 13
  by_cases hRLtL : R.length < L.length
  · have hmEq : mLen = R.length := by dsimp only [mLen]; simp [hRLtL]
    have hGtT : (BitVec.ofNat 64 R.length).ult (BitVec.ofNat 64 L.length) = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64), hRLtL]
    have hUleF : (BitVec.ofNat 64 L.length).ule (BitVec.ofNat 64 R.length) = false := by
      simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]; omega
    have hShlL : BitVec.ofNat 64 L.length <<< 3 = BitVec.ofNat 64 (8 * L.length) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hShlR : BitVec.ofNat 64 R.length <<< 3 = BitVec.ofNat 64 (8 * R.length) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hSplitLR : ptsTo leftPtr .full (u64ListBytes (L ++ R)) =
        (ptsTo leftPtr .full (u64ListBytes L) ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (8 * L.length)) .full (u64ListBytes R)) := by
      have h := u64Array_split_at leftPtr .full (L ++ R) L.length (by simp) (by simp; omega)
      simpa using h
    refine Entails.trans (by rw [hSplitLR]; exact Entails.refl _) ?_
    have hMc := hExt.hMemcpy .full oldBs (u64ListBytes R)
    simp only [hRLtL, hGtT, ↓reduceIte, hShlL, hShlR]
    prog_ext_call! hMc => _
    · exact hExt.hP2
    · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
      rw [u64ListBytes_length, hOldLen, hmEq]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * R.length < 2 ^ 64)]
      refine ⟨trivial, trivial, by omega, ?_⟩
      have hLRva : (leftPtr + BitVec.ofNat 64 (8 * L.length)).toNat = leftPtr.toNat + 8 * L.length := by
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * L.length < 2 ^ 64)]
        omega
      omega
    · prog_pure_n 2
      rw [hUleF]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      prog_enter
      prog_steps_block
      have hBuf := driftSortU64_bwd_merge_buf ext.symAddr ab cfg.tlsBase leftPtr scratchPtr L R top'
        hLSorted hRSorted hTotBound L.length R.length (L ++ R) hLPos (Nat.le_refl _) hRPos (Nat.le_refl _)
        (by simp) (by simp) (by simp)
      refine Entails.trans ?_ (ds64_wpBlockTerm_of_bufReaches_empty
        (F := ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * R.length)) (8 * (scLen - R.length)) ∗
          ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
          ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
          ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
          ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F)
        hBuf ?_ (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, hOut, _⟩; cases hOut))
      · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
        simp only [interpBufMem, interpBufCell, hmEq]
        change _ ⊢ ((ptsTo leftPtr .full (u64ListBytes (L ++ R)) ∗ (ptsTo scratchPtr .full (u64ListBytes R) ∗ emp)) ∗ _)
        rw [hSplitLR]
        sep_perm
      · rintro _ _ _ _ ⟨dstOff, remCount, seg', hSegLen, hDstOff, hRemLe, hMergeEq, hOut, hM'⟩
        injection hOut with hNb hNvs hNrs
        subst hNb hNvs hNrs hM'
        simp only [interpBufMem, interpBufCell]
        change ((ptsTo leftPtr .full (u64ListBytes seg') ∗ (ptsTo scratchPtr .full (u64ListBytes R) ∗ emp)) ∗ _) ⊢ _
        refine Entails.trans ?_ (driftSortU64_blk16_wp hExt
          (dstBase := leftPtr) (srcBase := scratchPtr) (cmpPtr := cmpPtr)
          (seg := seg') (srcArr := R) (dstOff := dstOff) (srcOff := 0) (remCount := remCount)
          (totalLen := L.length + R.length) (top' := top') (scLen := scLen) (power := power)
          (F := ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗ F)
          (by omega) (by omega) hDstOff (by omega) ?_ ?_ (by omega) hScBound ?_)
        · sep_perm
        · have hDva : (leftPtr + BitVec.ofNat 64 (8 * dstOff)).toNat = leftPtr.toNat + 8 * dstOff := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 8 * dstOff < 2 ^ 64)]
            omega
          omega
        · simp only [Nat.mul_zero, BitVec.add_zero]
          omega
        · simp only [List.drop_zero, hMergeEq]
          refine Entails.trans ?_ hCont17
          sep_perm
  · have hmEq : mLen = L.length := by dsimp only [mLen]; simp [hRLtL]
    have hGtF : (BitVec.ofNat 64 R.length).ult (BitVec.ofNat 64 L.length) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]; omega
    have hUleT : (BitVec.ofNat 64 L.length).ule (BitVec.ofNat 64 R.length) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64)]; omega
    have hShlL : BitVec.ofNat 64 L.length <<< 3 = BitVec.ofNat 64 (8 * L.length) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : L.length < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hSplitLR : ptsTo leftPtr .full (u64ListBytes (L ++ R)) =
        (ptsTo leftPtr .full (u64ListBytes L) ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (8 * L.length)) .full (u64ListBytes R)) := by
      have h := u64Array_split_at leftPtr .full (L ++ R) L.length (by simp) (by simp; omega)
      simpa using h
    refine Entails.trans (by rw [hSplitLR]; exact Entails.refl _) ?_
    have hMc := hExt.hMemcpy .full oldBs (u64ListBytes L)
    simp only [hRLtL, hGtF, Bool.false_eq_true, ↓reduceIte, hShlL]
    prog_ext_call! hMc => _
    · exact hExt.hP2
    · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
      rw [u64ListBytes_length, hOldLen, hmEq]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * L.length < 2 ^ 64)]
      exact ⟨trivial, trivial, by omega, by omega⟩
    · prog_pure_n 2
      rw [hUleT]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [↓reduceIte]
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      prog_enter
      prog_steps_block
      have hBuf := driftSortU64_fwd_merge_buf ext.symAddr ab cfg.tlsBase leftPtr scratchPtr L R top'
        hTotBound 0 0 (L ++ R) hLPos hRPos (by simp) (by simp) (by simp)
      simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at hBuf
      refine Entails.trans ?_ (ds64_wpBlockTerm_of_bufReaches_empty
        (F := ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * L.length)) (8 * (scLen - L.length)) ∗
          ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
          ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
          ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
          ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F)
        hBuf ?_ (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, hOut, _⟩; cases hOut))
      · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
        simp only [interpBufMem, interpBufCell, hmEq]
        change _ ⊢ ((ptsTo leftPtr .full (u64ListBytes (L ++ R)) ∗ (ptsTo scratchPtr .full (u64ListBytes L) ∗ emp)) ∗ _)
        rw [hSplitLR]
        sep_perm
      · rintro _ _ _ _ ⟨srcOff, dstOff, remCount, seg', hSegLen, hDstOff, hSrcEq, hMergeEq, hOut, hM'⟩
        injection hOut with hNb hNvs hNrs
        subst hNb hNvs hNrs hM'
        simp only [interpBufMem, interpBufCell]
        change ((ptsTo leftPtr .full (u64ListBytes seg') ∗ (ptsTo scratchPtr .full (u64ListBytes L) ∗ emp)) ∗ _) ⊢ _
        refine Entails.trans ?_ (driftSortU64_blk16_wp hExt
          (dstBase := leftPtr) (srcBase := scratchPtr) (cmpPtr := cmpPtr)
          (seg := seg') (srcArr := L) (dstOff := dstOff) (srcOff := srcOff) (remCount := remCount)
          (totalLen := L.length + R.length) (top' := top') (scLen := scLen) (power := power)
          (F := ptsToU64 (ab 0 + 48#64) .full (leftPtr + BitVec.ofNat 64 (8 * (L.length + R.length - 1))) ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗ F)
          (by omega) (by omega) hDstOff (by omega) ?_ ?_ (by omega) hScBound ?_)
        · sep_perm
        · have hDva : (leftPtr + BitVec.ofNat 64 (8 * dstOff)).toNat = leftPtr.toNat + 8 * dstOff := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 8 * dstOff < 2 ^ 64)]
            omega
          omega
        · have hSva : (scratchPtr + BitVec.ofNat 64 (8 * srcOff)).toNat = scratchPtr.toNat + 8 * srcOff := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 8 * srcOff < 2 ^ 64)]
            omega
          omega
        · rw [hMergeEq]
          refine Entails.trans ?_ hCont17
          sep_perm

end

end VerifiedLibraries.RustStd.Sort
