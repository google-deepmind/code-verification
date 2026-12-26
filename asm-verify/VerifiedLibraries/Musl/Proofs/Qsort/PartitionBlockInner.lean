/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo
public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import ProofLib.Arm64.V5

/-!
# BlockQuicksort Partition Inner & Cleanup Loops (`VerifiedLibraries.Musl.Proofs.Qsort.PartitionBlockInner`)

ProofLib V5 Tier 0 (`QsortWpBlk`) proofs for the five inner/cleanup loops of Region 4
(BlockQuicksort partition) of `qsortBodyFn`:
1. `OffBufOwn`: 64-byte scratch offset-buffer ownership (`sp1 + 0x900`, `sp1 + 0x980`)
2. `qsort_scan_left_160_wp`: left block scan (`160..161` → `162`)
3. `qsort_scan_right_163_wp`: right block scan (`163..164` → `165`)
4. `qsort_pair_swap_167_wp`: pairwise element swap loop (`167..171` → `158`)
5. `qsort_clean_left_172_wp` & `qsort_clean_right_181_wp`: residual offset cleanup (`172..186` → `190`/`192`)
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.Musl

open AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Musl.Pure

/-! ## 1. 64-Byte Offset Buffer Ownership (`OffBufOwn`) -/

/-- Ownership of a 64-byte BlockQuicksort offset scratch buffer (`sp1 + 0x900` or `sp1 + 0x980`),
    splitting into an initialized prefix `vals` and trailing uninitialized bytes. -/
public def OffBufOwn (bufPtr : BitVec 64) (vals : List (BitVec 8)) : SepProp :=
  ptsTo bufPtr .full vals ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 vals.length) (64 - vals.length)

public theorem OffBufOwn_nonvacuous (bufPtr : BitVec 64) :
    ptsToUninit bufPtr 64 ⊢ OffBufOwn bufPtr [] := by
  unfold OffBufOwn
  simp [ptsTo_nil, emp_sepConj]
  exact Entails.refl _

public theorem offBufOwn_empty_eq (bufPtr : BitVec 64) :
    OffBufOwn bufPtr [] = ptsToUninit bufPtr 64 := by
  unfold OffBufOwn
  simp [ptsTo_nil, emp_sepConj]

public theorem offBufOwn_bupd_uninit (bufPtr : BitVec 64) (vals : List (BitVec 8))
    (hlen : vals.length ≤ 64) :
    OffBufOwn bufPtr vals ⊢ |==> ptsToUninit bufPtr 64 := by
  unfold OffBufOwn
  refine Entails.trans
    (sepConj_mono (AtomSep.IPM.ptsTo_to_uninit (Prop_ := SepProp) bufPtr vals) (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  have heq := (ptsToUninit_split bufPtr vals.length (64 - vals.length) (by omega)).symm
  rw [show vals.length + (64 - vals.length) = 64 by omega] at heq
  change (ptsToUninit bufPtr vals.length ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 vals.length) (64 - vals.length)) ⊢ _
  rw [heq]; exact Entails.refl _

public theorem offBufOwn_bupd_reset (bufPtr : BitVec 64) (vals : List (BitVec 8))
    (hlen : vals.length ≤ 64) :
    OffBufOwn bufPtr vals ⊢ |==> OffBufOwn bufPtr [] := by
  rw [offBufOwn_empty_eq]
  exact offBufOwn_bupd_uninit bufPtr vals hlen

/-- Load one offset byte from `OffBufOwn bufPtr vals` at offset `idx < vals.length`. -/
public theorem wpOps_load_offBuf
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {bufPtr : BitVec 64} {vals : List (BitVec 8)} {idx : Nat} {Pre F : SepProp}
    (hAddr : (envGet env addrVar).as64 = bufPtr + BitVec.ofNat 64 idx)
    (hLt : idx < vals.length)
    (hPre : Pre ⊢ OffBufOwn bufPtr vals ∗ F)
    (hCont : (OffBufOwn bufPtr vals ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 (vals[idx]'hLt) :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_rows_u8 hAddr hLt
    (F := ptsToUninit (bufPtr + BitVec.ofNat 64 vals.length) (64 - vals.length) ∗ F)
    (by
      refine Entails.trans hPre ?_
      unfold OffBufOwn; sep_perm)
    (by
      refine Entails.trans ?_ hCont
      unfold OffBufOwn; sep_perm)

/-- Store one offset byte into `OffBufOwn bufPtr vals` at `idx` (`idx ≤ vals.length ≤ idx + 1`,
    `idx < 64`), updating the buffer to `OffBufOwn bufPtr (offBufPut vals idx b)`. -/
public theorem wpOps_store_offBuf
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {bufPtr : BitVec 64} {vals : List (BitVec 8)} {idx : Nat} {b : BitVec 8}
    {Pre F : SepProp}
    (hAddr : (envGet env addrVar).as64 = bufPtr + BitVec.ofNat 64 idx)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hLo : idx ≤ vals.length) (hHi : vals.length ≤ idx + 1) (h64 : idx < 64)
    (hPre : Pre ⊢ OffBufOwn bufPtr vals ∗ F)
    (hCont : (OffBufOwn bufPtr (offBufPut vals idx b) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store .w8 addrVar valVar :: rest) env k := by
  by_cases hlt : idx < vals.length
  · refine wpOps_store_rows_u8 hAddr hVal hlt
      (F := ptsToUninit (bufPtr + BitVec.ofNat 64 vals.length) (64 - vals.length) ∗ F)
      (by
        refine Entails.trans hPre ?_
        unfold OffBufOwn; sep_perm)
      (by
        refine Entails.trans ?_ hCont
        unfold OffBufOwn offBufPut
        simp only [hlt, ↓reduceIte, List.length_set]
        sep_perm)
  · have hlen : vals.length = idx := by omega
    refine Entails.trans hPre ?_
    refine Entails.trans (show OffBufOwn bufPtr vals ∗ F ⊢
        ptsToUninit (bufPtr + BitVec.ofNat 64 idx) (64 - idx) ∗
          (ptsTo bufPtr .full vals ∗ F) by
      unfold OffBufOwn; rw [hlen]; sep_perm) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_prefix_pulled_erased
      (A := progArch arm64V4Arch .erased P ext cfg onExit)
      rfl hAddr (by show 1 ≤ 64 - idx; omega) ?_
    refine Entails.trans ?_ hCont
    rw [hVal]
    have hApp : ptsTo bufPtr .full (vals ++ [b]) =
        ptsTo bufPtr .full vals ∗ ptsTo (bufPtr + BitVec.ofNat 64 idx) .full [b] := by
      have h := AtomSep.ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := vals) (bs2 := [b])
        (by simp [hlen]; omega)
      simpa [hlen] using h
    have hAddr1 : bufPtr + BitVec.ofNat 64 idx + BitVec.ofNat 64 MemW.w8.bytes =
        bufPtr + BitVec.ofNat 64 (idx + 1) := by
      show bufPtr + BitVec.ofNat 64 idx + BitVec.ofNat 64 1 = bufPtr + BitVec.ofNat 64 (idx + 1)
      bv_omega
    have hSub : 64 - idx - MemW.w8.bytes = 64 - (idx + 1) := by
      show 64 - idx - 1 = 64 - (idx + 1); omega
    have hPut : offBufPut vals idx b = vals ++ [b] := by
      simp [offBufPut, hlt]
    have hPutLen : (offBufPut vals idx b).length = idx + 1 := by
      rw [hPut]; simp [hlen]
    rw [show OffBufOwn bufPtr (offBufPut vals idx b) =
        ptsTo bufPtr .full (vals ++ [b]) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (idx + 1)) (64 - (idx + 1)) by
      unfold OffBufOwn; rw [hPutLen, hPut]]
    rw [hApp, hAddr1, hSub]
    change (ptsTo (bufPtr + BitVec.ofNat 64 idx) .full [b] ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (idx + 1)) (64 - (idx + 1)) ∗
        (ptsTo bufPtr .full vals ∗ F))) ⊢ _
    sep_perm

/-! ## 2. Arithmetic, Bitvector, & Fast Block-Entry Helpers -/

public theorem qsort_bv64_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (BitVec.ofNat_add n 1).symm

public theorem qsort_bv64_sub_one {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  rw [show BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + 1#64 by
    rw [qsort_bv64_add_one, Nat.sub_add_cancel hn]]
  bv_omega

public theorem qsort_bv64_add_sub_cancel (a b : BitVec 64) :
    a + (0#64 - b) = a - b := by bv_omega

public theorem qsort_bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have h0 := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
  omega

public theorem qsort_bv64_ofNat_ne_one {n : Nat} (hne : n ≠ 1) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have h0 := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
  omega

public theorem qsort_bv64_add_elem_byte (esPtr : BitVec 64) (s i k : Nat) :
    esPtr + BitVec.ofNat 64 (s * i + k) + 1#64 = esPtr + BitVec.ofNat 64 (s * i + (k + 1)) := by
  rw [show s * i + (k + 1) = (s * i + k) + 1 by omega, ← qsort_bv64_add_one]
  bv_omega

private theorem bv64_add_nat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_zext8_eq_ofNat (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]

private theorem bv64_sub_ofNat {x y : Nat} (hle : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  rw [show BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]]
  bv_omega

/-- Fast block entry using `qsortBodyFn_block_lt`, avoiding `Array.mapIdx` reduction depth
    on high block IDs (such as `195`). -/
public theorem qsort_enter_blk {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {k : BlockId} {args : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : qsortBodyFn.blocks[k]? = some blk)
    (hBody : P ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o)) .erased
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) blk.ops args.reverse
      (fun env' => wpTerm (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o)) .erased
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) k
        (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
        post post blk.term env')) :
    P ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post k args := by
  refine Entails.trans ?_
    (wpBlockTerm_unfold (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o)) .erased
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg qsortBodyFn (fun _ => sp1) post post (fun o _ => onExit o) k args)
  dsimp only [wpBlockStep]
  rw [hBlk]
  rw [V4Arch.emitLeak_erased]
  change P ⊢ emp ∗ _
  rw [emp_sepConj]
  exact hBody

/-! ## 3. Left & Right Block Scan Loops (`160..161` → `162`, `163..164` → `165`) -/

/-- Blocks `160..161`: left block scan of `lSize` elements (`1 ≤ lSize ≤ 64`) starting at
    `origFirst`, populating `offsets_l` (`sp1 + 0x900`) and exiting to block `162`. -/
public theorem qsort_scan_left_160_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b origFirst last baseR sR cntR lSize rSize : Nat}
    {valsR : List (BitVec 8)}
    (hPerm : cur.Perm rows)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hlPos : 1 ≤ lSize) (hl64 : lSize ≤ 64)
    (hRange : origFirst + lSize ≤ last + 1)
    (hInv0 : BlockPartInv E piv a b cur origFirst origFirst last baseR 0 0 sR cntR [] valsR)
    (hCont : ∀ cntL' valsL',
      cntL' ≤ lSize → cntL' ≤ valsL'.length → valsL'.length ≤ 64 →
      BlockPartInv E piv a b cur origFirst (origFirst + lSize) last baseR
        0 cntL' sR cntR valsL' valsR →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x900#64) valsL' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 162
          [.int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (BitVec.ofNat 64 cntL'),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (BitVec.ofNat 64 cntR)]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        OffBufOwn (sp1 + 0x900#64) [] ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 160
        [.int .w64 (BitVec.ofNat 64 origFirst),
         .int .w64 (BitVec.ofNat 64 rSize),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 lSize),
         .int .w64 (sp1 + 0x900#64),
         .int .w64 0#64,
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 cntR)] := by
  prog_enter
  prog_pure_n 3; prog_load; prog_pure_n 1
  dsimp only [wpOps, wpTerm, envGetList, envGet]
  rw [bv64_mul_ofNat]
  have hLoop : ∀ rem t cntL (valsL : List (BitVec 8)),
      rem = lSize - t → t < lSize → cntL ≤ t →
      cntL ≤ valsL.length → valsL.length ≤ cntL + 1 →
      BlockPartInv E piv a b cur origFirst (origFirst + t) last baseR
        0 cntL sR cntR valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 161
          [.int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (sp1 + 0x900#64),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (origFirst + t))),
           .int .w64 (BitVec.ofNat 64 t),
           .int .w64 (BitVec.ofNat 64 cntR),
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero => intro t _ _ hrem ht; omega
    | succ r ih =>
      intro t cntL valsL hrem ht hcnt_le hv_lo hv_hi hInv
      have hb_len := hInv.len_b
      have hbnds := hInv.bounds
      have ha_lt : a < cur.length := by omega
      have hcur_lt : origFirst + t < cur.length := by omega
      prog_enter
      prog_pure_n 6
      have hValEnc : Val.encodeLE .w8 (.int .w8 ((BitVec.ofNat 64 t).truncate 8)) =
          [BitVec.ofNat 8 t] := by
        simp only [Val.encodeLE, Val.asInt, List.cons.injEq, and_true]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat]
      refine wpOps_store_offBuf (bufPtr := sp1 + 0x900#64) (vals := valsL)
        (idx := cntL) (b := BitVec.ofNat 8 t) rfl hValEnc hv_lo hv_hi (by omega)
        (F := ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗ F)
        (by sep_perm) ?_
      refine wpOps_qsortCmp E (i := origFirst + t) (j := a) rfl rfl
        hPerm hcur_lt ha_lt hbnd
        (F := ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x900#64) (offBufPut valsL cntL (BitVec.ofNat 8 t)) ∗ F)
        (by sep_perm) ?_
      intro ret hRet
      prog_steps_block
      have hPivEq : cur[a]'ha_lt = piv := hInv.piv_eq ha_lt
      rw [hPivEq] at hRet
      have hIncEq : (((~~~(ret.truncate 32)) >>> (31 : Nat)).zeroExtend 64) =
          if !E.lt (cur[origFirst + t]'hcur_lt) piv then 1#64 else 0#64 := by
        have h1 := mvn32_lsr31_zext64 (ret.truncate 32)
        have h2 := bit31_eq_slt_zero (ret.truncate 32)
        rw [h2, hRet] at h1
        cases hlt : E.lt (cur[origFirst + t]'hcur_lt) piv <;> simpa [hlt] using h1
      have hCmp : if (!E.lt (cur[origFirst + t]'hcur_lt) piv) then
            E.le piv (cur[origFirst + t]'hcur_lt)
          else
            E.le (cur[origFirst + t]'hcur_lt) piv := by
        cases hlt : E.lt (cur[origFirst + t]'hcur_lt) piv
        · simpa using E.lt_false_imp_ge hlt
        · simpa using E.lt_imp_le hlt
      have hInv' := hInv.step_scan_left (by omega) hcnt_le (by omega) hv_lo hv_hi hCmp
      have hv'_len : (offBufPut valsL cntL (BitVec.ofNat 8 t)).length = cntL + 1 :=
        offBufPut_length _ hv_lo hv_hi
      have hCntAdd : BitVec.ofNat 64 cntL + (((~~~(ret.truncate 32)) >>> (31 : Nat)).zeroExtend 64) =
          BitVec.ofNat 64 (cntL + if !E.lt (cur[origFirst + t]'hcur_lt) piv then 1 else 0) := by
        rw [hIncEq]
        cases E.lt (cur[origFirst + t]'hcur_lt) piv
        · simp [qsort_bv64_add_one]
        · simp
      cases r with
      | zero =>
        have ht1 : t + 1 = lSize := by omega
        have heq : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 lSize := by
          rw [qsort_bv64_add_one, ht1]
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hCntAdd]
        rw [ht1] at hInv'
        refine Entails.trans (by sep_perm)
          (hCont _ _ (by cases E.lt (cur[origFirst + t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origFirst + t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; omega) hInv')
      | succ r' =>
        have hne : BitVec.ofNat 64 lSize ≠ BitVec.ofNat 64 t + 1#64 := by
          rw [qsort_bv64_add_one]
          intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lSize < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show t + 1 < 2 ^ 64 by omega)] at this
          omega
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        rw [hCntAdd, qsort_bv64_add_one, bv64_elem_ptr_add_step]
        refine Entails.trans (by sep_perm)
          (ih (t + 1) (cntL + if !E.lt (cur[origFirst + t]'hcur_lt) piv then 1 else 0)
            (offBufPut valsL cntL (BitVec.ofNat 8 t)) (by omega) (by omega)
            (by cases E.lt (cur[origFirst + t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origFirst + t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origFirst + t]'hcur_lt) piv <;> simp <;> omega)
            hInv')
  have h0 := hLoop lSize 0 0 [] (by omega) (by omega) (Nat.le_refl 0)
    (Nat.le_refl 0) (by decide) (by simpa using hInv0)
  simpa using h0

/-- Blocks `163..164`: right block scan of `rSize` elements (`1 ≤ rSize ≤ 64`) starting at
    `origLast` downward, populating `offsets_r` (`sp1 + 0x980`) and exiting to block `165`. -/
public theorem qsort_scan_right_163_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b baseL first origLast sL cntL lSize rSize : Nat}
    {valsL : List (BitVec 8)}
    (hPerm : cur.Perm rows)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hrPos : 1 ≤ rSize) (hr64 : rSize ≤ 64)
    (hRange : first + rSize ≤ origLast + 1)
    (hInv0 : BlockPartInv E piv a b cur baseL first origLast origLast sL cntL 0 0 valsL [])
    (hCont : ∀ cntR' valsR',
      cntR' ≤ rSize → cntR' ≤ valsR'.length → valsR'.length ≤ 64 →
      BlockPartInv E piv a b cur baseL first (origLast - rSize) origLast
        sL cntL 0 cntR' valsL valsR' →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 origLast) ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x980#64) valsR' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 165
          [.int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (BitVec.ofNat 64 cntR')]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 origLast) ∗
        ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
        ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
        OffBufOwn (sp1 + 0x980#64) [] ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 163
        [.int .w64 (BitVec.ofNat 64 rSize),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 lSize),
         .int .w64 (BitVec.ofNat 64 cntL),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 0#64] := by
  prog_enter
  prog_pure_n 1; prog_load
  prog_pure_n 2; prog_load
  prog_pure_n 2; prog_load
  prog_pure_n 5
  dsimp only [wpOps, wpTerm, envGetList, envGet]
  rw [bv64_mul_ofNat]
  have hLoop : ∀ rem t cntR (valsR : List (BitVec 8)),
      rem = rSize - t → t < rSize → cntR ≤ t →
      cntR ≤ valsR.length → valsR.length ≤ cntR + 1 →
      BlockPartInv E piv a b cur baseL first (origLast - t) origLast
        sL cntL 0 cntR valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 origLast) ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 164
          [.int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (sp1 + 0x980#64),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (origLast - t))),
           .int .w64 (BitVec.ofNat 64 t),
           .int .w64 (BitVec.ofNat 64 cntR),
           .int .w64 cmpAddr] := by
    intro rem
    induction rem with
    | zero => intro t _ _ hrem ht; omega
    | succ r ih =>
      intro t cntR valsR hrem ht hcnt_le hv_lo hv_hi hInv
      have hb_len := hInv.len_b
      have hbnds := hInv.bounds
      have ha_lt : a < cur.length := by omega
      have hcur_lt : origLast - t < cur.length := by omega
      prog_enter
      prog_pure_n 6
      have hValEnc : Val.encodeLE .w8 (.int .w8 ((BitVec.ofNat 64 t).truncate 8)) =
          [BitVec.ofNat 8 t] := by
        simp only [Val.encodeLE, Val.asInt, List.cons.injEq, and_true]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat]
      refine wpOps_store_offBuf (bufPtr := sp1 + 0x980#64) (vals := valsR)
        (idx := cntR) (b := BitVec.ofNat 8 t) rfl hValEnc hv_lo hv_hi (by omega)
        (F := ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
          ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 origLast) ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗ F)
        (by sep_perm) ?_
      refine wpOps_qsortCmp E (i := origLast - t) (j := a) rfl rfl
        hPerm hcur_lt ha_lt hbnd
        (F := ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 origLast) ∗
          ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
          ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
          OffBufOwn (sp1 + 0x980#64) (offBufPut valsR cntR (BitVec.ofNat 8 t)) ∗ F)
        (by sep_perm) ?_
      intro ret hRet
      prog_steps_block
      have hPivEq : cur[a]'ha_lt = piv := hInv.piv_eq ha_lt
      rw [hPivEq] at hRet
      have hIncEq : (((ret.truncate 32) >>> (31 : Nat)).zeroExtend 64) =
          if E.lt (cur[origLast - t]'hcur_lt) piv then 1#64 else 0#64 := by
        have h1 := lsr32_31_zext64 (ret.truncate 32)
        have h2 := bit31_eq_slt_zero (ret.truncate 32)
        rw [h2, hRet] at h1
        simpa using h1
      have hCmp : if (E.lt (cur[origLast - t]'hcur_lt) piv) then
            E.le (cur[origLast - t]'hcur_lt) piv
          else
            E.le piv (cur[origLast - t]'hcur_lt) := by
        cases hlt : E.lt (cur[origLast - t]'hcur_lt) piv
        · simpa using E.lt_false_imp_ge hlt
        · simpa using E.lt_imp_le hlt
      have hInv' := hInv.step_scan_right (by omega) hcnt_le (by omega) hv_lo hv_hi hCmp
      have hv'_len : (offBufPut valsR cntR (BitVec.ofNat 8 t)).length = cntR + 1 :=
        offBufPut_length _ hv_lo hv_hi
      have hCntAdd : BitVec.ofNat 64 cntR + (((ret.truncate 32) >>> (31 : Nat)).zeroExtend 64) =
          BitVec.ofNat 64 (cntR + if E.lt (cur[origLast - t]'hcur_lt) piv then 1 else 0) := by
        rw [hIncEq]
        cases E.lt (cur[origLast - t]'hcur_lt) piv
        · simp
        · simp [qsort_bv64_add_one]
      cases r with
      | zero =>
        have ht1 : t + 1 = rSize := by omega
        have heq : BitVec.ofNat 64 t + 1#64 = BitVec.ofNat 64 rSize := by
          rw [qsort_bv64_add_one, ht1]
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hCntAdd]
        rw [ht1] at hInv'
        refine Entails.trans (by sep_perm)
          (hCont _ _ (by cases E.lt (cur[origLast - t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origLast - t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; omega) hInv')
      | succ r' =>
        have hne : BitVec.ofNat 64 rSize ≠ BitVec.ofNat 64 t + 1#64 := by
          rw [qsort_bv64_add_one]
          intro h
          have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rSize < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show t + 1 < 2 ^ 64 by omega)] at this
          omega
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hPtrStep : (esPtr + BitVec.ofNat 64 (E.elemSize * (origLast - t))) +
            (0#64 - BitVec.ofNat 64 E.elemSize) =
            esPtr + BitVec.ofNat 64 (E.elemSize * (origLast - (t + 1))) := by
          rw [qsort_bv64_add_sub_cancel, bv64_elem_ptr_sub_step esPtr E.elemSize (origLast - t) (by omega),
              show origLast - t - 1 = origLast - (t + 1) by omega]
        rw [hCntAdd, qsort_bv64_add_one, hPtrStep]
        refine Entails.trans (by sep_perm)
          (ih (t + 1) (cntR + if E.lt (cur[origLast - t]'hcur_lt) piv then 1 else 0)
            (offBufPut valsR cntR (BitVec.ofNat 8 t)) (by omega) (by omega)
            (by cases E.lt (cur[origLast - t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origLast - t]'hcur_lt) piv <;> simp <;> omega)
            (by rw [hv'_len]; cases E.lt (cur[origLast - t]'hcur_lt) piv <;> simp <;> omega)
            hInv')
  have h0 := hLoop rSize 0 0 [] (by omega) (by omega) (Nat.le_refl 0)
    (Nat.le_refl 0) (by decide) (by simpa using hInv0)
  simpa using h0

/-! ## 4. Pairwise Offset Swap Loop (`167..171` → `158`) -/

/-- Blocks `167..171`: swaps `num` pairs (`1 ≤ num`, `num ≤ cntL`, `num ≤ cntR`) indexed by
    `offsets_l[sL + i]` and `offsets_r[sR + i]`, exiting to block `158`. -/
public theorem qsort_pair_swap_167_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b baseL first last lastReg baseR sL cntL sR cntR num lSize rSize : Nat}
    {valsL valsR : List (BitVec 8)}
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hNumPos : 1 ≤ num) (hNumL : num ≤ cntL) (hNumR : num ≤ cntR)
    (hInv0 : BlockPartInv E piv a b cur baseL first last baseR sL cntL sR cntR valsL valsR)
    (hCont : ∀ cur',
      SlicePerm cur cur' a b →
      BlockPartInv E piv a b cur' baseL first last baseR
        (sL + num) (cntL - num) (sR + num) (cntR - num) valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 158
          [.int .w64 (BitVec.ofNat 64 lastReg),
           .int .w64 (BitVec.ofNat 64 baseR),
           .int .w64 (BitVec.ofNat 64 baseL),
           .int .w64 (BitVec.ofNat 64 num),
           .int .w64 (BitVec.ofNat 64 sL),
           .int .w64 (BitVec.ofNat 64 sR),
           .int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (sp1 + 0x900#64),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 cntR)]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
        OffBufOwn (sp1 + 0x900#64) valsL ∗
        OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 167
        [.int .w64 (BitVec.ofNat 64 lastReg),
         .int .w64 (BitVec.ofNat 64 baseR),
         .int .w64 (BitVec.ofNat 64 baseL),
         .int .w64 (BitVec.ofNat 64 num),
         .int .w64 (sp1 + 0x980#64),
         .int .w64 (BitVec.ofNat 64 sL),
         .int .w64 (BitVec.ofNat 64 sR),
         .int .w64 (BitVec.ofNat 64 rSize),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 lSize),
         .int .w64 (sp1 + 0x900#64),
         .int .w64 (BitVec.ofNat 64 cntL),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 cntR)] := by
  have hs_pos := E.elemSize_pos
  prog_enter
  prog_pure_n 3
  dsimp only [wpOps, wpTerm, envGetList, envGet]
  have hOuter : ∀ rem i cur_i,
      rem = num - i → i < num →
      SlicePerm cur cur_i a b →
      BlockPartInv E piv a b cur_i baseL first last baseR
        (sL + i) (cntL - i) (sR + i) (cntR - i) valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur_i) ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 168
          [.int .w64 (BitVec.ofNat 64 lastReg),
           .int .w64 (BitVec.ofNat 64 baseR),
           .int .w64 (BitVec.ofNat 64 baseL),
           .int .w64 (BitVec.ofNat 64 num),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (sp1 + 0x900#64 + BitVec.ofNat 64 sL),
           .int .w64 (sp1 + 0x980#64 + BitVec.ofNat 64 sR),
           .int .w64 (BitVec.ofNat 64 sL),
           .int .w64 (BitVec.ofNat 64 sR),
           .int .w64 (BitVec.ofNat 64 rSize),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 lSize),
           .int .w64 (sp1 + 0x900#64),
           .int .w64 (BitVec.ofNat 64 cntL),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 cntR)] := by
    intro rem
    induction rem with
    | zero => intro i _ hrem hi; omega
    | succ r ih =>
      intro i cur_i hrem hi hSp hInv
      have hBufL := hInv.bufL_len
      have hBufR := hInv.bufR_len
      have hIdxL_lt : sL + i < valsL.length := by omega
      have hIdxR_lt : sR + i < valsR.length := by omega
      have hInvSucc : BlockPartInv E piv a b cur_i baseL first last baseR
          (sL + i) ((cntL - i - 1) + 1) (sR + i) ((cntR - i - 1) + 1) valsL valsR := by
        simpa [show (cntL - i - 1) + 1 = cntL - i by omega,
               show (cntR - i - 1) + 1 = cntR - i by omega] using hInv
      have hBndL := hInv.bndL 0 (by simpa using hIdxL_lt) (by omega)
      have hBndR := hInv.bndR 0 (by simpa using hIdxR_lt) (by omega)
      simp only [Nat.zero_add] at hBndL hBndR
      have hBaseL := hInv.baseL_le
      have hBnds := hInv.bounds
      have hLenB := hInv.len_b
      let offL := valsL[sL + i]'hIdxL_lt
      let offR := valsR[sR + i]'hIdxR_lt
      let idxL := baseL + offL.toNat
      let idxR := baseR - offR.toNat
      have hL_lt : idxL < cur_i.length := by dsimp only [idxL, offL]; omega
      have hR_lt : idxR < cur_i.length := by dsimp only [idxR, offR]; omega
      prog_enter
      prog_pure_n 1
      refine wpOps_load_offBuf (bufPtr := sp1 + 0x900#64) (vals := valsL) (idx := sL + i)
        (by exact bv64_add_nat_add (sp1 + 0x900#64) sL i) hIdxL_lt
        (F := ptsTo esPtr .full (E.rowsBytes cur_i) ∗ OffBufOwn (sp1 + 0x980#64) valsR ∗ F)
        (by sep_perm) ?_
      prog_pure_n 2
      refine wpOps_load_offBuf (bufPtr := sp1 + 0x980#64) (vals := valsR) (idx := sR + i)
        (by exact bv64_add_nat_add (sp1 + 0x980#64) sR i) hIdxR_lt
        (F := ptsTo esPtr .full (E.rowsBytes cur_i) ∗ OffBufOwn (sp1 + 0x900#64) valsL ∗ F)
        (by sep_perm) ?_
      prog_pure_n 9
      dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hAddrL : esPtr + (BitVec.ofNat 64 baseL + offL.zeroExtend 64) * BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * idxL) := by
        rw [bv64_zext8_eq_ofNat, ← BitVec.ofNat_add, bv64_mul_ofNat_comm]
      have hAddrR : esPtr + (BitVec.ofNat 64 baseR - offR.zeroExtend 64) * BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * idxR) := by
        rw [bv64_zext8_eq_ofNat, bv64_sub_ofNat hBndR.2, bv64_mul_ofNat_comm]
      rw [hAddrL, hAddrR]
      -- Inner byte-swap loop at block 169
      have hInner : ∀ remB k, remB = E.elemSize - k → k < E.elemSize →
          (ptsTo esPtr .full (rowsBytesSwapPrefix E cur_i idxR idxL k) ∗
              OffBufOwn (sp1 + 0x900#64) valsL ∗
              OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
            QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 169
              [.int .w64 (BitVec.ofNat 64 lastReg),
               .int .w64 (BitVec.ofNat 64 baseR),
               .int .w64 (BitVec.ofNat 64 baseL),
               .int .w64 (BitVec.ofNat 64 num),
               .int .w64 (BitVec.ofNat 64 i),
               .int .w64 (sp1 + 0x900#64 + BitVec.ofNat 64 sL),
               .int .w64 (sp1 + 0x980#64 + BitVec.ofNat 64 sR),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idxL + k)),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idxR + k)),
               .int .w64 (BitVec.ofNat 64 (E.elemSize - k)),
               .int .w64 (BitVec.ofNat 64 sL),
               .int .w64 (BitVec.ofNat 64 sR),
               .int .w64 (BitVec.ofNat 64 rSize),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 lSize),
               .int .w64 (sp1 + 0x900#64),
               .int .w64 (BitVec.ofNat 64 cntL),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 cntR)] := by
        intro remB
        induction remB with
        | zero => intro k hremB hk; omega
        | succ rb ihB =>
          intro k hremB hk
          prog_enter
          have hOffR : E.elemSize * idxR + k < (rowsBytesSwapPrefix E cur_i idxR idxL k).length := by
            rw [rowsBytesSwapPrefix_length]
            calc E.elemSize * idxR + k < E.elemSize * idxR + E.elemSize := by omega
              _ = E.elemSize * (idxR + 1) := (Nat.mul_succ _ _).symm
              _ ≤ E.elemSize * cur_i.length := Nat.mul_le_mul_left _ (by omega)
          have hOffL : E.elemSize * idxL + k < (rowsBytesSwapPrefix E cur_i idxR idxL k).length := by
            rw [rowsBytesSwapPrefix_length]
            calc E.elemSize * idxL + k < E.elemSize * idxL + E.elemSize := by omega
              _ = E.elemSize * (idxL + 1) := (Nat.mul_succ _ _).symm
              _ ≤ E.elemSize * cur_i.length := Nat.mul_le_mul_left _ (by omega)
          refine wpOps_load_rows_u8 (off := E.elemSize * idxR + k) rfl hOffR (Entails.refl _) ?_
          refine wpOps_load_rows_u8 (off := E.elemSize * idxL + k) rfl hOffL (Entails.refl _) ?_
          prog_pure_n 4
          refine wpOps_store_rows_u8 (off := E.elemSize * idxL + k)
            (b := (rowsBytesSwapPrefix E cur_i idxR idxL k)[E.elemSize * idxR + k]'hOffR)
            rfl rfl hOffL (Entails.refl _) ?_
          prog_pure_n 2
          have hOffR' : E.elemSize * idxR + k <
              ((rowsBytesSwapPrefix E cur_i idxR idxL k).set (E.elemSize * idxL + k)
                ((rowsBytesSwapPrefix E cur_i idxR idxL k)[E.elemSize * idxR + k]'hOffR)).length := by
            simpa using hOffR
          refine wpOps_store_rows_u8 (off := E.elemSize * idxR + k)
            (b := (rowsBytesSwapPrefix E cur_i idxR idxL k)[E.elemSize * idxL + k]'hOffL)
            rfl rfl hOffR' (Entails.refl _) ?_
          refine Entails.trans (sepConj_mono
            (by rw [ptsTo_swap_byte_step_ji E esPtr cur_i hR_lt hL_lt hk]; exact Entails.refl _)
            (Entails.refl _)) ?_
          prog_steps_block
          cases rb with
          | zero =>
            have h1 : BitVec.ofNat 64 (E.elemSize - k) = 1#64 := by
              rw [show E.elemSize - k = 1 by omega]
            simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hk1 : k + 1 = E.elemSize := by omega
            rw [hk1, rowsBytesSwapPrefix_full]
            -- Step block 170
            prog_enter
            prog_steps_block
            have hInvNext := hInvSucc.step_swap_pair
            have hSpNext : SlicePerm cur (listSwap cur_i idxR idxL) a b :=
              hSp.trans (SlicePerm.of_listSwap (by dsimp only [idxR, offR]; omega)
                (by dsimp only [idxR, offR]; omega) (by dsimp only [idxL, offL]; omega)
                (by dsimp only [idxL, offL]; omega) hLenB)
            cases r with
            | zero =>
              have hi1 : i + 1 = num := by omega
              have heq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 num := by
                rw [qsort_bv64_add_one, hi1]
              simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              prog_enter
              dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              have hInvFin : BlockPartInv E piv a b (listSwap cur_i idxR idxL) baseL first last baseR
                  (sL + num) (cntL - num) (sR + num) (cntR - num) valsL valsR := by
                simpa [show sL + i + 1 = sL + num by omega,
                       show cntL - i - 1 = cntL - num by omega,
                       show sR + i + 1 = sR + num by omega,
                       show cntR - i - 1 = cntR - num by omega] using hInvNext
              exact hCont _ hSpNext hInvFin
            | succ r' =>
              have hne : BitVec.ofNat 64 i + 1#64 ≠ BitVec.ofNat 64 num := by
                rw [qsort_bv64_add_one]
                intro h
                have := congrArg BitVec.toNat h
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show num < 2 ^ 64 by omega),
                      Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this
                omega
              simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
              rw [qsort_bv64_add_one]
              have hInvNext' : BlockPartInv E piv a b (listSwap cur_i idxR idxL) baseL first last baseR
                  (sL + (i + 1)) (cntL - (i + 1)) (sR + (i + 1)) (cntR - (i + 1)) valsL valsR := by
                simpa [show sL + i + 1 = sL + (i + 1) by omega,
                       show cntL - i - 1 = cntL - (i + 1) by omega,
                       show sR + i + 1 = sR + (i + 1) by omega,
                       show cntR - i - 1 = cntR - (i + 1) by omega] using hInvNext
              exact ih (i + 1) (listSwap cur_i idxR idxL) (by omega) (by omega) hSpNext hInvNext'
          | succ rb' =>
            have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - k) (by omega) (by omega)
            simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
            have hSub : BitVec.ofNat 64 (E.elemSize - k) - 1#64 = BitVec.ofNat 64 (E.elemSize - (k + 1)) := by
              rw [qsort_bv64_sub_one (by omega), show E.elemSize - k - 1 = E.elemSize - (k + 1) by omega]
            rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
            exact ihB (k + 1) (by omega) (by omega)
      have h0 := hInner E.elemSize 0 (by omega) hs_pos
      rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
      exact Entails.trans (by sep_perm) h0
  have h0 := hOuter num 0 cur (by omega) (by omega) (SlicePerm.refl cur a b) (by simpa using hInv0)
  exact h0

/-! ## 5. Residual Offset Cleanup Loops (`172..180`, `181..186`) -/

/-- Blocks `172..180`: residual left cleanup (when `cntL > 0, cntR = 0`, exiting to `190`) or
    dispatch (when `cntL = 0`, exiting to `190` if `cntR = 0` or `181` if `cntR > 0`). -/
public theorem qsort_clean_left_172_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b baseL last baseR sL cntL sR cntR : Nat}
    {valsL valsR : List (BitVec 8)}
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hOneZero : cntL = 0 ∨ cntR = 0)
    (hInv0 : BlockPartInv E piv a b cur baseL (last + 1) last baseR sL cntL sR cntR valsL valsR)
    (hCont190 : ∀ cur' last',
      SlicePerm cur cur' a b →
      BlockPartInv E piv a b cur' baseL (last' + 1) last' last sL 0 0 0 valsL [] →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 190
          [.int .w64 (BitVec.ofNat 64 last'),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr])
    (hCont181 :
      cntL = 0 → 1 ≤ cntR →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗
          ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
          ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
          OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 181
          [.int .w64 (BitVec.ofNat 64 baseR),
           .int .w64 (BitVec.ofNat 64 sR),
           .int .w64 (BitVec.ofNat 64 (last + 1)),
           .int .w64 (sp1 + 0x980#64),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 cntR)]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
        ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
        OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 172
        [.int .w64 (BitVec.ofNat 64 last),
         .int .w64 (BitVec.ofNat 64 baseR),
         .int .w64 (BitVec.ofNat 64 baseL),
         .int .w64 (BitVec.ofNat 64 sR),
         .int .w64 (BitVec.ofNat 64 sL),
         .int .w64 (BitVec.ofNat 64 (last + 1)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (sp1 + 0x900#64),
         .int .w64 (BitVec.ofNat 64 cntL),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 cntR)] := by
  have hs_pos := E.elemSize_pos
  have hs_ne : BitVec.ofNat 64 E.elemSize ≠ 0#64 := qsort_bv64_ofNat_ne_zero hs_pos hs_lt64
  have hBufL0 := hInv0.bufL_len
  have hBufR0 := hInv0.bufR_len
  prog_enter
  prog_steps_block
  by_cases hCntL0 : cntL = 0
  · subst hCntL0
    simp only [beq_self_eq_true, ↓reduceIte]
    -- Block 180
    prog_enter
    prog_steps_block
    by_cases hCntR0 : cntR = 0
    · subst hCntR0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hCont190 cur last (SlicePerm.refl cur a b) hInv0.reset_right
    · have hneR : BitVec.ofNat 64 cntR ≠ 0#64 :=
        qsort_bv64_ofNat_ne_zero (by omega) (by omega)
      simp only [beq_iff_eq, hneR, ↓reduceIte]
      exact hCont181 rfl (by omega)
  · have hCntR0 : cntR = 0 := by omega
    subst hCntR0
    have hneL : BitVec.ofNat 64 cntL ≠ 0#64 :=
      qsort_bv64_ofNat_ne_zero (by omega) (by omega)
    simp only [beq_iff_eq, hneL, ↓reduceIte]
    -- Block 173
    prog_enter
    prog_steps_block
    simp only [beq_iff_eq, hs_ne, ↓reduceIte]
    -- Block 174
    prog_enter
    prog_pure_n 3
    dsimp only [wpOps, wpTerm, envGetList, envGet]
    rw [bv64_mul_ofNat]
    -- Loop 175..177
    have hLoop : ∀ rem cur_k last_k,
        1 ≤ rem →
        SlicePerm cur cur_k a b →
        BlockPartInv E piv a b cur_k baseL (last_k + 1) last_k last sL rem 0 0 valsL [] →
        (ptsTo esPtr .full (E.rowsBytes cur_k) ∗
            ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
            OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 175
            [.int .w64 (BitVec.ofNat 64 last_k),
             .int .w64 (BitVec.ofNat 64 baseR),
             .int .w64 (BitVec.ofNat 64 baseL),
             .int .w64 (BitVec.ofNat 64 sR),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last_k)),
             .int .w64 (sp1 + 0x900#64 + BitVec.ofNat 64 sL),
             .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
             .int .w64 (sp1 + 0x980#64),
             .int .w64 (BitVec.ofNat 64 (b - a)),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 rem),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
             .int .w64 esPtr,
             .int .w64 0#64] := by
      intro rem
      induction rem with
      | zero => intro _ _ h; omega
      | succ k ih =>
        intro cur_k last_k _ hSp hInv
        have hBufL := hInv.bufL_len
        have hBnds := hInv.bounds
        have hBaseL := hInv.baseL_le
        have hLenB := hInv.len_b
        have hK_lt : k + sL < valsL.length := by omega
        have hBndL := hInv.bndL k hK_lt (by omega)
        let offL := valsL[k + sL]'hK_lt
        let idxL := baseL + offL.toNat
        have hLast_lt : last_k < cur_k.length := by omega
        have hIdxL_lt : idxL < cur_k.length := by dsimp only [idxL, offL]; omega
        have hLastPos : 1 ≤ last_k := by omega
        prog_enter
        prog_pure_n 7
        have hOffAddr : sp1 + 0x900#64 + BitVec.ofNat 64 sL + (BitVec.ofNat 64 (k + 1) - 1#64) =
            sp1 + 0x900#64 + BitVec.ofNat 64 (k + sL) := by
          rw [qsort_bv64_sub_one (by omega), show k + 1 - 1 = k by omega,
              bv64_add_nat_add, Nat.add_comm sL k]
        refine wpOps_load_offBuf (bufPtr := sp1 + 0x900#64) (vals := valsL) (idx := k + sL)
          hOffAddr hK_lt
          (F := ptsTo esPtr .full (E.rowsBytes cur_k) ∗
            ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F)
          (by sep_perm) ?_
        prog_pure_n 4
        dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hAddrL : esPtr + (BitVec.ofNat 64 baseL + offL.zeroExtend 64) * BitVec.ofNat 64 E.elemSize =
            esPtr + BitVec.ofNat 64 (E.elemSize * idxL) := by
          rw [bv64_zext8_eq_ofNat, ← BitVec.ofNat_add, bv64_mul_ofNat_comm]
        have hKSub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
          rw [qsort_bv64_sub_one (by omega)]; rfl
        rw [hAddrL, hKSub]
        -- Inner byte-swap loop at block 176
        have hInner : ∀ remB j, remB = E.elemSize - j → j < E.elemSize →
            (ptsTo esPtr .full (rowsBytesSwapPrefix E cur_k last_k idxL j) ∗
                ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
                ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
                OffBufOwn (sp1 + 0x900#64) valsL ∗ F) ⊢
              QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 176
                [.int .w64 (BitVec.ofNat 64 last_k),
                 .int .w64 (BitVec.ofNat 64 baseR),
                 .int .w64 (BitVec.ofNat 64 baseL),
                 .int .w64 (BitVec.ofNat 64 sR),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last_k)),
                 .int .w64 (sp1 + 0x900#64 + BitVec.ofNat 64 sL),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idxL + j)),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * last_k + j)),
                 .int .w64 (BitVec.ofNat 64 (E.elemSize - j)),
                 .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
                 .int .w64 (sp1 + 0x980#64),
                 .int .w64 (BitVec.ofNat 64 (b - a)),
                 .int .w64 (BitVec.ofNat 64 E.elemSize),
                 .int .w64 (BitVec.ofNat 64 k),
                 .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
                 .int .w64 esPtr,
                 .int .w64 0#64] := by
          intro remB
          induction remB with
          | zero => intro j hremB hj; omega
          | succ rb ihB =>
            intro j hremB hj
            prog_enter
            have hOffLast : E.elemSize * last_k + j < (rowsBytesSwapPrefix E cur_k last_k idxL j).length := by
              rw [rowsBytesSwapPrefix_length]
              calc E.elemSize * last_k + j < E.elemSize * last_k + E.elemSize := by omega
                _ = E.elemSize * (last_k + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ ≤ E.elemSize * cur_k.length := Nat.mul_le_mul_left _ (by omega)
            have hOffL : E.elemSize * idxL + j < (rowsBytesSwapPrefix E cur_k last_k idxL j).length := by
              rw [rowsBytesSwapPrefix_length]
              calc E.elemSize * idxL + j < E.elemSize * idxL + E.elemSize := by omega
                _ = E.elemSize * (idxL + 1) := (Nat.mul_succ _ _).symm
                _ ≤ E.elemSize * cur_k.length := Nat.mul_le_mul_left _ (by omega)
            refine wpOps_load_rows_u8 (off := E.elemSize * last_k + j) rfl hOffLast (Entails.refl _) ?_
            refine wpOps_load_rows_u8 (off := E.elemSize * idxL + j) rfl hOffL (Entails.refl _) ?_
            prog_pure_n 4
            refine wpOps_store_rows_u8 (off := E.elemSize * idxL + j)
              (b := (rowsBytesSwapPrefix E cur_k last_k idxL j)[E.elemSize * last_k + j]'hOffLast)
              rfl rfl hOffL (Entails.refl _) ?_
            prog_pure_n 2
            have hOffLast' : E.elemSize * last_k + j <
                ((rowsBytesSwapPrefix E cur_k last_k idxL j).set (E.elemSize * idxL + j)
                  ((rowsBytesSwapPrefix E cur_k last_k idxL j)[E.elemSize * last_k + j]'hOffLast)).length := by
              simpa using hOffLast
            refine wpOps_store_rows_u8 (off := E.elemSize * last_k + j)
              (b := (rowsBytesSwapPrefix E cur_k last_k idxL j)[E.elemSize * idxL + j]'hOffL)
              rfl rfl hOffLast' (Entails.refl _) ?_
            refine Entails.trans (sepConj_mono
              (by rw [ptsTo_swap_byte_step_ji E esPtr cur_k hLast_lt hIdxL_lt hj]; exact Entails.refl _)
              (Entails.refl _)) ?_
            prog_steps_block
            cases rb with
            | zero =>
              have h1 : BitVec.ofNat 64 (E.elemSize - j) = 1#64 := by
                rw [show E.elemSize - j = 1 by omega]
              simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hj1 : j + 1 = E.elemSize := by omega
              rw [hj1, rowsBytesSwapPrefix_full]
              -- Block 177
              prog_enter
              prog_steps_block
              have hInvNext := hInv.step_clean_left
              have hInvNext' : BlockPartInv E piv a b (listSwap cur_k last_k idxL)
                  baseL ((last_k - 1) + 1) (last_k - 1) last sL k 0 0 valsL [] := by
                simpa [Nat.sub_add_cancel hLastPos] using hInvNext
              have hSpNext : SlicePerm cur (listSwap cur_k last_k idxL) a b :=
                hSp.trans (SlicePerm.of_listSwap (by omega) (by omega)
                  (by dsimp only [idxL, offL]; omega) (by dsimp only [idxL, offL]; omega) hLenB)
              have hLastSub : BitVec.ofNat 64 last_k - 1#64 = BitVec.ofNat 64 (last_k - 1) :=
                qsort_bv64_sub_one hLastPos
              cases k with
              | zero =>
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                -- Block 178 -> 179 -> 190
                prog_enter
                prog_steps_block
                prog_enter
                prog_steps 1
                rw [hLastSub]
                exact hCont190 (listSwap cur_k last_k idxL) (last_k - 1) hSpNext hInvNext'
              | succ k' =>
                have hneK : BitVec.ofNat 64 (k' + 1) ≠ 0#64 :=
                  qsort_bv64_ofNat_ne_zero (by omega) (by omega)
                simp only [bne_iff_ne, ne_eq, hneK, not_false_eq_true, ↓reduceIte]
                have hPtrStep : (esPtr + BitVec.ofNat 64 (E.elemSize * last_k)) +
                    (0#64 - BitVec.ofNat 64 E.elemSize) =
                    esPtr + BitVec.ofNat 64 (E.elemSize * (last_k - 1)) := by
                  rw [qsort_bv64_add_sub_cancel, bv64_elem_ptr_sub_step esPtr E.elemSize last_k hLastPos]
                rw [hLastSub, hPtrStep]
                exact ih (listSwap cur_k last_k idxL) (last_k - 1) (by omega) hSpNext hInvNext'
            | succ rb' =>
              have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - j) (by omega) (by omega)
              simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
              have hSub : BitVec.ofNat 64 (E.elemSize - j) - 1#64 = BitVec.ofNat 64 (E.elemSize - (j + 1)) := by
                rw [qsort_bv64_sub_one (by omega), show E.elemSize - j - 1 = E.elemSize - (j + 1) by omega]
              rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
              exact ihB (j + 1) (by omega) (by omega)
        have h0 := hInner E.elemSize 0 (by omega) hs_pos
        rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
        exact Entails.trans (by sep_perm) h0
    exact hLoop cntL cur last (by omega) (SlicePerm.refl cur a b) hInv0.reset_right

/-- Blocks `181..186`: residual right cleanup (`cntR ≥ 1`, `cntL = 0`), exiting to block `192`. -/
public theorem qsort_clean_right_181_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {piv : α} {a b baseL first baseR sR cntR : Nat}
    {valsL valsR : List (BitVec 8)}
    (hs_lt64 : E.elemSize < 2 ^ 64)
    (hCntRPos : 1 ≤ cntR)
    (hInv0 : BlockPartInv E piv a b cur baseL first (first - 1) baseR 0 0 sR cntR valsL valsR)
    (hCont192 : ∀ cur' last',
      SlicePerm cur cur' a b →
      BlockPartInv E piv a b cur' baseL (last' + 1) last' baseR 0 0 sR 0 valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 192
          [.int .w64 (BitVec.ofNat 64 last'),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * last')),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
        OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 181
        [.int .w64 (BitVec.ofNat 64 baseR),
         .int .w64 (BitVec.ofNat 64 sR),
         .int .w64 (BitVec.ofNat 64 first),
         .int .w64 (sp1 + 0x980#64),
         .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 cntR)] := by
  have hs_pos := E.elemSize_pos
  have hs_ne : BitVec.ofNat 64 E.elemSize ≠ 0#64 := qsort_bv64_ofNat_ne_zero hs_pos hs_lt64
  prog_enter
  prog_steps_block
  simp only [beq_iff_eq, hs_ne, ↓reduceIte]
  -- Block 182
  prog_enter
  prog_pure_n 3
  dsimp only [wpOps, wpTerm, envGetList, envGet]
  rw [bv64_mul_ofNat]
  -- Loop 183..185
  have hLoop : ∀ rem cur_k first_k,
      1 ≤ rem →
      SlicePerm cur cur_k a b →
      BlockPartInv E piv a b cur_k baseL first_k (first_k - 1) baseR 0 0 sR rem valsL valsR →
      (ptsTo esPtr .full (E.rowsBytes cur_k) ∗
          OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 183
          [.int .w64 (BitVec.ofNat 64 baseR),
           .int .w64 (sp1 + 0x980#64 + BitVec.ofNat 64 sR),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first_k)),
           .int .w64 (BitVec.ofNat 64 first_k),
           .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 rem)] := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro cur_k first_k _ hSp hInv
      have hBufR := hInv.bufR_len
      have hBnds := hInv.bounds
      have hLenB := hInv.len_b
      have hK_lt : k + sR < valsR.length := by omega
      have hBndR := hInv.bndR k hK_lt (by omega)
      let offR := valsR[k + sR]'hK_lt
      let idxR := baseR - offR.toNat
      have hFirst_lt : first_k < cur_k.length := by omega
      have hIdxR_lt : idxR < cur_k.length := by dsimp only [idxR, offR]; omega
      prog_enter
      prog_pure_n 7
      have hOffAddr : sp1 + 0x980#64 + BitVec.ofNat 64 sR + (BitVec.ofNat 64 (k + 1) - 1#64) =
          sp1 + 0x980#64 + BitVec.ofNat 64 (k + sR) := by
        rw [qsort_bv64_sub_one (by omega), show k + 1 - 1 = k by omega,
            bv64_add_nat_add, Nat.add_comm sR k]
      refine wpOps_load_offBuf (bufPtr := sp1 + 0x980#64) (vals := valsR) (idx := k + sR)
        hOffAddr hK_lt
        (F := ptsTo esPtr .full (E.rowsBytes cur_k) ∗ F)
        (by sep_perm) ?_
      prog_pure_n 5
      dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hAddrR : esPtr + (BitVec.ofNat 64 baseR - offR.zeroExtend 64) * BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * idxR) := by
        rw [bv64_zext8_eq_ofNat, bv64_sub_ofNat hBndR.2, bv64_mul_ofNat_comm]
      have hKSub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        rw [qsort_bv64_sub_one (by omega)]; rfl
      rw [hAddrR, hKSub, bv64_mul_ofNat_comm]
      -- Inner byte-swap loop at block 184
      have hInner : ∀ remB j, remB = E.elemSize - j → j < E.elemSize →
          (ptsTo esPtr .full (rowsBytesSwapPrefix E cur_k first_k idxR j) ∗
              OffBufOwn (sp1 + 0x980#64) valsR ∗ F) ⊢
            QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 184
              [.int .w64 (BitVec.ofNat 64 baseR),
               .int .w64 (sp1 + 0x980#64 + BitVec.ofNat 64 sR),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first_k)),
               .int .w64 (BitVec.ofNat 64 (E.elemSize * first_k)),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idxR + j)),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first_k + j)),
               .int .w64 (BitVec.ofNat 64 (E.elemSize - j)),
               .int .w64 (BitVec.ofNat 64 first_k),
               .int .w64 (BitVec.ofNat 64 (b - a)),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 k)] := by
        intro remB
        induction remB with
        | zero => intro j hremB hj; omega
        | succ rb ihB =>
          intro j hremB hj
          prog_enter
          have hOffFirst : E.elemSize * first_k + j < (rowsBytesSwapPrefix E cur_k first_k idxR j).length := by
            rw [rowsBytesSwapPrefix_length]
            calc E.elemSize * first_k + j < E.elemSize * first_k + E.elemSize := by omega
              _ = E.elemSize * (first_k + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ E.elemSize * cur_k.length := Nat.mul_le_mul_left _ (by omega)
          have hOffR : E.elemSize * idxR + j < (rowsBytesSwapPrefix E cur_k first_k idxR j).length := by
            rw [rowsBytesSwapPrefix_length]
            calc E.elemSize * idxR + j < E.elemSize * idxR + E.elemSize := by omega
              _ = E.elemSize * (idxR + 1) := (Nat.mul_succ _ _).symm
              _ ≤ E.elemSize * cur_k.length := Nat.mul_le_mul_left _ (by omega)
          refine wpOps_load_rows_u8 (off := E.elemSize * first_k + j) rfl hOffFirst (Entails.refl _) ?_
          refine wpOps_load_rows_u8 (off := E.elemSize * idxR + j) rfl hOffR (Entails.refl _) ?_
          prog_pure_n 4
          refine wpOps_store_rows_u8 (off := E.elemSize * idxR + j)
            (b := (rowsBytesSwapPrefix E cur_k first_k idxR j)[E.elemSize * first_k + j]'hOffFirst)
            rfl rfl hOffR (Entails.refl _) ?_
          prog_pure_n 2
          have hOffFirst' : E.elemSize * first_k + j <
              ((rowsBytesSwapPrefix E cur_k first_k idxR j).set (E.elemSize * idxR + j)
                ((rowsBytesSwapPrefix E cur_k first_k idxR j)[E.elemSize * first_k + j]'hOffFirst)).length := by
            simpa using hOffFirst
          refine wpOps_store_rows_u8 (off := E.elemSize * first_k + j)
            (b := (rowsBytesSwapPrefix E cur_k first_k idxR j)[E.elemSize * idxR + j]'hOffR)
            rfl rfl hOffFirst' (Entails.refl _) ?_
          refine Entails.trans (sepConj_mono
            (by rw [ptsTo_swap_byte_step_ji E esPtr cur_k hFirst_lt hIdxR_lt hj]; exact Entails.refl _)
            (Entails.refl _)) ?_
          prog_steps_block
          cases rb with
          | zero =>
            have h1 : BitVec.ofNat 64 (E.elemSize - j) = 1#64 := by
              rw [show E.elemSize - j = 1 by omega]
            simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hj1 : j + 1 = E.elemSize := by omega
            rw [hj1, rowsBytesSwapPrefix_full]
            -- Block 185
            prog_enter
            prog_steps_block
            have hInvNext := hInv.step_clean_right
            have hSpNext : SlicePerm cur (listSwap cur_k first_k idxR) a b :=
              hSp.trans (SlicePerm.of_listSwap (by omega) (by omega)
                (by dsimp only [idxR, offR]; omega) (by dsimp only [idxR, offR]; omega) hLenB)
            cases k with
            | zero =>
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              -- Block 186 -> 192
              prog_enter
              dsimp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              exact hCont192 (listSwap cur_k first_k idxR) first_k hSpNext hInvNext
            | succ k' =>
              have hneK : BitVec.ofNat 64 (k' + 1) ≠ 0#64 :=
                qsort_bv64_ofNat_ne_zero (by omega) (by omega)
              simp only [bne_iff_ne, ne_eq, hneK, not_false_eq_true, ↓reduceIte]
              rw [qsort_bv64_add_one, bv64_elem_ptr_add_step]
              have hInvNext' : BlockPartInv E piv a b (listSwap cur_k first_k idxR)
                  baseL (first_k + 1) ((first_k + 1) - 1) baseR 0 0 sR (k' + 1) valsL valsR := by
                simpa using hInvNext
              exact ih (listSwap cur_k first_k idxR) (first_k + 1) (by omega) hSpNext hInvNext'
          | succ rb' =>
            have hne := qsort_bv64_ofNat_ne_one (n := E.elemSize - j) (by omega) (by omega)
            simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
            have hSub : BitVec.ofNat 64 (E.elemSize - j) - 1#64 = BitVec.ofNat 64 (E.elemSize - (j + 1)) := by
              rw [qsort_bv64_sub_one (by omega), show E.elemSize - j - 1 = E.elemSize - (j + 1) by omega]
            rw [hSub, qsort_bv64_add_elem_byte, qsort_bv64_add_elem_byte]
            exact ihB (j + 1) (by omega) (by omega)
      have h0 := hInner E.elemSize 0 (by omega) hs_pos
      rw [rowsBytesSwapPrefix_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at h0
      exact Entails.trans (by sep_perm) h0
  exact hLoop cntR cur first hCntRPos (SlicePerm.refl cur a b) hInv0

end VerifiedLibraries.Musl
