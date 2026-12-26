/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5

/-!
# ProofLib V5 Tier-0 Ergonomics & Performance Regression Tests

Covers four 0-TCB ProofLib V5 Tier-0 improvements:
1. `v5_vcgen` Tier-0 memory rules:
   - Normalized `.w16`/`.w32`/`.w64`/`.w128` slice loads (producing `.int`/`.v128` constructors so
     downstream `zext`/`trunc`/`CorePureEval` fires cleanly).
   - Canonical `base + k#64` auto-splitting of `ptsToUninit` across repeated non-adjacent stores.
   - Multi-width (`.w16`/`.w32`/`.w64`/`.w128`) slice stores, including offset-0 `ptsTo_slice0`.
2. `x8`-first `CallSig.sret` entrypoint adapters (`abiCallOk_of_wpProgCall_sret_first`,
   `fnSpecAt_of_wpProgCall_sret_first`, `mkV4SretFirstSpec`, `arm64ExtSound_withCall_sret_first`).
3. Bounded-heartbeat performance fixes:
   - `prog_reclaim` merging 4–6 mixed `ptsTo`/`ptsToUninit` stack pieces into `ptsToUninit (ab 0) {32,64}`.
   - `prog_ext_call!` on a 48-entry SSA `env` and a 50-entry external-call `Arm64EnvCtx` chain.
4. `IpmLogic` leakage & ergonomics fixes:
   - `prog_alloca_split` + `sep_perm` with zero `IpmLogic.{Entails,sepConj,ptsToUninit}` leakage.
   - Concrete `SepProp` `wpBlockTerm_frame`, `wpBlockTerm_frame_r`, `wpBlockTerm_mono_sep`,
     `wpProgCall_frame`, `wpProgCall_mono_sep`, and implicit-`A` `wpProgCall_mono`.
   - `prog_call! ... => _` / `prog_ext_call! => _` cleanly unpacking void `⌜rets = []⌝` posts.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.ErgonomicsTests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

private def baseEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s => BitVec.ofNat 64 (0x400000 + s * 0x100))
    (arm64CallConvTableOf
      [(0, aapcs64CallConv 2 1 0 0 false),
       (1, aapcs64CallConv 1 0 0 0 false),
       (2, aapcs64CallConv 3 1 0 0 false)])

/-! ## 1a. Normalized `.w16`/`.w32`/`.w64`/`.w128` Slice Loads + Downstream `CorePureEval` -/

/-- Loads `.w32` at offset 9, zero-extends to 64 bits, adds 1, and also loads `.w16` at offset 2
    and `.w64` at offset 0 — verifying `v5_vcgen` produces `.int` constructors directly so
    downstream `zext` / `bin .add` fire cleanly via `CorePureEval`. -/
private def fnSliceLoadsAndZext : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops :=
         [ .pure (.const .w64 9#64) []              -- v1 = 9#64
         , .pure (.bin .add .w64) [1, 0]            -- v2 = buf + 9#64
         , .load .w32 0                             -- v3 = .int .w32 (word32OfBytesLE bs 9)
         , .pure (.zext .w32 .w64) [0]              -- v4 = .int .w64 (setWidth 64 ...)
         , .pure (.const .w64 1#64) []              -- v5 = 1#64
         , .pure (.bin .add .w64) [1, 0]            -- v6 = zext(word32) + 1
         , .pure (.const .w64 2#64) []              -- v7 = 2#64
         , .pure (.bin .add .w64) [7, 0]            -- v8 = buf + 2#64
         , .load .w16 0                             -- v9 = .int .w16 (word16OfBytesLE bs 2)
         , .pure (.zext .w16 .w64) [0]              -- v10 = zext16
         , .load .w64 10                            -- v11 = .int .w64 (word64OfBytesLE bs 0)
         , .pure (.bin .add .w64) [5, 1]            -- v12 = v6 + v10
         , .pure (.bin .add .w64) [0, 1]            -- v13 = v12 + v11
         ]
       term := .ret [0] }]

private def progSliceLoads : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnSliceLoadsAndZext, cc := 0 }

theorem test_1a_slice_loads_normalize_for_core_pure_eval (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (buf : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 16) :
    ptsTo buf .full bs ⊢
      wpFnTerm (progArch arm64V4Arch .erased progSliceLoads baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fnSliceLoadsAndZext ab
        (fun rets =>
          ⌜rets = [.int .w64
            ((BitVec.setWidth 64 (AsmCore.word32OfBytesLE bs 9) + 1#64) +
              BitVec.setWidth 64 (AsmCore.word16OfBytesLE bs 2) +
              AsmCore.word64OfBytesLE bs 0)]⌝ ∗
          ptsTo buf .full bs)
        (fun _ => emp) (fun o _ => onExit o) [.int .w64 buf] := by
  v5_vcgen

/-- `.w128` slice load produces `.v128 (AsmCore.word128OfBytesLE bs 4)` directly. -/
private def fnSliceLoad128 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops :=
         [ .pure (.const .w64 4#64) []
         , .pure (.bin .add .w64) [1, 0]
         , .load .w128 0
         ]
       term := .ret [0] }]

theorem test_1a_slice_load_w128_normalizes (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (buf : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 24) :
    ptsTo buf .full bs ⊢
      wpFnTerm (progArch arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fnSliceLoad128 ab
        (fun rets => ⌜rets = [.v128 (AsmCore.word128OfBytesLE bs 4)]⌝ ∗ ptsTo buf .full bs)
        (fun _ => emp) (fun o _ => onExit o) [.int .w64 buf] := by
  v5_vcgen

/-! ## 1b. Canonical `base + k#64` Auto-Splitting of `ptsToUninit` in `v5_vcgen` -/

/-- Performs 4 non-adjacent stores into a single `ptsToUninit (ab 0) 64` (at offsets +8 `.w64`,
    +20 `.w32`, +0 `.w64`, and +48 `.w128`), then reclaims all mixed pieces back into
    `ptsToUninit (ab 0) 64` — all under 200k heartbeats with zero `ab 0 + BitVec.ofNat 64 (8 + 8)`
    stalls. -/
private def fnUninitAutoSplit : V4Fn where
  cc := 0; allocas := [{ size := 64, align := 16 }]; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w32]
       -- Initial reversed env: [v32 (0), v64 (1)]
       ops :=
         [ .pure (.allocaAddr 0 8) []               -- env: [ab0+8 (0), v32 (1), v64 (2)]
         , .store .w64 0 2                          -- splits [0,8) + [8,16) + [16,64)
         , .pure (.allocaAddr 0 20) []              -- env: [ab0+20 (0), ab0+8 (1), v32 (2), v64 (3)]
         , .store .w32 0 2                          -- splits [16,20) + [20,24) + [24,64)
         , .pure (.allocaAddr 0 0) []               -- env: [ab0 (0), ..., v32 (3), v64 (4)]
         , .store .w64 0 4                          -- exact store into [0,8)
         , .pure (.allocaAddr 0 48) []              -- env: [ab0+48 (0), ...]
         , .pure (.const128 0xdeadbeef#128) []      -- env: [c128 (0), ab0+48 (1), ...]
         , .store .w128 1 0                         -- suffix store into [48,64) (no empty tail!)
         ]
       term := .ret [] }]

private def progUninitSplit : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnUninitAutoSplit, cc := 0 }

set_option maxHeartbeats 200000 in
theorem test_1b_uninit_autosplit_canonical_and_reclaim (onExit : ProcessOutcome → Prop)
    (v64 : BitVec 64) (v32 : BitVec 32) :
    emp ⊢
      wpProgCall arm64V4Arch .erased progUninitSplit baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 v64, .int .w32 v32] (fun rets => ⌜rets = []⌝) := by
  prog_inline
  intro ab _
  v5_vcgen

/-! ## 1c. Multi-Width (`.w16`/`.w32`/`.w64`/`.w128`) Slice Stores Including Offset-0 -/

/-- Writes `.w32` at offset 0 (via `ptsTo_slice0`, no `take 0` / `+ 0#64`), `.w16` at offset 4,
    `.w64` at offset 8, and `.w128` at offset 16 inside a 32-byte `ptsTo buf .full bs`. -/
private def fnMultiWidthSliceStores : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w32, .int .w16, .int .w64, .v128]
       -- Initial reversed env: [w128 (0), w64 (1), w16 (2), w32 (3), buf (4)]
       ops :=
         [ .store .w32 4 3                          -- offset 0: w32
         , .pure (.const .w64 4#64) []              -- [4 (0), w128 (1), w64 (2), w16 (3), w32 (4), buf (5)]
         , .pure (.bin .add .w64) [5, 0]            -- [buf+4 (0), 4 (1), w128 (2), w64 (3), w16 (4), w32 (5), buf (6)]
         , .store .w16 0 4                          -- offset 4: w16
         , .pure (.const .w64 8#64) []              -- [8 (0), ..., w64 (4), ..., buf (7)]
         , .pure (.bin .add .w64) [7, 0]            -- [buf+8 (0), ..., w64 (5), ..., buf (8)]
         , .store .w64 0 5                          -- offset 8: w64
         , .pure (.const .w64 16#64) []             -- [16 (0), ..., w128 (5), ..., buf (9)]
         , .pure (.bin .add .w64) [9, 0]            -- [buf+16 (0), ..., w128 (6), ..., buf (10)]
         , .store .w128 0 6                         -- offset 16: w128
         ]
       term := .ret [] }]

set_option maxHeartbeats 200000 in
theorem test_1c_multi_width_slice_stores_offset0_and_nonzero (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (buf : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 32)
    (w32 : BitVec 32) (w16 : BitVec 16) (w64 : BitVec 64) (w128 : BitVec 128) :
    ptsTo buf .full bs ⊢
      wpFnTerm (progArch arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fnMultiWidthSliceStores ab
        (fun rets =>
          let bs1 := AsmCore.leBytes32 w32 ++ bs.drop 4
          let bs2 := bs1.take 4 ++ AsmCore.leBytes16 w16 ++ bs1.drop 6
          let bs3 := bs2.take 8 ++ AsmCore.leBytes64 w64 ++ bs2.drop 16
          let bs4 := bs3.take 16 ++ AsmCore.leBytes128 w128 ++ bs3.drop 32
          ⌜rets = []⌝ ∗ ptsTo buf .full bs4)
        (fun _ => emp) (fun o _ => onExit o)
        [.int .w64 buf, .int .w32 w32, .int .w16 w16, .int .w64 w64, .v128 w128] := by
  v5_vcgen

/-! ## 2. `x8`-First `CallSig.sret` Entrypoint & Callee Adapters -/

/-- Simulated `arm64-decompile`-emitted `x8`-first `*_cc` record (`[x8, x0, x1] -> []`). -/
private def sretFirst2Cc : CallConv Arm64Loc :=
  mkArm64CallConv [.x ⟨8, by omega⟩, .x ⟨0, by omega⟩, .x ⟨1, by omega⟩] [] aapcs64Default.preservedLocs 16 true

private def sretFirstEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s => BitVec.ofNat 64 (0x500000 + s * 0x100))
    (arm64CallConvTableOf [(0, sretFirst2Cc)])

/-- Minimal `x8`-first sret function: writes `x0` at `[x8]` and `x1` at `[x8 + 8]`, returns `[]`. -/
private def fnSretFirstPair : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64, .int .w64]
       -- Reversed env: [x1 (0), x0 (1), x8 (2)]
       ops :=
         [ .store .w64 2 1
         , .pure (.const .w64 8#64) []              -- [8 (0), x1 (1), x0 (2), x8 (3)]
         , .pure (.bin .add .w64) [3, 0]            -- [x8+8 (0), 8 (1), x1 (2), x0 (3), x8 (4)]
         , .store .w64 0 2
         ]
       term := .ret [] }]

private def progSretFirst : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnSretFirstPair, cc := 0 }

theorem test_2_abiCallOk_of_wpProgCall_sret_first {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {stackOf : SymId → Nat} {flavor : AbiFlavor}
    (hLinked : Arm64ProgLinked onExit ctx progSretFirst sretFirstEnv stackOf flavor)
    (hStack : stackOf 0 ≤ 32) :
    AbiCallOk onExit (sretFirstEnv.symAddr 0) ctx
      { stackNeed := 32
        pre := fun rb => ptsToUninit rb.x8 16
        post := fun rb _ => ptsTo rb.x8 .full (AsmCore.leBytes64 rb.x0) ∗
          ptsTo (rb.x8 + 8#64) .full (AsmCore.leBytes64 rb.x1) } flavor := by
  refine abiCallOk_of_wpProgCall_sret_first (ccId := 0) (cc := sretFirst2Cc) (nArgs := 2) (tp := 0#64)
    hLinked rfl hStack
    (fun sretPtr _ => ptsToUninit sretPtr 16)
    (fun sretPtr xs =>
      ptsTo sretPtr .full (AsmCore.leBytes64 (xs.getD 0 0#64)) ∗
      ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 (xs.getD 1 0#64)))
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [a, b], _ =>
          dsimp only [List.map]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          prog_inline
          intro ab _
          v5_vcgen
          dsimp only [matchGprList, Val.encodeLE, Val.as64, List.getD]
          sep_perm)

theorem test_2_fnSpecAt_of_wpProgCall_sret_first {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {stackOf : SymId → Nat} {flavor : AbiFlavor}
    (hLinked : Arm64ProgLinked onExit ctx progSretFirst sretFirstEnv stackOf flavor)
    (hStack : stackOf 0 ≤ 32) :
    ctx ⊢ FnSpecAt onExit (sretFirstEnv.symAddr 0)
      { sig := CallSig.sret 2 32 flavor
        pre := fun args =>
          match args with
          | [.gpr sretPtr, .gpr _, .gpr _] => ptsToUninit sretPtr 16
          | _ => ⌜False⌝
        post := fun args _ =>
          match args with
          | [.gpr sretPtr, .gpr a, .gpr b] =>
              ptsTo sretPtr .full (AsmCore.leBytes64 a) ∗
              ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 b)
          | _ => ⌜False⌝ } := by
  refine fnSpecAt_of_wpProgCall_sret_first (ccId := 0) (cc := sretFirst2Cc) (nArgs := 2) (tp := 0#64)
    hLinked rfl rfl hStack
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [a, b], _ =>
          dsimp only [List.map]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          prog_inline
          intro ab _
          v5_vcgen
          dsimp only [matchGprList, Val.encodeLE, Val.as64, List.getD]
          sep_perm)

/-! ## 3a. Fast `prog_reclaim` Over 4–6 Mixed `ptsTo`/`ptsToUninit` Stack Pieces -/

set_option maxHeartbeats 200000 in
theorem test_3a_prog_reclaim_6_mixed_pieces_64 (ab : AllocaId → BitVec 64)
    (v0 v2 : BitVec 64) (v1 : BitVec 32) (F : SepProp) :
    (F ∗
      ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes32 v1) ∗
      ptsToUninit (ab 0 + 20#64) 4 ∗
      ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 v2) ∗
      ptsToUninit (ab 0 + 32#64) 32) ⊢
      |==> (ptsToUninit (ab 0) 64 ∗ F) := by
  prog_reclaim

set_option maxHeartbeats 200000 in
theorem test_3a_prog_reclaim_5_mixed_unnormalized_offsets_32 (ab : AllocaId → BitVec 64)
    (v0 : BitVec 64) (v1 : BitVec 32) (b : BitVec 8) (F : SepProp) :
    (ptsTo (ab 0 + BitVec.ofNat 64 (8 + 8)) .full (AsmCore.leBytes32 v1) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (8 + 8) + 4#64) .full [b] ∗
      ptsToUninit (ab 0 + 21#64) 11 ∗ F) ⊢
      |==> (ptsToUninit (ab 0) 32 ∗ F) := by
  prog_reclaim

/-! ## 3b. Fast `prog_ext_call!` on Large `env` (48 SSA Entries) & Large `ext` (50 `withCall` Entries) -/

private def mkLargeExtEnv (n : Nat) (leafSpec : V4CallSpec SepProp) : Arm64EnvCtx :=
  let rec go : Nat → Arm64EnvCtx
    | 0 => baseEnv.withCall 100 0 leafSpec
    | k + 1 => (go k).withCall (101 + k) 0
        { cc := 0, pre := fun _ => emp, post := fun _ rs => ⌜rs = [.int .w64 0#64]⌝ }
  go n

/-- Function with 47 prior SSA ops before an external call referencing deep env entries
    (indices 47, 46, 0) plus a second back-to-back call (`[r].reverse ++ env`). -/
private def fnLargeEnvExtCall : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         (List.replicate 46 (Op.pure (.const .w64 1#64) [])) ++
         [ .call 100 0 [47, 46, 0]
         , .call 100 0 [48, 47, 0]
         ]
       term := .ret [0] }]

set_option maxHeartbeats 200000 in
theorem test_3b_prog_ext_call_bang_large_env_and_large_ext (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (x y : BitVec 64) (F : SepProp) :
    let leafSpec : V4CallSpec SepProp :=
      { cc := 0, pre := fun _ => F, post := fun _ rs => ⌜rs = [.int .w64 x]⌝ ∗ F }
    let bigExt := mkLargeExtEnv 50 leafSpec
    F ⊢
      wpFnTerm (progArch arm64V4Arch .erased MidProg.empty bigExt { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased bigExt { tlsBase := 0#64 } fnLargeEnvExtCall ab
        (fun rets => ⌜rets = [.int .w64 x]⌝ ∗ F)
        (fun _ => emp) (fun o _ => onExit o) [.int .w64 x, .int .w64 y] := by
  intro leafSpec bigExt
  prog_enter
  prog_steps
  prog_ext_call! => r0
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h0 => ?_; injection h0 with h0'
  prog_ext_call! => r1
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h1 => ?_; injection h1 with h1'
  prog_steps
  refine pure_sepConj_intro_left (by simp [h1']) ?_
  sep_perm

/-! ## 4. Zero `IpmLogic` Leakage, Implicit-`A` `mono`/`frame`, & Void `prog_call! ... => _` -/

theorem test_4a_prog_alloca_split_no_ipm_leakage (ab : AllocaId → BitVec 64) (F : SepProp) :
    (midAllocaRes arm64V4Arch.logic [{ size := 32, align := 8 }] ab ∗ F) ⊢
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 8) 8 ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 16) 16 ∗ F) := by
  prog_alloca_split (ab 0) into [8, 8, 16]
  sep_perm

theorem test_4b_wpBlockTerm_frame_and_mono_sep_no_ipm_leakage
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {P R Q1 Q2 : SepProp} {blkId : BlockId} {args : List Val}
    (hBlk : P ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fn ab
        (fun _ => Q1) (fun _ => emp) (fun o _ => onExit o) blkId args)
    (hQ : Q1 ⊢ Q2) :
    (P ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased baseEnv { tlsBase := 0#64 } fn ab
        (fun _ => R ∗ Q2) (fun _ => R) (fun o _ => onExit o) blkId args := by
  refine Entails.trans (by sep_perm : (P ∗ R) ⊢ (R ∗ P)) ?_
  refine Entails.trans (sepConj_mono_right R hBlk) ?_
  refine Entails.trans (wpBlockTerm_frame R) ?_
  refine wpBlockTerm_mono_sep (fun _ => sepConj_mono_right R hQ) (fun _ => by sep_perm)

theorem test_4b_wpProgCall_mono_infers_A
    {onExit : ProcessOutcome → Prop} {P Q1 Q2 R : SepProp} {sym : SymId} {cc : CallConvId}
    {args : List Val}
    (hCall : P ⊢
      wpProgCall arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        sym cc args (fun _ => Q1))
    (hQ : Q1 ⊢ Q2) :
    (P ∗ R) ⊢
      wpProgCall arm64V4Arch .erased MidProg.empty baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        sym cc args (fun _ => Q2 ∗ R) := by
  refine Entails.trans (sepConj_mono_left R hCall) ?_
  refine Entails.trans (wpProgCall_frame_r R) ?_
  exact wpProgCall_mono_sep fun _ => sepConj_mono_left R hQ

/-- Callee returning void with explicit `⌜rets = []⌝ ∗ Q` postcondition unpacked cleanly via
    `prog_call! ... => _`. -/
private def fnVoidCaller : V4Fn where
  cc := 1; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops := [.call 1 1 [0]]
       term := .ret [] }]

private def fnVoidCallee : V4Fn where
  cc := 1; allocas := []; entry := 0
  blocks := [{ params := [.int .w64], ops := [], term := .ret [] }]

private def progVoidCall : MidProg :=
  (MidProg.empty.add 0 { fn := fnVoidCaller, cc := 1 }).add 1 { fn := fnVoidCallee, cc := 1 }

theorem test_4c_prog_call_bang_void_unpack_pure_nil {onExit : ProcessOutcome → Prop}
    (x : BitVec 64) (P Q F : SepProp)
    (hCallee : P ⊢
      wpProgCall arm64V4Arch .erased progVoidCall baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        1 1 [.int .w64 x] (fun rets => ⌜rets = []⌝ ∗ Q)) :
    (P ∗ F) ⊢
      wpProgCall arm64V4Arch .erased progVoidCall baseEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        0 1 [.int .w64 x] (fun rets => ⌜rets = []⌝ ∗ Q ∗ F) := by
  prog_inline
  intro ab _
  prog_enter
  prog_enter
  prog_call! hCallee => _
  prog_steps
  refine pure_sepConj_intro_left rfl ?_
  sep_perm

/-- Regression: exact-width `v5_vcgen` load from `AsmCore.leBytes64` / `AsmCore.leBytes128`
    decodes directly to `.int .w64 v` / `.v128 v` without nested `word*OfBytesLE (leBytes* v) 0`. -/
private def fnLoadLeBytes : V4Fn where
  cc := 1; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         [ .load .w64 1
         , .load .w128 1
         , .pure (.const .w64 1#64) []
         , .pure (.bin .add .w64) [2, 0] ]
       term := .ret [0, 2] }]

theorem test_1d_vcgen_exact_leBytes_roundtrip {onExit : ProcessOutcome → Prop}
    (p64 p128 : BitVec 64) (dq : Dfrac) (v64 : BitVec 64) (v128 : BitVec 128) :
    (ptsTo p64 dq (AsmCore.leBytes64 v64) ∗ ptsTo p128 dq (AsmCore.leBytes128 v128)) ⊢
      wpFnTerm arm64V4Arch .erased baseEnv { tlsBase := 0#64 } fnLoadLeBytes (fun _ => 0#64)
        (fun rets => ⌜rets = [.int .w64 (v64 + 1#64), .v128 v128]⌝ ∗
          ptsTo p64 dq (AsmCore.leBytes64 v64) ∗ ptsTo p128 dq (AsmCore.leBytes128 v128))
        (fun _ => ⌜False⌝) (fun o _ => onExit o) [.int .w64 p64, .int .w64 p128] := by
  v5_vcgen

end ProofLib.Arm64.Testing.V5.ErgonomicsTests
