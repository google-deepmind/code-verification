/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.FastExec
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleRowCopy
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec

/-!
# ProofLib V5 Phase 2 for `mlkem768::incremental::encapsulate1_serialized` (`b8`, `b9..b142`, `b5..b7` -> `b143`)

Verifies the `SampleNTT` 3×3 matrix `A^T` generation loop (`b8`, `b9..b142`, `b5..b7` -> `b143`,
138 blocks, 3,077 instructions) of `mlkemV5Encaps1_l1` under `keptAllocaPlan 16896`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample

open Arm64 (leBytes16 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open scoped ProofLib.Core.FastExec
open CryptoGames.SHA3 (KeccakState keccakRoundConstants keccakF1600 keccakF1600Round keccakAbsorb keccakExtractRate keccakPermuteN sha3_512List)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly bytesToPoly16 sampleNtt sampleMatrixWith Shake128MatrixTerminates)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim symBases symBases_agree
  lookupNat symEnvGet stepMlKemOpsFast stepBlockBrFast runBrChain
  keptAllocaPlan bufReaches_keptAllocaPlan bufFuncMReaches_of_stepMlKemOpsFast
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_runBrChain arm64WpFuncM_of_stepMlKemOpsFast
  stepMlKemOpsFast_preserves_bases stepMlKemOpsFast_append envGet_map_symVal
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue (
  b8Args Encaps1Phase1Stack encaps1V5_keptPlan_valid
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64 lane64_dup2x64 simdFneg2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  lane64_xor lane64_and lane64_not lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step
  lane64_or rot64_1 rot64_2 rot64_3 rot64_6 rot64_8 rot64_10 rot64_14 rot64_15
  rot64_18 rot64_20 rot64_21 rot64_25 rot64_27 rot64_28 rot64_36 rot64_39
  rot64_41 rot64_43 rot64_44 rot64_45 rot64_55 rot64_56 rot64_61 rot64_62
  keccakF1600Round_getD_0 keccakF1600Round_getD_1 keccakF1600Round_getD_2
  keccakF1600Round_getD_3 keccakF1600Round_getD_4 keccakF1600Round_getD_5
  keccakF1600Round_getD_6 keccakF1600Round_getD_7 keccakF1600Round_getD_8
  keccakF1600Round_getD_9 keccakF1600Round_getD_10 keccakF1600Round_getD_11
  keccakF1600Round_getD_12 keccakF1600Round_getD_13 keccakF1600Round_getD_14
  keccakF1600Round_getD_15 keccakF1600Round_getD_16 keccakF1600Round_getD_17
  keccakF1600Round_getD_18 keccakF1600Round_getD_19 keccakF1600Round_getD_20
  keccakF1600Round_getD_21 keccakF1600Round_getD_22 keccakF1600Round_getD_23
  keccakF1600Round_getD_24
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  bv64_rot0 selKeccak lane64_dualLane_sel selKeccak_round kLane getD_eq_kLane ext_lane64_all
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 (
  rotl64_2d lane64_rotl64_2d simdUsra2d_simdShl2d_eq_rotl64_2d simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1
)

/-! ## 1. Public Contracts, Rodata Constants, & Phase-2 Stack Postcondition -/

/-- External `memset` contract at `(sym := 1, ccId := 1)` for 1632-byte (`0x660`) zero-fills
    of `hws[0..2]` (`3 × 544` B) at `ab 0 + 0x10d0` (`4304`). -/
@[expose] def Encaps1Memset1632Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 1632 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1632 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1632#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1632#64] rets ⊢
          ptsTo dst .full (List.replicate 1632 0#8) ∗ ⌜rets = [.int .w64 dst]⌝)

/-- Exact 16-byte `.rodata.cst16.off0` mask (`libcrux_ml_kem_cst16_off0Atom.bytes`). -/
@[expose] def encaps1SampleRo0Bytes : List (BitVec 8) :=
  leBytes128 0xffffffffffffffffffffffffff0000ff#128

/-- Exact 16-byte `.rodata.cst16.off10` constant (`libcrux_ml_kem_cst16_off10Atom.bytes`). -/
@[expose] def encaps1SampleRo10Bytes : List (BitVec 8) :=
  leBytes128 0x000000000000000000000000001f0100#128

/-- Exact 16-byte `.rodata.cst16.off20` constant (`libcrux_ml_kem_cst16_off20Atom.bytes`). -/
@[expose] def encaps1SampleRo20Bytes : List (BitVec 8) :=
  leBytes128 0x000000000000000000000000001f0200#128

/-- Exact single entry argument passed from `b7` into `b143` (`x29 = ab0 + 16960#64`). -/
@[expose] def b143Args (ab0 : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 16960#64)]

/-- Stack postcondition on `alloca 0` (`16896` B at `ab 0`) upon entering block `143` after
    Phase 2 (`SampleNTT` 3×3 matrix `A^T`). -/
structure Encaps1Phase2Stack
    (ab0 sretPtr randPtr esPtr esLen ssPtr : BitVec 64)
    (hdr64 randBytes stack : List (BitVec 8)) : Prop where
  len : stack.length = 16896
  ssPtr_eq : (stack.drop 0).take 8 = leBytes64 ssPtr
  sretPtr_eq : (stack.drop 8).take 8 = leBytes64 sretPtr
  randPtr_eq : (stack.drop 16).take 8 = leBytes64 randPtr
  esPtr_eq : (stack.drop 24).take 8 = leBytes64 esPtr
  esLen_eq : (stack.drop 32).take 8 = leBytes64 esLen
  ss_eq : (stack.drop 6800).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).take 32
  coins_eq : (stack.drop 6832).take 32 = (sha3_512List (randBytes ++ hdr64.drop 32)).drop 32
  aT_bounded : ∀ i j : Fin 3,
    PolyBounded16 3328 (bytesToPoly16 ((stack.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512))
  aT_rep : ∀ i j : Fin 3,
    PolyRepresents (bytesToPoly16 ((stack.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512))
      (((sampleMatrixWith sampleNtt 3 (hdr64.take 32) false).getD i.val #[]).getD j.val zeroPoly)

/-! ## 2. Core Pure, Buffer, & Keccak-f[1600] 24-Round Helpers -/

private theorem val_encodeLE_w64_eq (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  simp [Val.encodeLE, Arm64.leBytes64]

private theorem val_encodeLE_w128_eq (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp [Val.encodeLE, Arm64.leBytes128]

private theorem chunk16_of_bytes (bs : List (BitVec 8)) (k : Nat) (hk : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs (16 * k))) := by
  rw [val_encodeLE_w128_eq, AtomSep.Pure.leBytes128_word128OfBytesLE hk]

private theorem mkStackSymBuf_matches
    {ab0 : BitVec 64} {stack : List (BitVec 8)} {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × BitVec 64)}
    (hLen : stack.length = 16896)
    (hC16 : ∀ off v, lookupNat c16 off = some v → off % 16 = 0 ∧ off + 16 ≤ 16896 ∧ (stack.drop off).take 16 = leBytes128 v)
    (hC8 : ∀ off v, lookupNat c8 off = some v → off % 8 = 0 ∧ off + 8 ≤ 16896 ∧ (stack.drop off).take 8 = leBytes64 v) :
    SymBuf.Matches
      { base := ab0, len := 16896, dq := .full,
        chunk16 := some (fun k => word128OfBytesLE stack (16 * k)),
        cache16 := c16, cache8 := c8 }
      (.init ab0 .full stack) := by
  refine ⟨stack, rfl, hLen, by dsimp only; omega, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro off v hLk; obtain ⟨hM, hB, hE⟩ := hC16 off v hLk
    exact ⟨hM, hB, by rw [hE, val_encodeLE_w128_eq]⟩
  · intro off v hLk; obtain ⟨hM, hB, hE⟩ := hC8 off v hLk
    exact ⟨hM, hB, by rw [hE, val_encodeLE_w64_eq]⟩
  · intro f k hCh _ hLt; cases hCh; exact chunk16_of_bytes stack k (by dsimp only at hLt; omega)

private theorem buf_matches_chunk16_preserved
    {ab0 : BitVec 64} {stack stack' : List (BitVec 8)} {c16 : List (Nat × BitVec 128)} {c8 : List (Nat × BitVec 64)}
    (hLen : stack.length = 16896)
    (hM : SymBuf.Matches
      { base := ab0, len := 16896, dq := .full,
        chunk16 := some (fun k => word128OfBytesLE stack (16 * k)),
        cache16 := c16, cache8 := c8 }
      (.init ab0 .full stack'))
    {k : Nat} (hk : 16 * k + 16 ≤ 16896) (hMiss : lookupNat c16 (16 * k) = none) :
    (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
  have h1 := hM.get_chunk16 rfl hMiss hk
  rw [h1, chunk16_of_bytes stack k (by omega)]

private theorem symBufsMatch_extract2
    {sb0 sb1 : SymBuf} {m : BufMem}
    (hM : SymBufsMatch [sb0, sb1] m) :
    ∃ bs0 bs1 : List (BitVec 8),
      m = [.init sb0.base sb0.dq bs0, .init sb1.base sb1.dq bs1] ∧
      sb0.Matches (.init sb0.base sb0.dq bs0) ∧
      sb1.Matches (.init sb1.base sb1.dq bs1) := by
  obtain ⟨c0, r0, hEq0, hM0, hT0⟩ := symBufsMatch_cons_elim hM
  obtain ⟨c1, r1, hEq1, hM1, hT1⟩ := symBufsMatch_cons_elim hT0
  have hNil := MlKemV5BufSim.symBufsMatch_nil_elim hT1
  subst hEq0 hEq1 hNil
  rcases hM0 with ⟨bs0, hC0, h0⟩; subst hC0
  rcases hM1 with ⟨bs1, hC1, h1⟩; subst hC1
  exact ⟨bs0, bs1, rfl, ⟨bs0, rfl, h0⟩, ⟨bs1, rfl, h1⟩⟩

private theorem symBuf_matches_len {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hM : sb.Matches (.init base dq bs)) : bs.length = sb.len := by
  rcases hM with ⟨_, hEq, hLen, _⟩; cases hEq; exact hLen

private def keysOf {α : Type} : List (Nat × α) → List Nat
  | [] => []
  | (k, _) :: rest => k :: keysOf rest

private theorem lookupNat_eq_none_of_keys {α : Type} {l : List (Nat × α)} {keys : List Nat} {k : Nat}
    (hSub : keysOf l ⊆ keys) (hNot : k ∉ keys) : lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    simp only [keysOf, List.cons_subset] at hSub
    simp only [lookupNat]
    have hne : o.beq k = false := by
      cases hEq : o.beq k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hEq ▸ hSub.1) hNot
    rw [hne]; exact ih hSub.2

private theorem symBuf_matches_cache16_eq {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {v v' : BitVec 128}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache16 off = some v) (hEq : v = v') :
    (bs.drop off).take 16 = leBytes128 v' := by
  have h := (hM.get_cache16 hLk).2.2; rw [val_encodeLE_w128_eq, hEq] at h; exact h

private theorem forall_mem_cons_iff {α : Type} {P : α → Prop} {x : α} {xs : List α} :
    (∀ p ∈ x :: xs, P p) ↔ P x ∧ ∀ p ∈ xs, P p := by
  simp [List.mem_cons]

private theorem val_decodeLE_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  rw [← val_encodeLE_w64_eq]; exact Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 v) rfl

/-- Load a 64-bit round constant from `rcBuf` (cell 1) at `rcPtr + BitVec.ofNat 64 (8 * r)` inside `BufFuncMReaches`. -/
private theorem bufFuncMReaches_load_rc64
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {addrVar : VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    {ab0 rcPtr : BitVec 64} {stack rcBytes : List (BitVec 8)} {r : Nat}
    (hr : r < 24) (hRcLen : rcBytes.length = 192)
    (hRcAt : (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    (hAddr : (envGet env addrVar).as64 = rcPtr + BitVec.ofNat 64 (8 * r))
    (hCont : BufFuncMReaches [.init ab0 .full stack, .init rcPtr .discarded rcBytes]
      (evalPromotedOps symAddr ab tls rest (.int .w64 (keccakRoundConstants.getD r 0#64) :: env) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches [.init ab0 .full stack, .init rcPtr .discarded rcBytes]
      (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs k)
      Q arm64BufRawSem := by
  dsimp only [evalPromotedOps]
  refine BufFuncMReachesAux.load_at (idx := 1) (c := .init rcPtr .discarded rcBytes)
    (v := .int .w64 (keccakRoundConstants.getD r 0#64)) rfl ?_ hCont
  rw [hAddr]
  have hR := BufCell.read_init_at rcPtr .discarded rcBytes (8 * r) .w64 (by omega) (by rw [hRcLen]; simp [MemW.bytes]; omega)
  simpa only [MemW.bytes, hRcAt, val_decodeLE_leBytes64] using hR

/-- Reusable 24-round `Keccak-f[1600]` `BufReaches` loop driver over `keccakRoundFrom`. -/
private theorem step_keccak24_buf
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bLoop bExit : BlockId} {rcPtr : BitVec 64} {rcBytes : List (BitVec 8)}
    (mkLoopArgs : Nat → KeccakState → KeccakState → List Val)
    (mkExitArgs : KeccakState → KeccakState → List Val)
    (Inv : Nat → KeccakState → KeccakState → List (BitVec 8) → Prop)
    (hStep : ∀ (r : Nat), r < 24 → ∀ (s0 s1 : KeccakState) (stack : List (BitVec 8)),
      Inv r s0 s1 stack →
      (∀ stack' : List (BitVec 8),
        Inv (r + 1) (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64)) stack' →
        if r < 23 then
          BufReaches pfn symAddr ab tls Stop bLoop
            (mkLoopArgs (r + 1) (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
                                (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64)))
            rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem
        else
          BufReaches pfn symAddr ab tls Stop bExit
            (mkExitArgs (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
                        (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64)))
            rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) →
      BufReaches pfn symAddr ab tls Stop bLoop (mkLoopArgs r s0 s1) rs
        [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem)
    {s0 s1 : KeccakState} {stack : List (BitVec 8)}
    (hInit : Inv 0 s0 s1 stack)
    (hExit : ∀ stack' : List (BitVec 8), Inv 24 (keccakF1600 s0) (keccakF1600 s1) stack' →
      BufReaches pfn symAddr ab tls Stop bExit (mkExitArgs (keccakF1600 s0) (keccakF1600 s1)) rs
        [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches pfn symAddr ab tls Stop bLoop (mkLoopArgs 0 s0 s1) rs
      [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  have hGen : ∀ (rem r : Nat), rem + r = 24 → 0 < rem →
      ∀ (a b : KeccakState) (st : List (BitVec 8)), Inv r a b st →
      (∀ st' : List (BitVec 8), Inv 24 (keccakRoundFrom r a) (keccakRoundFrom r b) st' →
        BufReaches pfn symAddr ab tls Stop bExit (mkExitArgs (keccakRoundFrom r a) (keccakRoundFrom r b)) rs
          [.init (ab 0) .full st', .init rcPtr .discarded rcBytes] arm64BufRawSem) →
      BufReaches pfn symAddr ab tls Stop bLoop (mkLoopArgs r a b) rs
        [.init (ab 0) .full st, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
    intro rem
    induction rem with
    | zero => intro _ _ h0; omega
    | succ rem' ih =>
      intro r hSum _ a b st hInv hEnd
      refine hStep r (by omega) a b st hInv fun st' hInv' => ?_
      rw [keccakRoundFrom_step (by omega) a, keccakRoundFrom_step (by omega) b] at hEnd
      cases rem' with
      | zero =>
        have hr23 : r = 23 := by omega
        subst hr23
        simp only [show ¬ (23 < 23) by decide, ↓reduceIte]
        rw [keccakRoundFrom_24, keccakRoundFrom_24] at hEnd
        exact hEnd st' hInv'
      | succ rem'' =>
        simp only [show r < 23 by omega, ↓reduceIte]
        exact ih (r + 1) (by omega) (by omega) _ _ st' hInv' hEnd
  exact hGen 24 0 rfl (by decide) s0 s1 stack hInit (by simpa [keccakRoundFrom_zero] using hExit)

/-- Generic 4-block Keccak round stepper (`b0 -> b1 -> b2[..rcIdx] -> load rc -> b2[rcIdx+1..] -> b3 condBr`). -/
private theorem bufReaches_keccak4_round
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {b0 b2 b3 tb eb : BlockId} {blk2 blk3 : V4Block}
    {rcIdx : Nat} {rcAddrVar : VarId} {b2NextArgs : List VarId}
    {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {sargs0 sargs2 senv2a senv2b senv3 : List SymVal}
    {sbufs0 sbufs2 sbufs2a sbufs2b sbufs3 : List SymBuf}
    {ab0 rcPtr : BitVec 64} {stack rcBytes : List (BitVec 8)} {r : Nat}
    (hr : r < 24) (hRcLen : rcBytes.length = 192)
    (hRcAt : (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64))
    (hBlk2 : fn.blocks[b2]? = some blk2) (hTerm2 : blk2.term = .br b3 b2NextArgs)
    (hSplit2 : blk2.ops = blk2.ops.take rcIdx ++ [.load .w64 rcAddrVar] ++ blk2.ops.drop (rcIdx + 1))
    (hBlk3 : fn.blocks[b3]? = some blk3) (hTerm3 : blk3.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ i sb, sbufs0[i]? = some sb → sb.base = symBases sbufs0 i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval (symBases sbufs0) = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval (symBases sbufs0) = .int .w64 (ab slot))
    (hChain01 : runBrChain fn symMap allocaMap 2 b0 sargs0 sbufs0 = some (b2, sargs2, sbufs2))
    (hStep2a : stepMlKemOpsFast symMap allocaMap (blk2.ops.take rcIdx) sargs2.reverse sbufs2 = some (senv2a, sbufs2a))
    (hRcAddr : (symEnvGet senv2a rcAddrVar).eval (symBases sbufs0) = .int .w64 (rcPtr + BitVec.ofNat 64 (8 * r)))
    (hStep2b : stepMlKemOpsFast symMap allocaMap (blk2.ops.drop (rcIdx + 1))
        (.val (.int .w64 (keccakRoundConstants.getD r 0#64)) :: senv2a) sbufs2a = some (senv2b, sbufs2b))
    (hStep3 : stepMlKemOpsFast symMap allocaMap blk3.ops (b2NextArgs.map (symEnvGet senv2b)).reverse sbufs2b = some (senv3, sbufs3))
    (hCond : (symEnvGet senv3 condVar).eval (symBases sbufs0) = .bool cond)
    (hMatch0 : SymBufsMatch sbufs0 [.init ab0 .full stack, .init rcPtr .discarded rcBytes])
    (hSb2a : ∀ m', SymBufsMatch sbufs2a m' → ∃ st', m' = [.init ab0 .full st', .init rcPtr .discarded rcBytes])
    (hNext : ∀ m', SymBufsMatch sbufs3 m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv3)).map (SymVal.eval (symBases sbufs0))) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv3)).map (SymVal.eval (symBases sbufs0))) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b0
      (sargs0.map (SymVal.eval (symBases sbufs0))) rs
      [.init ab0 .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  -- Extract bases preservation along runBrChain 2
  have hBases2 : ∀ i sb, sbufs2[i]? = some sb → sb.base = symBases sbufs0 i := by
    simp only [runBrChain, Option.bind_eq_some_iff] at hChain01
    rcases hChain01 with ⟨⟨b1, sargs1, sbufs1⟩, hS0, ⟨b2', sargs2', sbufs2'⟩, hS1, hEnd⟩
    cases hEnd
    dsimp only [stepBlockBrFast] at hS0 hS1
    cases hB0 : fn.blocks[b0]? with
    | none => simp [hB0] at hS0
    | some blk0 =>
      rw [hB0] at hS0; dsimp only at hS0; cases hT0 : blk0.term with
      | br _ _ =>
        rw [hT0] at hS0; simp only [Option.map_eq_some_iff] at hS0
        rcases hS0 with ⟨⟨_, sb1⟩, hO0, hE0⟩; cases hE0
        have hB1' := stepMlKemOpsFast_preserves_bases hO0 hBases
        cases hB1 : fn.blocks[b1]? with
        | none => simp [hB1] at hS1
        | some blk1 =>
          rw [hB1] at hS1; dsimp only at hS1; cases hT1 : blk1.term with
          | br _ _ =>
            rw [hT1] at hS1; simp only [Option.map_eq_some_iff] at hS1
            rcases hS1 with ⟨⟨_, sb2⟩, hO1, hE1⟩; cases hE1
            exact stepMlKemOpsFast_preserves_bases hO1 hB1'
          | _ => simp [hT1] at hS1
      | _ => simp [hT0] at hS0
  have hBases2a := stepMlKemOpsFast_preserves_bases hStep2a hBases2
  have hBases2b := stepMlKemOpsFast_preserves_bases hStep2b hBases2a
  refine bufReaches_runBrChain 2 hBases hSym hAlloca hChain01 hMatch0 fun m2 hM2 => ?_
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk2 (ops := blk2.ops.map .orig)
    (by simp [promoteBlock, promoteOps_empty]) ?_
  rw [hSplit2, List.map_append, List.map_append, List.append_assoc, ← List.map_reverse]
  refine bufFuncMReaches_of_stepMlKemOpsFast hBases2 hSym hAlloca hStep2a hM2 fun m2a hM2a => ?_
  obtain ⟨st2a, hM2aEq⟩ := hSb2a m2a hM2a
  subst hM2aEq
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine bufFuncMReaches_load_rc64 hr hRcLen hRcAt ?_ ?_
  · rw [envGet_map_symVal, hRcAddr]
  · have hApp : (blk2.ops.drop (rcIdx + 1)).map PromotedOp.orig =
        (blk2.ops.drop (rcIdx + 1)).map PromotedOp.orig ++ [] := (List.append_nil _).symm
    have hCons : Val.int .w64 (keccakRoundConstants.getD r 0#64) ::
        senv2a.map (SymVal.eval (symBases sbufs0)) =
        (.val (.int .w64 (keccakRoundConstants.getD r 0#64)) :: senv2a).map (SymVal.eval (symBases sbufs0)) := rfl
    rw [hApp, hCons]
    refine bufFuncMReaches_of_stepMlKemOpsFast hBases2a hSym hAlloca hStep2b hM2a fun m2b hM2b => ?_
    simp only [evalPromotedOps, hTerm2, evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal]
    refine BufFuncMReachesAux.ret ?_
    exact bufReaches_condBr_of_stepMlKemOpsFast hBlk3 hTerm3 hBases2b hSym hAlloca hStep3 hCond hM2b hNext

private theorem bufReaches_keccak_args_subseq
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {m : BufMem}
    {tb eb : BlockId} {senv : List SymVal} {bases : Nat → BitVec 64}
    {tArgs eArgs : List VarId} {idxMap : List Nat} {tExpect eExpect : List Val} {cond : Bool}
    (hSub : eArgs = idxMap.map (fun i => tArgs.getD i 0))
    (hExpectSub : eExpect = idxMap.map (fun i => tExpect.getD i (.int .w64 0#64)))
    (hLen : ∀ i ∈ idxMap, i < tArgs.length)
    (hLoop : (tArgs.map (symEnvGet senv)).map (SymVal.eval bases) = tExpect)
    (hCont : if cond then BufReaches pfn symAddr ab tls Stop tb tExpect rs m arm64BufRawSem
             else BufReaches pfn symAddr ab tls Stop eb eExpect rs m arm64BufRawSem) :
    if cond then BufReaches pfn symAddr ab tls Stop tb ((tArgs.map (symEnvGet senv)).map (SymVal.eval bases)) rs m arm64BufRawSem
    else BufReaches pfn symAddr ab tls Stop eb ((eArgs.map (symEnvGet senv)).map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hExit : (eArgs.map (symEnvGet senv)).map (SymVal.eval bases) = eExpect := by
    rw [hSub, hExpectSub, List.map_map, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' := hLen i hi
    have hEqI := congrArg (fun l => l.getD i (.int .w64 0#64)) hLoop
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, hi'] using hEqI
  rw [hLoop, hExit]; exact hCont

private theorem simdUsra2d_simdShl2d_eq_rotl (v : BitVec 128) (r s : Nat)
    (h : 0 < r ∧ r < 64 ∧ s = 64 - r) :
    SimdEval.simdUsra2d (SimdEval.simdShl2d v r) v s = rotl64_2d v r := by
  rcases h with ⟨h1, h2, rfl⟩
  exact simdUsra2d_simdShl2d_eq_rotl64_2d v h1 h2

/-- Close a single `BitVec 128` Keccak-f[1600] round lane equality `lhs = dualLane (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) k`. -/
local macro "close_keccak_lane_v5" : tactic =>
  `(tactic| (
    simp (discharger := decide) only [Nat.reduceSub, Nat.reduceDiv,
      simdUsra2d_simdAdd2d_self_eq_rotl64_2d_1,
      simdUsra2d_simdShl2d_eq_rotl]
    apply ext_lane64_all; intro i
    simp only [lane64_dualLane_sel, selKeccak_round,
      lane64_xor, lane64_and, lane64_not, lane64_or,
      lane64_dup2x64, lane64_rotl64_2d, BitVec.or_self, bv64_rot0,
      rot64_1, rot64_2, rot64_3, rot64_6, rot64_8, rot64_10, rot64_14, rot64_15,
      rot64_18, rot64_20, rot64_21, rot64_25, rot64_27, rot64_28, rot64_36, rot64_39,
      rot64_41, rot64_43, rot64_44, rot64_45, rot64_55, rot64_56, rot64_61, rot64_62,
      keccakF1600Round_getD_0, keccakF1600Round_getD_1, keccakF1600Round_getD_2,
      keccakF1600Round_getD_3, keccakF1600Round_getD_4, keccakF1600Round_getD_5,
      keccakF1600Round_getD_6, keccakF1600Round_getD_7, keccakF1600Round_getD_8,
      keccakF1600Round_getD_9, keccakF1600Round_getD_10, keccakF1600Round_getD_11,
      keccakF1600Round_getD_12, keccakF1600Round_getD_13, keccakF1600Round_getD_14,
      keccakF1600Round_getD_15, keccakF1600Round_getD_16, keccakF1600Round_getD_17,
      keccakF1600Round_getD_18, keccakF1600Round_getD_19, keccakF1600Round_getD_20,
      keccakF1600Round_getD_21, keccakF1600Round_getD_22, keccakF1600Round_getD_23,
      keccakF1600Round_getD_24]
    simp only [getD_eq_kLane]
    keccak_ac_close))

private theorem keccak_cond_eval (r : Nat) (hr : r < 24) :
    ((!(BitVec.ofNat 64 (8 * r) + 8#64 - 192#64 == 0#64)) : Bool) = decide (r < 23) := by
  have hAll : ∀ i : Fin 24,
      ((!(BitVec.ofNat 64 (8 * i.1) + 8#64 - 192#64 == 0#64)) : Bool) = decide (i.1 < 23) := by
    decide
  exact hAll ⟨r, hr⟩

/-! ## 3. All 8 Inlined NEON Keccak-f[1600] 24-Round Loops (`L1..L8`) -/

private inductive LoopSlot where
  | sc (i : Nat) | ctr | lane (k : Nat)

private structure KeccakLoopCfg where
  b0 : BlockId
  b2 : BlockId
  b3 : BlockId
  eb : BlockId
  rcIdx : Nat
  rcAddrVar : VarId
  slots : List LoopSlot
  exitIdx : List Nat
  spills : List (Nat × Nat)
  exitSpills : List (Nat × Nat)
  clobbers : List Nat

private def mkLoopSargs (cfg : KeccakLoopCfg) (sc : List (BitVec 64)) (r : Nat) (st : Nat → BitVec 128) : List SymVal :=
  cfg.slots.map fun
    | .sc i   => .val (.int .w64 (sc.getD i 0#64))
    | .ctr    => .val (.int .w64 (BitVec.ofNat 64 (8 * r)))
    | .lane k => .val (.v128 (st k))

private def mkLoopExitSargs (cfg : KeccakLoopCfg) (sc : List (BitVec 64)) (st : Nat → BitVec 128) : List SymVal :=
  cfg.exitIdx.map fun i => (mkLoopSargs cfg sc 0 st).getD i (.val (.int .w64 0#64))

private def mkLoopSpills : List (Nat × Nat) → (Nat → BitVec 128) → List (Nat × BitVec 128)
  | [], _ => []
  | (off, lane) :: rest, st => (off, st lane) :: mkLoopSpills rest st

private theorem mkLoopSpills_mem {sp : List (Nat × Nat)} {st : Nat → BitVec 128} {off : Nat} {v : BitVec 128}
    (h : lookupNat (mkLoopSpills sp st) off = some v) :
    ∃ lane, (off, lane) ∈ sp ∧ v = st lane := by
  induction sp with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨o, l⟩
    simp only [mkLoopSpills, lookupNat] at h
    split at h
    · rename_i heq; simp only [Nat.beq_eq] at heq; cases h; subst heq; exact ⟨l, List.mem_cons_self, rfl⟩
    · obtain ⟨lane, hm, hv⟩ := ih h; exact ⟨lane, List.mem_cons_of_mem _ hm, hv⟩

private def alloca0Map : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none
private def emptySymMap : SymId → Option SymVal := fun _ => none
private def sc9 : List LoopSlot := [.sc 0, .sc 1, .sc 2, .sc 3, .sc 4, .sc 5, .sc 6, .sc 7, .sc 8]
private def lanesOf (ls : List Nat) : List LoopSlot := ls.map .lane

private def KeccakLoop24Stmt (cfg : KeccakLoopCfg) : Prop :=
  ∀ {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {sc : List (BitVec 64)} {rcBytes stack : List (BitVec 8)} {s0 s1 : KeccakState},
    rcBytes.length = 192 →
    (∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64)) →
    stack.length = 16896 →
    (∀ p ∈ cfg.spills, (stack.drop p.1).take 16 = leBytes128 (dualLane s0 s1 p.2)) →
    (∀ stack' : List (BitVec 8), stack'.length = 16896 →
      (∀ p ∈ cfg.exitSpills,
        (stack'.drop p.1).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) p.2)) →
      (∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ cfg.clobbers →
        (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop cfg.eb
        ((mkLoopExitSargs cfg sc (dualLane (keccakF1600 s0) (keccakF1600 s1))).map (SymVal.eval fun _ => 0#64))
        rs [.init (ab 0) .full stack', .init (sc.getD 1 0#64) .discarded rcBytes] arm64BufRawSem) →
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop cfg.b0
      ((mkLoopSargs cfg sc 0 (dualLane s0 s1)).map (SymVal.eval fun _ => 0#64))
      rs [.init (ab 0) .full stack, .init (sc.getD 1 0#64) .discarded rcBytes] arm64BufRawSem

private def encaps1BlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5Encaps1_l1.blocks

private theorem encaps1BlkTree_get? (bid : BlockId) :
    encaps1BlkTree.get? bid = mlkemV5Encaps1_l1.blocks[bid]? :=
  MlKemV5SymEngine.get?_idxTreeOfList mlkemV5Encaps1_l1.blocks bid

private inductive EChunkEnv (α : Type) where
  | c0 (rest : List (α × α × α × α × α × α × α × α))
  | c1 (a0 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c2 (a0 a1 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c3 (a0 a1 a2 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c4 (a0 a1 a2 a3 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c5 (a0 a1 a2 a3 a4 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (rest : List (α × α × α × α × α × α × α × α))

private def EChunkEnv.push {α : Type} (v : α) : EChunkEnv α → EChunkEnv α
  | .c0 rest => .c1 v rest
  | .c1 a0 rest => .c2 v a0 rest
  | .c2 a0 a1 rest => .c3 v a0 a1 rest
  | .c3 a0 a1 a2 rest => .c4 v a0 a1 a2 rest
  | .c4 a0 a1 a2 a3 rest => .c5 v a0 a1 a2 a3 rest
  | .c5 a0 a1 a2 a3 a4 rest => .c6 v a0 a1 a2 a3 a4 rest
  | .c6 a0 a1 a2 a3 a4 a5 rest => .c7 v a0 a1 a2 a3 a4 a5 rest
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest => .c0 ((v, a0, a1, a2, a3, a4, a5, a6) :: rest)

private def EChunkEnv.ofArgs {α : Type} (args : List α) : EChunkEnv α :=
  args.foldl (fun ce v => ce.push v) (.c0 [])

private def EChunkEnv.getBlocks {α : Type} (d : α) :
    List (α × α × α × α × α × α × α × α) → Nat → Nat → α
  | [], _, _ => d
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest, q, r =>
      match q with
      | 0 => match r with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7
      | q' + 1 => EChunkEnv.getBlocks d rest q' r

private def EChunkEnv.getD {α : Type} (d : α) : EChunkEnv α → Nat → α
  | .c0 rest, i => EChunkEnv.getBlocks d rest (i / 8) (i % 8)
  | .c1 a0 rest, i =>
      match i with | 0 => a0 | i' + 1 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c2 a0 a1 rest, i =>
      match i with | 0 => a0 | 1 => a1 | i' + 2 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c3 a0 a1 a2 rest, i =>
      match i with | 0 => a0 | 1 => a1 | 2 => a2 | i' + 3 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c4 a0 a1 a2 a3 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
      | i' + 4 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c5 a0 a1 a2 a3 a4 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
      | i' + 5 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c6 a0 a1 a2 a3 a4 a5 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
      | i' + 6 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6
      | i' + 7 => EChunkEnv.getBlocks d rest (i' / 8) (i' % 8)

private def EChunkEnv.toBlocks {α : Type} : List (α × α × α × α × α × α × α × α) → List α
  | [] => []
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest =>
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: EChunkEnv.toBlocks rest

private def EChunkEnv.toList {α : Type} : EChunkEnv α → List α
  | .c0 rest => EChunkEnv.toBlocks rest
  | .c1 a0 rest => a0 :: EChunkEnv.toBlocks rest
  | .c2 a0 a1 rest => a0 :: a1 :: EChunkEnv.toBlocks rest
  | .c3 a0 a1 a2 rest => a0 :: a1 :: a2 :: EChunkEnv.toBlocks rest
  | .c4 a0 a1 a2 a3 rest => a0 :: a1 :: a2 :: a3 :: EChunkEnv.toBlocks rest
  | .c5 a0 a1 a2 a3 a4 rest => a0 :: a1 :: a2 :: a3 :: a4 :: EChunkEnv.toBlocks rest
  | .c6 a0 a1 a2 a3 a4 a5 rest => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: EChunkEnv.toBlocks rest
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: EChunkEnv.toBlocks rest

private theorem EChunkEnv.toList_push {α : Type} (v : α) (ce : EChunkEnv α) :
    (ce.push v).toList = v :: ce.toList := by
  cases ce <;> rfl

private theorem EChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (EChunkEnv.ofArgs args).toList = args.reverse := by
  suffices ∀ (xs : List α) (ce : EChunkEnv α),
      (xs.foldl (fun c v => c.push v) ce).toList = xs.reverse ++ ce.toList by
    simpa [EChunkEnv.ofArgs, EChunkEnv.toList, EChunkEnv.toBlocks] using this args (.c0 [])
  intro xs
  induction xs with
  | nil => intro ce; rfl
  | cons x xs ih =>
      intro ce
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [ih (ce.push x), EChunkEnv.toList_push]

private theorem EChunkEnv.getBlocks_eq {α : Type} (d : α) :
    ∀ (rest : List (α × α × α × α × α × α × α × α)) (i : Nat),
      EChunkEnv.getBlocks d rest (i / 8) (i % 8) = (EChunkEnv.toBlocks rest).getD i d
  | [], i => by simp [EChunkEnv.getBlocks, EChunkEnv.toBlocks]
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest, i => by
      by_cases hi : i < 8
      · have hq : i / 8 = 0 := Nat.div_eq_of_lt hi
        have hr : i % 8 = i := Nat.mod_eq_of_lt hi
        rw [hq, hr]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · have hge : 8 ≤ i := Nat.le_of_not_lt hi
        have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
        have hmod : i % 8 = (i - 8) % 8 := by omega
        rw [hdiv, hmod]
        simp only [EChunkEnv.getBlocks, EChunkEnv.toBlocks]
        rw [EChunkEnv.getBlocks_eq d rest (i - 8)]
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 8 := ⟨i - 8, by omega⟩
        simp [List.getD]

private theorem EChunkEnv.getD_eq_toList {α : Type} (d : α) (ce : EChunkEnv α) (i : Nat) :
    ce.getD d i = ce.toList.getD i d := by
  cases ce with
  | c0 rest => exact EChunkEnv.getBlocks_eq d rest i
  | c1 a0 rest =>
      cases i with
      | zero => rfl
      | succ i' => exact EChunkEnv.getBlocks_eq d rest i'
  | c2 a0 a1 rest =>
      match i with
      | 0 | 1 => rfl
      | i' + 2 => exact EChunkEnv.getBlocks_eq d rest i'
  | c3 a0 a1 a2 rest =>
      match i with
      | 0 | 1 | 2 => rfl
      | i' + 3 => exact EChunkEnv.getBlocks_eq d rest i'
  | c4 a0 a1 a2 a3 rest =>
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | i' + 4 => exact EChunkEnv.getBlocks_eq d rest i'
  | c5 a0 a1 a2 a3 a4 rest =>
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | i' + 5 => exact EChunkEnv.getBlocks_eq d rest i'
  | c6 a0 a1 a2 a3 a4 a5 rest =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i' + 6 => exact EChunkEnv.getBlocks_eq d rest i'
  | c7 a0 a1 a2 a3 a4 a5 a6 rest =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | i' + 7 => exact EChunkEnv.getBlocks_eq d rest i'

private def LoopSlot.toKParamDesc : LoopSlot → KeccakNeonPermute.KParamDesc
  | .sc 1 => .rcBase
  | .sc i => .pass i
  | .ctr => .rcOff
  | .lane k => .lane k

private def LoopSlot.toKExitDesc : LoopSlot → KeccakNeonPermute.KExitDesc
  | .sc 1 => .rcBase
  | .sc i => .pass i
  | .ctr => .pass 15
  | .lane k => .lane k

private def KeccakLoopCfg.exitSlots (cfg : KeccakLoopCfg) : List LoopSlot :=
  cfg.exitIdx.map fun i => cfg.slots.getD i (.sc 0)

private def KeccakLoopCfg.toFlatCfg (cfg : KeccakLoopCfg) : MlKemV5RejKeccak.KeccakLoopCfg :=
  MlKemV5RejKeccak.KeccakLoopCfg.ofSpills
    (cfg.slots.map LoopSlot.toKParamDesc)
    cfg.spills cfg.exitSpills cfg.clobbers
    (cfg.exitSlots.map LoopSlot.toKExitDesc)

private def noDupNatE : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNatE xs

private def checkEncaps1KeccakLoop (cfg : KeccakLoopCfg) : Bool :=
  cfg.slots.all (fun | .sc i => i < 16 | _ => true) &&
  cfg.exitIdx.all (fun i => i < cfg.slots.length) &&
  cfg.exitSlots.all (fun | .sc i => i < 16 | .ctr => false | _ => true) &&
  cfg.spills.all (fun p => p.1 + 16 ≤ 16896 && cfg.clobbers.contains p.1) &&
  cfg.exitSpills.all (fun p => p.1 + 16 ≤ 16896 && cfg.clobbers.contains p.1) &&
  noDupNatE (cfg.spills.map Prod.fst) &&
  noDupNatE (cfg.exitSpills.map Prod.fst) &&
  cfg.clobbers.all (fun o => o % 16 == 0) &&
  (cfg.toFlatCfg.slots.map Prod.fst == cfg.clobbers) &&
  MlKemV5RejKeccak.checkKeccak24Flat mlkemV5Encaps1_l1 cfg.b0 cfg.eb 16896 cfg.toFlatCfg

private theorem list_find?_eq_some_of_nodupE {l : List (Nat × Nat)} {a b : Nat}
    (hNd : noDupNatE (l.map Prod.fst) = true) (hMem : (a, b) ∈ l) :
    l.find? (fun p => p.1 == a) = some (a, b) := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨x, y⟩
      simp only [List.map_cons, noDupNatE, Bool.and_eq_true, Bool.not_eq_true'] at hNd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hMem with hEq | hInTl
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
      · have hNe : x ≠ a := by
          intro h; subst h
          have hC : (tl.map Prod.fst).contains x = true :=
            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(x, b), hInTl, rfl⟩)
          rw [hNd.1] at hC; cases hC
        simp only [beq_eq_false_iff_ne.mpr hNe]
        exact ih hNd.2 hInTl

private theorem rcBytes_eq_keccakRcAtom {rcBytes : List (BitVec 8)}
    (hLen : rcBytes.length = 192)
    (hAll : ∀ r < 24, (rcBytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64)) :
    rcBytes = KeccakNeonDefs.keccakRcAtom.bytes := by
  have hAtomLen : KeccakNeonDefs.keccakRcAtom.bytes.length = 192 :=
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.keccakRcAtom_bytes_len
  refine List.ext_getElem (hLen.trans hAtomLen.symm) fun i hi1 hi2 => ?_
  have hr : i / 8 < 24 := by omega
  have hEq := (hAll (i / 8) hr).trans
    (SampleNttLoopDefs.keccakRcAtom_slice_eq_leBytes64 hr).symm
  have hGet := congrArg (fun l => l[i % 8]?) hEq
  have hm : i % 8 < 8 := by omega
  simp only [List.getElem?_take, hm, ↓reduceIte, List.getElem?_drop,
    show 8 * (i / 8) + i % 8 = i by omega,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.some.injEq] at hGet
  exact hGet

private theorem getD_range16_map (sc : List (BitVec 64)) (i : Nat) (hi : i < 16) :
    ((List.range 16).map fun j => Val.int .w64 (sc.getD j 0#64)).getD i (.int .w64 0#64) =
      Val.int .w64 (sc.getD i 0#64) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem evalLoopParams_of_loopSlots (ab0 : BitVec 64) (sc : List (BitVec 64))
    (s0 s1 : KeccakState) :
    ∀ (slots : List LoopSlot),
      slots.all (fun | .sc i => i < 16 | _ => true) = true →
      KeccakNeonPermute.evalLoopParams ab0 s0 s1 (sc.getD 1 0#64) 0#64
        ((List.range 16).map fun i => Val.int .w64 (sc.getD i 0#64))
        (slots.map LoopSlot.toKParamDesc) =
      (slots.map fun
        | .sc i => SymVal.val (.int .w64 (sc.getD i 0#64))
        | .ctr => SymVal.val (.int .w64 (BitVec.ofNat 64 (8 * 0)))
        | .lane k => SymVal.val (.v128 (dualLane s0 s1 k))).map (SymVal.eval fun _ => 0#64)
  | [], _ => rfl
  | sl :: rest, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      have hTail := evalLoopParams_of_loopSlots ab0 sc s0 s1 rest hAll.2
      rw [List.map_cons, List.map_cons, List.map_cons]
      cases sl with
      | ctr => simp only [LoopSlot.toKParamDesc, KeccakNeonPermute.evalLoopParams, SymVal.eval, hTail]
      | lane k => simp only [LoopSlot.toKParamDesc, KeccakNeonPermute.evalLoopParams, SymVal.eval, hTail]
      | sc i =>
          have hi : i < 16 := by simpa using hAll.1
          match i, hi with
          | 1, _ => simp only [LoopSlot.toKParamDesc, KeccakNeonPermute.evalLoopParams, SymVal.eval, hTail]
          | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
          | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
              simp only [LoopSlot.toKParamDesc, KeccakNeonPermute.evalLoopParams, SymVal.eval, hTail,
                getD_range16_map sc _ (by omega)]

private theorem evalLoopExitArgs_of_loopSlots (ab0 : BitVec 64) (sc : List (BitVec 64))
    (s0 s1 : KeccakState) :
    ∀ (slots : List LoopSlot),
      slots.all (fun | .sc i => i < 16 | .ctr => false | _ => true) = true →
      KeccakNeonPermute.evalLoopExitArgs ab0 s0 s1 (sc.getD 1 0#64)
        ((List.range 16).map fun i => Val.int .w64 (sc.getD i 0#64))
        (slots.map LoopSlot.toKExitDesc) =
      (slots.map fun
        | .sc i => SymVal.val (.int .w64 (sc.getD i 0#64))
        | .ctr => SymVal.val (.int .w64 (BitVec.ofNat 64 (8 * 0)))
        | .lane k => SymVal.val (.v128 (dualLane s0 s1 k))).map (SymVal.eval fun _ => 0#64)
  | [], _ => rfl
  | sl :: rest, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      have hTail := evalLoopExitArgs_of_loopSlots ab0 sc s0 s1 rest hAll.2
      rw [List.map_cons, List.map_cons, List.map_cons]
      cases sl with
      | ctr => simp at hAll
      | lane k => simp only [LoopSlot.toKExitDesc, KeccakNeonPermute.evalLoopExitArgs, SymVal.eval, hTail]
      | sc i =>
          have hi : i < 16 := by simpa using hAll.1
          match i, hi with
          | 1, _ => simp only [LoopSlot.toKExitDesc, KeccakNeonPermute.evalLoopExitArgs, SymVal.eval, hTail]
          | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
          | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
              simp only [LoopSlot.toKExitDesc, KeccakNeonPermute.evalLoopExitArgs, SymVal.eval, hTail,
                getD_range16_map sc _ (by omega)]

private theorem mkLoopExitSargs_eq_exitSlots (cfg : KeccakLoopCfg) (sc : List (BitVec 64))
    (st : Nat → BitVec 128) (hIdx : cfg.exitIdx.all (fun i => i < cfg.slots.length) = true) :
    mkLoopExitSargs cfg sc st =
      cfg.exitSlots.map fun
        | .sc i => .val (.int .w64 (sc.getD i 0#64))
        | .ctr => .val (.int .w64 (BitVec.ofNat 64 (8 * 0)))
        | .lane k => .val (.v128 (st k)) := by
  unfold mkLoopExitSargs KeccakLoopCfg.exitSlots mkLoopSargs
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hLt : i < cfg.slots.length := by
    have := List.all_eq_true.mp hIdx i hi
    simpa using this
  simp only [Function.comp_def, List.getD, List.getElem?_map, List.getElem?_eq_getElem hLt,
    Option.map_some, Option.getD_some]

private theorem keccakLoop24Stmt_of_check (cfg : KeccakLoopCfg)
    (hchk : checkEncaps1KeccakLoop cfg = true) :
    KeccakLoop24Stmt cfg := by
  unfold checkEncaps1KeccakLoop at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInSc, hExIdx⟩, hExSc⟩, hSpAll⟩, hExSpAll⟩, hSpNd⟩, hExSpNd⟩, hClob16⟩, hSlotsW⟩, hFlat⟩
  intro symAddr ab tls Stop rs sc rcBytes stack s0 s1 hRcLen hRcAll hStLen hSp hCont
  have hRcEq := rcBytes_eq_keccakRcAtom hRcLen hRcAll
  subst hRcEq
  have hInEq :
      KeccakNeonPermute.evalLoopParams (ab 0) s0 s1 (sc.getD 1 0#64) 0#64
        ((List.range 16).map fun i => Val.int .w64 (sc.getD i 0#64))
        cfg.toFlatCfg.params =
      (mkLoopSargs cfg sc 0 (dualLane s0 s1)).map (SymVal.eval fun _ => 0#64) :=
    evalLoopParams_of_loopSlots (ab 0) sc s0 s1 cfg.slots hInSc
  rw [← hInEq]
  refine MlKemV5RejKeccak.bufReaches_keccak24_of_check cfg.toFlatCfg hFlat (stkIdx := 0) (rcIdx := 1)
    (by decide) (by decide) hStLen ?_ rfl rfl ?_
  · intro p hp k hk
    simp only [MlKemV5RejKeccak.KeccakLoopCfg.inSlots, KeccakLoopCfg.toFlatCfg,
      MlKemV5RejKeccak.KeccakLoopCfg.ofSpills, List.mem_map] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, ⟨o', ho', hEq⟩, rfl⟩
    cases hEq
    dsimp only at hk
    rw [Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨o1, l1⟩, hFind, rfl⟩
    have hMemIn : (o1, l1) ∈ cfg.spills := List.mem_of_find?_eq_some hFind
    have hCond := List.find?_some hFind
    simp only [beq_iff_eq] at hCond; subst hCond
    have hBnd := List.all_eq_true.mp hSpAll (o1, l1) hMemIn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64)] using hSp (o1, l1) hMemIn
  · intro stack' hLen' hOutSlots hOutPres
    have hExEq :
        KeccakNeonPermute.evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) (sc.getD 1 0#64)
          ((List.range 16).map fun i => Val.int .w64 (sc.getD i 0#64))
          cfg.toFlatCfg.exitArgs =
        (mkLoopExitSargs cfg sc (dualLane (keccakF1600 s0) (keccakF1600 s1))).map (SymVal.eval fun _ => 0#64) := by
      rw [mkLoopExitSargs_eq_exitSlots cfg sc _ hExIdx]
      exact evalLoopExitArgs_of_loopSlots (ab 0) sc (keccakF1600 s0) (keccakF1600 s1) cfg.exitSlots hExSc
    rw [hExEq]
    refine hCont stack' hLen' ?_ ?_
    · intro p hp
      have hBnd := List.all_eq_true.mp hExSpAll p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hBnd
      have hInAll : p.1 ∈ (cfg.clobbers ++ cfg.spills.map Prod.fst ++ cfg.exitSpills.map Prod.fst).eraseDups := by
        rw [List.mem_eraseDups]; exact List.mem_append_left _ (List.mem_append_left _ hBnd.2)
      have hFind : cfg.exitSpills.find? (fun q => q.1 == p.1) = some (p.1, p.2) :=
        list_find?_eq_some_of_nodupE hExSpNd hp
      have hInOut : (BitVec.ofNat 64 p.1, some p.2) ∈ cfg.toFlatCfg.outSlots := by
        simp only [MlKemV5RejKeccak.KeccakLoopCfg.outSlots, KeccakLoopCfg.toFlatCfg,
          MlKemV5RejKeccak.KeccakLoopCfg.ofSpills, List.mem_map]
        exact ⟨(p.1, (cfg.spills.find? fun q => q.1 == p.1).map Prod.snd, some p.2),
          ⟨p.1, hInAll, by simp [hFind]⟩, rfl⟩
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.1 < 2 ^ 64)] using
        hOutSlots _ hInOut p.2 rfl
    · intro k hk hNotClob
      refine List.ext_getElem (by simp [hLen', hStLen]) fun j hj1 hj2 => ?_
      have hj : j < 16 := by simp [hLen'] at hj1; omega
      have hByte : stack'[16 * k + j]? = stack[16 * k + j]? := by
        refine hOutPres (16 * k + j) fun o ho => ?_
        rw [hSlotsW] at ho
        have hMod : o % 16 = 0 := by
          have := List.all_eq_true.mp hClob16 o ho
          simpa using this
        have hNe : o ≠ 16 * k := fun h => hNotClob (h ▸ ho)
        omega
      simp only [List.getElem_take, List.getElem_drop]
      have h1 : stack'[16 * k + j]? = some stack'[16 * k + j] := List.getElem?_eq_getElem (by omega)
      have h2 : stack[16 * k + j]? = some stack[16 * k + j] := List.getElem?_eq_getElem (by omega)
      rw [h1, h2] at hByte
      exact Option.some.inj hByte

private def cfgL1 : KeccakLoopCfg :=
  { b0 := 9, b2 := 11, b3 := 12, eb := 13, rcIdx := 48, rcAddrVar := 55,
    slots := sc9 ++ [.lane 0, .ctr, .sc 9, .sc 10] ++ lanesOf [17, 19, 3, 18, 11, 13, 14, 10, 23, 24, 5, 22, 6, 21, 20, 12, 16, 1, 2, 15],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
    spills := [(1536, 7), (1776, 8), (1808, 9), (1872, 4)],
    exitSpills := [(1536, 7), (1776, 8), (1808, 9), (1872, 4)],
    clobbers := [1504, 1536, 1552, 1776, 1808, 1872, 1904, 2160, 2192, 2208] }

private def cfgL2 : KeccakLoopCfg :=
  { b0 := 14, b2 := 16, b3 := 17, eb := 18, rcIdx := 54, rcAddrVar := 60,
    slots := sc9 ++ [.ctr, .sc 9, .sc 10] ++ lanesOf [15, 3, 14, 12, 16, 7, 9, 0, 5, 23, 24, 20, 17, 11, 21, 8, 13, 1, 2, 18, 19, 6, 22, 10],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35],
    spills := [(1744, 4)],
    exitSpills := [(1296, 1), (1312, 6), (1744, 4), (2176, 2)],
    clobbers := [1296, 1312, 1424, 1440, 1456, 1472, 1488, 1744, 2176, 2208] }

private def cfgL3 : KeccakLoopCfg :=
  { b0 := 19, b2 := 21, b3 := 22, eb := 23, rcIdx := 64, rcAddrVar := 69,
    slots := sc9 ++ [.ctr, .sc 9, .sc 10] ++ lanesOf [10, 13, 6, 14, 11, 9, 20, 5, 22, 21, 16, 19, 7, 17, 12, 1, 2, 0, 18, 23, 24, 15],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33],
    spills := [(1520, 3), (1840, 8), (1856, 4)],
    exitSpills := [(1264, 1), (1280, 2), (1520, 3), (1840, 8), (1856, 4)],
    clobbers := [1264, 1280, 1344, 1360, 1376, 1392, 1408, 1520, 1840, 1856, 1904, 2192] }

private def cfgL4 : KeccakLoopCfg :=
  { b0 := 24, b2 := 26, b3 := 27, eb := 28, rcIdx := 53, rcAddrVar := 59,
    slots := sc9 ++ [.ctr, .sc 9, .sc 10] ++ lanesOf [8, 2, 6, 10, 5, 22, 21, 4, 16, 18, 20, 17, 12, 3, 19, 0, 23, 24, 9, 13, 11],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
    spills := [(1680, 1), (1824, 15), (1888, 7), (2144, 14)],
    exitSpills := [(1680, 1), (1824, 15), (1888, 7), (2144, 14)],
    clobbers := [1680, 1696, 1824, 1888, 1904, 2016, 2096, 2112, 2128, 2144, 2160, 2192] }

private def cfgL5 : KeccakLoopCfg :=
  { b0 := 29, b2 := 31, b3 := 32, eb := 33, rcIdx := 47, rcAddrVar := 56,
    slots := sc9 ++ [.ctr, .sc 9, .sc 10] ++ lanesOf [6, 24, 21, 1, 13, 9, 20, 0, 5, 17, 19, 14, 16, 11, 2, 15, 18, 10, 12, 22, 4],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
    spills := [(1328, 3), (1712, 7), (1728, 8), (2208, 23)],
    exitSpills := [(1328, 3), (1712, 7), (1728, 8), (2208, 23)],
    clobbers := [1200, 1216, 1232, 1248, 1328, 1712, 1728, 2032, 2048, 2064, 2080, 2208] }

private def cfgL6 : KeccakLoopCfg :=
  { b0 := 34, b2 := 36, b3 := 37, eb := 38, rcIdx := 48, rcAddrVar := 54,
    slots := sc9 ++ [.ctr, .sc 9, .sc 10] ++ lanesOf [20, 4, 24, 21, 17, 15, 16, 14, 11, 18, 19, 12, 0, 2, 22, 9],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
    spills := [(1568, 10), (1584, 5), (1600, 6), (1616, 7), (1648, 13), (1664, 3), (1920, 8), (2000, 1), (2208, 23)],
    exitSpills := [(1568, 10), (1584, 5), (1600, 6), (1616, 7), (1648, 13), (1664, 3), (1920, 8), (2000, 1), (2208, 23)],
    clobbers := [1184, 1568, 1584, 1600, 1616, 1632, 1648, 1664, 1920, 1984, 2000, 2032, 2048, 2064, 2080, 2208] }

private def cfgL7 : KeccakLoopCfg :=
  { b0 := 89, b2 := 91, b3 := 92, eb := 93, rcIdx := 62, rcAddrVar := 58,
    slots := sc9 ++ [.sc 11, .sc 9, .sc 10] ++ lanesOf [22, 10, 17, 9, 20, 15, 1, 0, 23, 16, 13, 11, 19, 24, 7] ++ [.ctr] ++ lanesOf [21, 12, 6, 5, 14, 18, 8],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34],
    spills := [(2016, 2), (2128, 3), (2192, 4)],
    exitSpills := [(2016, 2), (2128, 3), (2192, 4)],
    clobbers := [1936, 1952, 1968, 2016, 2096, 2112, 2128, 2144, 2160, 2176, 2192] }

private def cfgL8 : KeccakLoopCfg :=
  { b0 := 95, b2 := 97, b3 := 98, eb := 99, rcIdx := 42, rcAddrVar := 40,
    slots := sc9 ++ [.sc 11, .sc 9, .sc 10] ++ lanesOf [19, 21, 5, 2, 10, 14, 4, 8, 0, 24, 17, 11, 16, 6, 1, 20, 7, 22, 15] ++ [.sc 12] ++ lanesOf [18, 3, 12, 13, 9] ++ [.sc 13, .ctr],
    exitIdx := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
    spills := [(2208, 23)],
    exitSpills := [(2000, 1), (2208, 23)],
    clobbers := [1920, 1984, 2000, 2032, 2048, 2064, 2080, 2176, 2208] }

private theorem keccakLoop1_chk : checkEncaps1KeccakLoop cfgL1 = true := by rfl_kernel
private theorem keccakLoop2_chk : checkEncaps1KeccakLoop cfgL2 = true := by rfl_kernel
private theorem keccakLoop3_chk : checkEncaps1KeccakLoop cfgL3 = true := by rfl_kernel
private theorem keccakLoop4_chk : checkEncaps1KeccakLoop cfgL4 = true := by rfl_kernel
private theorem keccakLoop5_chk : checkEncaps1KeccakLoop cfgL5 = true := by rfl_kernel
private theorem keccakLoop6_chk : checkEncaps1KeccakLoop cfgL6 = true := by rfl_kernel
private theorem keccakLoop7_chk : checkEncaps1KeccakLoop cfgL7 = true := by rfl_kernel
private theorem keccakLoop8_chk : checkEncaps1KeccakLoop cfgL8 = true := by rfl_kernel

private theorem keccakLoop1_ok : KeccakLoop24Stmt cfgL1 := keccakLoop24Stmt_of_check cfgL1 keccakLoop1_chk
private theorem keccakLoop2_ok : KeccakLoop24Stmt cfgL2 := keccakLoop24Stmt_of_check cfgL2 keccakLoop2_chk
private theorem keccakLoop3_ok : KeccakLoop24Stmt cfgL3 := keccakLoop24Stmt_of_check cfgL3 keccakLoop3_chk
private theorem keccakLoop4_ok : KeccakLoop24Stmt cfgL4 := keccakLoop24Stmt_of_check cfgL4 keccakLoop4_chk
private theorem keccakLoop5_ok : KeccakLoop24Stmt cfgL5 := keccakLoop24Stmt_of_check cfgL5 keccakLoop5_chk
private theorem keccakLoop6_ok : KeccakLoop24Stmt cfgL6 := keccakLoop24Stmt_of_check cfgL6 keccakLoop6_chk
private theorem keccakLoop7_ok : KeccakLoop24Stmt cfgL7 := keccakLoop24Stmt_of_check cfgL7 keccakLoop7_chk
private theorem keccakLoop8_ok : KeccakLoop24Stmt cfgL8 := keccakLoop24Stmt_of_check cfgL8 keccakLoop8_chk

/-! ## 4. Byte-Exact Patch-List Symbolic Stepper (`PatchSim`) & Squeeze Helpers -/

private def symValTy : SymVal → Ty | .val v => v.ty | _ => .int .w64

private theorem symValTy_eval (bases : Nat → BitVec 64) (sv : SymVal) :
    (sv.eval bases).ty = symValTy sv := by
  cases sv with
  | ptr _ off => cases off <;> rfl
  | _ => rfl

private theorem updateBytes_len (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_drop_take_eq (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  simp only [updateBytes]
  have hL : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      show (bs.take off).drop off = [] by rw [List.drop_eq_nil_iff]; omega, List.nil_append,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem updateBytes_drop_take_disjoint (bs patch : List (BitVec 8)) (po off n : Nat)
    (hP : po + patch.length ≤ bs.length)
    (hDisj : MlKemV5BufSim.disjointRange po patch.length off n = true) :
    ((updateBytes bs po patch).drop off).take n = (bs.drop off).take n := by
  simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
  simp only [updateBytes]
  rcases hDisj with hL | hR
  · have hLen1 : (bs.take po ++ patch).length = po + patch.length := by
      simp only [List.length_append, List.length_take]; omega
    rw [List.drop_append, show (bs.take po ++ patch).drop off = [] by rw [List.drop_eq_nil_iff]; omega,
        List.nil_append, List.drop_drop, hLen1, show po + patch.length + (off - (po + patch.length)) = off by omega]
  · have h1 : (bs.take po).length = po := by simp; omega
    rw [List.append_assoc, List.drop_append, List.take_append_of_le_length (by simp [h1]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private def applyPatches (ab0 : BitVec 64) : List (Nat × MemW × SymVal) → List (BitVec 8) → List (BitVec 8)
  | [], bs => bs
  | p :: rest, bs => updateBytes (applyPatches ab0 rest bs) p.1 (Val.encodeLE p.2.1 (p.2.2.eval fun _ => ab0))

private def patchRanges : List (Nat × MemW × SymVal) → List (Nat × Nat)
  | [] => []
  | (off, w, _) :: rest => (off, w.bytes) :: patchRanges rest

private def patchesBounded (ps : List (Nat × MemW × SymVal)) : Prop :=
  ∀ p ∈ ps, p.1 + p.2.1.bytes ≤ 16896 ∧ (symValTy p.2.2 = p.2.1.toTy)

private theorem applyPatches_len {ab0 : BitVec 64} {ps : List (Nat × MemW × SymVal)} {bs : List (BitVec 8)}
    (hLen : bs.length = 16896) (hB : patchesBounded ps) :
    (applyPatches ab0 ps bs).length = 16896 := by
  induction ps with
  | nil => exact hLen
  | cons p rest ih =>
    have hRest := ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))
    have hP := hB p List.mem_cons_self
    dsimp only [applyPatches]
    exact (updateBytes_len _ _ _ (by rw [Val.encodeLE_length, hRest]; exact hP.1)).trans hRest

private theorem applyPatches_disjoint {ab0 : BitVec 64} {ps : List (Nat × MemW × SymVal)} {bs : List (BitVec 8)}
    {off n : Nat} (hLen : bs.length = 16896) (hB : patchesBounded ps)
    (hDisj : (patchRanges ps).all (fun r => MlKemV5BufSim.disjointRange r.1 r.2 off n) = true) :
    ((applyPatches ab0 ps bs).drop off).take n = (bs.drop off).take n := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨po, pw, pv⟩
    simp only [patchRanges, List.all_cons, Bool.and_eq_true] at hDisj
    have hBR : patchesBounded rest := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    have hP := hB (po, pw, pv) List.mem_cons_self
    have hRL := applyPatches_len (ab0 := ab0) hLen hBR
    dsimp only [applyPatches]
    have hStep := updateBytes_drop_take_disjoint (applyPatches ab0 rest bs)
      (Val.encodeLE pw (pv.eval fun _ => ab0)) po off n
      (by rw [Val.encodeLE_length, hRL]; exact hP.1)
      (by rw [Val.encodeLE_length]; exact hDisj.1)
    exact hStep.trans (ih hBR hDisj.2)

private def patchLookup (ps known : List (Nat × MemW × SymVal)) (_orig : List (BitVec 8))
    (w : MemW) (off : Nat) : Option SymVal :=
  if Nat.ble (off + w.bytes) 16896 then
    let rec go : List (Nat × MemW × SymVal) → Option SymVal
      | [] =>
        let rec goK : List (Nat × MemW × SymVal) → Option SymVal
          | [] => none
          | (ko, kw, kv) :: kr => if Nat.beq ko off && (kw == w) then some kv else goK kr
        goK known
      | (po, pw, pv) :: pr =>
        if Nat.beq po off && (pw == w) then some pv
        else if MlKemV5BufSim.disjointRange po pw.bytes off w.bytes then go pr
        else none
    go ps
  else none

private def KnownOk (ab0 : BitVec 64) (orig : List (BitVec 8)) (known : List (Nat × MemW × SymVal)) : Prop :=
  ∀ p ∈ known, p.1 + p.2.1.bytes ≤ 16896 ∧ symValTy p.2.2 = p.2.1.toTy ∧
    (orig.drop p.1).take p.2.1.bytes = Val.encodeLE p.2.1 (p.2.2.eval fun _ => ab0)

private theorem patchLookup_sound {ab0 : BitVec 64} {ps known : List (Nat × MemW × SymVal)}
    {orig : List (BitVec 8)} {w : MemW} {off : Nat} {sv : SymVal}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known)
    (hLk : patchLookup ps known orig w off = some sv) :
    off + w.bytes ≤ 16896 ∧
      Val.decodeLE w (((applyPatches ab0 ps orig).drop off).take w.bytes) = sv.eval (fun _ => ab0) := by
  unfold patchLookup at hLk
  split at hLk
  · rename_i hLe; simp only [Nat.ble_eq] at hLe
    refine ⟨hLe, ?_⟩
    induction ps with
    | nil =>
      dsimp only [applyPatches]
      induction known with
      | nil => simp only [patchLookup.go, patchLookup.go.goK] at hLk; cases hLk
      | cons kp kr ihk =>
        rcases kp with ⟨ko, kw, kv⟩
        simp only [patchLookup.go, patchLookup.go.goK] at hLk
        split at hLk
        · rename_i hHit; cases hLk
          simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hHit
          rcases hHit with ⟨rfl, rfl⟩
          have hKp := hK _ List.mem_cons_self
          rw [hKp.2.2, Val.decodeLE_encodeLE kw (by rw [symValTy_eval]; exact hKp.2.1)]
        · exact ihk (fun q hq => hK q (List.mem_cons_of_mem _ hq)) hLk
    | cons p pr ihp =>
      rcases p with ⟨po, pw, pv⟩
      simp only [patchLookup.go] at hLk
      have hBR : patchesBounded pr := fun q hq => hB q (List.mem_cons_of_mem _ hq)
      have hP := hB (po, pw, pv) List.mem_cons_self
      have hRL := applyPatches_len (ab0 := ab0) hLen hBR
      split at hLk
      · rename_i hHit; cases hLk
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hHit
        rcases hHit with ⟨rfl, rfl⟩
        dsimp only [applyPatches]
        rw [show pw.bytes = (Val.encodeLE pw (sv.eval fun _ => ab0)).length from (Val.encodeLE_length pw _).symm,
            updateBytes_drop_take_eq _ _ _ (by rw [Val.encodeLE_length, hRL]; exact hP.1),
            Val.decodeLE_encodeLE pw (by rw [symValTy_eval]; exact hP.2)]
      · split at hLk
        · rename_i hDisj
          dsimp only [applyPatches]
          rw [updateBytes_drop_take_disjoint _ _ _ _ _ (by rw [Val.encodeLE_length, hRL]; exact hP.1)
                (by rw [Val.encodeLE_length]; exact hDisj)]
          exact ihp hBR hLk
        · cases hLk
  · cases hLk

private theorem applyPatches_read_eq {ab0 : BitVec 64} {ps : List (Nat × MemW × SymVal)}
    {orig : List (BitVec 8)} {w : MemW} {off : Nat} {sv : SymVal}
    (hLen : orig.length = 16896) (hB : patchesBounded ps)
    (hLk : patchLookup ps [] orig w off = some sv) :
    ((applyPatches ab0 ps orig).drop off).take w.bytes = Val.encodeLE w (sv.eval fun _ => ab0) := by
  obtain ⟨hLe, hDec⟩ := patchLookup_sound hLen hB (fun _ h => by cases h) hLk
  have hSL : (((applyPatches ab0 ps orig).drop off).take w.bytes).length = w.bytes := by
    rw [List.length_take, List.length_drop, applyPatches_len hLen hB]; omega
  rw [← Val.encodeLE_decodeLE w hSL, hDec]

private def extractPatchVals : List SymVal → Option (List Val)
  | [] => some []
  | .val v :: rest => (extractPatchVals rest).map (v :: ·)
  | _ :: _ => none

private theorem extractPatchVals_sound {bases : Nat → BitVec 64} {l : List SymVal} {vs : List Val}
    (h : extractPatchVals l = some vs) : l.map (SymVal.eval bases) = vs := by
  induction l generalizing vs with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x with
    | val v =>
      simp only [extractPatchVals, Option.map_eq_some_iff] at h
      rcases h with ⟨ys, hys, rfl⟩; simp only [List.map, SymVal.eval, ih hys]
    | _ => cases h

private def stepPatchPure (p : CorePureOp) (sargs : List SymVal) : Option SymVal :=
  match p with
  | .symAddr _ _ | .tlsBase => none
  | .allocaAddr 0 off => some (.ptr 0 (BitVec.ofInt 64 off).toNat)
  | .allocaAddr _ _ => none
  | .bin .add .w64 => match sargs with
      | [.ptr 0 off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr 0 off] =>
          some (.ptr 0 ((off + k.toNat) % 2 ^ 64))
      | _ => (extractPatchVals sargs).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)
  | .bin .sub .w64 => match sargs with
      | [.ptr 0 off, .val (.int .w64 k)] => some (.ptr 0 ((off + (-k).toNat) % 2 ^ 64))
      | [.ptr 0 o1, .ptr 0 o2] => some (.val (.int .w64 (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2)))
      | _ => (extractPatchVals sargs).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)
  | .bin .or .w64 => match sargs with
      | [.ptr 0 off, .val (.int .w64 0#64)] | [.val (.int .w64 0#64), .ptr 0 off] => some (.ptr 0 off)
      | _ => (extractPatchVals sargs).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)
  | .select (.int .w64) => match sargs with
      | [.val (.bool c), .val (.int .w64 t), .val (.int .w64 e)] =>
          some (.val (.int .w64 (if c then t else e)))
      | _ => (extractPatchVals sargs).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)
  | _ => (extractPatchVals sargs).map fun vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs)

private theorem bv64_add_ofNat_mod (a k : BitVec 64) (off : Nat) :
    (a + BitVec.ofNat 64 off) + k = a + BitVec.ofNat 64 ((off + k.toNat) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]

private theorem symVal_eval_ptr (ab0 : BitVec 64) (off : Nat) :
    (SymVal.ptr 0 off).eval (fun _ => ab0) = .int .w64 (ab0 + BitVec.ofNat 64 off) := by
  cases off <;> simp [SymVal.eval]

private theorem stepPatchPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {p : CorePureOp} {sargs : List SymVal} {res : SymVal}
    (h : stepPatchPure p sargs = some res) :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval fun _ => ab 0)) = res.eval (fun _ => ab 0) := by
  have hExt : ∀ {p : CorePureOp} {vs : List Val},
      (∀ s a, p ≠ .symAddr s a) → (∀ s o, p ≠ .allocaAddr s o) → p ≠ .tlsBase →
      extractPatchVals sargs = some vs →
      evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval fun _ => ab 0)) =
        evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vs := by
    intro p vs hS hA hT hE
    rw [extractPatchVals_sound hE]
    cases p <;> first | rfl | exact absurd rfl (hS _ _) | exact absurd rfl (hA _ _) | exact absurd rfl hT
  unfold stepPatchPure at h
  cases p with
  | symAddr _ _ | tlsBase => cases h
  | allocaAddr slot off =>
    cases slot with
    | zero => cases h; rw [symVal_eval_ptr, BitVec.ofNat_toNat]; rfl
    | succ _ => cases h
  | bin op w =>
    cases op <;> cases w <;> dsimp only at h
    all_goals try (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩; exact hExt (by simp) (by simp) (by simp) hE)
    · -- add w64
      split at h
      · rename_i off k; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, bv64_add_ofNat_mod]
      · rename_i k off; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true]
        rw [BitVec.add_comm, bv64_add_ofNat_mod]
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
        exact hExt (by simp) (by simp) (by simp) hE
    · -- sub w64
      split at h
      · rename_i off k; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true]
        rw [BitVec.sub_eq_add_neg, bv64_add_ofNat_mod]
      · rename_i o1 o2; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true]
        congr 1
        rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_comm (ab 0), BitVec.add_assoc,
            BitVec.sub_eq_add_neg, ← BitVec.add_assoc (ab 0), ← BitVec.sub_eq_add_neg (ab 0),
            BitVec.sub_self, BitVec.zero_add, ← BitVec.sub_eq_add_neg]
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
        exact hExt (by simp) (by simp) (by simp) hE
    · -- or w64
      split at h
      · rename_i off; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, BitVec.or_zero]
      · rename_i off; cases h
        rw [List.map_cons, List.map_cons, List.map_nil, symVal_eval_ptr]
        simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true, BitVec.zero_or]
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
        exact hExt (by simp) (by simp) (by simp) hE
  | select ty =>
    cases ty with
    | int w =>
      cases w with
      | w64 =>
        dsimp only at h
        split at h
        · rename_i c t e; cases h; cases c <;> rfl
        · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
          exact hExt (by simp) (by simp) (by simp) hE
      | _ =>
        dsimp only at h
        simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
        exact hExt (by simp) (by simp) (by simp) hE
    | _ =>
      dsimp only at h
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
      exact hExt (by simp) (by simp) (by simp) hE
  | _ =>
    dsimp only at h
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨vs, hE, rfl⟩
    exact hExt (by simp) (by simp) (by simp) hE

private def stepPatchRaw (id : RawId) (args : List VarId) (senv : List SymVal) : Option SymVal :=
  match id, args with
  | 835, [a, b] =>
      if a == b then
        match symEnvGet senv a with
        | .val (.v128 v) => some (.val (.v128 v))
        | _ => none
      else
        (extractPatchVals (args.map (symEnvGet senv))).bind fun vs =>
          (MlKemV5BufSim.evalMlKemRaw 835 vs).bind fun | [r] => some (.val r) | _ => none
  | _, _ =>
      (extractPatchVals (args.map (symEnvGet senv))).bind fun vs =>
        (MlKemV5BufSim.evalMlKemRaw id vs).bind fun | [r] => some (.val r) | _ => none

private theorem stepPatchRaw_sound {ab0 : BitVec 64} {id : RawId} {args : List VarId}
    {senv : List SymVal} {r : SymVal} (h : stepPatchRaw id args senv = some r) :
    ∃ vs : List Val, ∃ eff timing retTys,
      (args.map (symEnvGet senv)).map (SymVal.eval fun _ => ab0) = vs ∧
      arm64RawTable id = some (eff, timing, retTys) ∧
      ∀ c outs, arm64RawRel c id vs outs → outs = [r.eval (fun _ => ab0)] := by
  have hGen : ∀ (hE : ((extractPatchVals (args.map (symEnvGet senv))).bind fun vs =>
        (MlKemV5BufSim.evalMlKemRaw id vs).bind fun | [rv] => some (.val rv) | _ => none) = some r),
      ∃ vs : List Val, ∃ eff timing retTys,
        (args.map (symEnvGet senv)).map (SymVal.eval fun _ => ab0) = vs ∧
        arm64RawTable id = some (eff, timing, retTys) ∧
        ∀ c outs, arm64RawRel c id vs outs → outs = [r.eval (fun _ => ab0)] := by
    intro hE
    simp only [Option.bind_eq_some_iff] at hE
    rcases hE with ⟨vs, hEx, outs, hRaw, hM⟩
    cases outs with
    | nil => cases hM
    | cons rv rs' =>
      cases rs' with
      | cons _ _ => cases hM
      | nil =>
        cases hM
        obtain ⟨eff, tm, rt, hTab, hDet⟩ := MlKemV5BufSim.evalMlKemRaw_sound id vs [rv] hRaw
        exact ⟨vs, eff, tm, rt, extractPatchVals_sound hEx, hTab, hDet⟩
  unfold stepPatchRaw at h
  split at h
  · rename_i a b
    split at h
    · rename_i hEq
      simp only [beq_iff_eq] at hEq; subst hEq
      cases hA : symEnvGet senv a with
      | val va =>
        cases va with
        | v128 v =>
          simp only [hA, Option.some.injEq] at h; subst h
          have hRaw : MlKemV5BufSim.evalMlKemRaw 835 [.v128 v, .v128 v] = some [.v128 (v ||| v)] := rfl
          obtain ⟨eff, tm, rt, hTab, hDet⟩ := MlKemV5BufSim.evalMlKemRaw_sound 835 _ _ hRaw
          refine ⟨[.v128 v, .v128 v], eff, tm, rt, ?_, hTab, fun c outs hRel => ?_⟩
          · simp [hA, SymVal.eval]
          · rw [hDet c outs hRel, BitVec.or_self]; rfl
        | _ => simp only [hA] at h; cases h
      | _ => simp only [hA] at h; cases h
    · exact hGen h
  · exact hGen h

private def stepPatchOp (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8))
    (op : Op) (senv : List SymVal) (ps : List (Nat × MemW × SymVal)) :
    Option (List SymVal × List (Nat × MemW × SymVal)) :=
  match op with
  | .pure p args => (stepPatchPure p (args.map (symEnvGet senv))).map fun r => (r :: senv, ps)
  | .isaRaw id args => (stepPatchRaw id args senv).map fun r => (r :: senv, ps)
  | .load w addrVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off => (patchLookup ps known orig w off).map fun r => (r :: senv, ps)
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          let sv := symEnvGet senv valVar
          if Nat.ble (off + w.bytes) 16896 && (symValTy sv == w.toTy) then
            some (senv, (off, w, sv) :: ps)
          else none
      | _ => none
  | _ => none

private def stepPatchOps (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8)) :
    List Op → List SymVal → List (Nat × MemW × SymVal) →
    Option (List SymVal × List (Nat × MemW × SymVal))
  | [], senv, ps => some (senv, ps)
  | op :: rest, senv, ps =>
      match stepPatchOp known orig op senv ps with
      | none => none
      | some (senv', ps') => stepPatchOps known orig rest senv' ps'

private theorem stepPatchOps_bounded {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)}
    {ops : List Op} {senv senv' : List SymVal} {ps ps' : List (Nat × MemW × SymVal)}
    (hStep : stepPatchOps known orig ops senv ps = some (senv', ps')) (hB : patchesBounded ps) :
    patchesBounded ps' := by
  induction ops generalizing senv ps with
  | nil => cases hStep; exact hB
  | cons op rest ih =>
    simp only [stepPatchOps] at hStep
    cases h1 : stepPatchOp known orig op senv ps with
    | none => rw [h1] at hStep; cases hStep
    | some p1 =>
      rw [h1] at hStep; refine ih hStep ?_
      cases op with
      | pure _ _ =>
        simp only [stepPatchOp, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨_, _, hEq⟩; cases hEq; exact hB
      | load _ _ =>
        simp only [stepPatchOp] at h1
        split at h1
        · simp only [Option.map_eq_some_iff] at h1; rcases h1 with ⟨_, _, hEq⟩; cases hEq; exact hB
        · cases h1
      | store w addrVar valVar =>
        simp only [stepPatchOp] at h1
        cases hA : symEnvGet senv addrVar with
        | ptr idx off =>
          cases idx with
          | zero =>
            rw [hA] at h1
            by_cases hC : (Nat.ble (off + w.bytes) 16896 && (symValTy (symEnvGet senv valVar) == w.toTy)) = true
            · simp only [hC, ↓reduceIte, Option.some.injEq] at h1; subst h1
              simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hC
              intro q hq; rcases List.mem_cons.mp hq with rfl | hq'; exact hC; exact hB q hq'
            · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          | succ _ => rw [hA] at h1; cases h1
        | _ => rw [hA] at h1; cases h1
      | isaRaw _ _ =>
        simp only [stepPatchOp, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨_, _, hEq⟩; cases hEq; exact hB
      | _ => simp [stepPatchOp] at h1

private theorem bufFuncMReaches_of_stepPatchOps
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {extra : List BufCell}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal}
    {ps ps' : List (Nat × MemW × SymVal)} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop}
    (hLen : orig.length = 16896) (hK : KnownOk (ab 0) orig known) (hB : patchesBounded ps)
    (hStep : stepPatchOps known orig ops senv ps = some (senv', ps'))
    (hCont : BufFuncMReaches (.init (ab 0) .full (applyPatches (ab 0) ps' orig) :: extra)
      (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval fun _ => ab 0)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra)
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval fun _ => ab 0)) regs k) Q arm64BufRawSem := by
  induction ops generalizing senv ps with
  | nil => cases hStep; exact hCont
  | cons op restOps ih =>
    simp only [stepPatchOps] at hStep
    cases h1 : stepPatchOp known orig op senv ps with
    | none => rw [h1] at hStep; cases hStep
    | some p1 =>
      rw [h1] at hStep; simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p args =>
        simp only [stepPatchOp, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨r, hP, hEq⟩; cases hEq
        simp only [evalPromotedOps, MlKemV5BufSim.envGetList_map_symVal, stepPatchPure_sound hP]
        exact ih hB hStep
      | isaRaw id args =>
        simp only [stepPatchOp, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨r, hRaw, hEq⟩; cases hEq
        obtain ⟨vs, eff, tm, rt, hMap, hTab, hDet⟩ := stepPatchRaw_sound (ab0 := ab 0) hRaw
        simp only [evalPromotedOps, MlKemV5BufSim.envGetList_map_symVal, hMap]
        refine BufFuncMReachesAux.isaRaw (m := .init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra) hTab fun outs' hRel _ => ?_
        rcases hRel with ⟨c, hRel⟩
        rw [hDet c _ hRel]; exact ih hB hStep
      | load w addrVar =>
        simp only [stepPatchOp] at h1
        cases hA : symEnvGet senv addrVar with
        | ptr idx off =>
          cases idx with
          | zero =>
            rw [hA] at h1; simp only [Option.map_eq_some_iff] at h1
            rcases h1 with ⟨r, hLk, hEq⟩; cases hEq
            obtain ⟨hLe, hDec⟩ := patchLookup_sound hLen hB hK hLk
            have hALen := applyPatches_len (ab0 := ab 0) hLen hB
            have hEAddr : (envGet (senv.map (SymVal.eval fun _ => ab 0)) addrVar).as64 = ab 0 + BitVec.ofNat 64 off := by
              rw [envGet_map_symVal, hA, symVal_eval_ptr]
            simp only [evalPromotedOps, hEAddr]
            refine BufFuncMReachesAux.load_at (idx := 0) (c := .init (ab 0) .full (applyPatches (ab 0) ps orig))
              (w := w) (addr := ab 0 + BitVec.ofNat 64 off) (v := r.eval fun _ => ab 0)
              rfl (by
                have hR := BufCell.read_init_at (ab 0) .full (applyPatches (ab 0) ps orig) off w
                  (by rw [hALen]; decide) (by rw [hALen]; exact hLe)
                rw [hDec] at hR; exact hR) ?_
            exact ih hB hStep
          | succ _ => rw [hA] at h1; cases h1
        | _ => rw [hA] at h1; cases h1
      | store w addrVar valVar =>
        simp only [stepPatchOp] at h1
        cases hA : symEnvGet senv addrVar with
        | ptr idx off =>
          cases idx with
          | zero =>
            rw [hA] at h1
            by_cases hC : (Nat.ble (off + w.bytes) 16896 && (symValTy (symEnvGet senv valVar) == w.toTy)) = true
            · simp only [hC, ↓reduceIte, Option.some.injEq] at h1; subst h1
              simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hC
              have hB' : patchesBounded ((off, w, symEnvGet senv valVar) :: ps) := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'; exact hC; exact hB q hq'
              have hALen := applyPatches_len (ab0 := ab 0) hLen hB
              have hEAddr : (envGet (senv.map (SymVal.eval fun _ => ab 0)) addrVar).as64 = ab 0 + BitVec.ofNat 64 off := by
                rw [envGet_map_symVal, hA, symVal_eval_ptr]
              simp only [evalPromotedOps]
              rw [hEAddr, envGet_map_symVal]
              refine BufFuncMReachesAux.store_at (idx := 0) (c := .init (ab 0) .full (applyPatches (ab 0) ps orig))
                (w := w) (addr := ab 0 + BitVec.ofNat 64 off) (v := (symEnvGet senv valVar).eval fun _ => ab 0)
                (cs' := [.init (ab 0) .full (applyPatches (ab 0) ((off, w, symEnvGet senv valVar) :: ps) orig)])
                rfl (BufCell.write_init_at (ab 0) (applyPatches (ab 0) ps orig) off w _
                  (by rw [hALen]; decide) (by rw [hALen]; exact hC.1)) ?_
              exact ih hB' hStep
            · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
          | succ _ => rw [hA] at h1; cases h1
        | _ => rw [hA] at h1; cases h1
      | _ => simp [stepPatchOp] at h1

private theorem bufReaches_br_of_stepPatchOps
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {b nb : BlockId} {blk : V4Block} {nArgs : List VarId}
    {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs senv' : List SymVal} {ps ps' : List (Nat × MemW × SymVal)}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nb nArgs)
    (hLen : orig.length = 16896) (hK : KnownOk (ab 0) orig known) (hB : patchesBounded ps)
    (hStep : stepPatchOps known orig blk.ops sargs.reverse ps = some (senv', ps'))
    (hNext : BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb
      ((nArgs.map (symEnvGet senv')).map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full (applyPatches (ab 0) ps' orig) :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra) arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (ops := blk.ops.map .orig)
    (by simp [promoteBlock, promoteOps_empty]) ?_
  have hApp : blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hApp, ← List.map_reverse]
  refine bufFuncMReaches_of_stepPatchOps hLen hK hB hStep ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal]
  exact BufFuncMReachesAux.ret hNext

private theorem bufReaches_condBr_of_stepPatchOps
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {b tb eb : BlockId} {blk : V4Block} {cv : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs senv' : List SymVal} {ps ps' : List (Nat × MemW × SymVal)}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .condBr cv tb tArgs eb eArgs)
    (hLen : orig.length = 16896) (hK : KnownOk (ab 0) orig known) (hB : patchesBounded ps)
    (hStep : stepPatchOps known orig blk.ops sargs.reverse ps = some (senv', ps'))
    (hCond : (symEnvGet senv' cv).eval (fun _ => ab 0) = .bool cond)
    (hNext : if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv')).map (SymVal.eval fun _ => ab 0)) rs
          (.init (ab 0) .full (applyPatches (ab 0) ps' orig) :: extra) arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv')).map (SymVal.eval fun _ => ab 0)) rs
          (.init (ab 0) .full (applyPatches (ab 0) ps' orig) :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra) arm64BufRawSem := by
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (ops := blk.ops.map .orig)
    (by simp [promoteBlock, promoteOps_empty]) ?_
  have hApp : blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] := (List.append_nil _).symm
  rw [hApp, ← List.map_reverse]
  refine bufFuncMReaches_of_stepPatchOps hLen hK hB hStep ?_
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGet_map_symVal, hCond,
    MlKemV5BufSim.envGetList_map_symVal]
  cases cond <;> exact BufFuncMReachesAux.ret hNext

private theorem list_drop_take_split {α : Type} (bs : List α) (off a b : Nat) :
    (bs.drop off).take (a + b) = (bs.drop off).take a ++ (bs.drop (off + a)).take b := by
  rw [List.take_add, List.drop_drop]

private theorem leBytes128_eq_lane64 (v : BitVec 128) :
    leBytes128 v = leBytes64 (lane64 v 0) ++ leBytes64 (lane64 v 1) := by
  have hE : ∀ (s1 s2 : Nat), s2 + 8 ≤ 64 →
      (v.extractLsb' s1 64).extractLsb' s2 8 = v.extractLsb' (s1 + s2) 8 := by
    intro s1 s2 hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show s2 + i < 64 by omega, Nat.add_assoc]
  simp only [leBytes128, leBytes64, lane64, Fin.val_zero, Fin.val_one, Nat.reduceMul,
    List.cons_append, List.nil_append,
    hE 0 0 (by decide), hE 0 8 (by decide), hE 0 16 (by decide), hE 0 24 (by decide),
    hE 0 32 (by decide), hE 0 40 (by decide), hE 0 48 (by decide), hE 0 56 (by decide),
    hE 64 0 (by decide), hE 64 8 (by decide), hE 64 16 (by decide), hE 64 24 (by decide),
    hE 64 32 (by decide), hE 64 40 (by decide), hE 64 48 (by decide), hE 64 56 (by decide),
    Nat.reduceAdd]

private theorem extract_shake128_block_168 {bs : List (BitVec 8)} {off : Nat} {s : KeccakState}
    (h : ∀ k < 10, (bs.drop (off + 16 * k)).take 16 =
      leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64))
    (h20 : (bs.drop (off + 160)).take 8 = leBytes64 (s.getD 20 0#64)) :
    (bs.drop off).take 168 = keccakExtractRate 21 s := by
  rw [SampleNttLoopDefs.keccakExtractRate_21_eq]
  have hU : ∀ x : BitVec 64, CryptoGames.SHA3.unpackLane64 x = leBytes64 x := fun _ => rfl
  simp only [hU]
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have h8 := h 8 (by decide); have h9 := h 9 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h168 : (168 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 8))))))))) := by decide
  rw [h168, list_drop_take_split, h0, list_drop_take_split, h1, list_drop_take_split,
      show off + 16 + 16 = off + 32 by omega, h2, list_drop_take_split,
      show off + 32 + 16 = off + 48 by omega, h3, list_drop_take_split,
      show off + 48 + 16 = off + 64 by omega, h4, list_drop_take_split,
      show off + 64 + 16 = off + 80 by omega, h5, list_drop_take_split,
      show off + 80 + 16 = off + 96 by omega, h6, list_drop_take_split,
      show off + 96 + 16 = off + 112 by omega, h7, list_drop_take_split,
      show off + 112 + 16 = off + 128 by omega, h8, list_drop_take_split,
      show off + 128 + 16 = off + 144 by omega, h9,
      show off + 144 + 16 = off + 160 by omega, h20]
  simp only [List.append_assoc]

/-! ## 5. Unified Symbolic Rejection-Sampling DAG Checker (`b49..b82` & `b106..b139`) -/

open CryptoGames.MLKEM (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D1W32 rej12D2W32 rej12D1W32_toNat rej12D2W32_toNat
  rej12D1W32_ult_3329 rej12D2W32_ult_3329 rej12D1W32_truncate16 rej12D2W32_truncate16
  parseRej12Triple parseRej12Chunk24 parseRej12Chunk24_length_le_16
  packHalfwordsLE packHalfwordsLE_length rejWriteCandidates rejWriteCandidates_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (writeSlice_packHalfwordsLE)

private def rejCandNat (chunk : List (BitVec 8)) (c : Nat) : Nat :=
  let t := c / 2
  if c % 2 = 0 then rej12D1 (chunk.getD (3 * t) 0#8) (chunk.getD (3 * t + 1) 0#8)
  else rej12D2 (chunk.getD (3 * t + 1) 0#8) (chunk.getD (3 * t + 2) 0#8)

private def rejCandW32 (chunk : List (BitVec 8)) (c : Nat) : BitVec 32 :=
  let t := c / 2
  if c % 2 = 0 then rej12D1W32 (chunk.getD (3 * t) 0#8) (chunk.getD (3 * t + 1) 0#8)
  else rej12D2W32 (chunk.getD (3 * t + 1) 0#8) (chunk.getD (3 * t + 2) 0#8)

private theorem rejCandW32_toNat (chunk : List (BitVec 8)) (c : Nat) :
    (rejCandW32 chunk c).toNat = rejCandNat chunk c := by
  unfold rejCandW32 rejCandNat; split
  · exact rej12D1W32_toNat _ _
  · exact rej12D2W32_toNat _ _

private theorem rejCandW32_lt_3329 (chunk : List (BitVec 8)) (c : Nat) :
    (rejCandW32 chunk c < 3329#32) ↔ rejCandNat chunk c < mlkemQ := by
  unfold rejCandW32 rejCandNat; split
  · exact rej12D1W32_ult_3329 _ _
  · exact rej12D2W32_ult_3329 _ _

private theorem rejCandW32_truncate16 (chunk : List (BitVec 8)) (c : Nat) :
    (rejCandW32 chunk c).truncate 16 = BitVec.ofNat 16 (rejCandNat chunk c) := by
  unfold rejCandW32 rejCandNat; split
  · exact rej12D1W32_truncate16 _ _
  · exact rej12D2W32_truncate16 _ _

private theorem bvInsertBits_8_4_eq_rej12D1W32 (b0 b1 : BitVec 8) :
    bvInsertBits 8 4 (b0.zeroExtend 32) (b1.zeroExtend 32) = rej12D1W32 b0 b1 := by
  unfold bvInsertBits rej12D1W32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h15 : ∀ k : Nat, (BitVec.ofNat 32 (2 ^ 4 - 1)).getLsbD k = decide (k < 4) := by
    intro k; simp only [BitVec.getLsbD_ofNat]
    by_cases hk : k < 4
    · have hk32 : k < 32 := by omega
      have hMod : (15 : Nat) / 2 ^ k % 2 = 1 := by
        cases k with
        | zero => decide
        | succ k1 => cases k1 with
          | zero => decide
          | succ k2 => cases k2 with
            | zero => decide
            | succ k3 => cases k3 with
              | zero => decide
              | succ _ => omega
      simp [hk, hk32, Nat.testBit, Nat.shiftRight_eq_div_pow, hMod]
    · have hDiv : (15 : Nat) / 2 ^ k = 0 := Nat.div_eq_of_lt (by
        have : 16 ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ k); omega
        omega)
      simp [hk, Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv]
  have h15' : ∀ k : Nat, (15#32 : BitVec 32).getLsbD k = decide (k < 4) := h15
  rw [h15, h15']
  by_cases h8 : i < 8
  · simp [h8]
  · have hb0 : b0.getLsbD i = false := BitVec.getLsbD_of_ge b0 i (by omega)
    simp [h8, hb0]

private theorem lsr4_or_shl4_eq_rej12D2W32 (b1 b2 : BitVec 8) :
    ((b1.zeroExtend 32) >>> 4) ||| ((b2.zeroExtend 32) <<< 4) = rej12D2W32 b1 b2 := by
  unfold rej12D2W32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]

private def rejCandsFrom (chunk : List (BitVec 8)) (c : Nat) : List Nat :=
  if c < 16 then
    let rest := rejCandsFrom chunk (c + 1)
    if rejCandNat chunk c < mlkemQ then rejCandNat chunk c :: rest else rest
  else []
termination_by 16 - c

private theorem rejCandsFrom_step (chunk : List (BitVec 8)) (c : Nat) (hc : c < 16) :
    rejCandsFrom chunk c =
      if rejCandNat chunk c < mlkemQ then rejCandNat chunk c :: rejCandsFrom chunk (c + 1)
      else rejCandsFrom chunk (c + 1) := by
  conv_lhs => unfold rejCandsFrom
  simp [hc]

private theorem rejCandsFrom_16 (chunk : List (BitVec 8)) : rejCandsFrom chunk 16 = [] := by
  unfold rejCandsFrom; simp

private theorem rejCandsFrom_two (chunk : List (BitVec 8)) (t : Nat) (ht : t < 8) :
    rejCandsFrom chunk (2 * t) =
      parseRej12Triple (chunk.getD (3 * t) 0#8) (chunk.getD (3 * t + 1) 0#8) (chunk.getD (3 * t + 2) 0#8) ++
      rejCandsFrom chunk (2 * (t + 1)) := by
  rw [rejCandsFrom_step chunk (2 * t) (by omega), rejCandsFrom_step chunk (2 * t + 1) (by omega)]
  unfold rejCandNat parseRej12Triple
  have hM0 : (2 * t) % 2 = 0 := by omega
  have hD0 : (2 * t) / 2 = t := by omega
  have hM1 : ¬ ((2 * t + 1) % 2 = 0) := by omega
  have hD1 : (2 * t + 1) / 2 = t := by omega
  have hN : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  simp only [hM0, hD0, hM1, hD1, hN, ↓reduceIte]
  split <;> split <;> simp

private theorem rejCandsFrom_zero_eq_parse (chunk : List (BitVec 8)) :
    rejCandsFrom chunk 0 = parseRej12Chunk24 chunk := by
  rw [show (0 : Nat) = 2 * 0 from rfl, rejCandsFrom_two chunk 0 (by decide),
    rejCandsFrom_two chunk 1 (by decide), rejCandsFrom_two chunk 2 (by decide),
    rejCandsFrom_two chunk 3 (by decide), rejCandsFrom_two chunk 4 (by decide),
    rejCandsFrom_two chunk 5 (by decide), rejCandsFrom_two chunk 6 (by decide),
    rejCandsFrom_two chunk 7 (by decide), show 2 * (7 + 1) = 16 from rfl,
    rejCandsFrom_16, List.append_nil]
  simp only [parseRej12Chunk24, Nat.reduceMul, Nat.reduceAdd, List.append_assoc]

private def rejRemCands (chunk : List (BitVec 8)) (stage : Nat) (pend : Option Nat) : List Nat :=
  (match pend with | some c => [rejCandNat chunk c] | none => []) ++ rejCandsFrom chunk stage

private def rejWriteStack (stack : List (BitVec 8)) (hwsOff pos : Nat) : List Nat → List (BitVec 8)
  | [] => stack
  | c :: cs =>
    rejWriteStack (updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))) hwsOff (pos + 1) cs

private theorem rejWriteStack_len {stack : List (BitVec 8)} {hwsOff pos : Nat} {cs : List Nat}
    (hLen : stack.length = 16896) (hHws : hwsOff + 544 ≤ 16896) (hFit : pos + cs.length ≤ 272) :
    (rejWriteStack stack hwsOff pos cs).length = 16896 := by
  induction cs generalizing stack pos with
  | nil => exact hLen
  | cons c rest ih =>
    simp only [rejWriteStack]
    have hWLen : (leBytes16 (BitVec.ofNat 16 c)).length = 2 := by simp [leBytes16]
    have hUpLen : (updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))).length = 16896 :=
      (updateBytes_len _ _ _ (by rw [hLen, hWLen]; simp at hFit; omega)).trans hLen
    exact ih hUpLen (by simp at hFit; omega)

private theorem rejWriteStack_disjoint {stack : List (BitVec 8)} {hwsOff pos o n : Nat} {cs : List Nat}
    (hLen : stack.length = 16896) (hHws : hwsOff + 544 ≤ 16896) (hFit : pos + cs.length ≤ 272)
    (hDisj : o + n ≤ hwsOff ∨ hwsOff + 544 ≤ o) :
    ((rejWriteStack stack hwsOff pos cs).drop o).take n = (stack.drop o).take n := by
  induction cs generalizing stack pos with
  | nil => rfl
  | cons c rest ih =>
    simp only [rejWriteStack]
    have hWLen : (leBytes16 (BitVec.ofNat 16 c)).length = 2 := by simp [leBytes16]
    have hUpLen : (updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))).length = 16896 :=
      (updateBytes_len _ _ _ (by rw [hLen, hWLen]; simp at hFit; omega)).trans hLen
    have hD1 : ((updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))).drop o).take n =
        (stack.drop o).take n :=
      updateBytes_drop_take_disjoint stack _ (hwsOff + 2 * pos) o n
        (by rw [hLen, hWLen]; simp at hFit; omega)
        (by rw [hWLen]; simp [MlKemV5BufSim.disjointRange]; simp at hFit; omega)
    exact (ih hUpLen (by simp at hFit; omega)).trans hD1

private theorem updateBytes_slice_eq_writeSlice (stack bs : List (BitVec 8)) (hwsOff rel : Nat)
    (hLen : hwsOff + 544 ≤ stack.length) (hFit : rel + bs.length ≤ 544) :
    ((updateBytes stack (hwsOff + rel) bs).drop hwsOff).take 544 =
      AtomSep.Pure.writeSlice ((stack.drop hwsOff).take 544) rel bs := by
  have hL : (updateBytes stack (hwsOff + rel) bs).length = stack.length :=
    updateBytes_len stack bs (hwsOff + rel) (by omega)
  have hM1 : min 544 (stack.length - hwsOff) = 544 := Nat.min_eq_left (by omega)
  have hM2 : min rel 544 = rel := Nat.min_eq_left (by omega)
  have hM3 : min (hwsOff + rel) stack.length = hwsOff + rel := Nat.min_eq_left (by omega)
  apply List.ext_getElem
  · simp [AtomSep.Pure.writeSlice, hL]; omega
  · intro i hi1 hi2
    have hi544 : i < 544 := by simp at hi1; exact hi1.1
    simp only [updateBytes, AtomSep.Pure.writeSlice, List.getElem_take, List.getElem_drop,
      List.getElem_append, List.length_append, List.length_take, List.length_drop]
    simp only [hM1, hM2, hM3]
    by_cases h1 : i < rel
    · have h1a : hwsOff + i < hwsOff + rel := by omega
      have h1b : hwsOff + i < hwsOff + rel + bs.length := by omega
      have h1c : i < rel + bs.length := by omega
      simp [h1, h1a, h1b, h1c]
    · by_cases h2 : i < rel + bs.length
      · have h2a : ¬ (hwsOff + i < hwsOff + rel) := by omega
        have h2b : hwsOff + i < hwsOff + rel + bs.length := by omega
        simp only [h1, h2, h2a, h2b, ↓reduceDIte]
        congr 1; omega
      · have h3b : ¬ (hwsOff + i < hwsOff + rel + bs.length) := by omega
        simp only [h2, h3b, ↓reduceDIte]
        congr 1; omega

private theorem rejWriteStack_hws_eq {stack : List (BitVec 8)} {hwsOff pos : Nat}
    {hws : List (BitVec 16)} {cs : List Nat}
    (hLen : stack.length = 16896) (hHws : hwsOff + 544 ≤ 16896) (hHwsLen : hws.length = 272)
    (hSlice : (stack.drop hwsOff).take 544 = packHalfwordsLE hws) (hFit : pos + cs.length ≤ 272) :
    ((rejWriteStack stack hwsOff pos cs).drop hwsOff).take 544 =
      packHalfwordsLE (rejWriteCandidates hws pos cs) := by
  induction cs generalizing stack pos hws with
  | nil => exact hSlice
  | cons c rest ih =>
    simp only [rejWriteStack, rejWriteCandidates]
    have hWLen : (leBytes16 (BitVec.ofNat 16 c)).length = 2 := by simp [leBytes16]
    have hUpLen : (updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))).length = 16896 :=
      (updateBytes_len _ _ _ (by rw [hLen, hWLen]; simp at hFit; omega)).trans hLen
    have hSl' : ((updateBytes stack (hwsOff + 2 * pos) (leBytes16 (BitVec.ofNat 16 c))).drop hwsOff).take 544 =
        packHalfwordsLE (hws.set pos (BitVec.ofNat 16 c)) := by
      rw [updateBytes_slice_eq_writeSlice stack _ hwsOff (2 * pos) (by omega) (by rw [hWLen]; simp at hFit; omega),
        hSlice]
      exact writeSlice_packHalfwordsLE hws (BitVec.ofNat 16 c) (by simp at hFit; omega)
    exact ih hUpLen (by simp [hHwsLen]) hSl' (by simp at hFit; omega)

private inductive RejVal where
  | carry (i : Nat)
  | x11 | sampled | hwsBase | rem
  | srcOff (off : Nat)
  | sampledShl1 | hwsCur
  | delta (k : Nat) | deltaShl1 (k : Nat) | hwsAddr (k : Nat)
  | byte8 (off : Nat) | byte64 (off : Nat) | byte32 (off : Nat)
  | byteShr32 (off : Nat) | byteShr64 (off : Nat) | byteShl32 (off : Nat)
  | cand32 (c : Nat) | cand64 (c : Nat) | cand16 (c : Nat)
  | sub32 (c : Nat) (imm : Nat) | eq32 (c : Nat) (imm : Nat) | ne32 (c : Nat) (imm : Nat)
  | uge32 (c : Nat) (imm : Nat) | gt3328 (c : Nat) | lt3329 (c : Nat) (pos : Bool)
  | const64 (v : BitVec 64) | const32 (v : BitVec 32)
  | ign
deriving DecidableEq

private def RejVal.eval (ab0 : BitVec 64) (pre : List Val) (x11Val remVal : BitVec 64)
    (hwsOff srcOff sampled delta : Nat) (chunk : List (BitVec 8)) : RejVal → Val
  | .carry i => pre.getD i (.int .w64 0#64)
  | .x11 => .int .w64 x11Val
  | .sampled => .int .w64 (BitVec.ofNat 64 sampled)
  | .hwsBase => .int .w64 (ab0 + BitVec.ofNat 64 hwsOff)
  | .rem => .int .w64 remVal
  | .srcOff off => .int .w64 (ab0 + BitVec.ofNat 64 (srcOff + off))
  | .sampledShl1 => .int .w64 (BitVec.ofNat 64 (2 * sampled))
  | .hwsCur => .int .w64 (ab0 + BitVec.ofNat 64 (hwsOff + 2 * sampled))
  | .delta k => .int .w64 (BitVec.ofNat 64 (delta + k))
  | .deltaShl1 k => .int .w64 (BitVec.ofNat 64 (2 * (delta + k)))
  | .hwsAddr k => .int .w64 (ab0 + BitVec.ofNat 64 (hwsOff + 2 * (sampled + delta + k)))
  | .byte8 off => .int .w8 (chunk.getD off 0#8)
  | .byte64 off => .int .w64 ((chunk.getD off 0#8).zeroExtend 64)
  | .byte32 off => .int .w32 ((chunk.getD off 0#8).zeroExtend 32)
  | .byteShr32 off => .int .w32 ((chunk.getD off 0#8).zeroExtend 32 >>> 4)
  | .byteShr64 off => .int .w64 (((chunk.getD off 0#8).zeroExtend 32 >>> 4).zeroExtend 64)
  | .byteShl32 off => .int .w32 ((chunk.getD off 0#8).zeroExtend 32 <<< 4)
  | .cand32 c => .int .w32 (rejCandW32 chunk c)
  | .cand64 c => .int .w64 ((rejCandW32 chunk c).zeroExtend 64)
  | .cand16 c => .int .w16 ((rejCandW32 chunk c).truncate 16)
  | .sub32 c imm => .int .w32 (rejCandW32 chunk c - BitVec.ofNat 32 imm)
  | .eq32 c imm => .bool (rejCandW32 chunk c == BitVec.ofNat 32 imm)
  | .ne32 c imm => .bool (!(rejCandW32 chunk c == BitVec.ofNat 32 imm))
  | .uge32 c imm => .bool (decide (BitVec.ofNat 32 imm ≤ rejCandW32 chunk c))
  | .gt3328 c => .bool (!decide (rejCandNat chunk c < mlkemQ))
  | .lt3329 c pos => .bool (if pos then decide (rejCandNat chunk c < mlkemQ) else !decide (rejCandNat chunk c < mlkemQ))
  | .const64 v => .int .w64 v
  | .const32 v => .int .w32 v
  | .ign => .int .w64 0#64

private def rejEnvGet (env : List RejVal) (v : VarId) : RejVal := env.getD v .ign

private def hasDeltaVal (vs : List RejVal) : Bool :=
  vs.any fun | .delta _ => true | _ => false

private def stepRejPureWith (zeroDelta : Bool) (p : CorePureOp) (args : List VarId) (get : VarId → RejVal) :
    Option RejVal :=
  match p with
  | .const .w64 v => match args with | [] => some (.const64 v) | _ => none
  | .const .w32 v => match args with | [] => some (.const32 v) | _ => none
  | .bin bop w =>
    match bop, w, args with
    | .add, .w64, [a, b] =>
      match get a, get b with
      | .srcOff off, .const64 k =>
        let off' := (off + k.toNat) % 2 ^ 64
        if off' < 24 then some (.srcOff off') else none
      | .hwsBase, .sampledShl1 => some .hwsCur
      | .hwsCur, .deltaShl1 k => some (.hwsAddr k)
      | .delta k, .const64 kv => if kv == 1#64 then some (.delta (k + 1)) else none
      | _, _ => none
    | .shl, .w64, [a, b] =>
      match get a, get b with
      | .sampled, .const64 kv => if kv == 1#64 then some .sampledShl1 else none
      | .delta k, .const64 kv => if kv == 1#64 then some (.deltaShl1 k) else none
      | _, _ => none
    | .or, .w64, [a, b] =>
      match get a, get b with
      | .const64 v1, .const64 v2 => if v1 == 0#64 && v2 == 0#64 && zeroDelta then some (.delta 0) else none
      | _, _ => none
    | .lshr, .w32, [a, b] =>
      match get a, get b with
      | .byte32 off, .const32 kv => if kv == 4#32 then some (.byteShr32 off) else none
      | _, _ => none
    | .shl, .w32, [a, b] =>
      match get a, get b with
      | .byte32 off, .const32 kv => if kv == 4#32 then some (.byteShl32 off) else none
      | _, _ => none
    | .or, .w32, [a, b] =>
      match get a, get b with
      | .byteShr32 o1, .byteShl32 o2 =>
        if o2 == o1 + 1 && o1 % 3 == 1 && o2 < 24 then some (.cand32 (2 * (o1 / 3) + 1)) else none
      | _, _ => none
    | .sub, .w32, [a, b] =>
      match get a, get b with
      | .cand32 c, .const32 k => some (.sub32 c k.toNat)
      | _, _ => none
    | _, _, _ => none
  | .zext src dst =>
    match src, dst, args with
    | .w8, .w64, [a] =>
      match get a with | .byte8 off => some (.byte64 off) | _ => none
    | .w32, .w64, [a] =>
      match get a with
      | .cand32 c => some (.cand64 c)
      | .byteShr32 off => some (.byteShr64 off)
      | .const32 kv => if kv == 1#32 && zeroDelta then some (.delta 1) else none
      | _ => none
    | _, _, _ => none
  | .trunc src dst =>
    match src, dst, args with
    | .w64, .w32, [a] =>
      match get a with
      | .byte64 off => some (.byte32 off)
      | .cand64 c => some (.cand32 c)
      | .byteShr64 off => some (.byteShr32 off)
      | _ => none
    | .w64, .w16, [a] =>
      match get a with | .cand64 c => some (.cand16 c) | _ => none
    | _, _, _ => none
  | .insertBits w lo width =>
    match w, lo, width, args with
    | .w32, 8, 4, [a, b] =>
      match get a, get b with
      | .byte32 o0, .byte32 o1 =>
        if o1 == o0 + 1 && o0 % 3 == 0 && o0 < 24 then some (.cand32 (2 * (o0 / 3))) else none
      | _, _ => none
    | _, _, _, _ => none
  | .cmp pred w =>
    match pred, w, args with
    | .uge, .w32, [a, b] =>
      match get a, get b with
      | .cand32 c, .const32 k =>
        if k.toNat == 3328 || k.toNat == 3329 then some (.uge32 c k.toNat) else none
      | _, _ => none
    | .eq, .w32, [a, b] =>
      match get a, get b with
      | .sub32 c imm, .const32 kv => if kv == 0#32 then some (.eq32 c imm) else some .ign
      | _, _ => some .ign
    | .slt, .w32, [_, _] => some .ign
    | _, _, _ => none
  | .ovf _ _ => match args with | [_, _] => some .ign | _ => none
  | .boolNot =>
    match args with
    | [a] =>
      match get a with
      | .uge32 c imm => if imm == 3329 then some (.lt3329 c true) else none
      | .eq32 c imm => some (.ne32 c imm)
      | .gt3328 c => some (.lt3329 c true)
      | .lt3329 c pos => some (.lt3329 c (!pos))
      | _ => none
    | _ => none
  | .boolAnd =>
    match args with
    | [a, b] =>
      match get a, get b with
      | .uge32 c imm1, .ne32 c' imm2 =>
        if imm1 == 3328 && imm2 == 3328 && c == c' then some (.gt3328 c) else none
      | _, _ => none
    | _ => none
  | _ => none

private def stepRejPure (zeroDelta : Bool) (p : CorePureOp) (args : List VarId) (env : List RejVal) :
    Option RejVal :=
  stepRejPureWith zeroDelta p args (rejEnvGet env)

private theorem stepRejPureWith_congr (zeroDelta : Bool) (p : CorePureOp) (args : List VarId)
    {g1 g2 : VarId → RejVal} (h : ∀ v, g1 v = g2 v) :
    stepRejPureWith zeroDelta p args g1 = stepRejPureWith zeroDelta p args g2 := by
  have hEq : g1 = g2 := funext h
  rw [hEq]

private def stepRejOp (zeroDelta : Bool) (op : Op) (env : List RejVal) (wrote : Option (Nat × Nat)) :
    Option (List RejVal × Option (Nat × Nat)) :=
  match op with
  | .pure p args => (stepRejPure zeroDelta p args env).map fun r => (r :: env, wrote)
  | .load .w8 a =>
    match rejEnvGet env a with
    | .srcOff off => if off < 24 then some (.byte8 off :: env, wrote) else none
    | _ => none
  | .store .w16 a v =>
    match wrote, rejEnvGet env a, rejEnvGet env v with
    | none, .hwsCur, .cand16 c => if zeroDelta then some (env, some (0, c)) else none
    | none, .hwsAddr k, .cand16 c => some (env, some (k, c))
    | _, _, _ => none
  | _ => none

private def stepRejOps (zeroDelta : Bool) :
    List Op → List RejVal → Option (Nat × Nat) → Option (List RejVal × Option (Nat × Nat))
  | [], env, w => some (env, w)
  | op :: rest, env, w =>
    match stepRejOp zeroDelta op env w with
    | none => none
    | some (env', w') => stepRejOps zeroDelta rest env' w'

private def rejCondInfo : RejVal → Option (Nat × Bool)
  | .lt3329 c true => some (c, false)
  | .lt3329 c false => some (c, true)
  | .uge32 c 3329 => some (c, true)
  | .gt3328 c => some (c, true)
  | _ => none

private def normRejOut (shift : Nat) : List RejVal → Option (List RejVal)
  | [] => some []
  | .delta k :: rest =>
    if k == shift then (normRejOut shift rest).map (.delta 0 :: ·) else none
  | .deltaShl1 _ :: _ => none
  | .hwsAddr _ :: _ => none
  | .ign :: _ => none
  | v :: rest => (normRejOut shift rest).map (v :: ·)

private def rejCarryPrefix (nPre : Nat) : List RejVal :=
  (List.range nPre).map .carry ++ [.x11, .sampled, .hwsBase, .srcOff 11, .rem]

private def rejInitSig (nPre : Nat) : List RejVal := rejCarryPrefix nPre
private def rejExitSig (nPre : Nat) (shift : Nat) : List RejVal := rejCarryPrefix nPre ++ [.delta shift]

private def rejDagOrder (base : BlockId) : List (BlockId × Nat × Option Nat) :=
  [ (base + 36, 16, some 15), (base + 22, 16, some 15),
    (base + 35, 15, some 14), (base + 21, 15, none),
    (base + 34, 14, some 13), (base + 20, 14, none),
    (base + 33, 13, some 12), (base + 19, 13, none),
    (base + 32, 12, some 11), (base + 18, 12, none),
    (base + 31, 11, some 10), (base + 17, 11, none),
    (base + 30, 10, some 9),  (base + 16, 10, none),
    (base + 29, 9, some 8),   (base + 15, 9, none),
    (base + 28, 8, some 7),   (base + 14, 8, none),
    (base + 27, 7, some 6),   (base + 13, 7, none),
    (base + 26, 6, some 5),   (base + 12, 6, none),
    (base + 25, 5, some 4),   (base + 11, 5, none),
    (base + 24, 4, some 3),   (base + 10, 4, none),
    (base + 23, 3, some 2),   (base + 9, 3, none),
    (base + 8, 2, none),      (base + 7, 2, some 1),
    (base + 6, 1, none),      (base + 5, 2, none),
    (base + 4, 1, some 0),    (base + 3, 0, none) ]

private def rejNodeSig (base : BlockId) (nPre : Nat) (bid : BlockId) : Option (List RejVal) :=
  if bid < base + 3 then none
  else
    let pre := rejCarryPrefix nPre
    match bid - base with
    | 3  => some pre
    | 4  => some (pre ++ [.hwsCur, .byte64 1, .cand64 0])
    | 5  => some (pre ++ [.hwsCur, .delta 0])
    | 6  => some (pre ++ [.hwsCur, .byte64 1])
    | 7  => some (pre ++ [.hwsCur, .cand64 1, .delta 0])
    | 8  => some (pre ++ [.hwsCur, .delta 0])
    | 9  => some (pre ++ [.hwsCur, .byte64 4, .delta 0])
    | 10 => some (pre ++ [.hwsCur, .delta 0])
    | 11 => some (pre ++ [.hwsCur, .byte64 7, .delta 0])
    | 12 => some (pre ++ [.hwsCur, .delta 0])
    | 13 => some (pre ++ [.hwsCur, .byte64 10, .delta 0])
    | 14 => some (pre ++ [.hwsCur, .delta 0])
    | 15 => some (pre ++ [.hwsCur, .byte64 13, .delta 0])
    | 16 => some (pre ++ [.hwsCur, .delta 0])
    | 17 => some (.byte64 17 :: pre ++ [.hwsCur, .byte64 16, .delta 0])
    | 18 => some (pre ++ [.hwsCur, .delta 0])
    | 19 => some (.byte64 20 :: pre ++ [.hwsCur, .byte64 19, .delta 0])
    | 20 => some (pre ++ [.hwsCur, .delta 0])
    | 21 => some (.byte64 23 :: pre ++ [.hwsCur, .byte64 22, .delta 0])
    | 22 => some (pre ++ [.hwsCur, .cand64 15, .delta 0])
    | 23 => some (.cand64 2 :: pre ++ [.hwsCur, .byte64 4, .delta 0])
    | 24 => some (pre ++ [.hwsCur, .cand64 3, .delta 0])
    | 25 => some (.cand64 4 :: pre ++ [.hwsCur, .byte64 7, .delta 0])
    | 26 => some (pre ++ [.hwsCur, .cand64 5, .delta 0])
    | 27 => some (.cand64 6 :: pre ++ [.hwsCur, .byte64 10, .delta 0])
    | 28 => some (pre ++ [.hwsCur, .cand64 7, .delta 0])
    | 29 => some (.cand64 8 :: pre ++ [.hwsCur, .byte64 13, .delta 0])
    | 30 => some (pre ++ [.hwsCur, .cand64 9, .delta 0])
    | 31 => some (.byte64 17 :: .cand64 10 :: pre ++ [.hwsCur, .byte64 16, .delta 0])
    | 32 => some (pre ++ [.hwsCur, .cand64 11, .delta 0])
    | 33 => some (.byte64 20 :: .cand64 12 :: pre ++ [.hwsCur, .byte64 19, .delta 0])
    | 34 => some (pre ++ [.hwsCur, .cand64 13, .delta 0])
    | 35 => some (.byte64 23 :: .cand64 14 :: pre ++ [.hwsCur, .byte64 22, .delta 0])
    | 36 => some (pre ++ [.hwsCur, .cand64 15, .delta 0])
    | _  => none

private def checkRejTarget (bExit : BlockId) (nPre shift : Nat) (srcZero : Bool)
    (checked : List (BlockId × Nat × Option Nat)) (sigOf : BlockId → Option (List RejVal))
    (nb : BlockId) (outVals : List RejVal) (expStage : Nat) (expPend : Option Nat) : Bool :=
  if nb == bExit then
    expStage == 16 && expPend.isNone && (outVals == rejExitSig nPre shift)
  else
    match lookupNat checked nb, sigOf nb, normRejOut shift outVals with
    | some (st, pd), some expIn, some normOut =>
      st == expStage && pd == expPend && normOut == expIn &&
      (hasDeltaVal expIn || (srcZero && shift == 0))
    | _, _, _ => false

private def checkRejNode (fn : V4Fn) (bExit : BlockId) (nPre : Nat)
    (checked : List (BlockId × Nat × Option Nat)) (sigOf : BlockId → Option (List RejVal))
    (bid : BlockId) (stage : Nat) (pend : Option Nat) : Bool :=
  match sigOf bid, fn.blocks[bid]? with
  | some inVals, some blk =>
    let zeroDelta := !hasDeltaVal inVals
    match stepRejOps zeroDelta blk.ops inVals.reverse none with
    | some (env', wrote) =>
      let wOk : Bool := match pend, wrote with
        | none, none => true
        | some c, some (0, c') => c == c'
        | some _, none => true
        | _, _ => false
      let didWrite := wrote.isSome
      let shift := if didWrite then 1 else 0
      let remPend := if didWrite then none else pend
      if !wOk then false
      else match blk.term with
      | .br nb na =>
        checkRejTarget bExit nPre shift zeroDelta checked sigOf nb (na.map (rejEnvGet env')) stage remPend
      | .condBr cv tb ta eb ea =>
        if remPend.isSome || !(stage < 16) then false
        else match rejCondInfo (rejEnvGet env' cv) with
        | some (c, flip) =>
          if c != stage then false
          else
            let tVals := ta.map (rejEnvGet env')
            let eVals := ea.map (rejEnvGet env')
            let (accB, accV, rejB, rejV) := if flip then (eb, eVals, tb, tVals) else (tb, tVals, eb, eVals)
            checkRejTarget bExit nPre shift zeroDelta checked sigOf accB accV (stage + 1) (some stage) &&
            checkRejTarget bExit nPre shift zeroDelta checked sigOf rejB rejV (stage + 1) none
        | none => false
      | _ => false
    | none => false
  | _, _ => false

private def checkRejDag (fn : V4Fn) (bExit : BlockId) (nPre : Nat)
    (sigOf : BlockId → Option (List RejVal)) :
    List (BlockId × Nat × Option Nat) → List (BlockId × Nat × Option Nat) → Bool
  | [], _ => true
  | (bid, st, pd) :: rest, checked =>
    checkRejNode fn bExit nPre checked sigOf bid st pd &&
    checkRejDag fn bExit nPre sigOf rest ((bid, st, pd) :: checked)

private def stepRejOpFE (zeroDelta : Bool) (op : Op) (cenv : EChunkEnv RejVal) (wrote : Option (Nat × Nat)) :
    Option (EChunkEnv RejVal × Option (Nat × Nat)) :=
  match op with
  | .pure p args => (stepRejPureWith zeroDelta p args (cenv.getD .ign)).map fun r => (cenv.push r, wrote)
  | .load .w8 a =>
    match cenv.getD .ign a with
    | .srcOff off => if off < 24 then some (cenv.push (.byte8 off), wrote) else none
    | _ => none
  | .store .w16 a v =>
    match wrote, cenv.getD .ign a, cenv.getD .ign v with
    | none, .hwsCur, .cand16 c => if zeroDelta then some (cenv, some (0, c)) else none
    | none, .hwsAddr k, .cand16 c => some (cenv, some (k, c))
    | _, _, _ => none
  | _ => none

private def stepRejOpsFE (zeroDelta : Bool) :
    List Op → EChunkEnv RejVal → Option (Nat × Nat) → Option (EChunkEnv RejVal × Option (Nat × Nat))
  | [], cenv, w => some (cenv, w)
  | op :: rest, cenv, w =>
    match stepRejOpFE zeroDelta op cenv w with
    | none => none
    | some (cenv', w') => stepRejOpsFE zeroDelta rest cenv' w'

private theorem stepRejOpFE_eq (zeroDelta : Bool) (op : Op) (cenv : EChunkEnv RejVal) (w : Option (Nat × Nat)) :
    match stepRejOpFE zeroDelta op cenv w, stepRejOp zeroDelta op cenv.toList w with
    | none, none => True
    | some (ce', w1), some (e', w2) => ce'.toList = e' ∧ w1 = w2
    | _, _ => False := by
  have hGet : ∀ v, cenv.getD .ign v = rejEnvGet cenv.toList v := fun v => cenv.getD_eq_toList .ign v
  cases op with
  | pure p args =>
      simp only [stepRejOpFE, stepRejOp, stepRejPure, stepRejPureWith_congr zeroDelta p args hGet]
      cases stepRejPureWith zeroDelta p args (rejEnvGet cenv.toList) with
      | none => trivial
      | some r => exact ⟨EChunkEnv.toList_push r cenv, rfl⟩
  | load lw a =>
      cases lw with
      | w8 =>
          simp only [stepRejOpFE, stepRejOp, hGet]
          cases rejEnvGet cenv.toList a with
          | srcOff off =>
              dsimp only
              by_cases hlt : off < 24
              · rw [ite_eq_left hlt, ite_eq_left hlt]; exact ⟨EChunkEnv.toList_push (.byte8 off) cenv, rfl⟩
              · rw [ite_eq_right hlt, ite_eq_right hlt]; trivial
          | _ => trivial
      | w16 | w32 | w64 | w128 => trivial
  | store sw a v =>
      cases sw with
      | w16 =>
          simp only [stepRejOpFE, stepRejOp, hGet]
          cases w with
          | some _ => trivial
          | none =>
              cases rejEnvGet cenv.toList a with
              | hwsCur =>
                  cases rejEnvGet cenv.toList v with
                  | cand16 c =>
                      dsimp only
                      by_cases hz : zeroDelta = true
                      · rw [ite_eq_left hz, ite_eq_left hz]; exact ⟨rfl, rfl⟩
                      · rw [ite_eq_right hz, ite_eq_right hz]; trivial
                  | _ => trivial
              | hwsAddr k =>
                  cases rejEnvGet cenv.toList v with
                  | cand16 c => exact ⟨rfl, rfl⟩
                  | _ => trivial
              | _ => trivial
      | w8 | w32 | w64 | w128 => trivial
  | _ => trivial

private theorem stepRejOpsFE_eq (zeroDelta : Bool) :
    ∀ (ops : List Op) (cenv : EChunkEnv RejVal) (w : Option (Nat × Nat)),
      match stepRejOpsFE zeroDelta ops cenv w, stepRejOps zeroDelta ops cenv.toList w with
      | none, none => True
      | some (ce', w1), some (e', w2) => ce'.toList = e' ∧ w1 = w2
      | _, _ => False
  | [], _, _ => ⟨rfl, rfl⟩
  | op :: rest, cenv, w => by
      simp only [stepRejOpsFE, stepRejOps]
      have h1 := stepRejOpFE_eq zeroDelta op cenv w
      cases hF : stepRejOpFE zeroDelta op cenv w with
      | none => cases hS : stepRejOp zeroDelta op cenv.toList w with | none => trivial | some _ => simp only [hF, hS] at h1
      | some pF =>
          cases hS : stepRejOp zeroDelta op cenv.toList w with
          | none => simp only [hF, hS] at h1
          | some pS =>
              simp only [hF, hS] at h1; rcases pF with ⟨ce1, w1⟩; rcases pS with ⟨e1, w2⟩
              rcases h1 with ⟨rfl, rfl⟩
              exact stepRejOpsFE_eq zeroDelta rest ce1 w1

private def checkRejTargetFE (bExit : BlockId) (nPre shift : Nat) (srcZero : Bool)
    (checked : MlKemV5SymEngine.NatTrie (Nat × Option Nat)) (sigOf : BlockId → Option (List RejVal))
    (nb : BlockId) (outVals : List RejVal) (expStage : Nat) (expPend : Option Nat) : Bool :=
  if nb == bExit then
    expStage == 16 && expPend.isNone && (outVals == rejExitSig nPre shift)
  else
    match checked.get? nb, sigOf nb, normRejOut shift outVals with
    | some (st, pd), some expIn, some normOut =>
      st == expStage && pd == expPend && normOut == expIn &&
      (hasDeltaVal expIn || (srcZero && shift == 0))
    | _, _, _ => false

private def checkRejNodeFE (bExit : BlockId) (nPre : Nat)
    (checked : MlKemV5SymEngine.NatTrie (Nat × Option Nat)) (sigOf : BlockId → Option (List RejVal))
    (bid : BlockId) (stage : Nat) (pend : Option Nat) : Bool :=
  match sigOf bid, encaps1BlkTree.get? bid with
  | some inVals, some blk =>
    let zeroDelta := !hasDeltaVal inVals
    match stepRejOpsFE zeroDelta blk.ops (EChunkEnv.ofArgs inVals) none with
    | some (cenv', wrote) =>
      let wOk : Bool := match pend, wrote with
        | none, none => true
        | some c, some (0, c') => c == c'
        | some _, none => true
        | _, _ => false
      let didWrite := wrote.isSome
      let shift := if didWrite then 1 else 0
      let remPend := if didWrite then none else pend
      if !wOk then false
      else match blk.term with
      | .br nb na =>
        checkRejTargetFE bExit nPre shift zeroDelta checked sigOf nb (na.map (cenv'.getD .ign)) stage remPend
      | .condBr cv tb ta eb ea =>
        if remPend.isSome || !(stage < 16) then false
        else match rejCondInfo (cenv'.getD .ign cv) with
        | some (c, flip) =>
          if c != stage then false
          else
            let tVals := ta.map (cenv'.getD .ign)
            let eVals := ea.map (cenv'.getD .ign)
            let (accB, accV, rejB, rejV) := if flip then (eb, eVals, tb, tVals) else (tb, tVals, eb, eVals)
            checkRejTargetFE bExit nPre shift zeroDelta checked sigOf accB accV (stage + 1) (some stage) &&
            checkRejTargetFE bExit nPre shift zeroDelta checked sigOf rejB rejV (stage + 1) none
        | none => false
      | _ => false
    | none => false
  | _, _ => false

private def checkRejDagFE (bExit : BlockId) (nPre : Nat)
    (sigOf : BlockId → Option (List RejVal)) :
    List (BlockId × Nat × Option Nat) → MlKemV5SymEngine.NatTrie (Nat × Option Nat) → Bool
  | [], _ => true
  | (bid, st, pd) :: rest, checked =>
    checkRejNodeFE bExit nPre checked sigOf bid st pd &&
    MlKemV5RejKeccak.forceTrie (checked.set bid (some (st, pd))) fun checked' =>
      checkRejDagFE bExit nPre sigOf rest checked'

private theorem checkRejTargetFE_eq (bExit : BlockId) (nPre shift : Nat) (srcZero : Bool)
    {t : MlKemV5SymEngine.NatTrie (Nat × Option Nat)} {checked : List (BlockId × Nat × Option Nat)}
    (hT : ∀ nb, t.get? nb = lookupNat checked nb)
    (sigOf : BlockId → Option (List RejVal)) (nb : BlockId) (outVals : List RejVal)
    (expStage : Nat) (expPend : Option Nat) :
    checkRejTargetFE bExit nPre shift srcZero t sigOf nb outVals expStage expPend =
      checkRejTarget bExit nPre shift srcZero checked sigOf nb outVals expStage expPend := by
  unfold checkRejTargetFE checkRejTarget
  rw [hT nb]

private theorem checkRejNodeFE_eq (bExit : BlockId) (nPre : Nat)
    {t : MlKemV5SymEngine.NatTrie (Nat × Option Nat)} {checked : List (BlockId × Nat × Option Nat)}
    (hT : ∀ nb, t.get? nb = lookupNat checked nb)
    (sigOf : BlockId → Option (List RejVal)) (bid : BlockId) (stage : Nat) (pend : Option Nat) :
    checkRejNodeFE bExit nPre t sigOf bid stage pend =
      checkRejNode mlkemV5Encaps1_l1 bExit nPre checked sigOf bid stage pend := by
  unfold checkRejNodeFE checkRejNode
  rw [encaps1BlkTree_get?]
  cases sigOf bid with
  | none => rfl
  | some inVals =>
      cases mlkemV5Encaps1_l1.blocks[bid]? with
      | none => rfl
      | some blk =>
          dsimp only
          have hOps := stepRejOpsFE_eq (!hasDeltaVal inVals) blk.ops (EChunkEnv.ofArgs inVals) none
          rw [EChunkEnv.toList_ofArgs] at hOps
          cases hF : stepRejOpsFE (!hasDeltaVal inVals) blk.ops (EChunkEnv.ofArgs inVals) none with
          | none =>
              cases hS : stepRejOps (!hasDeltaVal inVals) blk.ops inVals.reverse none with
              | none => rfl
              | some _ => simp only [hF, hS] at hOps
          | some pF =>
              cases hS : stepRejOps (!hasDeltaVal inVals) blk.ops inVals.reverse none with
              | none => simp only [hF, hS] at hOps
              | some pS =>
                  simp only [hF, hS] at hOps; rcases pF with ⟨ce', w1⟩; rcases pS with ⟨e', w2⟩
                  rcases hOps with ⟨rfl, rfl⟩
                  have hGet : ∀ v, ce'.getD .ign v = rejEnvGet ce'.toList v := fun v => ce'.getD_eq_toList .ign v
                  have hMap : ∀ vs : List VarId, vs.map (ce'.getD .ign) = vs.map (rejEnvGet ce'.toList) :=
                    fun vs => List.map_congr_left fun v _ => hGet v
                  dsimp only
                  generalize (match pend, w1 with
                    | none, none => true
                    | some c, some (0, c') => c == c'
                    | some _, none => true
                    | _, _ => false) = wOk
                  cases wOk with
                  | false => rfl
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases blk.term with
                      | br nb na =>
                          dsimp only
                          rw [hMap, checkRejTargetFE_eq _ _ _ _ hT]
                      | condBr cv tb ta eb ea =>
                          dsimp only
                          rw [hGet cv, hMap ta, hMap ea]
                          cases ((if w1.isSome then none else pend).isSome || !(stage < 16)) with
                          | true => rfl
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              cases rejCondInfo (rejEnvGet ce'.toList cv) with
                              | none => rfl
                              | some p =>
                                  rcases p with ⟨c, flip⟩
                                  dsimp only
                                  cases (c != stage) with
                                  | true => rfl
                                  | false =>
                                      simp only [Bool.false_eq_true, ↓reduceIte]
                                      cases flip <;> simp only [↓reduceIte, Bool.false_eq_true, checkRejTargetFE_eq _ _ _ _ hT]
                      | _ => rfl

private theorem checkRejDagFE_eq (bExit : BlockId) (nPre : Nat)
    (sigOf : BlockId → Option (List RejVal)) :
    ∀ (order : List (BlockId × Nat × Option Nat))
      (t : MlKemV5SymEngine.NatTrie (Nat × Option Nat))
      (checked : List (BlockId × Nat × Option Nat)),
      (∀ nb, t.get? nb = lookupNat checked nb) →
      checkRejDagFE bExit nPre sigOf order t =
        checkRejDag mlkemV5Encaps1_l1 bExit nPre sigOf order checked
  | [], _, _, _ => rfl
  | (bid, st, pd) :: rest, t, checked, hT => by
      simp only [checkRejDagFE, checkRejDag]
      have hForce : ∀ (tr : MlKemV5SymEngine.NatTrie (Nat × Option Nat))
          (k : MlKemV5SymEngine.NatTrie (Nat × Option Nat) → Bool),
          MlKemV5RejKeccak.forceTrie tr k = k tr := fun tr k => by cases tr <;> rfl
      rw [hForce, checkRejNodeFE_eq bExit nPre hT]
      congr 1
      refine checkRejDagFE_eq bExit nPre sigOf rest _ ((bid, st, pd) :: checked) fun nb => ?_
      rw [MlKemV5SymEngine.NatTrie.get?_set, hT nb]
      simp only [lookupNat]
      by_cases hEq : bid = nb
      · subst hEq; simp only [Nat.beq_refl, ↓reduceIte]
      · have hNe : Nat.beq bid nb = false := by
          cases hb : Nat.beq bid nb with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hEq
        have hNe' : nb ≠ bid := Ne.symm hEq
        simp only [hNe, hNe', Bool.false_eq_true, ↓reduceIte]

private theorem checkRejDagFE_init_chk :
    checkRejDagFE 46 35 (rejNodeSig 46 35) (rejDagOrder 46) .empty = true := by
  rfl_kernel

private theorem checkRejDagFE_refill_chk :
    checkRejDagFE 103 34 (rejNodeSig 103 34) (rejDagOrder 103) .empty = true := by
  rfl_kernel

private theorem checkRejDag_init_true :
    checkRejDag mlkemV5Encaps1_l1 46 35 (rejNodeSig 46 35) (rejDagOrder 46) [] = true := by
  rw [← checkRejDagFE_eq 46 35 (rejNodeSig 46 35) (rejDagOrder 46) .empty [] (fun _ => rfl)]
  exact checkRejDagFE_init_chk

private theorem checkRejDag_refill_true :
    checkRejDag mlkemV5Encaps1_l1 103 34 (rejNodeSig 103 34) (rejDagOrder 103) [] = true := by
  rw [← checkRejDagFE_eq 103 34 (rejNodeSig 103 34) (rejDagOrder 103) .empty [] (fun _ => rfl)]
  exact checkRejDagFE_refill_chk

private def RejEnvMatches (ev : RejVal → Val) (env : List RejVal) (cenv : List Val) : Prop :=
  env.length = cenv.length ∧ ∀ (i : Nat) (rv : RejVal), env[i]? = some rv → rv ≠ .ign → cenv[i]? = some (ev rv)

private theorem rejEnvMatches_map (ev : RejVal → Val) (env : List RejVal) :
    RejEnvMatches ev env (env.map ev) := by
  refine ⟨by simp, fun i rv hI _ => ?_⟩
  simp [List.getElem?_map, hI]

private theorem rejEnvMatches_cons {ev : RejVal → Val} {env : List RejVal} {cenv : List Val}
    (hM : RejEnvMatches ev env cenv) (rv : RejVal) (v : Val) (hV : rv ≠ .ign → v = ev rv) :
    RejEnvMatches ev (rv :: env) (v :: cenv) := by
  refine ⟨by simp [hM.1], fun i r hI hNe => ?_⟩
  cases i with
  | zero =>
    simp at hI; subst hI; simp [hV hNe]
  | succ k =>
    exact hM.2 k r hI hNe

private theorem rejEnvMatches_get {ev : RejVal → Val} {env : List RejVal} {cenv : List Val}
    (hM : RejEnvMatches ev env cenv) {v : VarId} {rv : RejVal}
    (hGet : rejEnvGet env v = rv) (hNe : rv ≠ .ign) :
    envGet cenv v = ev rv := by
  simp only [rejEnvGet, List.getD] at hGet
  cases hI : env[v]? with
  | none => rw [hI] at hGet; simp at hGet; exact absurd hGet.symm hNe
  | some r =>
    rw [hI] at hGet; simp at hGet; subst hGet
    have hC := hM.2 v r hI hNe
    simp [envGet, List.getD, hC]

private theorem rejEnvMatches_getList {ev : RejVal → Val} {env : List RejVal} {cenv : List Val}
    (hM : RejEnvMatches ev env cenv) (vs : List VarId)
    (hNoIgn : ∀ v ∈ vs, rejEnvGet env v ≠ .ign) :
    envGetList cenv vs = (vs.map (rejEnvGet env)).map ev := by
  simp only [envGetList, List.map_map]
  apply List.map_congr_left
  intro v hv
  exact rejEnvMatches_get hM rfl (hNoIgn v hv)

private theorem normRejOut_noIgn {shift : Nat} {outVals expIn : List RejVal}
    (hNorm : normRejOut shift outVals = some expIn) : ∀ rv ∈ outVals, rv ≠ .ign := by
  induction outVals generalizing expIn with
  | nil => intro rv h; cases h
  | cons v rest ih =>
    intro rv hMem
    cases v <;> simp only [normRejOut] at hNorm
    case ign => cases hNorm
    case deltaShl1 _ => cases hNorm
    case hwsAddr _ => cases hNorm
    case delta k =>
      split at hNorm
      · simp only [Option.map_eq_some_iff] at hNorm
        rcases hNorm with ⟨r', hr', _⟩
        rcases List.mem_cons.mp hMem with rfl | hR
        · intro h; cases h
        · exact ih hr' rv hR
      · cases hNorm
    all_goals
      simp only [Option.map_eq_some_iff] at hNorm
      rcases hNorm with ⟨r', hr', _⟩
      rcases List.mem_cons.mp hMem with rfl | hR
      · intro h; cases h
      · exact ih hr' rv hR

private theorem rejExitSig_noIgn (nPre shift : Nat) : ∀ rv ∈ rejExitSig nPre shift, rv ≠ .ign := by
  intro rv hMem
  simp only [rejExitSig, rejCarryPrefix, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with (⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl) | rfl <;> intro h <;> cases h

private theorem normRejOut_eval {ab0 : BitVec 64} {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled delta shift : Nat} {chunk : List (BitVec 8)}
    {outVals expIn : List RejVal} (hNorm : normRejOut shift outVals = some expIn) :
    outVals.map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled delta chunk) =
      expIn.map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled (delta + shift) chunk) := by
  induction outVals generalizing expIn with
  | nil => cases hNorm; rfl
  | cons v rest ih =>
    cases v <;> simp only [normRejOut, Option.map_eq_some_iff] at hNorm
    case delta k =>
      split at hNorm
      · next hk =>
        simp only [Option.map_eq_some_iff] at hNorm
        rcases hNorm with ⟨r', hr', rfl⟩
        have hkeq : k = shift := Nat.eq_of_beq_eq_true hk
        subst hkeq
        simp only [List.map_cons, RejVal.eval, Nat.add_zero, ih hr']
      · cases hNorm
    case deltaShl1 _ => cases hNorm
    case hwsAddr _ => cases hNorm
    case ign => cases hNorm
    all_goals
      rcases hNorm with ⟨r', hr', rfl⟩
      simp only [List.map_cons, RejVal.eval, ih hr']

private theorem rejCarryPrefix_eval_delta (ab0 : BitVec 64) (pre : List Val) (x11Val remVal : BitVec 64)
    (hwsOff srcOff sampled d1 d2 : Nat) (chunk : List (BitVec 8)) (nPre : Nat) :
    (rejCarryPrefix nPre).map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled d1 chunk) =
      (rejCarryPrefix nPre).map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled d2 chunk) := by
  simp only [rejCarryPrefix, List.map_append, List.map_map]
  congr 1

private theorem rejCarryPrefix_eval_eq (ab0 : BitVec 64) (pre : List Val) (x11Val remVal : BitVec 64)
    (hwsOff srcOff sampled delta : Nat) (chunk : List (BitVec 8)) :
    (rejCarryPrefix pre.length).map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled delta chunk) =
      pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
              .int .w64 (ab0 + BitVec.ofNat 64 hwsOff),
              .int .w64 (ab0 + BitVec.ofNat 64 (srcOff + 11)), .int .w64 remVal] := by
  simp only [rejCarryPrefix, List.map_append, List.map_map, List.map_cons, List.map_nil, RejVal.eval]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [RejVal.eval, List.getD, List.getElem?_eq_getElem hi2]

private theorem rejExitSig_eval_eq (ab0 : BitVec 64) (pre : List Val) (x11Val remVal : BitVec 64)
    (hwsOff srcOff sampled delta shift : Nat) (chunk : List (BitVec 8)) (nPre : Nat) :
    (rejExitSig nPre shift).map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled delta chunk) =
      (rejCarryPrefix nPre).map (RejVal.eval ab0 pre x11Val remVal hwsOff srcOff sampled 0 chunk) ++
        [.int .w64 (BitVec.ofNat 64 (delta + shift))] := by
  simp only [rejExitSig, List.map_append, List.map_cons, List.map_nil, RejVal.eval,
    rejCarryPrefix_eval_delta ab0 pre x11Val remVal hwsOff srcOff sampled delta 0 chunk nPre]

private theorem rejCondInfo_ne_ign {v : RejVal} {c : Nat} {flip : Bool}
    (hInfo : rejCondInfo v = some (c, flip)) : v ≠ .ign := by
  intro h; subst h; simp [rejCondInfo] at hInfo

private theorem rejCondInfo_sound {ab0 : BitVec 64} {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled delta c : Nat} {chunk : List (BitVec 8)} {v : RejVal} {flip : Bool}
    (hInfo : rejCondInfo v = some (c, flip)) :
    v.eval ab0 pre x11Val remVal hwsOff srcOff sampled delta chunk =
      .bool (if flip then !decide (rejCandNat chunk c < mlkemQ) else decide (rejCandNat chunk c < mlkemQ)) := by
  unfold rejCondInfo at hInfo
  split at hInfo
  · simp at hInfo; rcases hInfo with ⟨rfl, rfl⟩; simp [RejVal.eval]
  · simp at hInfo; rcases hInfo with ⟨rfl, rfl⟩; simp [RejVal.eval]
  · next c' =>
    simp at hInfo; rcases hInfo with ⟨rfl, rfl⟩
    simp only [RejVal.eval, ↓reduceIte, Val.bool.injEq]
    have hLt := rejCandW32_lt_3329 chunk c'
    by_cases h : rejCandNat chunk c' < mlkemQ
    · have h1 : rejCandW32 chunk c' < 3329#32 := hLt.mpr h
      have h2 : ¬ (BitVec.ofNat 32 3329 ≤ rejCandW32 chunk c') := fun hle => Nat.not_lt.mpr hle h1
      simp [h, h2]
    · have h1 : ¬ (rejCandW32 chunk c' < 3329#32) := mt hLt.mp h
      have h2 : BitVec.ofNat 32 3329 ≤ rejCandW32 chunk c' := Nat.le_of_not_lt h1
      simp [h, h2]
  · simp at hInfo; rcases hInfo with ⟨rfl, rfl⟩; simp [RejVal.eval]
  · cases hInfo

private theorem val_asInt_int (w : W) (x : BitVec w.bits) : (Val.int w x).asInt w = x := by
  simp [Val.asInt]

private theorem argAt_0_1 (x : Val) : argAt [x] 0 = x := rfl
private theorem argAt_0_2 (x y : Val) : argAt [x, y] 0 = x := rfl
private theorem argAt_1_2 (x y : Val) : argAt [x, y] 1 = y := rfl

private theorem stepRejPure_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled delta : Nat} {chunk : List (BitVec 8)}
    {zeroDelta : Bool} {p : CorePureOp} {args : List VarId} {env : List RejVal} {cenv : List Val} {r : RejVal}
    (hM : RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env cenv)
    (hZero : zeroDelta = true → delta = 0)
    (hStep : stepRejPure zeroDelta p args env = some r) (hNe : r ≠ .ign) :
    evalCorePureOp symAddr ab tls p (envGetList cenv args) =
      r.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk := by
  let ev := RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk
  have hModAdd : ∀ (off : Nat) (kv : BitVec 64),
      ab 0 + BitVec.ofNat 64 (srcOff + off) + kv =
        ab 0 + BitVec.ofNat 64 (srcOff + (off + kv.toNat) % 2 ^ 64) := by
    intro off kv; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hShl1 : ∀ (n : Nat), BitVec.ofNat 64 n <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 * n) := by
    intro n; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hGet1 : ∀ {a : VarId} {ra : RejVal}, rejEnvGet env a = ra → ra ≠ .ign →
      envGetList cenv [a] = [ev ra] := fun ha hNe => by
    simp only [envGetList, List.map_cons, List.map_nil, rejEnvMatches_get hM ha hNe, ev]
  have hGet2 : ∀ {a b : VarId} {ra rb : RejVal}, rejEnvGet env a = ra → rejEnvGet env b = rb →
      ra ≠ .ign → rb ≠ .ign → envGetList cenv [a, b] = [ev ra, ev rb] := fun ha hb hNeA hNeB => by
    simp only [envGetList, List.map_cons, List.map_nil,
      rejEnvMatches_get hM ha hNeA, rejEnvMatches_get hM hb hNeB, ev]
  cases p with
  | const w v =>
    cases w <;> cases args <;> simp only [stepRejPure, stepRejPureWith] at hStep
    all_goals first | cases hStep; rfl | cases hStep
  | bin bop w =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | srcOff off =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const64 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · cases hStep
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hModAdd]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | hwsBase =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | sampledShl1 =>
          rw [hb] at hStep; cases hStep
          rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
          simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        | _ => rw [hb] at hStep; cases hStep
      | hwsCur =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | deltaShl1 dk =>
          rw [hb] at hStep; cases hStep
          rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
          simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 3; omega
        | _ => rw [hb] at hStep; cases hStep
      | delta dk =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const64 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h1 : kv = 1#64 := eq_of_beq hkv; subst h1
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval]
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add, Nat.add_assoc]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | sampled =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const64 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h1 : kv = 1#64 := eq_of_beq hkv; subst h1
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hShl1]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | delta dk =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const64 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h1 : kv = 1#64 := eq_of_beq hkv; subst h1
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hShl1]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | const64 v1 =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const64 v2 =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hCond =>
            cases hStep
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨rfl, rfl⟩, hz⟩
            have hd0 := hZero hz
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hd0, Nat.add_zero]
            rfl
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | byte32 off =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const32 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h4 : kv = 4#32 := eq_of_beq hkv; subst h4
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval]
            rfl
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | byte32 off =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const32 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h4 : kv = 4#32 := eq_of_beq hkv; subst h4
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval]
            rfl
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | byteShr32 o1 =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | byteShl32 o2 =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hCond =>
            cases hStep
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
            have hC : rejCandW32 chunk (2 * (o1 / 3) + 1) = rej12D2W32 (chunk.getD o1 0#8) (chunk.getD o2 0#8) := by
              unfold rejCandW32
              simp [show (2 * (o1 / 3) + 1) / 2 = o1 / 3 by omega,
                show 3 * (o1 / 3) + 1 = o1 by omega, show 3 * (o1 / 3) + 2 = o2 by omega]
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, lsr4_or_shl4_eq_rej12D2W32, ← hC]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | cand32 c =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const32 kv =>
          rw [hb] at hStep; cases hStep
          rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
          have hKv : BitVec.ofNat 32 kv.toNat = kv := BitVec.eq_of_toNat_eq (by simp)
          simp only [ev, evalCorePureOp, evalBinOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hKv]
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | zext src dst =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a =>
      cases ha : rejEnvGet env a with
      | byte8 off =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
      | _ => rw [ha] at hStep; cases hStep
    · next a =>
      cases ha : rejEnvGet env a with
      | cand32 c =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
      | byteShr32 off =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
      | const32 kv =>
        rw [ha] at hStep; dsimp only at hStep; split at hStep
        · next hCond =>
          cases hStep
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨rfl, hz⟩
          have hd0 := hZero hz; rw [hGet1 ha (by intro h; cases h)]
          simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval, hd0, Nat.zero_add]
          rfl
        · cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | trunc src dst =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a =>
      cases ha : rejEnvGet env a with
      | byte64 off =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
        congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; have hi32 : i < 32 := hi; simp [hi32]
      | cand64 c =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
        congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; have hi32 : i < 32 := hi; simp [hi32]
      | byteShr64 off =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
        apply congrArg (Val.int .w32); apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi32 : i < 32 := hi
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hi32, show i < 64 by omega, decide_true, Bool.true_and]
      | _ => rw [ha] at hStep; cases hStep
    · next a =>
      cases ha : rejEnvGet env a with
      | cand64 c =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, val_asInt_int, RejVal.eval]
        apply congrArg (Val.int .w16); apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi16 : i < 16 := hi; simp [hi16, show i < 64 by omega, show i < 32 by omega]
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | insertBits w lo width =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | byte32 o0 =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | byte32 o1 =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hCond =>
            cases hStep
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
            have hC : rejCandW32 chunk (2 * (o0 / 3)) = rej12D1W32 (chunk.getD o0 0#8) (chunk.getD o1 0#8) := by
              unfold rejCandW32
              simp [show (2 * (o0 / 3)) % 2 = 0 by omega, show (2 * (o0 / 3)) / 2 = o0 / 3 by omega,
                show 3 * (o0 / 3) = o0 by omega, hCond.1.1]
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, bvInsertBits_8_4_eq_rej12D1W32, ← hC]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | cmp pred w =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | cand32 c =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const32 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · cases hStep
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            have hKv : BitVec.ofNat 32 kv.toNat = kv := BitVec.eq_of_toNat_eq (by simp)
            simp only [ev, evalCorePureOp, evalCmpPred, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval,
              hKv, BitVec.ule, BitVec.le_def]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | sub32 c imm =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | const32 kv =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hkv =>
            cases hStep; have h0 : kv = 0#32 := eq_of_beq hkv; subst h0
            have hSubEq : (rejCandW32 chunk c - BitVec.ofNat 32 imm == 0#32) =
                (rejCandW32 chunk c == BitVec.ofNat 32 imm) := by
              cases h : rejCandW32 chunk c == BitVec.ofNat 32 imm
              · simp only [beq_eq_false_iff_ne] at h ⊢
                intro hSub
                exact h (by have hA := congrArg (· + BitVec.ofNat 32 imm) hSub; rw [BitVec.sub_add_cancel, BitVec.zero_add] at hA; exact hA)
              · simp only [beq_iff_eq] at h ⊢; rw [h]; simp
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, evalCmpPred, argAt_0_2, argAt_1_2, val_asInt_int, RejVal.eval, hSubEq]
          · cases hStep; exact absurd rfl hNe
        | _ => rw [hb] at hStep; cases hStep; exact absurd rfl hNe
      | _ => rw [ha] at hStep; cases hStep; exact absurd rfl hNe
    · cases hStep; exact absurd rfl hNe
    · cases hStep
  | ovf _ _ =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · cases hStep; exact absurd rfl hNe
    · cases hStep
  | boolNot =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a =>
      cases ha : rejEnvGet env a with
      | uge32 c imm =>
        rw [ha] at hStep; dsimp only at hStep; split at hStep
        · next himm =>
          cases hStep; have h3329 : imm = 3329 := Nat.eq_of_beq_eq_true himm; subst h3329
          have hEq : (!decide (BitVec.ofNat 32 3329 ≤ rejCandW32 chunk c)) = decide (rejCandNat chunk c < mlkemQ) := by
            have hLt := rejCandW32_lt_3329 chunk c
            by_cases h : rejCandNat chunk c < mlkemQ
            · have h1 : rejCandW32 chunk c < 3329#32 := hLt.mpr h
              have h2 : ¬ (BitVec.ofNat 32 3329 ≤ rejCandW32 chunk c) := fun hle => Nat.not_lt.mpr hle h1
              simp [h, h2]
            · have h1 : ¬ (rejCandW32 chunk c < 3329#32) := mt hLt.mp h
              have h2 : BitVec.ofNat 32 3329 ≤ rejCandW32 chunk c := Nat.le_of_not_lt h1
              simp [h, h2]
          rw [hGet1 ha (by intro h; cases h)]
          simp only [ev, evalCorePureOp, argAt_0_1, Val.asBool, RejVal.eval, ↓reduceIte, hEq]
        · cases hStep
      | eq32 c imm =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, Val.asBool, RejVal.eval]
      | gt3328 c =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        simp only [ev, evalCorePureOp, argAt_0_1, Val.asBool, RejVal.eval, Bool.not_not, ↓reduceIte]
      | lt3329 c pos =>
        rw [ha] at hStep; cases hStep; rw [hGet1 ha (by intro h; cases h)]
        cases pos
        · simp only [ev, evalCorePureOp, argAt_0_1, Val.asBool, RejVal.eval, Bool.not_false, Bool.false_eq_true, Bool.not_not, ↓reduceIte]
        · simp only [ev, evalCorePureOp, argAt_0_1, Val.asBool, RejVal.eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | boolAnd =>
    simp only [stepRejPure, stepRejPureWith] at hStep; split at hStep
    · next a b =>
      cases ha : rejEnvGet env a with
      | uge32 c1 imm1 =>
        rw [ha] at hStep
        cases hb : rejEnvGet env b with
        | ne32 c2 imm2 =>
          rw [hb] at hStep; dsimp only at hStep; split at hStep
          · next hCond =>
            cases hStep
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨rfl, rfl⟩, rfl⟩
            have hGt : (decide (BitVec.ofNat 32 3328 ≤ rejCandW32 chunk c1) &&
                !(rejCandW32 chunk c1 == BitVec.ofNat 32 3328)) = !decide (rejCandNat chunk c1 < mlkemQ) := by
              have hTN := rejCandW32_toNat chunk c1
              have hQ : mlkemQ = 3329 := rfl
              by_cases h : rejCandNat chunk c1 < mlkemQ
              · have h1 : (rejCandW32 chunk c1).toNat < 3329 := by rw [hTN]; exact h
                by_cases hEq : rejCandW32 chunk c1 = BitVec.ofNat 32 3328
                · simp [h, hEq]
                · have hNotLe : ¬ (BitVec.ofNat 32 3328 ≤ rejCandW32 chunk c1) := by
                    intro hle; have hne : (rejCandW32 chunk c1).toNat ≠ 3328 := fun ht => hEq (BitVec.eq_of_toNat_eq ht)
                    have hge : 3328 ≤ (rejCandW32 chunk c1).toNat := hle; omega
                  simp [h, hNotLe]
              · have h1 : 3329 ≤ (rejCandW32 chunk c1).toNat := by rw [hTN]; omega
                have hLe : BitVec.ofNat 32 3328 ≤ rejCandW32 chunk c1 := by
                  show (BitVec.ofNat 32 3328).toNat ≤ (rejCandW32 chunk c1).toNat; simp; omega
                have hNe : (rejCandW32 chunk c1 == BitVec.ofNat 32 3328) = false := by
                  simp only [beq_eq_false_iff_ne]; intro heq
                  have := congrArg BitVec.toNat heq; simp at this; omega
                simp [h, hLe, hNe]
            rw [hGet2 ha hb (by intro h; cases h) (by intro h; cases h)]
            simp only [ev, evalCorePureOp, argAt_0_2, argAt_1_2, Val.asBool, RejVal.eval, hGt]
          · cases hStep
        | _ => rw [hb] at hStep; cases hStep
      | _ => rw [ha] at hStep; cases hStep
    · cases hStep
  | _ => simp only [stepRejPure, stepRejPureWith] at hStep; cases hStep

private theorem stepRejOp_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled delta : Nat} {chunk stack : List (BitVec 8)}
    {extra : List BufCell} {regs : RegEnv} {Q : StepOutcome → BufMem → Prop}
    {k : List Val → RegEnv → FuncM StepOutcome} {rest : List PromotedOp}
    {zeroDelta : Bool} {op : Op} {env env' : List RejVal} {cenv : List Val} {w0 w1 : Option (Nat × Nat)}
    (hM : RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env cenv)
    (hZero : zeroDelta = true → delta = 0)
    (hLen : stack.length = 16896) (hHws : hwsOff + 544 ≤ 16896) (hSrc : srcOff + 24 ≤ 16896)
    (hChunk : (stack.drop srcOff).take 24 = chunk) (hChunkLen : chunk.length = 24)
    (hStep : stepRejOp zeroDelta op env w0 = some (env', w1))
    (hFit : ∀ k' c', w0 = none → w1 = some (k', c') → sampled + delta + k' < 272)
    (hCont : ∀ cenv' stack',
      RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env' cenv' →
      ((w1 = w0 ∧ stack' = stack) ∨
       (∃ k' c', w0 = none ∧ w1 = some (k', c') ∧
         stack' = updateBytes stack (hwsOff + 2 * (sampled + delta + k')) (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c'))))) →
      BufFuncMReaches (.init (ab 0) .full stack' :: extra)
        (evalPromotedOps symAddr ab tls rest cenv' regs k) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: extra)
      (evalPromotedOps symAddr ab tls (.orig op :: rest) cenv regs k) Q arm64BufRawSem := by
  cases op with
  | pure p args =>
    simp only [stepRejOp, Option.map_eq_some_iff] at hStep
    rcases hStep with ⟨r, hP, hEq⟩; cases hEq
    simp only [evalPromotedOps]
    exact hCont _ stack (rejEnvMatches_cons hM r _ fun hNe => stepRejPure_sound hM hZero hP hNe) (Or.inl ⟨rfl, rfl⟩)
  | load w a =>
    cases w <;> simp only [stepRejOp] at hStep
    case w8 =>
      split at hStep
      · next off ha =>
        split at hStep
        · next hOff =>
          cases hStep
          have hGa := rejEnvMatches_get hM ha (by intro h; cases h)
          have hEAddr : (envGet cenv a).as64 = ab 0 + BitVec.ofNat 64 (srcOff + off) := by rw [hGa]; rfl
          have hByte : stack[srcOff + off]'(by omega) = chunk.getD off 0#8 := by
            have hG : ((stack.drop srcOff).take 24)[off]'(by simp [hLen]; omega) = chunk[off]'(by omega) := by simp [hChunk]
            simp only [List.getElem_take, List.getElem_drop] at hG
            rw [hG]; simp [List.getD, List.getElem?_eq_getElem (by omega : off < chunk.length)]
          simp only [evalPromotedOps, hEAddr]
          refine BufFuncMReachesAux.load_at (idx := 0) (c := .init (ab 0) .full stack)
            (w := .w8) (addr := ab 0 + BitVec.ofNat 64 (srcOff + off))
            (v := .int .w8 (chunk.getD off 0#8)) rfl ?_ ?_
          · have hR := BufCell.read_init_w8 (ab 0) .full stack (srcOff + off) (by rw [hLen]; decide) (by omega)
            rw [hByte] at hR; exact hR
          · exact hCont _ stack (rejEnvMatches_cons hM _ _ fun _ => rfl) (Or.inl ⟨rfl, rfl⟩)
        · cases hStep
      · cases hStep
    all_goals cases hStep
  | store w a v =>
    cases w <;> simp only [stepRejOp] at hStep
    case w16 =>
      cases w0 with
      | some _ => simp at hStep
      | none =>
        cases ha : rejEnvGet env a with
        | hwsCur =>
          rw [ha] at hStep
          cases hv : rejEnvGet env v with
          | cand16 c =>
            rw [hv] at hStep; dsimp only at hStep; split at hStep
            · next hz =>
              cases hStep; have hd0 := hZero hz
              have hF := hFit 0 c rfl rfl
              have hGa := rejEnvMatches_get hM ha (by intro h; cases h)
              have hGv := rejEnvMatches_get hM hv (by intro h; cases h)
              have hEAddr : (envGet cenv a).as64 = ab 0 + BitVec.ofNat 64 (hwsOff + 2 * (sampled + delta + 0)) := by
                rw [hGa]; simp [RejVal.eval, hd0]
              have hEVal : envGet cenv v = .int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)) := by
                rw [hGv]; simp [RejVal.eval, rejCandW32_truncate16]
              have hEnc : Val.encodeLE .w16 (.int .w16 (BitVec.ofNat 16 (rejCandNat chunk c))) =
                  leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c)) := rfl
              simp only [evalPromotedOps, hEAddr, hEVal]
              refine BufFuncMReachesAux.store_at (idx := 0) (c := .init (ab 0) .full stack)
                (w := .w16) (addr := ab 0 + BitVec.ofNat 64 (hwsOff + 2 * (sampled + delta + 0)))
                (v := .int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)))
                (cs' := [.init (ab 0) .full (updateBytes stack (hwsOff + 2 * (sampled + delta + 0))
                  (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c))))]) rfl ?_ ?_
              · have hW := BufCell.write_init_at (ab 0) stack (hwsOff + 2 * (sampled + delta + 0)) .w16
                  (.int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)))
                  (by rw [hLen]; decide) (by rw [hLen]; simp [MemW.bytes]; omega)
                rw [hEnc] at hW; exact hW
              · exact hCont _ _ hM (Or.inr ⟨0, c, rfl, rfl, rfl⟩)
            · cases hStep
          | _ => rw [hv] at hStep; cases hStep
        | hwsAddr dk =>
          rw [ha] at hStep
          cases hv : rejEnvGet env v with
          | cand16 c =>
            rw [hv] at hStep; cases hStep
            have hF := hFit dk c rfl rfl
            have hGa := rejEnvMatches_get hM ha (by intro h; cases h)
            have hGv := rejEnvMatches_get hM hv (by intro h; cases h)
            have hEAddr : (envGet cenv a).as64 = ab 0 + BitVec.ofNat 64 (hwsOff + 2 * (sampled + delta + dk)) := by
              rw [hGa]; rfl
            have hEVal : envGet cenv v = .int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)) := by
              rw [hGv]; simp [RejVal.eval, rejCandW32_truncate16]
            have hEnc : Val.encodeLE .w16 (.int .w16 (BitVec.ofNat 16 (rejCandNat chunk c))) =
                leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c)) := rfl
            simp only [evalPromotedOps, hEAddr, hEVal]
            refine BufFuncMReachesAux.store_at (idx := 0) (c := .init (ab 0) .full stack)
              (w := .w16) (addr := ab 0 + BitVec.ofNat 64 (hwsOff + 2 * (sampled + delta + dk)))
              (v := .int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)))
              (cs' := [.init (ab 0) .full (updateBytes stack (hwsOff + 2 * (sampled + delta + dk))
                (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c))))]) rfl ?_ ?_
            · have hW := BufCell.write_init_at (ab 0) stack (hwsOff + 2 * (sampled + delta + dk)) .w16
                (.int .w16 (BitVec.ofNat 16 (rejCandNat chunk c)))
                (by rw [hLen]; decide) (by rw [hLen]; simp [MemW.bytes]; omega)
              rw [hEnc] at hW; exact hW
            · exact hCont _ _ hM (Or.inr ⟨dk, c, rfl, rfl, rfl⟩)
          | _ => rw [hv] at hStep; cases hStep
        | _ => rw [ha] at hStep; cases hStep
    all_goals cases hStep
  | _ => simp [stepRejOp] at hStep

private theorem stepRejOps_wrote_mono {zeroDelta : Bool} {ops : List Op}
    {env env' : List RejVal} {w0 w1 : Option (Nat × Nat)}
    (hStep : stepRejOps zeroDelta ops env w0 = some (env', w1)) :
    ∀ x, w0 = some x → w1 = some x := by
  induction ops generalizing env w0 with
  | nil => cases hStep; intro _ h; exact h
  | cons op rest ih =>
    simp only [stepRejOps] at hStep
    cases h1 : stepRejOp zeroDelta op env w0 with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨env1, wMid⟩
      simp only [h1] at hStep
      intro x hx; subst hx
      have hSame : wMid = some x := by
        cases op with
        | pure pa args =>
          simp only [stepRejOp, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨_, _, hEq⟩; cases hEq; rfl
        | load w a =>
          cases w <;> simp only [stepRejOp] at h1
          case w8 =>
            split at h1
            · split at h1 <;> cases h1; rfl
            · cases h1
          all_goals cases h1
        | store w a v =>
          cases w <;> simp only [stepRejOp] at h1
          all_goals cases h1
        | _ => simp [stepRejOp] at h1
      exact ih hStep x hSame

private theorem stepRejOps_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled delta : Nat} {chunk stack : List (BitVec 8)}
    {extra : List BufCell} {regs : RegEnv} {Q : StepOutcome → BufMem → Prop}
    {k : List Val → RegEnv → FuncM StepOutcome} {rest : List PromotedOp}
    {zeroDelta : Bool} {ops : List Op} {env env' : List RejVal} {cenv : List Val} {w0 w1 : Option (Nat × Nat)}
    (hM : RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env cenv)
    (hZero : zeroDelta = true → delta = 0)
    (hLen : stack.length = 16896) (hHws : hwsOff + 544 ≤ 16896) (hSrc : srcOff + 24 ≤ 16896)
    (hDisj : srcOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ srcOff)
    (hChunk : (stack.drop srcOff).take 24 = chunk) (hChunkLen : chunk.length = 24)
    (hStep : stepRejOps zeroDelta ops env w0 = some (env', w1))
    (hFit : ∀ k' c', w0 = none → w1 = some (k', c') → sampled + delta + k' < 272)
    (hCont : ∀ cenv' stack',
      RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env' cenv' →
      ((w1 = w0 ∧ stack' = stack) ∨
       (∃ k' c', w0 = none ∧ w1 = some (k', c') ∧
         stack' = updateBytes stack (hwsOff + 2 * (sampled + delta + k')) (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c'))))) →
      BufFuncMReaches (.init (ab 0) .full stack' :: extra)
        (evalPromotedOps symAddr ab tls rest cenv' regs k) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: extra)
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) cenv regs k) Q arm64BufRawSem := by
  induction ops generalizing env cenv w0 stack with
  | nil => cases hStep; exact hCont cenv stack hM (Or.inl ⟨rfl, rfl⟩)
  | cons op restOps ih =>
    simp only [stepRejOps] at hStep
    cases h1 : stepRejOp zeroDelta op env w0 with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨env1, wMid⟩
      simp only [h1] at hStep
      simp only [List.map_cons, List.cons_append]
      have hFit1 : ∀ k' c', w0 = none → wMid = some (k', c') → sampled + delta + k' < 272 := by
        intro k' c' hw0 hp2
        exact hFit k' c' hw0 (stepRejOps_wrote_mono hStep (k', c') hp2)
      refine stepRejOp_sound hM hZero hLen hHws hSrc hChunk hChunkLen h1 hFit1 fun cenv1 stack1 hM1 hRes1 => ?_
      rcases hRes1 with ⟨hW1, rfl⟩ | ⟨k', c', hw0, hp2, rfl⟩
      · rw [hW1] at hStep
        exact ih hM1 hLen hChunk hStep hFit hCont
      · have hFinalW := stepRejOps_wrote_mono hStep (k', c') hp2
        have hF1 := hFit1 k' c' hw0 hp2
        have hWLen : (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c'))).length = 2 := by simp [leBytes16]
        have hLen1 : (updateBytes stack (hwsOff + 2 * (sampled + delta + k'))
            (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c')))).length = 16896 :=
          (updateBytes_len _ _ _ (by rw [hLen, hWLen]; omega)).trans hLen
        have hChunk1 : ((updateBytes stack (hwsOff + 2 * (sampled + delta + k'))
            (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c')))).drop srcOff).take 24 = chunk :=
          (updateBytes_drop_take_disjoint stack _ (hwsOff + 2 * (sampled + delta + k')) srcOff 24
            (by rw [hLen, hWLen]; omega)
            (by rw [hWLen]; simp [MlKemV5BufSim.disjointRange]; omega)).trans hChunk
        refine ih hM1 hLen1 hChunk1 hStep (by intro _ _ h; rw [hp2] at h; cases h) fun cenv2 stack2 hM2 hRes2 => ?_
        rcases hRes2 with ⟨_, rfl⟩ | ⟨_, _, h, _, _⟩
        · exact hCont cenv2 _ hM2 (Or.inr ⟨k', c', hw0, hFinalW, rfl⟩)
        · rw [hp2] at h; cases h

private theorem checkRejDag_sound
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bExit : BlockId} {nPre : Nat} {sigOf : BlockId → Option (List RejVal)}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled : Nat} {chunk : List (BitVec 8)} {extra : List BufCell}
    (hHws : hwsOff + 544 ≤ 16896) (hSrc : srcOff + 24 ≤ 16896)
    (hDisj : srcOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ srcOff)
    (hChunkLen : chunk.length = 24)
    {order checked : List (BlockId × Nat × Option Nat)}
    (hCheck : checkRejDag fn bExit nPre sigOf order checked = true) :
    let NodeOk (bid : BlockId) (stage : Nat) (pend : Option Nat) : Prop :=
      ∀ inVals, sigOf bid = some inVals →
      ∀ (delta : Nat) (stack : List (BitVec 8)),
        (hasDeltaVal inVals = false → delta = 0) →
        stack.length = 16896 →
        (stack.drop srcOff).take 24 = chunk →
        sampled + delta + (rejRemCands chunk stage pend).length ≤ 272 →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bExit
          ((rejCarryPrefix nPre).map (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk) ++
            [.int .w64 (BitVec.ofNat 64 (delta + (rejRemCands chunk stage pend).length))])
          rs (.init (ab 0) .full (rejWriteStack stack hwsOff (sampled + delta) (rejRemCands chunk stage pend)) :: extra)
          arm64BufRawSem →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bid
          (inVals.map (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk))
          rs (.init (ab 0) .full stack :: extra) arm64BufRawSem
    (∀ bid st pd, lookupNat checked bid = some (st, pd) → NodeOk bid st pd) →
    ∀ bid st pd, lookupNat (order.reverse ++ checked) bid = some (st, pd) → NodeOk bid st pd := by
  intro NodeOk
  have hTarget : ∀ (checked' : List (BlockId × Nat × Option Nat))
      (hChkOk : ∀ bid st pd, lookupNat checked' bid = some (st, pd) → NodeOk bid st pd)
      {shift delta expStage : Nat} {srcZero : Bool} {nb : BlockId}
      {na : List VarId} {env' : List RejVal} {cenv' : List Val}
      {expPend : Option Nat} {stack' : List (BitVec 8)},
      RejEnvMatches (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled delta chunk) env' cenv' →
      (srcZero = true → delta = 0) →
      stack'.length = 16896 →
      (stack'.drop srcOff).take 24 = chunk →
      sampled + (delta + shift) + (rejRemCands chunk expStage expPend).length ≤ 272 →
      checkRejTarget bExit nPre shift srcZero checked' sigOf nb (na.map (rejEnvGet env')) expStage expPend = true →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bExit
        ((rejCarryPrefix nPre).map (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk) ++
          [.int .w64 (BitVec.ofNat 64 ((delta + shift) + (rejRemCands chunk expStage expPend).length))])
        rs (.init (ab 0) .full (rejWriteStack stack' hwsOff (sampled + (delta + shift)) (rejRemCands chunk expStage expPend)) :: extra)
        arm64BufRawSem →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb (envGetList cenv' na)
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem := by
    intro checked' hChkOk shift delta expStage srcZero nb na env' cenv' expPend stack'
      hM' hSrcZ hLen' hCh' hFit' hTgt hExit
    unfold checkRejTarget at hTgt
    split at hTgt
    · next hNb =>
      have hNbEq : nb = bExit := Nat.eq_of_beq_eq_true hNb; subst hNbEq
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hTgt
      rcases hTgt with ⟨⟨hSt, hPd⟩, hOut⟩; subst hSt; subst hPd
      have hRemNil : rejRemCands chunk 16 none = [] := by simp [rejRemCands, rejCandsFrom_16]
      have hNoIgn : ∀ v ∈ na, rejEnvGet env' v ≠ .ign := fun v hv =>
        rejExitSig_noIgn nPre shift _ (hOut ▸ List.mem_map_of_mem hv)
      rw [rejEnvMatches_getList hM' na hNoIgn, hOut, rejExitSig_eval_eq]
      simpa [hRemNil, rejWriteStack] using hExit
    · cases hLkC : lookupNat checked' nb with
      | none => rw [hLkC] at hTgt; simp at hTgt
      | some stpd =>
        cases hLkS : sigOf nb with
        | none => rw [hLkC, hLkS] at hTgt; simp at hTgt
        | some expIn =>
          cases hNorm : normRejOut shift (na.map (rejEnvGet env')) with
          | none => rw [hLkC, hLkS, hNorm] at hTgt; simp at hTgt
          | some normOut =>
            rw [hLkC, hLkS, hNorm] at hTgt
            simp only [Bool.and_eq_true, beq_iff_eq] at hTgt
            rcases hTgt with ⟨⟨⟨hSt, hPd⟩, hEqIn⟩, hZeroOk⟩
            rcases stpd with ⟨st, pd⟩
            simp only at hSt hPd; subst hSt; subst hPd; subst hEqIn
            have hNoIgn : ∀ v ∈ na, rejEnvGet env' v ≠ .ign := fun v hv =>
              normRejOut_noIgn hNorm _ (List.mem_map_of_mem hv)
            rw [rejEnvMatches_getList hM' na hNoIgn, normRejOut_eval hNorm]
            refine hChkOk nb st pd hLkC normOut hLkS (delta + shift) stack' ?_ hLen' hCh' hFit' hExit
            intro hNoD
            rw [hNoD] at hZeroOk; simp at hZeroOk
            have hd0 := hSrcZ hZeroOk.1; omega
  induction order generalizing checked with
  | nil => intro hChk; simpa using hChk
  | cons entry rest ih =>
    rcases entry with ⟨bid, stage, pend⟩
    simp only [checkRejDag, Bool.and_eq_true] at hCheck
    rcases hCheck with ⟨hNode, hRest⟩
    intro hChk
    have hNodeOk : NodeOk bid stage pend := by
      intro inVals hSig delta stack hZeroD hLen hCh hFit hExit
      unfold checkRejNode at hNode
      rw [hSig] at hNode
      cases hBlk : fn.blocks[bid]? with
      | none => rw [hBlk] at hNode; simp at hNode
      | some blk =>
        rw [hBlk] at hNode; dsimp only at hNode
        cases hOps : stepRejOps (!hasDeltaVal inVals) blk.ops inVals.reverse none with
        | none => rw [hOps] at hNode; simp at hNode
        | some res =>
          rcases res with ⟨env', wrote⟩
          rw [hOps] at hNode; dsimp only at hNode
          have hZeroFn : (!hasDeltaVal inVals) = true → delta = 0 := by
            intro h; exact hZeroD (by simpa using h)
          have hWOk_and_node :
              (∀ k' c', wrote = some (k', c') → k' = 0 ∧ pend = some c') ∧
              (let shift := if wrote.isSome then 1 else 0
               let remPend := if wrote.isSome then none else pend
               match blk.term with
               | .br nb nArgs =>
                   checkRejTarget bExit nPre shift (!hasDeltaVal inVals) checked sigOf nb
                     (nArgs.map (rejEnvGet env')) stage remPend
               | .condBr cv tb ta eb ea =>
                   if remPend.isSome || !(decide (stage < 16)) then false
                   else
                     match rejCondInfo (rejEnvGet env' cv) with
                     | some (c, flip) =>
                         if c != stage then false
                         else
                           let (accB, accA, rejB, rejA) :=
                             if flip then (eb, ea.map (rejEnvGet env'), tb, ta.map (rejEnvGet env'))
                             else (tb, ta.map (rejEnvGet env'), eb, ea.map (rejEnvGet env'))
                           checkRejTarget bExit nPre shift (!hasDeltaVal inVals) checked sigOf accB accA (stage + 1) (some stage) &&
                           checkRejTarget bExit nPre shift (!hasDeltaVal inVals) checked sigOf rejB rejA (stage + 1) none
                     | none => false
               | _ => false) = true := by
            rcases pend with _ | c <;> rcases wrote with _ | ⟨k, c'⟩
            · exact ⟨(fun _ _ h => by cases h), by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hNode⟩
            · simp at hNode
            · exact ⟨(fun _ _ h => by cases h), by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hNode⟩
            · cases k with
              | zero =>
                cases hC : (c == c')
                · simp [hC] at hNode
                · refine ⟨fun k' c'' h => ?_, by simpa only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hNode⟩
                  cases h; exact ⟨rfl, congrArg some (Nat.eq_of_beq_eq_true hC)⟩
              | succ _ => simp at hNode
          rcases hWOk_and_node with ⟨hWOk, hNode⟩
          have hFitOps : ∀ k' c', (none : Option (Nat × Nat)) = none → wrote = some (k', c') → sampled + delta + k' < 272 := by
            intro k' c' _ hW
            obtain ⟨rfl, hPend⟩ := hWOk k' c' hW
            rw [hPend] at hFit; simp [rejRemCands] at hFit; omega
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk (ops := blk.ops.map .orig)
            (by simp [promoteBlock, promoteOps_empty]) ?_
          have hApp : blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] := (List.append_nil _).symm
          rw [hApp, ← List.map_reverse]
          refine stepRejOps_sound (rejEnvMatches_map _ inVals.reverse) hZeroFn hLen hHws hSrc hDisj
            hCh hChunkLen hOps hFitOps fun cenv' stack' hM' hRes => ?_
          have hStepState :
              let shift := if wrote.isSome then 1 else 0
              let remPend := if wrote.isSome then none else pend
              stack'.length = 16896 ∧
              (stack'.drop srcOff).take 24 = chunk ∧
              sampled + (delta + shift) + (rejRemCands chunk stage remPend).length ≤ 272 ∧
              delta + (rejRemCands chunk stage pend).length =
                (delta + shift) + (rejRemCands chunk stage remPend).length ∧
              rejWriteStack stack hwsOff (sampled + delta) (rejRemCands chunk stage pend) =
                rejWriteStack stack' hwsOff (sampled + (delta + shift)) (rejRemCands chunk stage remPend) := by
            rcases hRes with ⟨hWn, rfl⟩ | ⟨k', c', _, hWs, rfl⟩
            · simp only [hWn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ⟨hLen, hCh, hFit, trivial, trivial⟩
            · obtain ⟨rfl, hPend⟩ := hWOk k' c' hWs
              rw [hPend] at hFit ⊢
              have hWLen : (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c'))).length = 2 := by simp [leBytes16]
              have hF0 : sampled + delta < 272 := by simp [rejRemCands] at hFit; omega
              have hLen' : (updateBytes stack (hwsOff + 2 * (sampled + delta + 0))
                  (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c')))).length = 16896 :=
                (updateBytes_len _ _ _ (by rw [hLen, hWLen]; omega)).trans hLen
              have hCh' : ((updateBytes stack (hwsOff + 2 * (sampled + delta + 0))
                  (leBytes16 (BitVec.ofNat 16 (rejCandNat chunk c')))).drop srcOff).take 24 = chunk :=
                (updateBytes_drop_take_disjoint stack _ (hwsOff + 2 * (sampled + delta + 0)) srcOff 24
                  (by rw [hLen, hWLen]; omega)
                  (by rw [hWLen]; simp [MlKemV5BufSim.disjointRange]; omega)).trans hCh
              simp only [hWs, Option.isSome_some, ↓reduceIte, rejRemCands, List.singleton_append,
                List.nil_append, List.length_cons, rejWriteStack, Nat.add_zero] at hFit ⊢
              refine ⟨hLen', hCh', by omega, by omega, ?_⟩
              rw [show sampled + delta + 1 = sampled + (delta + 1) by omega]
          rcases hStepState with ⟨hLen', hCh', hFit', hDeltaEq, hWriteEq⟩
          rw [hDeltaEq, hWriteEq] at hExit
          dsimp only at hNode
          cases hTerm : blk.term with
          | br nb na =>
            rw [hTerm] at hNode
            simp only [evalPromotedOps, evalPromotedTerm]
            exact BufFuncMReachesAux.ret (hTarget checked hChk hM' hZeroFn hLen' hCh' hFit' hNode hExit)
          | condBr cv tb ta eb ea =>
            rw [hTerm] at hNode; dsimp only at hNode
            by_cases hPS : ((if wrote.isSome then none else pend).isSome || !decide (stage < 16)) = true
            · simp only [hPS, ↓reduceIte] at hNode; cases hNode
            · simp only [hPS, Bool.false_eq_true, ↓reduceIte] at hNode
              have hNoPendStage := hPS
              simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, Bool.not_eq_true',
                decide_eq_false_iff_not, not_or, not_not] at hNoPendStage
              have hRemNone : (if wrote.isSome then none else pend) = none := by
                simpa [Option.isSome_iff_ne_none] using hNoPendStage.1
              have hStLt : stage < 16 := hNoPendStage.2
              cases hCi : rejCondInfo (rejEnvGet env' cv) with
              | none => rw [hCi] at hNode; simp at hNode
              | some cf =>
                rcases cf with ⟨c, flip⟩
                rw [hCi] at hNode; dsimp only at hNode
                by_cases hCne : (c != stage) = true
                · simp only [hCne, ↓reduceIte] at hNode; cases hNode
                · simp only [hCne, Bool.false_eq_true, ↓reduceIte] at hNode
                  have hCeq : stage = c := by
                    have h' : c = stage := by simpa [bne_iff_ne] using hCne
                    exact h'.symm
                  rcases hCeq with rfl
                  simp only [Bool.and_eq_true] at hNode
                  have hCvVal := rejEnvMatches_get hM' rfl (rejCondInfo_ne_ign hCi)
                  rw [rejCondInfo_sound hCi] at hCvVal
                  simp only [evalPromotedOps, evalPromotedTerm, hCvVal]
                  have hStepCands : rejRemCands chunk stage (if wrote.isSome then none else pend) =
                      if rejCandNat chunk stage < mlkemQ then rejRemCands chunk (stage + 1) (some stage)
                      else rejRemCands chunk (stage + 1) none := by
                    rw [hRemNone]; simp only [rejRemCands, List.nil_append, List.singleton_append]
                    exact rejCandsFrom_step chunk stage hStLt
                  rw [hStepCands] at hFit' hExit
                  by_cases hAcc : rejCandNat chunk stage < mlkemQ
                  · simp only [hAcc, ↓reduceIte] at hFit' hExit ⊢
                    cases flip
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hNode ⊢
                      exact BufFuncMReachesAux.ret (hTarget checked hChk hM' hZeroFn hLen' hCh' hFit' hNode.1 hExit)
                    · simp only [↓reduceIte] at hNode ⊢
                      exact BufFuncMReachesAux.ret (hTarget checked hChk hM' hZeroFn hLen' hCh' hFit' hNode.1 hExit)
                  · simp only [hAcc, ↓reduceIte] at hFit' hExit ⊢
                    cases flip
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hNode ⊢
                      exact BufFuncMReachesAux.ret (hTarget checked hChk hM' hZeroFn hLen' hCh' hFit' hNode.2 hExit)
                    · simp only [↓reduceIte] at hNode ⊢
                      exact BufFuncMReachesAux.ret (hTarget checked hChk hM' hZeroFn hLen' hCh' hFit' hNode.2 hExit)
          | _ => rw [hTerm] at hNode; simp at hNode
    have hChk' : ∀ b s p, lookupNat ((bid, stage, pend) :: checked) b = some (s, p) → NodeOk b s p := by
      intro b s p hLk
      simp only [lookupNat] at hLk
      split at hLk
      · next hEq =>
        have hb : b = bid := (Nat.eq_of_beq_eq_true hEq).symm; subst hb
        cases hLk; exact hNodeOk
      · exact hChk b s p hLk
    have hRes := ih hRest hChk'
    simpa [List.reverse_cons, List.append_assoc] using hRes

private theorem rejChunk_init_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled : Nat} {chunk stack : List (BitVec 8)} {extra : List BufCell}
    (hPreLen : pre.length = 35)
    (hHws : hwsOff + 544 ≤ 16896) (hSrc : srcOff + 24 ≤ 16896)
    (hDisj : srcOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ srcOff)
    (hLen : stack.length = 16896) (hChunk : (stack.drop srcOff).take 24 = chunk)
    (hChunkLen : chunk.length = 24) (hSampled : sampled ≤ 256)
    (hExit : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 46
      (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)),
               .int .w64 remVal,
               .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)])
      rs (.init (ab 0) .full (rejWriteStack stack hwsOff sampled (parseRej12Chunk24 chunk)) :: extra)
      arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 49
      (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)),
               .int .w64 remVal])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  have hDag := checkRejDag_sound (pre := pre) (x11Val := x11Val) (remVal := remVal)
    (hwsOff := hwsOff) (srcOff := srcOff) (sampled := sampled) (chunk := chunk) (extra := extra)
    (symAddr := symAddr) (ab := ab) (tls := tls) (Stop := Stop) (rs := rs)
    hHws hSrc hDisj hChunkLen checkRejDag_init_true (fun _ _ _ h => by simp [lookupNat] at h)
  have hNode := hDag 49 0 none (by decide) (rejInitSig 35) (by decide) 0 stack (fun _ => rfl) hLen hChunk
  have hRem : rejRemCands chunk 0 none = parseRej12Chunk24 chunk := by
    simp [rejRemCands, rejCandsFrom_zero_eq_parse]
  have hFit : sampled + 0 + (rejRemCands chunk 0 none).length ≤ 272 := by
    rw [hRem]; have := parseRej12Chunk24_length_le_16 chunk; omega
  have hPrefix : (rejCarryPrefix 35).map (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk) =
      pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
              .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)), .int .w64 remVal] := by
    rw [← hPreLen]; exact rejCarryPrefix_eval_eq (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk
  have hRes := hNode hFit (by simpa [hRem, hPrefix] using hExit)
  simpa [rejInitSig, hPrefix] using hRes

private theorem rejChunk_refill_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre : List Val} {x11Val remVal : BitVec 64}
    {hwsOff srcOff sampled : Nat} {chunk stack : List (BitVec 8)} {extra : List BufCell}
    (hPreLen : pre.length = 34)
    (hHws : hwsOff + 544 ≤ 16896) (hSrc : srcOff + 24 ≤ 16896)
    (hDisj : srcOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ srcOff)
    (hLen : stack.length = 16896) (hChunk : (stack.drop srcOff).take 24 = chunk)
    (hChunkLen : chunk.length = 24) (hSampled : sampled ≤ 256)
    (hExit : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 103
      (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)),
               .int .w64 remVal,
               .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)])
      rs (.init (ab 0) .full (rejWriteStack stack hwsOff sampled (parseRej12Chunk24 chunk)) :: extra)
      arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 106
      (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)),
               .int .w64 remVal])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  have hDag := checkRejDag_sound (pre := pre) (x11Val := x11Val) (remVal := remVal)
    (hwsOff := hwsOff) (srcOff := srcOff) (sampled := sampled) (chunk := chunk) (extra := extra)
    (symAddr := symAddr) (ab := ab) (tls := tls) (Stop := Stop) (rs := rs)
    hHws hSrc hDisj hChunkLen checkRejDag_refill_true (fun _ _ _ h => by simp [lookupNat] at h)
  have hNode := hDag 106 0 none (by decide) (rejInitSig 34) (by decide) 0 stack (fun _ => rfl) hLen hChunk
  have hRem : rejRemCands chunk 0 none = parseRej12Chunk24 chunk := by
    simp [rejRemCands, rejCandsFrom_zero_eq_parse]
  have hFit : sampled + 0 + (rejRemCands chunk 0 none).length ≤ 272 := by
    rw [hRem]; have := parseRej12Chunk24_length_le_16 chunk; omega
  have hPrefix : (rejCarryPrefix 34).map (RejVal.eval (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk) =
      pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
              .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)), .int .w64 remVal] := by
    rw [← hPreLen]; exact rejCarryPrefix_eval_eq (ab 0) pre x11Val remVal hwsOff srcOff sampled 0 chunk
  have hRes := hNode hFit (by simpa [hRem, hPrefix] using hExit)
  simpa [rejInitSig, hPrefix] using hRes

/-! ## 5b. Outer Rejection Chunk & Slot Loops (`b45..b48 -> b44 -> b83`, `b102..b105 -> b101 -> b140`) -/

open CryptoGames.MLKEM (parseRej12Candidates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  RejSlotRawInv RejSlotClampedInv clampSampled rejChunkStepPure rejSlotClampedInv_init
  parseRej12Candidates_append parseRej12Candidates_eq_chunk24
)

private def revRangeFrom (start len : Nat) : List Nat :=
  (List.range len).reverse.map (· + start)

private theorem envGet_append_right {rest xs : List Val} {k : Nat} (hk : rest.length ≤ k) :
    envGet (rest ++ xs) k = envGet xs (k - rest.length) := by
  simp only [envGet, List.getD, List.getElem?_append_right hk]

private theorem envGet_append_left {rest xs : List Val} {k : Nat} (hk : k < rest.length) :
    envGet (rest ++ xs) k = envGet rest k := by
  simp only [envGet, List.getD, List.getElem?_append_left hk]

private theorem envGetList_revRangeFrom {rest pre : List Val} {start len : Nat}
    (hRest : rest.length = start) (hPre : pre.length = len) :
    envGetList (rest ++ pre.reverse) (revRangeFrom start len) = pre := by
  apply List.ext_getElem
  · simp [envGetList, revRangeFrom, hPre]
  · intro i hi1 hi2
    simp only [envGetList, revRangeFrom, List.getElem_map, List.getElem_reverse,
      List.length_range, List.getElem_range]
    have hGe : rest.length ≤ len - 1 - i + start := by omega
    rw [envGet_append_right hGe, show len - 1 - i + start - rest.length = pre.length - 1 - i by omega]
    have hLt : pre.length - 1 - i < pre.reverse.length := by simp; omega
    simp only [envGet, List.getD, List.getElem?_eq_getElem hLt, Option.getD_some,
      List.getElem_reverse]
    congr 1; omega

private theorem map_envGet_revRangeFrom {env pre : List Val} {start len : Nat}
    (hDrop : env.drop start = pre.reverse) (hLen : start ≤ env.length) (hPre : pre.length = len) :
    (revRangeFrom start len).map (envGet env) = pre := by
  have h1 : env = env.take start ++ pre.reverse := by rw [← hDrop, List.take_append_drop]
  rw [h1]
  exact envGetList_revRangeFrom (rest := env.take start) (pre := pre)
    (by rw [List.length_take]; omega) hPre

private theorem envGet_rev_idx {rest xs : List Val} {i : Nat} (hi : i < xs.length) :
    envGet (rest ++ xs.reverse) (rest.length + (xs.length - 1 - i)) = xs[i] := by
  rw [envGet_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hLt : xs.length - 1 - i < xs.reverse.length := by simp; omega
  simp only [envGet, List.getD, List.getElem?_eq_getElem hLt, Option.getD_some, List.getElem_reverse]
  congr 1; omega

private theorem rejChunkLoop_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bCheck bBody bAdd bDec bExit : BlockId} {nPre : Nat}
    {blkCheck blkAdd blkDec : V4Block}
    (hBlkCheck : mlkemV5Encaps1_l1.blocks[bCheck]? = some blkCheck)
    (hCheckOps : blkCheck.ops = [
      .pure (.const .w64 256#64) [],
      .pure (.bin .sub .w64) [4, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1],
      .pure (.cmp .uge .w64) [8, 4],
      .pure (.ovf .subS .w64) [9, 5]])
    (hCheckTerm : blkCheck.term = .condBr 1 bDec (revRangeFrom 12 nPre ++ [11, 10, 9, 8, 7])
      bBody (revRangeFrom 12 nPre ++ [11, 10, 9, 8, 7]))
    (hBlkAdd : mlkemV5Encaps1_l1.blocks[bAdd]? = some blkAdd)
    (hAddOps : blkAdd.ops = [.pure (.bin .add .w64) [0, 4]])
    (hAddTerm : blkAdd.term = .br bDec (revRangeFrom 7 nPre ++ [6, 0, 4, 3, 2]))
    (hBlkDec : mlkemV5Encaps1_l1.blocks[bDec]? = some blkDec)
    (hDecOps : blkDec.ops = [
      .pure (.const .w64 1#64) [],
      .pure (.bin .sub .w64) [1, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1],
      .pure (.cmp .uge .w64) [5, 4],
      .pure (.ovf .subS .w64) [6, 5],
      .pure (.const .w64 24#64) [],
      .pure (.bin .add .w64) [9, 0]])
    (hDecTerm : blkDec.term = .condBr 4 bExit (revRangeFrom 14 nPre ++ [13, 12])
      bCheck (revRangeFrom 14 nPre ++ [13, 12, 11, 0, 7]))
    (hBody : ∀ {pre : List Val} {x11Val remVal : BitVec 64} {hwsOff srcOff sampled : Nat}
      {chunk stack : List (BitVec 8)} {extra : List BufCell},
      pre.length = nPre → hwsOff + 544 ≤ 16896 → srcOff + 24 ≤ 16896 →
      (srcOff + 24 ≤ hwsOff ∨ hwsOff + 544 ≤ srcOff) →
      stack.length = 16896 → (stack.drop srcOff).take 24 = chunk →
      chunk.length = 24 → sampled ≤ 256 →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bAdd
        (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
                 .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
                 .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)), .int .w64 remVal,
                 .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)])
        rs (.init (ab 0) .full (rejWriteStack stack hwsOff sampled (parseRej12Chunk24 chunk)) :: extra)
        arm64BufRawSem →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bBody
        (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
                 .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
                 .int .w64 (ab 0 + BitVec.ofNat 64 (srcOff + 11)), .int .w64 remVal])
        rs (.init (ab 0) .full stack :: extra) arm64BufRawSem)
    {pre : List Val} {x11Val : BitVec 64} {hwsOff srcBase : Nat} {buf : List (BitVec 8)}
    {k m sampled : Nat} {cands : List Nat} {hws : List (BitVec 16)}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hPreLen : pre.length = nPre)
    (hHwsRange : hwsOff + 544 ≤ 16896)
    (hBufLen : buf.length = 24 * (k + (m + 1)))
    (hSrcRange : srcBase + 24 * (k + (m + 1)) ≤ 16896)
    (hDisj : srcBase + 24 * (k + (m + 1)) ≤ hwsOff ∨ hwsOff + 544 ≤ srcBase)
    (hStackLen : stack.length = 16896)
    (hBuf : (stack.drop srcBase).take (24 * (k + (m + 1))) = buf)
    (hHwsSlice : (stack.drop hwsOff).take 544 = packHalfwordsLE hws)
    (hInv : RejSlotRawInv cands sampled hws)
    (hExit : ∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (∀ o l, (o + l ≤ hwsOff ∨ hwsOff + 544 ≤ o) → (stack'.drop o).take l = (stack.drop o).take l) →
      (stack'.drop hwsOff).take 544 = packHalfwordsLE hws' →
      RejSlotRawInv (cands ++ parseRej12Candidates ((buf.drop (24 * k)).take (24 * (m + 1)))) sampled' hws' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bExit
        (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled')])
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bCheck
      (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled),
               .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
               .int .w64 (ab 0 + BitVec.ofNat 64 (srcBase + 24 * k + 11)),
               .int .w64 (BitVec.ofNat 64 (m + 1))])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  induction m generalizing k sampled cands hws stack with
  | zero =>
    have hSampledLe : sampled ≤ 271 := by
      rcases hInv with ⟨_, ⟨hLt, _⟩ | ⟨_, hLe, _⟩, _⟩ <;> omega
    have hChunk : (stack.drop (srcBase + 24 * k)).take 24 = (buf.drop (24 * k)).take 24 := by
      rw [← hBuf, List.drop_take, List.drop_drop, List.take_take]
      congr 1; omega
    have hChunkLen : ((buf.drop (24 * k)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop, hBufLen]; omega
    have hStepDec : ∀ (sampled1 : Nat) (hws1 : List (BitVec 16)) (stack1 : List (BitVec 8)),
        stack1.length = 16896 →
        (∀ o l, (o + l ≤ hwsOff ∨ hwsOff + 544 ≤ o) → (stack1.drop o).take l = (stack.drop o).take l) →
        (stack1.drop hwsOff).take 544 = packHalfwordsLE hws1 →
        RejSlotRawInv (cands ++ parseRej12Chunk24 ((buf.drop (24 * k)).take 24)) sampled1 hws1 →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bDec
          (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled1),
                   .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
                   .int .w64 (ab 0 + BitVec.ofNat 64 (srcBase + 24 * k + 11)),
                   .int .w64 1#64])
          rs (.init (ab 0) .full stack1 :: extra) arm64BufRawSem := by
      intro sampled1 hws1 stack1 hL1 hD1 hH1 hI1
      refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkDec (ops := blkDec.ops.map .orig)
        (by simp [promoteBlock, promoteOps_empty]) ?_
      rw [hDecOps, hDecTerm, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
        envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, argAt, Val.asInt, Val.asBool, dite_true,
        BitVec.sub_self, beq_self_eq_true, evalPromotedTerm, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hCeq : parseRej12Candidates ((buf.drop (24 * k)).take 24) =
          parseRej12Chunk24 ((buf.drop (24 * k)).take 24) := parseRej12Candidates_eq_chunk24 hChunkLen
      rw [show 24 * (0 + 1) = 24 from rfl] at hExit
      rw [← hCeq] at hI1
      exact hExit sampled1 hws1 stack1 hL1 hD1 hH1 hI1
    refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkCheck (ops := blkCheck.ops.map .orig)
      (by simp [promoteBlock, promoteOps_empty]) ?_
    rw [hCheckOps, hCheckTerm, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, argAt, Val.asInt, Val.asBool, dite_true, evalPromotedTerm]
    have hCond : (256#64).ule (BitVec.ofNat 64 sampled) = decide (256 ≤ sampled) := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    rw [hCond]
    by_cases hGe : 256 ≤ sampled
    · simp only [hGe, decide_true, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hI1 := hInv.step_chunk24 ((buf.drop (24 * k)).take 24)
      simp only [rejChunkStepPure, show ¬(sampled < 256) by omega, ↓reduceIte] at hI1
      exact hStepDec sampled hws stack hStackLen (fun _ _ _ => rfl) hHwsSlice hI1
    · simp only [hGe, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine hBody hPreLen hHwsRange (by omega) (by omega) hStackLen hChunk hChunkLen (by omega) ?_
      refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkAdd (ops := blkAdd.ops.map .orig)
        (by simp [promoteBlock, promoteOps_empty]) ?_
      rw [hAddOps, hAddTerm, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp,
        envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, argAt, Val.asInt, dite_true, evalPromotedTerm]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hAddEq : BitVec.ofNat 64 (parseRej12Chunk24 ((buf.drop (24 * k)).take 24)).length +
          BitVec.ofNat 64 sampled =
          BitVec.ofNat 64 (sampled + (parseRej12Chunk24 ((buf.drop (24 * k)).take 24)).length) := by
        rw [← BitVec.ofNat_add, Nat.add_comm]
      rw [hAddEq]
      have hCsLe := parseRej12Chunk24_length_le_16 ((buf.drop (24 * k)).take 24)
      have hI1 := hInv.step_chunk24 ((buf.drop (24 * k)).take 24)
      simp only [rejChunkStepPure, show sampled < 256 by omega, ↓reduceIte] at hI1
      exact hStepDec _ _ _
        (rejWriteStack_len hStackLen hHwsRange (by omega))
        (fun o l hD => rejWriteStack_disjoint hStackLen hHwsRange (by omega) hD)
        (rejWriteStack_hws_eq hStackLen hHwsRange hInv.1 hHwsSlice (by omega))
        hI1
  | succ m' ih =>
    have hSampledLe : sampled ≤ 271 := by
      rcases hInv with ⟨_, ⟨hLt, _⟩ | ⟨_, hLe, _⟩, _⟩ <;> omega
    have hChunk : (stack.drop (srcBase + 24 * k)).take 24 = (buf.drop (24 * k)).take 24 := by
      rw [← hBuf, List.drop_take, List.drop_drop, List.take_take]
      congr 1; omega
    have hChunkLen : ((buf.drop (24 * k)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop, hBufLen]; omega
    have hRemLt : m' + 1 < 2 ^ 64 := by omega
    have hStepDec : ∀ (sampled1 : Nat) (hws1 : List (BitVec 16)) (stack1 : List (BitVec 8)),
        stack1.length = 16896 →
        (∀ o l, (o + l ≤ hwsOff ∨ hwsOff + 544 ≤ o) → (stack1.drop o).take l = (stack.drop o).take l) →
        (stack1.drop hwsOff).take 544 = packHalfwordsLE hws1 →
        RejSlotRawInv (cands ++ parseRej12Chunk24 ((buf.drop (24 * k)).take 24)) sampled1 hws1 →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop bDec
          (pre ++ [.int .w64 x11Val, .int .w64 (BitVec.ofNat 64 sampled1),
                   .int .w64 (ab 0 + BitVec.ofNat 64 hwsOff),
                   .int .w64 (ab 0 + BitVec.ofNat 64 (srcBase + 24 * k + 11)),
                   .int .w64 (BitVec.ofNat 64 (m' + 2))])
          rs (.init (ab 0) .full stack1 :: extra) arm64BufRawSem := by
      intro sampled1 hws1 stack1 hL1 hD1 hH1 hI1
      refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkDec (ops := blkDec.ops.map .orig)
        (by simp [promoteBlock, promoteOps_empty]) ?_
      rw [hDecOps, hDecTerm, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
        envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, argAt, Val.asInt, Val.asBool, dite_true, evalPromotedTerm]
      have hSub : BitVec.ofNat 64 (m' + 2) - 1#64 = BitVec.ofNat 64 (m' + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hNe0 : (BitVec.ofNat 64 (m' + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hN := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at hN; omega
      rw [hSub, hNe0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hPtrAdd : ab 0 + BitVec.ofNat 64 (srcBase + 24 * k + 11) + 24#64 =
          ab 0 + BitVec.ofNat 64 (srcBase + 24 * (k + 1) + 11) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hPtrAdd]
      have hBuf1 : (stack1.drop srcBase).take (24 * (k + 1 + (m' + 1))) = buf := by
        rw [show k + 1 + (m' + 1) = k + (m' + 2) by omega]
        exact (hD1 srcBase (24 * (k + (m' + 2))) hDisj).trans hBuf
      refine ih (k := k + 1) (by rw [show k + 1 + (m' + 1) = k + (m' + 2) by omega]; exact hBufLen)
        (by omega) (by omega) hL1 hBuf1 hH1 hI1 ?_
      intro sampled' hws' stack' hL' hD' hH' hI'
      have hSplit : (buf.drop (24 * k)).take (24 * (m' + 2)) =
          (buf.drop (24 * k)).take 24 ++ (buf.drop (24 * (k + 1))).take (24 * (m' + 1)) := by
        rw [show 24 * (m' + 2) = 24 + 24 * (m' + 1) by omega, List.take_add, List.drop_drop,
            show 24 * k + 24 = 24 * (k + 1) by omega]
      rw [hSplit, parseRej12Candidates_append (by rw [hChunkLen]),
          parseRej12Candidates_eq_chunk24 hChunkLen, ← List.append_assoc] at hExit
      exact hExit sampled' hws' stack' hL' (fun o l hDis => (hD' o l hDis).trans (hD1 o l hDis)) hH' hI'
    refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkCheck (ops := blkCheck.ops.map .orig)
      (by simp [promoteBlock, promoteOps_empty]) ?_
    rw [hCheckOps, hCheckTerm, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, argAt, Val.asInt, Val.asBool, dite_true, evalPromotedTerm]
    have hCond : (256#64).ule (BitVec.ofNat 64 sampled) = decide (256 ≤ sampled) := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    rw [hCond]
    by_cases hGe : 256 ≤ sampled
    · simp only [hGe, decide_true, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hI1 := hInv.step_chunk24 ((buf.drop (24 * k)).take 24)
      simp only [rejChunkStepPure, show ¬(sampled < 256) by omega, ↓reduceIte] at hI1
      exact hStepDec sampled hws stack hStackLen (fun _ _ _ => rfl) hHwsSlice hI1
    · simp only [hGe, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine hBody hPreLen hHwsRange (by omega) (by omega) hStackLen hChunk hChunkLen (by omega) ?_
      refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlkAdd (ops := blkAdd.ops.map .orig)
        (by simp [promoteBlock, promoteOps_empty]) ?_
      rw [hAddOps, hAddTerm, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp,
        envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, argAt, Val.asInt, dite_true, evalPromotedTerm]
      apply BufFuncMReachesAux.ret; dsimp only
      rw [List.map_append, map_envGet_revRangeFrom rfl (by simp) hPreLen]
      simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hAddEq : BitVec.ofNat 64 (parseRej12Chunk24 ((buf.drop (24 * k)).take 24)).length +
          BitVec.ofNat 64 sampled =
          BitVec.ofNat 64 (sampled + (parseRej12Chunk24 ((buf.drop (24 * k)).take 24)).length) := by
        rw [← BitVec.ofNat_add, Nat.add_comm]
      rw [hAddEq]
      have hCsLe := parseRej12Chunk24_length_le_16 ((buf.drop (24 * k)).take 24)
      have hI1 := hInv.step_chunk24 ((buf.drop (24 * k)).take 24)
      simp only [rejChunkStepPure, show sampled < 256 by omega, ↓reduceIte] at hI1
      exact hStepDec _ _ _
        (rejWriteStack_len hStackLen hHwsRange (by omega))
        (fun o l hD => rejWriteStack_disjoint hStackLen hHwsRange (by omega) hD)
        (rejWriteStack_hws_eq hStackLen hHwsRange hInv.1 hHwsSlice (by omega))
        hI1

private theorem blk_48_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[48]? = some {
    params := ps,
    ops := [.pure (.const .w64 256#64) [], .pure (.bin .sub .w64) [4, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [8, 4],
      .pure (.ovf .subS .w64) [9, 5]],
    term := .condBr 1 47 (revRangeFrom 12 35 ++ [11, 10, 9, 8, 7])
      49 (revRangeFrom 12 35 ++ [11, 10, 9, 8, 7]) } := ⟨_, rfl⟩

private theorem blk_46_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[46]? = some {
    params := ps,
    ops := [.pure (.bin .add .w64) [0, 4]],
    term := .br 47 (revRangeFrom 7 35 ++ [6, 0, 4, 3, 2]) } := ⟨_, rfl⟩

private theorem blk_47_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[47]? = some {
    params := ps,
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [5, 4],
      .pure (.ovf .subS .w64) [6, 5], .pure (.const .w64 24#64) [],
      .pure (.bin .add .w64) [9, 0]],
    term := .condBr 4 44 (revRangeFrom 14 35 ++ [13, 12])
      48 (revRangeFrom 14 35 ++ [13, 12, 11, 0, 7]) } := ⟨_, rfl⟩

private theorem blk_45_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[45]? = some {
    params := ps,
    ops := [.pure (.bin .mul .w64) [7, 28], .pure (.bin .add .w64) [33, 0],
      .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [10, 0],
      .pure (.bin .add .w64) [35, 0], .load .w64 0,
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 14],
      .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [16, 0],
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 11],
      .pure (.const .w32 21#32) [], .pure (.zext .w32 .w64) [0]],
    term := .br 48 (revRangeFrom 22 27 ++ [4] ++ revRangeFrom 15 6 ++ [14, 6, 8, 12, 2, 0]) } := ⟨_, rfl⟩

private theorem blk_44_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[44]? = some {
    params := ps,
    ops := [.pure (.const .w64 3#64) [], .pure (.bin .sub .w64) [10, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [14, 4],
      .pure (.ovf .subS .w64) [15, 5], .pure (.const .w64 504#64) [],
      .pure (.bin .add .w64) [10, 0], .pure (.const .w64 3#64) [],
      .pure (.bin .shl .w64) [11, 0], .pure (.bin .add .w64) [44, 0],
      .store .w64 0 12],
    term := .condBr 7 83 (revRangeFrom 22 27 ++ revRangeFrom 15 6)
      45 (revRangeFrom 22 27 ++ [21] ++ revRangeFrom 15 6 ++ [3]) } := ⟨_, rfl⟩

private theorem blk_105_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[105]? = some {
    params := ps,
    ops := [.pure (.const .w64 256#64) [], .pure (.bin .sub .w64) [4, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [8, 4],
      .pure (.ovf .subS .w64) [9, 5]],
    term := .condBr 1 104 (revRangeFrom 12 34 ++ [11, 10, 9, 8, 7])
      106 (revRangeFrom 12 34 ++ [11, 10, 9, 8, 7]) } := ⟨_, rfl⟩

private theorem blk_103_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[103]? = some {
    params := ps,
    ops := [.pure (.bin .add .w64) [0, 4]],
    term := .br 104 (revRangeFrom 7 34 ++ [6, 0, 4, 3, 2]) } := ⟨_, rfl⟩

private theorem blk_104_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[104]? = some {
    params := ps,
    ops := [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [5, 4],
      .pure (.ovf .subS .w64) [6, 5], .pure (.const .w64 24#64) [],
      .pure (.bin .add .w64) [9, 0]],
    term := .condBr 4 101 (revRangeFrom 14 34 ++ [13, 12])
      105 (revRangeFrom 14 34 ++ [13, 12, 11, 0, 7]) } := ⟨_, rfl⟩

private theorem blk_102_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[102]? = some {
    params := ps,
    ops := [.pure (.bin .mul .w64) [0, 27], .pure (.bin .add .w64) [32, 0],
      .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [3, 0],
      .pure (.bin .add .w64) [34, 0], .load .w64 0,
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 7],
      .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [9, 0],
      .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 16],
      .pure (.const .w32 7#32) [], .pure (.zext .w32 .w64) [0]],
    term := .br 105 (revRangeFrom 20 28 ++ [19] ++ revRangeFrom 15 4 ++ [6, 4, 8, 12, 2, 0]) } := ⟨_, rfl⟩

private theorem blk_101_eq : ∃ ps, mlkemV5Encaps1_l1.blocks[101]? = some {
    params := ps,
    ops := [.pure (.const .w64 3#64) [], .pure (.bin .sub .w64) [2, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [6, 4],
      .pure (.ovf .subS .w64) [7, 5], .pure (.const .w64 168#64) [],
      .pure (.bin .add .w64) [15, 0], .pure (.const .w64 3#64) [],
      .pure (.bin .shl .w64) [12, 0], .pure (.bin .add .w64) [43, 0],
      .store .w64 0 12],
    term := .condBr 7 140 (revRangeFrom 20 28 ++ revRangeFrom 15 4)
      102 (revRangeFrom 20 28 ++ [3] ++ revRangeFrom 15 4 ++ [13]) } := ⟨_, rfl⟩

private theorem promoteBlock_empty_ops (b : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty b blk).ops = blk.ops.map .orig := by
  simp [promoteBlock, promoteOps_empty]

private theorem map_envGet_revRangeFrom_mid {env mid tail : List Val} {start len : Nat}
    (hDrop : env.drop start = mid.reverse ++ tail) (hLen : start ≤ env.length) (hMid : mid.length = len) :
    (revRangeFrom start len).map (envGet env) = mid := by
  have h1 : env = (env.take start ++ mid.reverse) ++ tail := by
    rw [List.append_assoc, ← hDrop, List.take_append_drop]
  have hCut : ∀ i ∈ revRangeFrom start len,
      envGet ((env.take start ++ mid.reverse) ++ tail) i = envGet (env.take start ++ mid.reverse) i := by
    intro i hi
    have hiLt : i < start + len := by simp [revRangeFrom] at hi; rcases hi with ⟨x, hx, rfl⟩; omega
    exact envGet_append_left (by simp [List.length_take, hMid]; omega)
  rw [h1, List.map_congr_left hCut]
  exact envGetList_revRangeFrom (rest := env.take start) (pre := mid) (by rw [List.length_take]; omega) hMid

private theorem rejSlotStep_init_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre27 mid6 : List Val} {slot sampled : Nat} {cands : List Nat}
    {buf : List (BitVec 8)} {hws : List (BitVec 16)} {stack : List (BitVec 8)} {extra : List BufCell}
    (hPre27 : pre27.length = 27) (hMid6 : mid6.length = 6)
    (hP2 : pre27[2]'(by omega) = .int .w64 (ab 0 + 4304#64))
    (hP3 : pre27[3]'(by omega) = .int .w64 (ab 0 + 12480#64))
    (hP6 : pre27[6]'(by omega) = .int .w64 544#64)
    (hSlot : slot < 3) (hBufLen : buf.length = 504) (hStackLen : stack.length = 16896)
    (hBuf : (stack.drop (2224 + 504 * slot)).take 504 = buf)
    (hHws : (stack.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws)
    (hSamp : (stack.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled))
    (hInv : RejSlotRawInv cands sampled hws)
    (hNext : ∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (∀ o l, (o + l ≤ 4304 + 544 * slot ∨ 4304 + 544 * slot + 544 ≤ o) →
              (o + l ≤ 12480 + 8 * slot ∨ 12480 + 8 * slot + 8 ≤ o) →
              (stack'.drop o).take l = (stack.drop o).take l) →
      (stack'.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws' →
      (stack'.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled') →
      RejSlotRawInv (cands ++ parseRej12Candidates buf) sampled' hws' →
      (if slot = 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 83
          (pre27 ++ mid6) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
          (pre27 ++ [.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ mid6 ++
           [.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * (slot + 1)))])
          rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem)) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
      (pre27 ++ [.int .w64 (BitVec.ofNat 64 slot)] ++ mid6 ++
       [.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  obtain ⟨ps45, hBlk45⟩ := blk_45_eq
  obtain ⟨ps44, hBlk44⟩ := blk_44_eq
  obtain ⟨ps48, hBlk48⟩ := blk_48_eq
  obtain ⟨ps46, hBlk46⟩ := blk_46_eq
  obtain ⟨ps47, hBlk47⟩ := blk_47_eq
  have hMul544 : BitVec.ofNat 64 slot * 544#64 = BitVec.ofNat 64 (544 * slot) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
  have hShl3 : BitVec.ofNat 64 slot <<< ((3#64).toNat % W.w64.bits) = BitVec.ofNat 64 (8 * slot) := by
    apply BitVec.eq_of_toNat_eq; simp [W.bits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hAddHws : ab 0 + 4304#64 + BitVec.ofNat 64 (544 * slot) = ab 0 + BitVec.ofNat 64 (4304 + 544 * slot) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAddSamp : ab 0 + 12480#64 + BitVec.ofNat 64 (8 * slot) = ab 0 + BitVec.ofNat 64 (12480 + 8 * slot) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSlot1 : BitVec.ofNat 64 slot + 1#64 = BitVec.ofNat 64 (slot + 1) := by
    rw [← BitVec.ofNat_add]
  set base45 : List Val :=
    [Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++
    ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ pre27.reverse)
  have hArgsRev : (pre27 ++ [Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid6 ++
      [Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))]).reverse = base45 := by
    simp [base45, List.reverse_append, List.append_assoc]
  have hB45 :
      base45[0]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot)) ∧
      base45[7]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 slot) ∧
      base45[28]?.getD (.int .w64 0#64) = .int .w64 544#64 ∧
      base45[31]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 12480#64) ∧
      base45[32]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 4304#64) := by
    have hL1 : ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse).length = 7 := by simp [hMid6]
    have hL2 : ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++
        [Val.int .w64 (BitVec.ofNat 64 slot)]).length = 8 := by simp [hMid6]
    have hEv : ∀ k, base45[k]?.getD (.int .w64 0#64) = envGet base45 k := fun _ => rfl
    simp only [hEv]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp only [base45]; rw [envGet_append_right (by omega), show 7 - ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse).length = 0 by omega]; rfl
    · simp only [base45]; rw [← List.append_assoc, show 28 = ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++ [Val.int .w64 (BitVec.ofNat 64 slot)]).length + (pre27.length - 1 - 6) by omega, envGet_rev_idx (by omega), hP6]
    · simp only [base45]; rw [← List.append_assoc, show 31 = ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++ [Val.int .w64 (BitVec.ofNat 64 slot)]).length + (pre27.length - 1 - 3) by omega, envGet_rev_idx (by omega), hP3]
    · simp only [base45]; rw [← List.append_assoc, show 32 = ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++ [Val.int .w64 (BitVec.ofNat 64 slot)]).length + (pre27.length - 1 - 2) by omega, envGet_rev_idx (by omega), hP2]
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk45
    (promoteBlock_empty_ops _ _) ?_
  dsimp only
  rw [hArgsRev]
  simp only [List.map_cons, List.map_nil, evalPromotedOps, envGetList, evalCorePureOp, evalBinOp,
    argAt, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Val.asInt, Val.as64, dite_true, hB45.1, hB45.2.1, hB45.2.2.1, hB45.2.2.2.1, hB45.2.2.2.2,
    hMul544, hAddHws, hShl3, hAddSamp]
  have hLoad5 : BufCell.read (.init (ab 0) .full stack) (ab 0 + BitVec.ofNat 64 (12480 + 8 * slot)) .w64 =
      some (.int .w64 (BitVec.ofNat 64 sampled)) := by
    have hR := BufCell.read_init_at (ab 0) .full stack (12480 + 8 * slot) .w64
      (by rw [hStackLen]; decide) (by rw [hStackLen]; simp [MemW.bytes]; omega)
    rw [hSamp, val_decodeLE_leBytes64] at hR; exact hR
  refine BufFuncMReachesAux.load_at (idx := 0) (c := .init (ab 0) .full stack) rfl hLoad5 ?_
  have hZext21 : (21#32).zeroExtend 64 = 21#64 := rfl
  simp only [envGetList, 
    
    BitVec.zero_or, hSlot1, hZext21, evalPromotedTerm]
  apply BufFuncMReachesAux.ret; dsimp only
  have hDropPre45 : base45.drop 8 = pre27.reverse := by
    simp only [base45, ← List.append_assoc]
    rw [List.drop_append_of_le_length] <;> simp [hMid6]
  have hDropMid45 : base45.drop 1 = mid6.reverse ++ ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ pre27.reverse) := by
    simp [base45]
  have hB45Len : base45.length = 35 := by simp [base45, hMid6, hPre27]
  simp only [List.map_append]
  rw [map_envGet_revRangeFrom (by simpa using hDropPre45) (by simp [hB45Len]) hPre27,
      map_envGet_revRangeFrom_mid (by simpa using hDropMid45) (by simp [hB45Len]) hMid6]
  simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, hB45.1]
  have hOffEq48 : 2235 + 504 * slot = 2224 + 504 * slot + 24 * 0 + 11 := by omega
  have hArgEq48 :
      pre27 ++ [Val.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ mid6 ++
      [Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot)),
       Val.int .w64 (BitVec.ofNat 64 slot), Val.int .w64 (BitVec.ofNat 64 sampled),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (4304 + 544 * slot)),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot)), Val.int .w64 21#64] =
      (pre27 ++ [.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ mid6 ++
       [.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))]) ++
      [.int .w64 (BitVec.ofNat 64 slot), .int .w64 (BitVec.ofNat 64 sampled),
       .int .w64 (ab 0 + BitVec.ofNat 64 (4304 + 544 * slot)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (2224 + 504 * slot + 24 * 0 + 11)), .int .w64 21#64] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append, ← hOffEq48]
  rw [hArgEq48]
  refine rejChunkLoop_ok (bCheck := 48) (bBody := 49) (bAdd := 46) (bDec := 47) (bExit := 44) (nPre := 35)
    hBlk48 rfl rfl hBlk46 rfl rfl hBlk47 rfl rfl
    (fun hPL hHR hSR hD hSL hCh hCL hS hE => rejChunk_init_ok hPL hHR hSR hD hSL hCh hCL hS hE)
    (k := 0) (m := 20) (buf := buf)
    (by simp [hPre27, hMid6]) (by omega) (by simpa using hBufLen) (by omega) (by omega)
    hStackLen (by simpa using hBuf) hHws hInv ?_
  intro sampled' hws' stack1 hL1 hD1 hH1 hI1
  set base44 : List Val :=
    [Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 slot),
     Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++
    ([Val.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ pre27.reverse)
  have hRev44 : ((pre27 ++ [Val.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ mid6 ++
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))]) ++
      [Val.int .w64 (BitVec.ofNat 64 slot), Val.int .w64 (BitVec.ofNat 64 sampled')]).reverse = base44 := by
    simp [base44, List.reverse_append, List.append_assoc]
  have hB44 :
      base44[0]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled') ∧
      base44[1]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 slot) ∧
      base44[2]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot)) ∧
      base44[9]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 (slot + 1)) ∧
      base44[33]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 12480#64) := by
    have hL1' : ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 slot),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse).length = 9 := by simp [hMid6]
    have hL2' : ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 slot),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++
        [Val.int .w64 (BitVec.ofNat 64 (slot + 1))]).length = 10 := by simp [hMid6]
    have hEv : ∀ k, base44[k]?.getD (.int .w64 0#64) = envGet base44 k := fun _ => rfl
    simp only [hEv]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simp only [base44]; rw [envGet_append_right (by omega), show 9 - ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 slot), Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse).length = 0 by omega]; rfl
    · simp only [base44]; rw [← List.append_assoc, show 33 = ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 slot), Val.int .w64 (ab 0 + BitVec.ofNat 64 (2235 + 504 * slot))] ++ mid6.reverse ++ [Val.int .w64 (BitVec.ofNat 64 (slot + 1))]).length + (pre27.length - 1 - 3) by omega, envGet_rev_idx (by omega), hP3]
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk44
    (promoteBlock_empty_ops _ _) ?_
  dsimp only
  rw [hRev44]
  simp only [List.map_cons, List.map_nil, evalPromotedOps, envGetList, evalCorePureOp, evalBinOp,
    evalCmpPred, evalOvfPred, argAt, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.as64, dite_true,
    hB44.1, hB44.2.1, hB44.2.2.1, hB44.2.2.2.1, hB44.2.2.2.2, hShl3, hAddSamp]
  set stack2 := updateBytes stack1 (12480 + 8 * slot) (leBytes64 (BitVec.ofNat 64 sampled'))
  have hStore12 : BufCell.write (.init (ab 0) .full stack1) (ab 0 + BitVec.ofNat 64 (12480 + 8 * slot))
      .w64 (.int .w64 (BitVec.ofNat 64 sampled')) = some [.init (ab 0) .full stack2] := by
    have hW := BufCell.write_init_at (ab 0) stack1 (12480 + 8 * slot) .w64 (.int .w64 (BitVec.ofNat 64 sampled'))
      (by rw [hL1]; decide) (by rw [hL1]; simp [MemW.bytes]; omega)
    simpa [stack2, val_encodeLE_w64_eq] using hW
  refine BufFuncMReachesAux.store_at (idx := 0) (c := .init (ab 0) .full stack1)
    (cs' := [.init (ab 0) .full stack2]) rfl hStore12 ?_
  have hL2 : stack2.length = 16896 :=
    (updateBytes_len stack1 _ _ (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)).trans hL1
  have hD2 : ∀ o l, (o + l ≤ 4304 + 544 * slot ∨ 4304 + 544 * slot + 544 ≤ o) →
      (o + l ≤ 12480 + 8 * slot ∨ 12480 + 8 * slot + 8 ≤ o) →
      (stack2.drop o).take l = (stack.drop o).take l := by
    intro o l hDh hDs
    have h1 := updateBytes_drop_take_disjoint stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) o l (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)
      (by rw [show (leBytes64 _).length = 8 by simp [leBytes64]]; simp [MlKemV5BufSim.disjointRange]; omega)
    exact h1.trans (hD1 o l hDh)
  have hH2 : (stack2.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws' := by
    have h1 := updateBytes_drop_take_disjoint stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) (4304 + 544 * slot) 544
      (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)
      (by rw [show (leBytes64 _).length = 8 by simp [leBytes64]]; simp [MlKemV5BufSim.disjointRange]; omega)
    exact h1.trans hH1
  have hS2 : (stack2.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled') := by
    have hWL : (leBytes64 (BitVec.ofNat 64 sampled')).length = 8 := by simp [leBytes64]
    simpa [hWL] using updateBytes_drop_take_eq stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) (by rw [hL1, hWL]; omega)
  have hI2 : RejSlotRawInv (cands ++ parseRej12Candidates buf) sampled' hws' := by
    simpa [List.take_of_length_le (by omega : buf.length ≤ 24 * 21)] using hI1
  have hNext' := hNext sampled' hws' stack2 hL2 hD2 hH2 hS2 hI2
  simp only [evalPromotedTerm, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asBool]
  have hCond44 : (BitVec.ofNat 64 (slot + 1) - 3#64 == 0#64) = decide (slot = 2) := by
    rcases (by omega : slot = 0 ∨ slot = 1 ∨ slot = 2) with rfl | rfl | rfl <;> decide
  rw [hCond44]
  have hDropPre44 : base44.drop 10 = pre27.reverse := by
    simp only [base44, ← List.append_assoc]
    rw [List.drop_append_of_le_length] <;> simp [hMid6]
  have hDropMid44 : base44.drop 3 = mid6.reverse ++ ([Val.int .w64 (BitVec.ofNat 64 (slot + 1))] ++ pre27.reverse) := by
    simp [base44]
  have hB44Len : base44.length = 37 := by simp [base44, hMid6, hPre27]
  by_cases hEq2 : slot = 2
  · simp only [hEq2, decide_true, ↓reduceIte] at hNext' ⊢
    apply BufFuncMReachesAux.ret; dsimp only
    simp only [envGetList, List.map_append]
    rw [map_envGet_revRangeFrom (by simpa using hDropPre44) (by simp [hB44Len]) hPre27,
        map_envGet_revRangeFrom_mid (by simpa using hDropMid44) (by simp [hB44Len]) hMid6]
    exact hNext'
  · simp only [hEq2, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext' ⊢
    apply BufFuncMReachesAux.ret; dsimp only
    simp only [envGetList, List.map_append]
    rw [map_envGet_revRangeFrom (by simpa using hDropPre44) (by simp [hB44Len]) hPre27,
        map_envGet_revRangeFrom_mid (by simpa using hDropMid44) (by simp [hB44Len]) hMid6]
    simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hB44.2.2.2.1]
    have hAdd504 : ab 0 + BitVec.ofNat 64 (2235 + 504 * slot) + 504#64 =
        ab 0 + BitVec.ofNat 64 (2235 + 504 * (slot + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [hAdd504]; exact hNext'

private theorem rejSlotLoop_init_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre27 mid6 : List Val} {s0 s1 s2 : Nat} {c0 c1 c2 : List Nat}
    {b0 b1 b2 : List (BitVec 8)} {h0 h1 h2 : List (BitVec 16)}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hPre27 : pre27.length = 27) (hMid6 : mid6.length = 6)
    (hP2 : pre27[2]'(by omega) = .int .w64 (ab 0 + 4304#64))
    (hP3 : pre27[3]'(by omega) = .int .w64 (ab 0 + 12480#64))
    (hP6 : pre27[6]'(by omega) = .int .w64 544#64)
    (hb0 : b0.length = 504) (hb1 : b1.length = 504) (hb2 : b2.length = 504)
    (hLen : stack.length = 16896)
    (hB0 : (stack.drop 2224).take 504 = b0)
    (hB1 : (stack.drop 2728).take 504 = b1)
    (hB2 : (stack.drop 3232).take 504 = b2)
    (hH0 : (stack.drop 4304).take 544 = packHalfwordsLE h0)
    (hH1 : (stack.drop 4848).take 544 = packHalfwordsLE h1)
    (hH2 : (stack.drop 5392).take 544 = packHalfwordsLE h2)
    (hS0 : (stack.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hS1 : (stack.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hS2 : (stack.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    (hI0 : RejSlotRawInv c0 s0 h0) (hI1 : RejSlotRawInv c1 s1 h1) (hI2 : RejSlotRawInv c2 s2 h2)
    (hExit : ∀ (s0' s1' s2' : Nat) (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (∀ o l, (o + l ≤ 4304 ∨ 5936 ≤ o) → (o + l ≤ 12480 ∨ 12504 ≤ o) →
              (stack'.drop o).take l = (stack.drop o).take l) →
      (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
      (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
      (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
      (stack'.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 s0') →
      (stack'.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 s1') →
      (stack'.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 s2') →
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) s0' h0' →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) s1' h1' →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) s2' h2' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 83
        (pre27 ++ mid6) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
      (pre27 ++ [.int .w64 0#64] ++ mid6 ++ [.int .w64 (ab 0 + 2235#64)])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  refine rejSlotStep_init_ok (slot := 0) hPre27 hMid6 hP2 hP3 hP6 (by decide) hb0 hLen hB0 hH0 hS0 hI0 ?_
  intro s0' h0' st1 hL1 hD1 hH0_1 hS0_1 hI0_1
  simp only [show ¬(0 = 2) by decide, ↓reduceIte]
  refine rejSlotStep_init_ok (slot := 1) hPre27 hMid6 hP2 hP3 hP6 (by decide) hb1 hL1
    ((hD1 2728 504 (by omega) (by omega)).trans hB1)
    ((hD1 4848 544 (by omega) (by omega)).trans hH1)
    ((hD1 12488 8 (by omega) (by omega)).trans hS1) hI1 ?_
  intro s1' h1' st2 hL2 hD2 hH1_2 hS1_2 hI1_2
  simp only [show ¬(1 = 2) by decide, ↓reduceIte]
  refine rejSlotStep_init_ok (slot := 2) hPre27 hMid6 hP2 hP3 hP6 (by decide) hb2 hL2
    ((hD2 3232 504 (by omega) (by omega)).trans ((hD1 3232 504 (by omega) (by omega)).trans hB2))
    ((hD2 5392 544 (by omega) (by omega)).trans ((hD1 5392 544 (by omega) (by omega)).trans hH2))
    ((hD2 12496 8 (by omega) (by omega)).trans ((hD1 12496 8 (by omega) (by omega)).trans hS2)) hI2 ?_
  intro s2' h2' st3 hL3 hD3 hH2_3 hS2_3 hI2_3
  simp only [↓reduceIte]
  exact hExit s0' s1' s2' h0' h1' h2' st3 hL3
    (fun o l hDh hDs => (hD3 o l (by omega) (by omega)).trans
      ((hD2 o l (by omega) (by omega)).trans (hD1 o l (by omega) (by omega))))
    ((hD3 4304 544 (by omega) (by omega)).trans ((hD2 4304 544 (by omega) (by omega)).trans hH0_1))
    ((hD3 4848 544 (by omega) (by omega)).trans hH1_2) hH2_3
    ((hD3 12480 8 (by omega) (by omega)).trans ((hD2 12480 8 (by omega) (by omega)).trans hS0_1))
    ((hD3 12488 8 (by omega) (by omega)).trans hS1_2) hS2_3
    hI0_1 hI1_2 hI2_3

private theorem rejSlotStep_refill_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre28 mid4 : List Val} {slot sampled : Nat} {cands : List Nat}
    {buf : List (BitVec 8)} {hws : List (BitVec 16)} {stack : List (BitVec 8)} {extra : List BufCell}
    (hPre28 : pre28.length = 28) (hMid4 : mid4.length = 4)
    (hP2 : pre28[2]'(by omega) = .int .w64 (ab 0 + 4304#64))
    (hP3 : pre28[3]'(by omega) = .int .w64 (ab 0 + 12480#64))
    (hP6 : pre28[6]'(by omega) = .int .w64 544#64)
    (hSlot : slot < 3) (hBufLen : buf.length = 168) (hStackLen : stack.length = 16896)
    (hBuf : (stack.drop (14016 + 168 * slot)).take 168 = buf)
    (hHws : (stack.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws)
    (hSamp : (stack.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled))
    (hInv : RejSlotRawInv cands sampled hws)
    (hNext : ∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (∀ o l, (o + l ≤ 4304 + 544 * slot ∨ 4304 + 544 * slot + 544 ≤ o) →
              (o + l ≤ 12480 + 8 * slot ∨ 12480 + 8 * slot + 8 ≤ o) →
              (stack'.drop o).take l = (stack.drop o).take l) →
      (stack'.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws' →
      (stack'.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled') →
      RejSlotRawInv (cands ++ parseRej12Candidates buf) sampled' hws' →
      (if slot = 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 140
          (pre28 ++ mid4) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem
       else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102
          (pre28 ++ [.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * (slot + 1)))] ++ mid4 ++
           [.int .w64 (BitVec.ofNat 64 (slot + 1))])
          rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem)) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102
      (pre28 ++ [.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ mid4 ++
       [.int .w64 (BitVec.ofNat 64 slot)])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  obtain ⟨ps102, hBlk102⟩ := blk_102_eq
  obtain ⟨ps101, hBlk101⟩ := blk_101_eq
  obtain ⟨ps105, hBlk105⟩ := blk_105_eq
  obtain ⟨ps103, hBlk103⟩ := blk_103_eq
  obtain ⟨ps104, hBlk104⟩ := blk_104_eq
  have hMul544 : BitVec.ofNat 64 slot * 544#64 = BitVec.ofNat 64 (544 * slot) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
  have hShl3 : BitVec.ofNat 64 slot <<< ((3#64).toNat % W.w64.bits) = BitVec.ofNat 64 (8 * slot) := by
    apply BitVec.eq_of_toNat_eq; simp [W.bits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hAddHws : ab 0 + 4304#64 + BitVec.ofNat 64 (544 * slot) = ab 0 + BitVec.ofNat 64 (4304 + 544 * slot) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAddSamp : ab 0 + 12480#64 + BitVec.ofNat 64 (8 * slot) = ab 0 + BitVec.ofNat 64 (12480 + 8 * slot) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSlot1 : BitVec.ofNat 64 slot + 1#64 = BitVec.ofNat 64 (slot + 1) := by
    rw [← BitVec.ofNat_add]
  set base102 : List Val :=
    [Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++
    ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ pre28.reverse)
  have hArgsRev : (pre28 ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ mid4 ++
      [Val.int .w64 (BitVec.ofNat 64 slot)]).reverse = base102 := by
    simp [base102, List.reverse_append, List.append_assoc]
  have hB102 :
      base102[0]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 slot) ∧
      base102[5]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot)) ∧
      base102[27]?.getD (.int .w64 0#64) = .int .w64 544#64 ∧
      base102[30]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 12480#64) ∧
      base102[31]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 4304#64) := by
    have hL1 : ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse).length = 5 := by simp [hMid4]
    have hL2 : ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length = 6 := by simp [hMid4]
    have hEv : ∀ k, base102[k]?.getD (.int .w64 0#64) = envGet base102 k := fun _ => rfl
    simp only [hEv]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp only [base102]; rw [envGet_append_right (by omega), show 5 - ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse).length = 0 by omega]; rfl
    · simp only [base102]; rw [← List.append_assoc, show 27 = ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length + (pre28.length - 1 - 6) by omega, envGet_rev_idx (by omega), hP6]
    · simp only [base102]; rw [← List.append_assoc, show 30 = ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length + (pre28.length - 1 - 3) by omega, envGet_rev_idx (by omega), hP3]
    · simp only [base102]; rw [← List.append_assoc, show 31 = ([Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length + (pre28.length - 1 - 2) by omega, envGet_rev_idx (by omega), hP2]
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk102
    (promoteBlock_empty_ops _ _) ?_
  dsimp only
  rw [hArgsRev]
  simp only [List.map_cons, List.map_nil, evalPromotedOps, envGetList, evalCorePureOp, evalBinOp,
    argAt, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Val.asInt, Val.as64, dite_true, hB102.1, hB102.2.1, hB102.2.2.1, hB102.2.2.2.1, hB102.2.2.2.2,
    hMul544, hAddHws, hShl3, hAddSamp]
  have hLoad5 : BufCell.read (.init (ab 0) .full stack) (ab 0 + BitVec.ofNat 64 (12480 + 8 * slot)) .w64 =
      some (.int .w64 (BitVec.ofNat 64 sampled)) := by
    have hR := BufCell.read_init_at (ab 0) .full stack (12480 + 8 * slot) .w64
      (by rw [hStackLen]; decide) (by rw [hStackLen]; simp [MemW.bytes]; omega)
    rw [hSamp, val_decodeLE_leBytes64] at hR; exact hR
  refine BufFuncMReachesAux.load_at (idx := 0) (c := .init (ab 0) .full stack) rfl hLoad5 ?_
  have hZext7 : (7#32).zeroExtend 64 = 7#64 := rfl
  simp only [envGetList, 
    
    BitVec.zero_or, hSlot1, hZext7, evalPromotedTerm]
  apply BufFuncMReachesAux.ret; dsimp only
  have hDropPre102 : base102.drop 6 = pre28.reverse := by
    simp only [base102, ← List.append_assoc]
    rw [List.drop_append_of_le_length] <;> simp [hMid4]
  have hDropMid102 : base102.drop 1 = mid4.reverse ++ ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ pre28.reverse) := by
    simp [base102]
  have hB102Len : base102.length = 34 := by simp [base102, hMid4, hPre28]
  simp only [List.map_append]
  rw [map_envGet_revRangeFrom (by simpa using hDropPre102) (by simp [hB102Len]) hPre28,
      map_envGet_revRangeFrom_mid (by simpa using hDropMid102) (by simp [hB102Len]) hMid4]
  simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, hB102.2.1]
  have hOffEq105 : 14027 + 168 * slot = 14016 + 168 * slot + 24 * 0 + 11 := by omega
  have hArgEq105 :
      pre28 ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ mid4 ++
      [Val.int .w64 (BitVec.ofNat 64 slot), Val.int .w64 (BitVec.ofNat 64 (slot + 1)),
       Val.int .w64 (BitVec.ofNat 64 sampled),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (4304 + 544 * slot)),
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot)), Val.int .w64 7#64] =
      (pre28 ++ [.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ mid4 ++
       [.int .w64 (BitVec.ofNat 64 slot)]) ++
      [.int .w64 (BitVec.ofNat 64 (slot + 1)), .int .w64 (BitVec.ofNat 64 sampled),
       .int .w64 (ab 0 + BitVec.ofNat 64 (4304 + 544 * slot)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (14016 + 168 * slot + 24 * 0 + 11)), .int .w64 7#64] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append, ← hOffEq105]
  rw [hArgEq105]
  refine rejChunkLoop_ok (bCheck := 105) (bBody := 106) (bAdd := 103) (bDec := 104) (bExit := 101) (nPre := 34)
    hBlk105 rfl rfl hBlk103 rfl rfl hBlk104 rfl rfl
    (fun hPL hHR hSR hD hSL hCh hCL hS hE => rejChunk_refill_ok hPL hHR hSR hD hSL hCh hCL hS hE)
    (k := 0) (m := 6) (buf := buf)
    (by simp [hPre28, hMid4]) (by omega) (by simpa using hBufLen) (by omega) (by omega)
    hStackLen (by simpa using hBuf) hHws hInv ?_
  intro sampled' hws' stack1 hL1 hD1 hH1 hI1
  set base101 : List Val :=
    [Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 (slot + 1)),
     Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++
    ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ pre28.reverse)
  have hRev101 : ((pre28 ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ mid4 ++
        [Val.int .w64 (BitVec.ofNat 64 slot)]) ++
      [Val.int .w64 (BitVec.ofNat 64 (slot + 1)), Val.int .w64 (BitVec.ofNat 64 sampled')]).reverse = base101 := by
    simp [base101, List.reverse_append, List.append_assoc]
  have hB101 :
      base101[0]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 sampled') ∧
      base101[1]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 (slot + 1)) ∧
      base101[2]?.getD (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 slot) ∧
      base101[7]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot)) ∧
      base101[32]?.getD (.int .w64 0#64) = .int .w64 (ab 0 + 12480#64) := by
    have hL1' : ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 (slot + 1)),
        Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse).length = 7 := by simp [hMid4]
    have hL2' : ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 (slot + 1)),
        Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length = 8 := by simp [hMid4]
    have hEv : ∀ k, base101[k]?.getD (.int .w64 0#64) = envGet base101 k := fun _ => rfl
    simp only [hEv]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simp only [base101]; rw [envGet_append_right (by omega), show 7 - ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 (slot + 1)), Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse).length = 0 by omega]; rfl
    · simp only [base101]; rw [← List.append_assoc, show 32 = ([Val.int .w64 (BitVec.ofNat 64 sampled'), Val.int .w64 (BitVec.ofNat 64 (slot + 1)), Val.int .w64 (BitVec.ofNat 64 slot)] ++ mid4.reverse ++ [Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))]).length + (pre28.length - 1 - 3) by omega, envGet_rev_idx (by omega), hP3]
  refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk101
    (promoteBlock_empty_ops _ _) ?_
  dsimp only
  rw [hRev101]
  simp only [List.map_cons, List.map_nil, evalPromotedOps, envGetList, evalCorePureOp, evalBinOp,
    evalCmpPred, evalOvfPred, argAt, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.as64, dite_true,
    hB101.1, hB101.2.1, hB101.2.2.1, hB101.2.2.2.1, hB101.2.2.2.2, hShl3, hAddSamp]
  set stack2 := updateBytes stack1 (12480 + 8 * slot) (leBytes64 (BitVec.ofNat 64 sampled'))
  have hStore12 : BufCell.write (.init (ab 0) .full stack1) (ab 0 + BitVec.ofNat 64 (12480 + 8 * slot))
      .w64 (.int .w64 (BitVec.ofNat 64 sampled')) = some [.init (ab 0) .full stack2] := by
    have hW := BufCell.write_init_at (ab 0) stack1 (12480 + 8 * slot) .w64 (.int .w64 (BitVec.ofNat 64 sampled'))
      (by rw [hL1]; decide) (by rw [hL1]; simp [MemW.bytes]; omega)
    simpa [stack2, val_encodeLE_w64_eq] using hW
  refine BufFuncMReachesAux.store_at (idx := 0) (c := .init (ab 0) .full stack1)
    (cs' := [.init (ab 0) .full stack2]) rfl hStore12 ?_
  have hL2 : stack2.length = 16896 :=
    (updateBytes_len stack1 _ _ (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)).trans hL1
  have hD2 : ∀ o l, (o + l ≤ 4304 + 544 * slot ∨ 4304 + 544 * slot + 544 ≤ o) →
      (o + l ≤ 12480 + 8 * slot ∨ 12480 + 8 * slot + 8 ≤ o) →
      (stack2.drop o).take l = (stack.drop o).take l := by
    intro o l hDh hDs
    have h1 := updateBytes_drop_take_disjoint stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) o l (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)
      (by rw [show (leBytes64 _).length = 8 by simp [leBytes64]]; simp [MlKemV5BufSim.disjointRange]; omega)
    exact h1.trans (hD1 o l hDh)
  have hH2 : (stack2.drop (4304 + 544 * slot)).take 544 = packHalfwordsLE hws' := by
    have h1 := updateBytes_drop_take_disjoint stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) (4304 + 544 * slot) 544
      (by rw [hL1, show (leBytes64 _).length = 8 by simp [leBytes64]]; omega)
      (by rw [show (leBytes64 _).length = 8 by simp [leBytes64]]; simp [MlKemV5BufSim.disjointRange]; omega)
    exact h1.trans hH1
  have hS2 : (stack2.drop (12480 + 8 * slot)).take 8 = leBytes64 (BitVec.ofNat 64 sampled') := by
    have hWL : (leBytes64 (BitVec.ofNat 64 sampled')).length = 8 := by simp [leBytes64]
    simpa [hWL] using updateBytes_drop_take_eq stack1 (leBytes64 (BitVec.ofNat 64 sampled'))
      (12480 + 8 * slot) (by rw [hL1, hWL]; omega)
  have hI2 : RejSlotRawInv (cands ++ parseRej12Candidates buf) sampled' hws' := by
    simpa [List.take_of_length_le (by omega : buf.length ≤ 24 * 7)] using hI1
  have hNext' := hNext sampled' hws' stack2 hL2 hD2 hH2 hS2 hI2
  simp only [evalPromotedTerm, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asBool]
  have hCond101 : (BitVec.ofNat 64 (slot + 1) - 3#64 == 0#64) = decide (slot = 2) := by
    rcases (by omega : slot = 0 ∨ slot = 1 ∨ slot = 2) with rfl | rfl | rfl <;> decide
  rw [hCond101]
  have hDropPre101 : base101.drop 8 = pre28.reverse := by
    simp only [base101, ← List.append_assoc]
    rw [List.drop_append_of_le_length] <;> simp [hMid4]
  have hDropMid101 : base101.drop 3 = mid4.reverse ++ ([Val.int .w64 (ab 0 + BitVec.ofNat 64 (14027 + 168 * slot))] ++ pre28.reverse) := by
    simp [base101]
  have hB101Len : base101.length = 36 := by simp [base101, hMid4, hPre28]
  by_cases hEq2 : slot = 2
  · simp only [hEq2, decide_true, ↓reduceIte] at hNext' ⊢
    apply BufFuncMReachesAux.ret; dsimp only
    simp only [envGetList, List.map_append]
    rw [map_envGet_revRangeFrom (by simpa using hDropPre101) (by simp [hB101Len]) hPre28,
        map_envGet_revRangeFrom_mid (by simpa using hDropMid101) (by simp [hB101Len]) hMid4]
    exact hNext'
  · simp only [hEq2, decide_false, Bool.false_eq_true, ↓reduceIte] at hNext' ⊢
    apply BufFuncMReachesAux.ret; dsimp only
    simp only [envGetList, List.map_append]
    rw [map_envGet_revRangeFrom (by simpa using hDropPre101) (by simp [hB101Len]) hPre28,
        map_envGet_revRangeFrom_mid (by simpa using hDropMid101) (by simp [hB101Len]) hMid4]
    simp only [List.map_cons, List.map_nil, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hB101.2.1]
    have hAdd168 : ab 0 + BitVec.ofNat 64 (14027 + 168 * slot) + 168#64 =
        ab 0 + BitVec.ofNat 64 (14027 + 168 * (slot + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    rw [hAdd168]; exact hNext'

private theorem rejSlotLoop_refill_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {pre28 mid4 : List Val} {s0 s1 s2 : Nat} {c0 c1 c2 : List Nat}
    {b0 b1 b2 : List (BitVec 8)} {h0 h1 h2 : List (BitVec 16)}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hPre28 : pre28.length = 28) (hMid4 : mid4.length = 4)
    (hP2 : pre28[2]'(by omega) = .int .w64 (ab 0 + 4304#64))
    (hP3 : pre28[3]'(by omega) = .int .w64 (ab 0 + 12480#64))
    (hP6 : pre28[6]'(by omega) = .int .w64 544#64)
    (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168)
    (hLen : stack.length = 16896)
    (hB0 : (stack.drop 14016).take 168 = b0)
    (hB1 : (stack.drop 14184).take 168 = b1)
    (hB2 : (stack.drop 14352).take 168 = b2)
    (hH0 : (stack.drop 4304).take 544 = packHalfwordsLE h0)
    (hH1 : (stack.drop 4848).take 544 = packHalfwordsLE h1)
    (hH2 : (stack.drop 5392).take 544 = packHalfwordsLE h2)
    (hS0 : (stack.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 s0))
    (hS1 : (stack.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 s1))
    (hS2 : (stack.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 s2))
    (hI0 : RejSlotRawInv c0 s0 h0) (hI1 : RejSlotRawInv c1 s1 h1) (hI2 : RejSlotRawInv c2 s2 h2)
    (hExit : ∀ (s0' s1' s2' : Nat) (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (∀ o l, (o + l ≤ 4304 ∨ 5936 ≤ o) → (o + l ≤ 12480 ∨ 12504 ≤ o) →
              (stack'.drop o).take l = (stack.drop o).take l) →
      (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
      (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
      (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
      (stack'.drop 12480).take 8 = leBytes64 (BitVec.ofNat 64 s0') →
      (stack'.drop 12488).take 8 = leBytes64 (BitVec.ofNat 64 s1') →
      (stack'.drop 12496).take 8 = leBytes64 (BitVec.ofNat 64 s2') →
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) s0' h0' →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) s1' h1' →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) s2' h2' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 140
        (pre28 ++ mid4) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102
      (pre28 ++ [.int .w64 (ab 0 + 14027#64)] ++ mid4 ++ [.int .w64 0#64])
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  refine rejSlotStep_refill_ok (slot := 0) hPre28 hMid4 hP2 hP3 hP6 (by decide) hb0 hLen hB0 hH0 hS0 hI0 ?_
  intro s0' h0' st1 hL1 hD1 hH0_1 hS0_1 hI0_1
  simp only [show ¬(0 = 2) by decide, ↓reduceIte]
  refine rejSlotStep_refill_ok (slot := 1) hPre28 hMid4 hP2 hP3 hP6 (by decide) hb1 hL1
    ((hD1 14184 168 (by omega) (by omega)).trans hB1)
    ((hD1 4848 544 (by omega) (by omega)).trans hH1)
    ((hD1 12488 8 (by omega) (by omega)).trans hS1) hI1 ?_
  intro s1' h1' st2 hL2 hD2 hH1_2 hS1_2 hI1_2
  simp only [show ¬(1 = 2) by decide, ↓reduceIte]
  refine rejSlotStep_refill_ok (slot := 2) hPre28 hMid4 hP2 hP3 hP6 (by decide) hb2 hL2
    ((hD2 14352 168 (by omega) (by omega)).trans ((hD1 14352 168 (by omega) (by omega)).trans hB2))
    ((hD2 5392 544 (by omega) (by omega)).trans ((hD1 5392 544 (by omega) (by omega)).trans hH2))
    ((hD2 12496 8 (by omega) (by omega)).trans ((hD1 12496 8 (by omega) (by omega)).trans hS2)) hI2 ?_
  intro s2' h2' st3 hL3 hD3 hH2_3 hS2_3 hI2_3
  simp only [↓reduceIte]
  exact hExit s0' s1' s2' h0' h1' h2' st3 hL3
    (fun o l hDh hDs => (hD3 o l (by omega) (by omega)).trans
      ((hD2 o l (by omega) (by omega)).trans (hD1 o l (by omega) (by omega))))
    ((hD3 4304 544 (by omega) (by omega)).trans ((hD2 4304 544 (by omega) (by omega)).trans hH0_1))
    ((hD3 4848 544 (by omega) (by omega)).trans hH1_2) hH2_3
    ((hD3 12480 8 (by omega) (by omega)).trans ((hD2 12480 8 (by omega) (by omega)).trans hS0_1))
    ((hD3 12488 8 (by omega) (by omega)).trans hS1_2) hS2_3
    hI0_1 hI1_2 hI2_3

/-! ## 6. Glue Blocks (`b8..b43`, `b83..b88`, `b93..b100`, `b140..b142`) & Refill Loop -/

private theorem applyPatches_read_eq_known {ab0 : BitVec 64} {ps known : List (Nat × MemW × SymVal)}
    {orig : List (BitVec 8)} {w : MemW} {off : Nat} {sv : SymVal}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known)
    (hLk : patchLookup ps known orig w off = some sv) :
    ((applyPatches ab0 ps orig).drop off).take w.bytes = Val.encodeLE w (sv.eval fun _ => ab0) := by
  obtain ⟨hLe, hDec⟩ := patchLookup_sound hLen hB hK hLk
  have hSL : (((applyPatches ab0 ps orig).drop off).take w.bytes).length = w.bytes := by
    rw [List.length_take, List.length_drop, applyPatches_len hLen hB]; omega
  rw [← Val.encodeLE_decodeLE w hSL, hDec]

private theorem knownOk_of_patchLookup_list
    {ab0 : BitVec 64} {ps known target : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known)
    (hAll : ∀ q ∈ target,
      ∃ sv, patchLookup ps known orig q.2.1 q.1 = some sv ∧
        symValTy q.2.2 = q.2.1.toTy ∧
        sv.eval (fun _ => ab0) = q.2.2.eval (fun _ => ab0)) :
    KnownOk ab0 (applyPatches ab0 ps orig) target := by
  intro q hq
  obtain ⟨sv, hLk, hTy, hEv⟩ := hAll q hq
  obtain ⟨hLe, _⟩ := patchLookup_sound hLen hB hK hLk
  have hRd := applyPatches_read_eq_known hLen hB hK hLk
  rw [hEv] at hRd
  exact ⟨hLe, hTy, hRd⟩

private def removeOverlappingKnown (off len : Nat) :
    List (Nat × MemW × SymVal) → List (Nat × MemW × SymVal)
  | [] => []
  | p :: rest =>
      if MlKemV5BufSim.disjointRange off len p.1 p.2.1.bytes then
        p :: removeOverlappingKnown off len rest
      else
        removeOverlappingKnown off len rest

private theorem mem_removeOverlappingKnown {off len : Nat} {l : List (Nat × MemW × SymVal)}
    {p : Nat × MemW × SymVal} (h : p ∈ removeOverlappingKnown off len l) :
    p ∈ l ∧ MlKemV5BufSim.disjointRange off len p.1 p.2.1.bytes = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [removeOverlappingKnown] at h
    split at h
    · rename_i hD
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨List.mem_cons_self, hD⟩
      · obtain ⟨hm, hd⟩ := ih h'; exact ⟨List.mem_cons_of_mem _ hm, hd⟩
    · obtain ⟨hm, hd⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hd⟩

private def applyPatchesToKnown :
    List (Nat × MemW × SymVal) → List (Nat × MemW × SymVal) → List (Nat × MemW × SymVal)
  | [], known => known
  | (off, w, sv) :: rest, known =>
      (off, w, sv) :: removeOverlappingKnown off w.bytes (applyPatchesToKnown rest known)

private theorem applyPatchesToKnown_sound {ab0 : BitVec 64}
    {ps known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known) :
    KnownOk ab0 (applyPatches ab0 ps orig) (applyPatchesToKnown ps known) := by
  induction ps with
  | nil => exact hK
  | cons p rest ih =>
    rcases p with ⟨off, w, sv⟩
    have hBR : patchesBounded rest := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    have hP := hB (off, w, sv) List.mem_cons_self
    have hKR := ih hBR
    have hRL := applyPatches_len (ab0 := ab0) hLen hBR
    intro q hq
    simp only [applyPatchesToKnown] at hq
    rcases List.mem_cons.mp hq with rfl | hRem
    · refine ⟨hP.1, hP.2, ?_⟩
      dsimp only [applyPatches]
      rw [show w.bytes = (Val.encodeLE w (sv.eval fun _ => ab0)).length from (Val.encodeLE_length w _).symm,
          updateBytes_drop_take_eq _ _ _ (by rw [Val.encodeLE_length, hRL]; exact hP.1)]
    · obtain ⟨hMem, hDisj⟩ := mem_removeOverlappingKnown hRem
      have hQ := hKR q hMem
      refine ⟨hQ.1, hQ.2.1, ?_⟩
      dsimp only [applyPatches]
      rw [updateBytes_drop_take_disjoint _ _ _ _ _ (by rw [Val.encodeLE_length, hRL]; exact hP.1)
            (by rw [Val.encodeLE_length]; exact hDisj)]
      exact hQ.2.2

private theorem slice_preserved_of_chunk16 {st st' : List (BitVec 8)} {off len : Nat}
    (h16 : (st'.drop (16 * (off / 16))).take 16 = (st.drop (16 * (off / 16))).take 16)
    (hIn : off % 16 + len ≤ 16) :
    (st'.drop off).take len = (st.drop off).take len := by
  have hEq : ∀ xs : List (BitVec 8),
      (xs.drop off).take len = (((xs.drop (16 * (off / 16))).take 16).drop (off % 16)).take len := by
    intro xs
    rw [List.drop_take, List.drop_drop, List.take_take,
        show 16 * (off / 16) + off % 16 = off by omega,
        Nat.min_eq_left (by omega)]
  rw [hEq st', hEq st, h16]

private def removeClobberedKnown (clobbers : List Nat) :
    List (Nat × MemW × SymVal) → List (Nat × MemW × SymVal)
  | [] => []
  | p :: rest =>
      if !(clobbers.contains (16 * (p.1 / 16))) && Nat.ble (p.1 % 16 + p.2.1.bytes) 16 then
        p :: removeClobberedKnown clobbers rest
      else
        removeClobberedKnown clobbers rest

private theorem mem_removeClobberedKnown {clobbers : List Nat} {l : List (Nat × MemW × SymVal)}
    {p : Nat × MemW × SymVal} (h : p ∈ removeClobberedKnown clobbers l) :
    p ∈ l ∧ 16 * (p.1 / 16) ∉ clobbers ∧ p.1 % 16 + p.2.1.bytes ≤ 16 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [removeClobberedKnown] at h
    split at h
    · rename_i hC
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hC
      have hNotMem : 16 * (x.1 / 16) ∉ clobbers := by
        intro hm; have hT := List.contains_iff_mem.mpr hm; rw [hC.1] at hT; cases hT
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨List.mem_cons_self, hNotMem, hC.2⟩
      · obtain ⟨hm, hnc, hin⟩ := ih h'; exact ⟨List.mem_cons_of_mem _ hm, hnc, hin⟩
    · obtain ⟨hm, hnc, hin⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hnc, hin⟩

private def loopSpillKnown (sp : List (Nat × Nat)) (st : Nat → BitVec 128) :
    List (Nat × MemW × SymVal) :=
  sp.map fun p => (p.1, .w128, .val (.v128 (st p.2)))

private theorem knownOk_after_keccakLoop {ab0 : BitVec 64} {cfg : KeccakLoopCfg}
    {st st' : List (BitVec 8)} {s0' s1' : KeccakState} {prev : List (Nat × MemW × SymVal)}
    (hK : KnownOk ab0 st prev)
    (hBd : ∀ p ∈ cfg.exitSpills, p.1 + 16 ≤ 16896)
    (hEx : ∀ p ∈ cfg.exitSpills,
      (st'.drop p.1).take 16 = leBytes128 (dualLane s0' s1' p.2))
    (hPres : ∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ cfg.clobbers →
      (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) :
    KnownOk ab0 st' (loopSpillKnown cfg.exitSpills (dualLane s0' s1') ++ removeClobberedKnown cfg.clobbers prev) := by
  intro q hq
  rcases List.mem_append.mp hq with hSp | hRem
  · simp only [loopSpillKnown, List.mem_map] at hSp
    rcases hSp with ⟨p, hp, rfl⟩
    refine ⟨hBd p hp, rfl, ?_⟩
    simpa [SymVal.eval, val_encodeLE_w128_eq] using hEx p hp
  · obtain ⟨hMem, hNotClob, hIn16⟩ := mem_removeClobberedKnown hRem
    have hQ := hK q hMem
    have hWpos : 1 ≤ q.2.1.bytes := by cases q.2.1 <;> decide
    have hK16 : 16 * (q.1 / 16) + 16 ≤ 16896 := by omega
    refine ⟨hQ.1, hQ.2.1, ?_⟩
    rw [slice_preserved_of_chunk16 (hPres (q.1 / 16) hK16 hNotClob) hIn16]
    exact hQ.2.2

private def stepPatchBlockBr (fn : V4Fn) (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8))
    (b : BlockId) (sargs : List SymVal) (ps : List (Nat × MemW × SymVal)) :
    Option (BlockId × List SymVal × List (Nat × MemW × SymVal)) :=
  match fn.blocks[b]? with
  | some blk =>
      match blk.term with
      | .br nb nArgs =>
          match stepPatchOps known orig blk.ops sargs.reverse ps with
          | some (senv', ps') => some (nb, nArgs.map (symEnvGet senv'), ps')
          | none => none
      | _ => none
  | none => none

private def runPatchBrChain (fn : V4Fn) (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8)) :
    List BlockId → BlockId → List SymVal → List (Nat × MemW × SymVal) →
    Option (BlockId × List SymVal × List (Nat × MemW × SymVal))
  | [], b, sargs, ps => some (b, sargs, ps)
  | b0 :: rest, b, sargs, ps =>
      if b == b0 then
        match stepPatchBlockBr fn known orig b sargs ps with
        | some (nb, sargs', ps') => runPatchBrChain fn known orig rest nb sargs' ps'
        | none => none
      else none

private theorem runPatchBrChain_bounded {fn : V4Fn} {known : List (Nat × MemW × SymVal)}
    {orig : List (BitVec 8)} {blks : List BlockId} {b nb : BlockId}
    {sargs sargs' : List SymVal} {ps ps' : List (Nat × MemW × SymVal)}
    (hRun : runPatchBrChain fn known orig blks b sargs ps = some (nb, sargs', ps'))
    (hB : patchesBounded ps) :
    patchesBounded ps' := by
  induction blks generalizing b sargs ps with
  | nil => cases hRun; exact hB
  | cons b0 rest ih =>
    simp only [runPatchBrChain] at hRun
    split at hRun
    · cases h1 : stepPatchBlockBr fn known orig b sargs ps with
      | none => rw [h1] at hRun; cases hRun
      | some res1 =>
        rcases res1 with ⟨nb1, sargs1, ps1⟩
        rw [h1] at hRun
        simp only [stepPatchBlockBr] at h1
        cases hBlk : fn.blocks[b]? with
        | none => simp only [hBlk] at h1; cases h1
        | some blk =>
          simp only [hBlk] at h1
          cases hT : blk.term with
          | br nb' nArgs' =>
            simp only [hT] at h1
            cases hSt : stepPatchOps known orig blk.ops sargs.reverse ps with
            | none => simp only [hSt] at h1; cases h1
            | some sp =>
              simp only [hSt, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              exact ih hRun (stepPatchOps_bounded hSt hB)
          | _ => simp only [hT] at h1; cases h1
    · cases hRun

private theorem bufReaches_runPatchBrChain
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {blks : List BlockId} {b nb : BlockId}
    {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs sargs' : List SymVal} {ps ps' : List (Nat × MemW × SymVal)}
    (hLen : orig.length = 16896) (hK : KnownOk (ab 0) orig known) (hB : patchesBounded ps)
    (hRun : runPatchBrChain fn known orig blks b sargs ps = some (nb, sargs', ps'))
    (hNext : patchesBounded ps' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb
        (sargs'.map (SymVal.eval fun _ => ab 0)) rs
        (.init (ab 0) .full (applyPatches (ab 0) ps' orig) :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra) arm64BufRawSem := by
  induction blks generalizing b sargs ps with
  | nil => cases hRun; exact hNext hB
  | cons b0 rest ih =>
    simp only [runPatchBrChain] at hRun
    split at hRun
    · cases h1 : stepPatchBlockBr fn known orig b sargs ps with
      | none => rw [h1] at hRun; cases hRun
      | some res1 =>
        rcases res1 with ⟨nb1, sargs1, ps1⟩
        rw [h1] at hRun
        simp only [stepPatchBlockBr] at h1
        cases hBlk : fn.blocks[b]? with
        | none => simp only [hBlk] at h1; cases h1
        | some blk =>
          simp only [hBlk] at h1
          cases hT : blk.term with
          | br nb' nArgs' =>
            simp only [hT] at h1
            cases hSt : stepPatchOps known orig blk.ops sargs.reverse ps with
            | none => simp only [hSt] at h1; cases h1
            | some sp =>
              simp only [hSt, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl⟩
              exact bufReaches_br_of_stepPatchOps hBlk hT hLen hK hB hSt
                (ih (stepPatchOps_bounded hSt hB) hRun)
          | _ => simp only [hT] at h1; cases h1
    · cases hRun

private theorem bufReaches_runPatchBrChain_isSome
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {blks : List BlockId} {b nb : BlockId}
    {known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs : List SymVal} {ps : List (Nat × MemW × SymVal)}
    (hLen : orig.length = 16896) (hK : KnownOk (ab 0) orig known) (hB : patchesBounded ps)
    (hSome : (runPatchBrChain fn known orig blks b sargs ps).isSome = true)
    (hNb : ((runPatchBrChain fn known orig blks b sargs ps).get hSome).1 = nb)
    (hNext :
      let res := (runPatchBrChain fn known orig blks b sargs ps).get hSome
      patchesBounded res.2.2 →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb
        (res.2.1.map (SymVal.eval fun _ => ab 0)) rs
        (.init (ab 0) .full (applyPatches (ab 0) res.2.2 orig) :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full (applyPatches (ab 0) ps orig) :: extra) arm64BufRawSem := by
  have hEq : runPatchBrChain fn known orig blks b sargs ps =
      some (nb, ((runPatchBrChain fn known orig blks b sargs ps).get hSome).2.1,
                ((runPatchBrChain fn known orig blks b sargs ps).get hSome).2.2) := by
    rw [← hNb]; exact (Option.some_get hSome).symm
  exact bufReaches_runPatchBrChain hLen hK hB hEq hNext

private theorem truncate64_dualLane (s0 s1 : KeccakState) (k : Nat) :
    (dualLane s0 s1 k).truncate 64 = s0.getD k 0#64 := by
  have h0 := lane64_dualLane s0 s1 k 0
  simp only [Fin.val_zero, ↓reduceIte] at h0
  rw [← h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane64, hi]

private theorem truncate64_zeroExtend128 (x : BitVec 64) :
    (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem leBytes128_simdZip1_dual (s0 s1 : KeccakState) (i0 i1 : Nat) :
    leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) =
      leBytes64 (s0.getD i0 0#64) ++ leBytes64 (s0.getD i1 0#64) := by
  rw [leBytes128_eq_lane64, Ntt768SimdBase.lane64_simdZip1_2d, Ntt768SimdBase.lane64_simdZip1_2d]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show ¬(1 = 0) by decide, lane64_dualLane]

private theorem leBytes128_simdZip2_dual (s0 s1 : KeccakState) (i0 i1 : Nat) :
    leBytes128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) =
      leBytes64 (s1.getD i0 0#64) ++ leBytes64 (s1.getD i1 0#64) := by
  rw [leBytes128_eq_lane64, Ntt768SimdBase.lane64_simdZip2_2d, Ntt768SimdBase.lane64_simdZip2_2d]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show ¬(1 = 0) by decide, lane64_dualLane]

private theorem extract_shake128_block_168_from_patches {ab0 : BitVec 64}
    {ps known : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)} {off : Nat} {s : KeccakState}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known)
    (h10 : ∀ k < 10, ∃ v : BitVec 128,
      patchLookup ps known orig .w128 (off + 16 * k) = some (.val (.v128 v)) ∧
      leBytes128 v = leBytes64 (s.getD (2 * k) 0#64) ++ leBytes64 (s.getD (2 * k + 1) 0#64))
    (h20 : ∃ v : BitVec 64,
      patchLookup ps known orig .w64 (off + 160) = some (.val (.int .w64 v)) ∧
      v = s.getD 20 0#64) :
    ((applyPatches ab0 ps orig).drop off).take 168 = keccakExtractRate 21 s := by
  refine extract_shake128_block_168 ?_ ?_
  · intro k hk
    obtain ⟨v, hLk, hEq⟩ := h10 k hk
    have hRd := applyPatches_read_eq_known hLen hB hK hLk
    simpa [SymVal.eval, val_encodeLE_w128_eq, hEq] using hRd
  · obtain ⟨v, hLk, hEq⟩ := h20
    have hRd := applyPatches_read_eq_known hLen hB hK hLk
    simpa [SymVal.eval, val_encodeLE_w64_eq, hEq] using hRd

private theorem keccak_block_3_cat {bs : List (BitVec 8)} {off : Nat} {seed : List (BitVec 8)} {r c : Nat}
    (h0 : (bs.drop off).take 168 = keccakExtractRate 21 (Encaps1SampleBase.sAbs seed r c))
    (h1 : (bs.drop (off + 168)).take 168 = keccakExtractRate 21 (keccakF1600 (Encaps1SampleBase.sAbs seed r c)))
    (h2 : (bs.drop (off + 336)).take 168 = keccakExtractRate 21 (keccakF1600 (keccakF1600 (Encaps1SampleBase.sAbs seed r c)))) :
    (bs.drop off).take 504 =
      CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) 3 := by
  have h504 : (504 : Nat) = 168 + (168 + 168) := by decide
  rw [h504, list_drop_take_split, h0, list_drop_take_split, show off + 168 + 168 = off + 336 by omega,
      h1, h2, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_three]
  simp only [SampleNttLoopDefs.shake128BlockAt_eq_extract, Encaps1SampleBase.sAbs, keccakPermuteN,
    List.append_assoc]

private def constKnown (seed : List (BitVec 8)) : List (Nat × MemW × SymVal) :=
  [ (40, .w64, .ptr 0 3528),
    (48, .w128, .val (.v128 0x000000000000000000000000001f0200#128)),
    (64, .w128, .val (.v128 0x000000000000000000000000001f0100#128)),
    (88, .w64, .ptr 0 2235),
    (336, .w128, .val (.v128 0xffffffffffffffffffffffffff0000ff#128)),
    (352, .w128, .val (.v128 (dup2x64 (word64OfBytesLE seed 24)))),
    (368, .w128, .val (.v128 (dup2x64 (word64OfBytesLE seed 16)))),
    (384, .w128, .val (.v128 (dup2x64 (word64OfBytesLE seed 8)))),
    (400, .w128, .val (.v128 (dup2x64 (word64OfBytesLE seed 0)))) ]

private theorem knownOk_constKnown {ab0 sretPtr randPtr esPtr esLen ssPtr : BitVec 64}
    {hdr64 randBytes stack : List (BitVec 8)}
    (hP1 : Encaps1Phase1Stack ab0 sretPtr randPtr esPtr esLen ssPtr hdr64 randBytes
      encaps1SampleRo0Bytes encaps1SampleRo10Bytes encaps1SampleRo20Bytes stack) :
    KnownOk ab0 stack (constKnown (hdr64.take 32)) := by
  intro q hq
  simp only [constKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hP1.ptrDc8_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo20Bytes] using hP1.ro20_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo10Bytes] using hP1.ro10_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hP1.ptr8bb_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo0Bytes] using hP1.ro0_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup3_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup2_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup1_eq⟩
  · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup0_eq⟩

/-! ### 6A. Batch `PatchSim` Combinators, Squeeze Extractors, & Clamp Lemmas -/

private theorem knownOk_append {ab0 : BitVec 64} {orig : List (BitVec 8)}
    {k1 k2 : List (Nat × MemW × SymVal)}
    (h1 : KnownOk ab0 orig k1) (h2 : KnownOk ab0 orig k2) :
    KnownOk ab0 orig (k1 ++ k2) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact h1 q h
  · exact h2 q h

private theorem knownOk_mono {ab0 : BitVec 64} {orig : List (BitVec 8)}
    {k1 k2 : List (Nat × MemW × SymVal)} (h1 : KnownOk ab0 orig k1) (hSub : ∀ q ∈ k2, q ∈ k1) :
    KnownOk ab0 orig k2 := fun q hq => h1 q (hSub q hq)

private theorem knownOk_disjoint_applyPatches {ab0 : BitVec 64}
    {ps keep : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hKeep : KnownOk ab0 orig keep)
    (hDisj : keep.all (fun q => (patchRanges ps).all (fun r =>
      MlKemV5BufSim.disjointRange r.1 r.2 q.1 q.2.1.bytes)) = true) :
    KnownOk ab0 (applyPatches ab0 ps orig) keep := by
  intro q hq
  have hQ := hKeep q hq
  have hD := List.all_eq_true.mp hDisj q hq
  refine ⟨hQ.1, hQ.2.1, ?_⟩
  rw [applyPatches_disjoint hLen hB hD]
  exact hQ.2.2

private theorem mapM_patchLookup_knownOk {ab0 : BitVec 64}
    {ps known target : List (Nat × MemW × SymVal)} {orig : List (BitVec 8)}
    (hLen : orig.length = 16896) (hB : patchesBounded ps) (hK : KnownOk ab0 orig known)
    (hTy : target.all (fun q => symValTy q.2.2 == q.2.1.toTy) = true)
    (hM : target.mapM (fun q => patchLookup ps known orig q.2.1 q.1) =
          some (target.map fun q => q.2.2)) :
    KnownOk ab0 (applyPatches ab0 ps orig) target := by
  induction target with
  | nil => intro _ h; cases h
  | cons q rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hTy
    simp only [List.mapM_cons, List.map_cons] at hM
    cases hLk : patchLookup ps known orig q.2.1 q.1 with
    | none => rw [hLk] at hM; cases hM
    | some v =>
      rw [hLk] at hM
      dsimp only [Bind.bind, Option.bind] at hM
      cases hRest : rest.mapM (fun q => patchLookup ps known orig q.2.1 q.1) with
      | none => rw [hRest] at hM; cases hM
      | some vs =>
        rw [hRest] at hM
        cases hM
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · obtain ⟨hLe, _⟩ := patchLookup_sound hLen hB hK hLk
          exact ⟨hLe, hTy.1, applyPatches_read_eq_known hLen hB hK hLk⟩
        · exact ih hTy.2 hRest p hp'

private theorem slice_preserved_of_keccakLoop {st st' : List (BitVec 8)} {clobbers : List Nat}
    {off len : Nat} (hL : st.length = 16896) (hL' : st'.length = 16896) (hBnd : off + len ≤ 16896)
    (hPres : ∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ clobbers →
      (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16)
    (hDisj : clobbers.all (fun c => MlKemV5BufSim.disjointRange c 16 off len) = true) :
    (st'.drop off).take len = (st.drop off).take len := by
  refine List.ext_getElem (by simp [hL, hL']) fun i hi1 hi2 => ?_
  have hiLen : i < len := by simp [hL'] at hi1; omega
  let pos := off + i
  let k := pos / 16
  let r := pos % 16
  have hK16 : 16 * k + 16 ≤ 16896 := by omega
  have hNotClob : 16 * k ∉ clobbers := by
    intro hm
    have hD := List.all_eq_true.mp hDisj (16 * k) hm
    simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD
    omega
  have hChunk := hPres k hK16 hNotClob
  have hGet := congrArg (fun l => l[r]?) hChunk
  have hrLt : r < 16 := by omega
  have hPosLt : pos < 16896 := by omega
  simp only [List.getElem?_take, hrLt, ↓reduceIte, List.getElem?_drop,
    show 16 * k + r = pos by omega,
    List.getElem?_eq_getElem (show pos < st'.length by omega),
    List.getElem?_eq_getElem (show pos < st.length by omega), Option.some.injEq] at hGet
  simp only [List.getElem_take, List.getElem_drop]
  exact hGet

private theorem knownOk_preserved_of_keccakLoop {ab0 : BitVec 64} {clobbers : List Nat}
    {st st' : List (BitVec 8)} {keep : List (Nat × MemW × SymVal)}
    (hL : st.length = 16896) (hL' : st'.length = 16896) (hKeep : KnownOk ab0 st keep)
    (hPres : ∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ clobbers →
      (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16)
    (hDisj : keep.all (fun q => clobbers.all (fun c =>
      MlKemV5BufSim.disjointRange c 16 q.1 q.2.1.bytes)) = true) :
    KnownOk ab0 st' keep := by
  intro q hq
  have hQ := hKeep q hq
  have hD := List.all_eq_true.mp hDisj q hq
  refine ⟨hQ.1, hQ.2.1, ?_⟩
  rw [slice_preserved_of_keccakLoop hL hL' hQ.1 hPres hD]
  exact hQ.2.2

private theorem knownOk_loopSpill {ab0 : BitVec 64} {st' : List (BitVec 8)}
    {sp : List (Nat × Nat)} {s0' s1' : KeccakState}
    (hBd : sp.all (fun p => Nat.ble (p.1 + 16) 16896) = true)
    (hEx : ∀ p ∈ sp, (st'.drop p.1).take 16 = leBytes128 (dualLane s0' s1' p.2)) :
    KnownOk ab0 st' (loopSpillKnown sp (dualLane s0' s1')) := by
  intro q hq
  simp only [loopSpillKnown, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  have hLe : p.1 + 16 ≤ 16896 := Nat.ble_eq.mp (List.all_eq_true.mp hBd p hp)
  exact ⟨hLe, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hEx p hp⟩

private def runPatchBrChainWith (fn : V4Fn) (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8))
    (blks : List BlockId) (b : BlockId) (sargs : List SymVal)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    Option (BlockId × List SymVal × List SymVal × Bool) :=
  match runPatchBrChain fn known orig blks b sargs [] with
  | none => none
  | some (nb, sargs', ps') =>
      match target.mapM fun q => patchLookup ps' known orig q.2.1 q.1 with
      | none => none
      | some vals =>
          let okTy := target.all fun q => symValTy q.2.2 == q.2.1.toTy
          let okKeep := keep.all fun q =>
            (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 q.1 q.2.1.bytes
          let okPres := presRanges.all fun pr =>
            (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 pr.1 pr.2
          some (nb, sargs', vals, okTy && okKeep && okPres)

private theorem bufReaches_runPatchBrChainWith
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {blks : List BlockId} {b nb : BlockId}
    {known target keep : List (Nat × MemW × SymVal)} {presRanges : List (Nat × Nat)}
    {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs sargs' : List SymVal}
    (hLen : orig.length = 16896)
    (hK : KnownOk (ab 0) orig known) (hKeep : KnownOk (ab 0) orig keep)
    (hRun : runPatchBrChainWith fn known orig blks b sargs target keep presRanges =
            some (nb, sargs', target.map fun q => q.2.2, true))
    (hNext : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' target →
      KnownOk (ab 0) stack' keep →
      (∀ pr ∈ presRanges, (stack'.drop pr.1).take pr.2 = (orig.drop pr.1).take pr.2) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb
        (sargs'.map (SymVal.eval fun _ => ab 0)) rs
        (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full orig :: extra) arm64BufRawSem := by
  unfold runPatchBrChainWith at hRun
  cases hR : runPatchBrChain fn known orig blks b sargs [] with
  | none => simp only [hR] at hRun; cases hRun
  | some res =>
    rcases res with ⟨nb1, sargs1, ps1⟩
    simp only [hR] at hRun
    cases hM : target.mapM (fun q => patchLookup ps1 known orig q.2.1 q.1) with
    | none => simp only [hM] at hRun; cases hRun
    | some vals =>
      simp only [hM, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hRun
      rcases hRun with ⟨rfl, rfl, rfl, ⟨hTy, hKeepD⟩, hPresD⟩
      refine bufReaches_runPatchBrChain (ps := []) hLen hK (fun _ h => by cases h) hR fun hB' => ?_
      exact hNext (applyPatches (ab 0) ps1 orig)
        (applyPatches_len hLen hB')
        (mapM_patchLookup_knownOk hLen hB' hK hTy hM)
        (knownOk_disjoint_applyPatches hLen hB' hKeep hKeepD)
        (fun pr hpr => applyPatches_disjoint hLen hB' (List.all_eq_true.mp hPresD pr hpr))

private def stepPatchCondBrWith (fn : V4Fn) (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8))
    (b : BlockId) (sargs : List SymVal)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    Option (SymVal × BlockId × List SymVal × BlockId × List SymVal × List SymVal × Bool) :=
  match fn.blocks[b]? with
  | some blk =>
      match blk.term with
      | .condBr cv tb tArgs eb eArgs =>
          match stepPatchOps known orig blk.ops sargs.reverse [] with
          | none => none
          | some (senv', ps') =>
              match target.mapM fun q => patchLookup ps' known orig q.2.1 q.1 with
              | none => none
              | some vals =>
                  let okTy := target.all fun q => symValTy q.2.2 == q.2.1.toTy
                  let okKeep := keep.all fun q =>
                    (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 q.1 q.2.1.bytes
                  let okPres := presRanges.all fun pr =>
                    (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 pr.1 pr.2
                  some (symEnvGet senv' cv, tb, tArgs.map (symEnvGet senv'),
                        eb, eArgs.map (symEnvGet senv'), vals, okTy && okKeep && okPres)
      | _ => none
  | none => none

private theorem bufReaches_condBrWith
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {b tb eb : BlockId} {cond : Bool} {cv : SymVal}
    {known target keep : List (Nat × MemW × SymVal)} {presRanges : List (Nat × Nat)}
    {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs tSargs eSargs : List SymVal}
    (hLen : orig.length = 16896)
    (hK : KnownOk (ab 0) orig known) (hKeep : KnownOk (ab 0) orig keep)
    (hStep : stepPatchCondBrWith fn known orig b sargs target keep presRanges =
             some (cv, tb, tSargs, eb, eSargs, target.map fun q => q.2.2, true))
    (hCond : cv.eval (fun _ => ab 0) = .bool cond)
    (hNext : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' target →
      KnownOk (ab 0) stack' keep →
      (∀ pr ∈ presRanges, (stack'.drop pr.1).take pr.2 = (orig.drop pr.1).take pr.2) →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          (tSargs.map (SymVal.eval fun _ => ab 0)) rs
          (.init (ab 0) .full stack' :: extra) arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          (eSargs.map (SymVal.eval fun _ => ab 0)) rs
          (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval fun _ => ab 0)) rs
      (.init (ab 0) .full orig :: extra) arm64BufRawSem := by
  unfold stepPatchCondBrWith at hStep
  cases hBlk : fn.blocks[b]? with
  | none => simp only [hBlk] at hStep; cases hStep
  | some blk =>
    simp only [hBlk] at hStep
    cases hT : blk.term with
    | condBr cvId tb1 tArgs1 eb1 eArgs1 =>
      simp only [hT] at hStep
      cases hSt : stepPatchOps known orig blk.ops sargs.reverse [] with
      | none => simp only [hSt] at hStep; cases hStep
      | some sp =>
        rcases sp with ⟨senv', ps'⟩
        simp only [hSt] at hStep
        cases hM : target.mapM (fun q => patchLookup ps' known orig q.2.1 q.1) with
        | none => simp only [hM] at hStep; cases hStep
        | some vals =>
          simp only [hM, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hStep
          rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨hTy, hKeepD⟩, hPresD⟩
          have hB' := stepPatchOps_bounded hSt (fun _ h => by cases h)
          refine bufReaches_condBr_of_stepPatchOps hBlk hT hLen hK (fun _ h => by cases h) hSt hCond ?_
          exact hNext (applyPatches (ab 0) ps' orig)
            (applyPatches_len hLen hB')
            (mapM_patchLookup_knownOk hLen hB' hK hTy hM)
            (knownOk_disjoint_applyPatches hLen hB' hKeep hKeepD)
            (fun pr hpr => applyPatches_disjoint hLen hB' (List.all_eq_true.mp hPresD pr hpr))
    | _ => simp only [hT] at hStep; cases hStep

private def spill128 (s0 s1 : KeccakState) (pairs : List (Nat × Nat)) : List (Nat × MemW × SymVal) :=
  pairs.map fun p => (p.1, .w128, .val (.v128 (dualLane s0 s1 p.2)))

private theorem spill128_append (s0 s1 : KeccakState) (ps1 ps2 : List (Nat × Nat)) :
    spill128 s0 s1 ps1 ++ spill128 s0 s1 ps2 = spill128 s0 s1 (ps1 ++ ps2) := by
  simp only [spill128, List.map_append]

private theorem knownOk_spill128_sub {ab0 : BitVec 64} {st : List (BitVec 8)}
    {s0 s1 : KeccakState} {ps1 ps2 : List (Nat × Nat)}
    (hK : KnownOk ab0 st (spill128 s0 s1 ps2))
    (hSub : ps1.all (fun p => ps2.contains p) = true) :
    KnownOk ab0 st (spill128 s0 s1 ps1) := by
  refine knownOk_mono hK fun q hq => ?_
  rw [spill128, List.mem_map] at hq ⊢
  rcases hq with ⟨p, hp, rfl⟩
  exact ⟨p, List.contains_iff_mem.mp (List.all_eq_true.mp hSub p hp), rfl⟩

private theorem knownOk_spill128_sub2 {ab0 : BitVec 64} {st : List (BitVec 8)}
    {s0 s1 : KeccakState} {ps1 ps2 ps3 : List (Nat × Nat)}
    (hK : KnownOk ab0 st (spill128 s0 s1 ps2 ++ spill128 s0 s1 ps3))
    (hSub : ps1.all (fun p => (ps2 ++ ps3).contains p) = true) :
    KnownOk ab0 st (spill128 s0 s1 ps1) := by
  rw [spill128_append] at hK
  exact knownOk_spill128_sub hK hSub

private theorem knownOk_spill128_sub3 {ab0 : BitVec 64} {st : List (BitVec 8)}
    {s0 s1 : KeccakState} {ps1 ps2 ps3 ps4 : List (Nat × Nat)}
    (hK : KnownOk ab0 st (spill128 s0 s1 ps2 ++ spill128 s0 s1 ps3 ++ spill128 s0 s1 ps4))
    (hSub : ps1.all (fun p => (ps2 ++ ps3 ++ ps4).contains p) = true) :
    KnownOk ab0 st (spill128 s0 s1 ps1) := by
  rw [spill128_append, spill128_append] at hK
  exact knownOk_spill128_sub hK hSub

private def sqz168Known0 (off : Nat) (s0 s1 : KeccakState) : List (Nat × MemW × SymVal) :=
  (List.range 10).map (fun k =>
    (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))) ++
  [(off + 160, .w64, .val (.int .w64 ((dualLane s0 s1 20).truncate 64)))]

private def sqz168Known1Init (off : Nat) (s0 s1 : KeccakState) : List (Nat × MemW × SymVal) :=
  (List.range 10).map (fun k =>
    (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))) ++
  [(off + 160, .w64, .val (.int .w64 (((lane64 (dualLane s0 s1 20) 1).zeroExtend 128).truncate 64)))]

private def sqz168Known1Refill (off : Nat) (s0 s1 : KeccakState) : List (Nat × MemW × SymVal) :=
  (List.range 10).map (fun k =>
    (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))) ++
  [(off + 160, .w64, .val (.int .w64 (lane64 (dualLane s0 s1 20) 1)))]

private theorem extract_sqz168Known0 {ab0 : BitVec 64} {st : List (BitVec 8)} {off : Nat}
    {s0 s1 : KeccakState} (hK : KnownOk ab0 st (sqz168Known0 off s0 s1)) :
    (st.drop off).take 168 = keccakExtractRate 21 s0 := by
  refine extract_shake128_block_168 ?_ ?_
  · intro k hk
    have hMem : (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))
        ∈ sqz168Known0 off s0 s1 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w128_eq, leBytes128_simdZip1_dual] using hEq
  · have hMem : (off + 160, .w64, .val (.int .w64 ((dualLane s0 s1 20).truncate 64)))
        ∈ sqz168Known0 off s0 s1 :=
      List.mem_append_right _ List.mem_cons_self
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w64_eq, truncate64_dualLane] using hEq

private theorem extract_sqz168Known1Init {ab0 : BitVec 64} {st : List (BitVec 8)} {off : Nat}
    {s0 s1 : KeccakState} (hK : KnownOk ab0 st (sqz168Known1Init off s0 s1)) :
    (st.drop off).take 168 = keccakExtractRate 21 s1 := by
  refine extract_shake128_block_168 ?_ ?_
  · intro k hk
    have hMem : (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))
        ∈ sqz168Known1Init off s0 s1 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w128_eq, leBytes128_simdZip2_dual] using hEq
  · have hMem : (off + 160, .w64, .val (.int .w64 (((lane64 (dualLane s0 s1 20) 1).zeroExtend 128).truncate 64)))
        ∈ sqz168Known1Init off s0 s1 :=
      List.mem_append_right _ List.mem_cons_self
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w64_eq, truncate64_zeroExtend128, lane64_dualLane] using hEq

private theorem extract_sqz168Known1Refill {ab0 : BitVec 64} {st : List (BitVec 8)} {off : Nat}
    {s0 s1 : KeccakState} (hK : KnownOk ab0 st (sqz168Known1Refill off s0 s1)) :
    (st.drop off).take 168 = keccakExtractRate 21 s1 := by
  refine extract_shake128_block_168 ?_ ?_
  · intro k hk
    have hMem : (off + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 (2 * k)) (dualLane s0 s1 (2 * k + 1)))))
        ∈ sqz168Known1Refill off s0 s1 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w128_eq, leBytes128_simdZip2_dual] using hEq
  · have hMem : (off + 160, .w64, .val (.int .w64 (lane64 (dualLane s0 s1 20) 1)))
        ∈ sqz168Known1Refill off s0 s1 :=
      List.mem_append_right _ List.mem_cons_self
    have hEq := (hK _ hMem).2.2
    simpa [SymVal.eval, val_encodeLE_w64_eq, lane64_dualLane] using hEq

private theorem knownOk_append_elim {ab0 : BitVec 64} {orig : List (BitVec 8)}
    {k1 k2 : List (Nat × MemW × SymVal)} (h : KnownOk ab0 orig (k1 ++ k2)) :
    KnownOk ab0 orig k1 ∧ KnownOk ab0 orig k2 :=
  ⟨fun q hq => h q (List.mem_append_left _ hq), fun q hq => h q (List.mem_append_right _ hq)⟩

private def scInit (ab0 rcPtr : BitVec 64) (r : Nat) : List (BitVec 64) :=
  [ ab0 + 16960#64, rcPtr, ab0 + 4304#64, ab0 + 12480#64, BitVec.ofNat 64 r,
    ab0 + 2488#64, 544#64, ab0 + 14280#64, ab0 + 14016#64,
    ab0 + 14027#64, 256#64, BitVec.ofNat 64 (r + 1) ]

private def scSymInit (rcPtr : BitVec 64) (r : Nat) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480, .val (.int .w64 (BitVec.ofNat 64 r)),
    .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
    .ptr 0 14027, .val (.int .w64 256#64), .val (.int .w64 (BitVec.ofNat 64 (r + 1))) ]

private def mkLoopSymArgs (cfg : KeccakLoopCfg) (scSym : List SymVal) (r : Nat)
    (st : Nat → BitVec 128) : List SymVal :=
  cfg.slots.map fun
    | .sc i   => scSym.getD i (.val (.int .w64 0#64))
    | .ctr    => .val (.int .w64 (BitVec.ofNat 64 (8 * r)))
    | .lane k => .val (.v128 (st k))

private def mkLoopExitSymArgs (cfg : KeccakLoopCfg) (scSym : List SymVal)
    (st : Nat → BitVec 128) : List SymVal :=
  cfg.exitIdx.map fun i => (mkLoopSymArgs cfg scSym 0 st).getD i (.val (.int .w64 0#64))

private theorem mkLoopSymArgs_eval (cfg : KeccakLoopCfg) (ab0 : BitVec 64)
    (sc : List (BitVec 64)) (scSym : List SymVal) (r : Nat) (st : Nat → BitVec 128)
    (hSc : ∀ i, (scSym.getD i (.val (.int .w64 0#64))).eval (fun _ => ab0) = .int .w64 (sc.getD i 0#64)) :
    (mkLoopSymArgs cfg scSym r st).map (SymVal.eval fun _ => ab0) =
      (mkLoopSargs cfg sc r st).map (SymVal.eval fun _ => 0#64) := by
  simp only [mkLoopSymArgs, mkLoopSargs, List.map_map]
  refine List.map_congr_left fun sl _ => ?_
  cases sl with
  | sc i => exact hSc i
  | ctr => rfl
  | lane k => rfl

private theorem mkLoopExitSymArgs_eval (cfg : KeccakLoopCfg) (ab0 : BitVec 64)
    (sc : List (BitVec 64)) (scSym : List SymVal) (st : Nat → BitVec 128)
    (hSc : ∀ i, (scSym.getD i (.val (.int .w64 0#64))).eval (fun _ => ab0) = .int .w64 (sc.getD i 0#64)) :
    (mkLoopExitSymArgs cfg scSym st).map (SymVal.eval fun _ => ab0) =
      (mkLoopExitSargs cfg sc st).map (SymVal.eval fun _ => 0#64) := by
  simp only [mkLoopExitSymArgs, mkLoopExitSargs, List.map_map]
  refine List.map_congr_left fun idx _ => ?_
  have hL := mkLoopSymArgs_eval cfg ab0 sc scSym 0 st hSc
  have hGet := congrArg (fun l => l.getD idx (.int .w64 0#64)) hL
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map] at hGet ⊢
  cases h1 : (mkLoopSymArgs cfg scSym 0 st)[idx]? with
  | none =>
    cases h2 : (mkLoopSargs cfg sc 0 st)[idx]? with
    | none => rfl
    | some _ =>
      simp only [h1, h2, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        SymVal.eval] at hGet ⊢
      exact hGet
  | some _ =>
    cases h2 : (mkLoopSargs cfg sc 0 st)[idx]? <;>
    (simp only [h1, h2, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      SymVal.eval] at hGet ⊢; exact hGet)

private theorem scSymInit_eval (ab0 rcPtr : BitVec 64) (r : Nat) (i : Nat) :
    ((scSymInit rcPtr r).getD i (.val (.int .w64 0#64))).eval (fun _ => ab0) =
      .int .w64 ((scInit ab0 rcPtr r).getD i 0#64) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [scSymInit, scInit, SymVal.eval]

private theorem scSymRefill_eval (ab0 rcPtr : BitVec 64) (r : Nat) (x9 x10 : BitVec 64) (i : Nat) :
    ((scSymInit rcPtr r ++ [SymVal.val (.int .w64 x9), SymVal.val (.int .w64 x10)]).getD i (.val (.int .w64 0#64))).eval (fun _ => ab0) =
      .int .w64 ((scInit ab0 rcPtr r ++ [x9, x10]).getD i 0#64) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [scSymInit, scInit, SymVal.eval]

private def clampExprBv (s : Nat) : BitVec 64 :=
  if ((255#64).ule (BitVec.ofNat 64 s) && !(BitVec.ofNat 64 s - 255#64 == 0#64)) then
    256#64 else BitVec.ofNat 64 s

private theorem clamp_val_v5 {s : Nat} (hs : s ≤ 271) :
    clampExprBv s = BitVec.ofNat 64 (clampSampled s) := by
  have hAll : ∀ i : Fin 272, clampExprBv i.1 = BitVec.ofNat 64 (clampSampled i.1) := by decide
  exact hAll ⟨s, by omega⟩

private theorem cond_not_uge256_v5 {s : Nat} (hs : s ≤ 271) :
    (!((256#64).ule (BitVec.ofNat 64 s))) = decide (clampSampled s < 256) := by
  have hAll : ∀ i : Fin 272,
      (!((256#64).ule (BitVec.ofNat 64 i.1))) = decide (clampSampled i.1 < 256) := by
    decide
  exact hAll ⟨s, by omega⟩

private theorem cond_uge256_v5 {s : Nat} (hs : s ≤ 271) :
    ((256#64).ule (BitVec.ofNat 64 s)) = decide (clampSampled s = 256) := by
  have hAll : ∀ i : Fin 272,
      ((256#64).ule (BitVec.ofNat 64 i.1)) = decide (clampSampled i.1 = 256) := by
    decide
  exact hAll ⟨s, by omega⟩

private theorem cond_hi255_v5 {s : Nat} (hs : s ≤ 271) :
    ((255#64).ule (BitVec.ofNat 64 s) && !(BitVec.ofNat 64 s - 255#64 == 0#64)) =
      decide (clampSampled s = 256) := by
  have hAll : ∀ i : Fin 272,
      ((255#64).ule (BitVec.ofNat 64 i.1) && !(BitVec.ofNat 64 i.1 - 255#64 == 0#64)) =
        decide (clampSampled i.1 = 256) := by
    decide
  exact hAll ⟨s, by omega⟩

private def ab0Lane4Const : Nat → BitVec 128
  | 0 => 0x00000000001f010000000000001f0000#128
  | 1 => 0x00000000001f010100000000001f0001#128
  | _ => 0x00000000001f010200000000001f0002#128

private def c0Lane4Const : Nat → BitVec 128
  | 0 => 0x00000000001f020000000000001f0200#128
  | 1 => 0x00000000001f020100000000001f0201#128
  | _ => 0x00000000001f020200000000001f0202#128

private theorem ab0Lane4Const_eq (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    ab0Lane4Const r =
      dualLane (Encaps1SampleBase.colState0 seed r 0) (Encaps1SampleBase.colState0 seed r 1) 4 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  · apply ext_lane64_all; intro i
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
      cases i with | mk v hv => rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
    rcases hi with rfl | rfl <;>
    · rw [lane64_dualLane]
      simp only [ab0Lane4Const, Encaps1SampleBase.colState0,
        SampleNttLoopDefs.shake128InitState_getD seed _ _ (by decide : 4 < 25),
        show ¬ (4 < 4) by decide, ↓reduceIte]
      decide

private theorem c0Lane4Const_eq (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    c0Lane4Const r =
      dualLane (Encaps1SampleBase.colState0 seed r 2) (Encaps1SampleBase.colState0 seed r 2) 4 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  · apply ext_lane64_all; intro i
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
      cases i with | mk v hv => rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
    rcases hi with rfl | rfl <;>
    · rw [lane64_dualLane]
      simp only [c0Lane4Const, Encaps1SampleBase.colState0,
        SampleNttLoopDefs.shake128InitState_getD seed _ _ (by decide : 4 < 25),
        show ¬ (4 < 4) by decide, ↓reduceIte]
      decide

private theorem fneg0_const_eq (seed : List (BitVec 8)) (r c0 c1 : Nat) :
    0x80000000000000008000000000000000#128 =
      dualLane (Encaps1SampleBase.colState0 seed r c0) (Encaps1SampleBase.colState0 seed r c1) 20 := by
  have h := Encaps1SampleBase.fneg0_eq_dualLane_colState0 seed r c0 c1
  rw [show simdFneg2d 0#128 = 0x80000000000000008000000000000000#128 by decide] at h
  exact h

private theorem dup2x64_seed_eq_dualLane (seed : List (BitVec 8)) (r c0 c1 idx : Nat) (hidx : idx < 4) :
    dup2x64 (word64OfBytesLE seed (8 * idx)) =
      dualLane (Encaps1SampleBase.colState0 seed r c0) (Encaps1SampleBase.colState0 seed r c1) idx :=
  Encaps1SampleBase.seedDupVec_eq_dualLane seed r c0 c1 idx hidx

/-! ### 6B. Initial Sponge, Squeeze (`b8[18..69]..b45`), & Initial Clamp (`b83..b87`) -/

private def initPresRanges : List (Nat × Nat) :=
  [(0, 96), (336, 80), (4304, 1632), (6800, 4672), (12480, 24)]

private def b8Sargs (rcPtr : BitVec 64) (r : Nat) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 14027, .val (.int .w64 256#64) ]

private def b8Senv18 (rcPtr : BitVec 64) (r : Nat) : List SymVal :=
  [ .ptr 0 4304, .ptr 0 12480, .val (.int .w64 (BitVec.ofNat 64 r)), .val (.int .w64 0#64),
    .val (.int .w64 0#64), .ptr 0 12496, .val (.int .w64 1632#64), .val (.int .w32 1632#32),
    .ptr 0 4304, .val (.int .w64 208#64), .val (.int .w64 0#64), .val (.int .w32 0#32),
    .val (.int .w32 0#32), .val (.int .w32 0#32), .ptr 0 4096, .val (.v128 0#128) ] ++
  (b8Sargs rcPtr r).reverse

private def b5Sargs (rcPtr : BitVec 64) (r : Nat) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016, .val (.int .w64 (BitVec.ofNat 64 (r + 1))),
    .ptr 0 14027, .val (.int .w64 256#64) ]

private def b45Pre27Sym (rcPtr : BitVec 64) (r : Nat) (sA3 sB3 sC3 : KeccakState) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016, .val (.v128 (dualLane sC3 sC3 3)),
    .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    .val (.v128 (dualLane sA3 sB3 14)), .val (.v128 (dualLane sC3 sC3 19)),
    .val (.v128 (dualLane sA3 sB3 3)), .val (.v128 (dualLane sA3 sB3 9)),
    .val (.v128 (dualLane sA3 sB3 5)), .val (.v128 (dualLane sC3 sC3 4)),
    .val (.v128 (dualLane sA3 sB3 1)), .val (.v128 (dualLane sA3 sB3 0)),
    .val (.v128 (dualLane sA3 sB3 16)), .val (.v128 (dualLane sA3 sB3 13)),
    .val (.v128 (dualLane sA3 sB3 11)), .val (.v128 (dualLane sA3 sB3 4)),
    .val (.v128 (dualLane sA3 sB3 19)), .val (.v128 (dualLane sA3 sB3 8)) ]

private def b45Mid6Sym (sA3 sB3 sC3 : KeccakState) : List SymVal :=
  [ .val (.v128 (dualLane sC3 sC3 18)), .val (.v128 (dualLane sA3 sB3 12)),
    .val (.v128 (dualLane sC3 sC3 13)), .val (.v128 (dualLane sA3 sB3 7)),
    .val (.v128 (dualLane sA3 sB3 18)), .val (.v128 (dualLane sA3 sB3 10)) ]

private def b45Sargs (rcPtr : BitVec 64) (r : Nat) (sA3 sB3 sC3 : KeccakState) : List SymVal :=
  b45Pre27Sym rcPtr r sA3 sB3 sC3 ++ [.val (.int .w64 0#64)] ++ b45Mid6Sym sA3 sB3 sC3 ++ [.ptr 0 2235]

private def b83Sargs (rcPtr : BitVec 64) (r : Nat) (sA3 sB3 sC3 : KeccakState) : List SymVal :=
  b45Pre27Sym rcPtr r sA3 sB3 sC3 ++ b45Mid6Sym sA3 sB3 sC3

private def b88Sargs (rcPtr : BitVec 64) (r : Nat) (sA sB sC : KeccakState) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016, .val (.v128 (dualLane sC sC 3)),
    .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    .val (.v128 (dualLane sA sB 14)), .val (.v128 (dualLane sC sC 21)),
    .val (.v128 (dualLane sC sC 19)), .val (.v128 (dualLane sA sB 3)),
    .val (.v128 (dualLane sA sB 9)), .val (.v128 (dualLane sA sB 5)),
    .val (.v128 (dualLane sC sC 4)), .val (.v128 (dualLane sA sB 1)),
    .val (.v128 (dualLane sA sB 21)), .val (.v128 (dualLane sA sB 0)),
    .val (.v128 (dualLane sC sC 24)), .val (.v128 (dualLane sA sB 16)),
    .val (.v128 (dualLane sA sB 13)), .val (.v128 (dualLane sA sB 11)),
    .val (.v128 (dualLane sA sB 4)), .val (.v128 (dualLane sA sB 19)),
    .val (.v128 (dualLane sA sB 8)), .val (.v128 (dualLane sC sC 22)),
    .val (.v128 (dualLane sA sB 22)), .val (.v128 (dualLane sA sB 23)),
    .val (.v128 (dualLane sA sB 24)), .val (.v128 (dualLane sC sC 18)),
    .val (.v128 (dualLane sA sB 12)), .val (.v128 (dualLane sA sB 7)),
    .val (.v128 (dualLane sC sC 13)), .val (.v128 (dualLane sA sB 18)),
    .val (.v128 (dualLane sA sB 10)) ]

private def b87Sargs (rcPtr : BitVec 64) (r s0 : Nat) (sA sB sC : KeccakState) : List SymVal :=
  (b88Sargs rcPtr r sA sB sC).take 31 ++ [.val (.int .w64 (BitVec.ofNat 64 s0))] ++ (b88Sargs rcPtr r sA sB sC).drop 31

private def b88Spills (sA sB sC : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA sB [(1008, 20), (1120, 17), (1136, 6), (1824, 15), (2016, 2)] ++
  spill128 sC sC [(1312, 20), (1456, 0), (1488, 15), (1568, 10), (1584, 5), (1600, 6), (1616, 7),
                  (1632, 2), (1712, 16), (1728, 11), (1744, 12), (1872, 17), (1920, 8), (2000, 1),
                  (2064, 14), (2080, 9), (2208, 23)]

private def b83ExtraSpills (sA sB sC : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA sB [(1168, 21), (1904, 23), (2112, 22), (2160, 24)] ++
  spill128 sC sC [(1152, 21), (1184, 22), (1984, 24)]

private def kAB1_b13 (sA1 sB1 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA1 sB1 [(768,0),(784,15),(800,20),(816,10),(832,16),(848,12),(864,1),(880,5),
                    (896,11),(912,6),(928,2),(944,18),(960,3),(976,13),(992,14),(1168,21),
                    (1504,17),(1552,19),(1904,23),(2112,22),(2160,24)]

private def kAB1_21 (sA1 sB1 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA1 sB1 [(768,0),(784,15),(800,20),(816,10),(832,16),(848,12),(864,1),(880,5),
                    (896,11),(912,6),(928,2),(944,18),(960,3),(976,13),(992,14),
                    (1504,17),(1536,7),(1552,19),(1776,8),(1808,9),(1872,4)]

private def kC1_b18 (sC1 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC1 sC1 [(576,20),(592,0),(608,15),(624,5),(640,10),(656,16),(672,17),(688,11),
                    (704,12),(720,18),(736,7),(752,3),(1152,21),(1184,22),(1424,19),(1440,13),
                    (1456,8),(1472,14),(1488,9),(1984,24),(2208,23)]

private def kC1_21 (sC1 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC1 sC1 [(576,20),(592,0),(608,15),(624,5),(640,10),(656,16),(672,17),(688,11),
                    (704,12),(720,18),(736,7),(752,3),(1296,1),(1312,6),(1424,19),(1440,13),
                    (1456,8),(1472,14),(1488,9),(1744,4),(2176,2)]

private def kAB2_b23 (sA2 sB2 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA2 sB2 [(320,20),(416,0),(432,10),(448,5),(464,15),(480,6),(496,16),(512,11),
                    (528,12),(544,7),(560,18),(1344,17),(1360,19),(1376,13),(1392,9),(1408,14),
                    (1680,1),(1824,15),(1888,7),(2144,14)]

private def kAB2_21 (sA2 sB2 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA2 sB2 [(320,20),(416,0),(432,10),(448,5),(464,15),(480,6),(496,16),(512,11),
                    (528,12),(544,7),(560,18),(1264,1),(1280,2),(1344,17),(1360,19),(1376,13),
                    (1392,9),(1408,14),(1520,3),(1840,8),(1856,4)]

private def kAB3_b28 (sA3 sB3 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA3 sB3 [(1008,20),(1024,0),(1040,10),(1056,5),(1072,16),(1088,11),(1104,12),
                    (1120,17),(1136,6),(1168,21),(1696,13),(1904,23),(1936,18),(1952,8),
                    (1968,9),(2016,2),(2096,19),(2112,22),(2128,3),(2160,24),(2192,4)]

private def kAB3_all (sA3 sB3 : KeccakState) : List (Nat × MemW × SymVal) :=
  kAB3_b28 sA3 sB3 ++ loopSpillKnown cfgL4.exitSpills (dualLane sA3 sB3)

private def kC2_b33 (sC2 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC2 sC2 [(96,20),(112,0),(128,15),(144,10),(160,16),(176,5),(192,17),(208,11),
                    (224,6),(240,1),(256,12),(272,18),(288,2),(304,14),(1200,13),(1216,19),
                    (1232,9),(1248,4)]

private def kC2_21 (sC2 : KeccakState) : List (Nat × MemW × SymVal) :=
  kC2_b33 sC2 ++ spill128 sC2 sC2 [(1328,3),(1712,7),(1728,8)]

private def kC3_b38 (sC3 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC3 sC3 [(1152,21),(1184,22),(1312,20),(1456,0),(1488,15),(1632,2),(1712,16),
                    (1728,11),(1744,12),(1872,17),(1984,24),(2064,14),(2080,9)]

private def sqzInit9 (sA1 sB1 sA2 sB2 sA3 sB3 sC1 sC2 sC3 : KeccakState) : List (Nat × MemW × SymVal) :=
  sqz168Known0 2224 sA1 sB1 ++ sqz168Known0 2392 sA2 sB2 ++ sqz168Known0 2560 sA3 sB3 ++
  sqz168Known1Init 2728 sA1 sB1 ++ sqz168Known1Init 2896 sA2 sB2 ++ sqz168Known1Init 3064 sA3 sB3 ++
  sqz168Known0 3232 sC1 sC1 ++ sqz168Known0 3400 sC2 sC2 ++ sqz168Known0 3568 sC3 sC3

private def b8PreOps : List Op :=
  ((mlkemV5Encaps1_l1.blocks[8]?.map V4Block.ops).getD []).take 17

private def b8PostOps : List Op :=
  ((mlkemV5Encaps1_l1.blocks[8]?.map V4Block.ops).getD []).drop 18

private def b8Args9 : List VarId :=
  [73, 72, 71, 70, 49, 69, 68, 67, 66, 2, 38, 64, 63, 18, 16, 32, 17, 35, 24, 23, 36, 12, 11, 42, 13, 41, 14, 27, 34, 19, 5, 29, 20]

private theorem blk_8_post_eq :
    ∃ ps : List Ty,
      mlkemV5Encaps1_l1.blocks[8]? =
        some { params := ps, ops := b8PreOps ++ [Op.call 1 1 [7, 9, 5]] ++ b8PostOps, term := .br 9 b8Args9 } :=
  ⟨_, rfl⟩

private def stepPatchOpsBrWith (known : List (Nat × MemW × SymVal)) (orig : List (BitVec 8))
    (ops : List Op) (senv : List SymVal) (nArgs : List VarId)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    Option (List SymVal × List SymVal × Bool) :=
  match stepPatchOps known orig ops senv [] with
  | none => none
  | some (senv', ps') =>
      match target.mapM fun q => patchLookup ps' known orig q.2.1 q.1 with
      | none => none
      | some vals =>
          let okTy := target.all fun q => symValTy q.2.2 == q.2.1.toTy
          let okKeep := keep.all fun q =>
            (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 q.1 q.2.1.bytes
          let okPres := presRanges.all fun pr =>
            (patchRanges ps').all fun r => MlKemV5BufSim.disjointRange r.1 r.2 pr.1 pr.2
          some (nArgs.map (symEnvGet senv'), vals, okTy && okKeep && okPres)

private theorem step_b8_post_to_b9
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {seed stack : List (BitVec 8)} {extra : List BufCell}
    (hr : r < 3) (hLen : stack.length = 16896)
    (hConst : KnownOk (ab 0) stack (constKnown seed))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (constKnown seed ++ [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]) →
      (∀ p ∈ cfgL1.spills, (stack'.drop p.1).take 16 =
        leBytes128 (dualLane (Encaps1SampleBase.colState0 seed r 0) (Encaps1SampleBase.colState0 seed r 1) p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 9
        ((mkLoopSymArgs cfgL1 (scSymInit rcPtr r) 0
          (dualLane (Encaps1SampleBase.colState0 seed r 0) (Encaps1SampleBase.colState0 seed r 1))).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: extra)
      (evalPromotedOps symAddr ab tls (b8PostOps.map .orig)
        ((b8Senv18 rcPtr r).map (SymVal.eval fun _ => ab 0)) rs
        fun env' rs' => evalPromotedTerm (.br 9 b8Args9) env' rs')
      (fun out m => match out with
        | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m arm64BufRawSem
        | .ret _ _ => False)
      arm64BufRawSem := by
  let target : List (Nat × MemW × SymVal) :=
    [(1536, .w128, .val (.v128 0#128)), (1776, .w128, .val (.v128 0#128)),
     (1808, .w128, .val (.v128 0#128)), (1872, .w128, .val (.v128 (ab0Lane4Const r))),
     (2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]
  let b9RawSargs : List SymVal :=
    [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
      .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
      .ptr 0 14280, .ptr 0 14016,
      .val (.v128 (dup2x64 (word64OfBytesLE seed 0))),
      .val (.int .w64 0#64), .ptr 0 14027, .val (.int .w64 256#64),
      .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 (dup2x64 (word64OfBytesLE seed 24))),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0x80000000000000008000000000000000#128),
      .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 (dup2x64 (word64OfBytesLE seed 8))),
      .val (.v128 (dup2x64 (word64OfBytesLE seed 16))),
      .val (.v128 0#128) ]
  have hRun : stepPatchOpsBrWith (constKnown seed) stack b8PostOps (b8Senv18 rcPtr r) b8Args9
      target (constKnown seed) initPresRanges = some (b9RawSargs, target.map fun q => q.2.2, true) := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rfl
  unfold stepPatchOpsBrWith at hRun
  cases hSt : stepPatchOps (constKnown seed) stack b8PostOps (b8Senv18 rcPtr r) [] with
  | none => simp only [hSt] at hRun; cases hRun
  | some sp =>
    rcases sp with ⟨senv', ps'⟩
    simp only [hSt] at hRun
    cases hM : target.mapM (fun q => patchLookup ps' (constKnown seed) stack q.2.1 q.1) with
    | none => simp only [hM] at hRun; cases hRun
    | some vals =>
      simp only [hM, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at hRun
      rcases hRun with ⟨hArgs, rfl, ⟨hTy, hKeepD⟩, hPresD⟩
      have hB' := stepPatchOps_bounded hSt (fun _ h => by cases h)
      have hApp : b8PostOps.map PromotedOp.orig = b8PostOps.map PromotedOp.orig ++ [] := (List.append_nil _).symm
      rw [hApp]
      refine bufFuncMReaches_of_stepPatchOps (ps := []) hLen hConst (fun _ h => by cases h) hSt ?_
      simp only [evalPromotedOps, evalPromotedTerm, MlKemV5BufSim.envGetList_map_symVal, hArgs]
      refine BufFuncMReachesAux.ret ?_
      have hKT := mapM_patchLookup_knownOk hLen hB' hConst hTy hM
      have hKC := knownOk_disjoint_applyPatches hLen hB' hConst hKeepD
      have hArgsEq : b9RawSargs =
          mkLoopSymArgs cfgL1 (scSymInit rcPtr r) 0
            (dualLane (Encaps1SampleBase.colState0 seed r 0) (Encaps1SampleBase.colState0 seed r 1)) := by
        simp only [b9RawSargs, mkLoopSymArgs, cfgL1, sc9, lanesOf, scSymInit, List.map, List.getD, Nat.reduceMul]
        have h0 := dup2x64_seed_eq_dualLane seed r 0 1 0 (by decide)
        have h1 := dup2x64_seed_eq_dualLane seed r 0 1 1 (by decide)
        have h2 := dup2x64_seed_eq_dualLane seed r 0 1 2 (by decide)
        have h3 := dup2x64_seed_eq_dualLane seed r 0 1 3 (by decide)
        have h20 := fneg0_const_eq seed r 0 1
        simp only [Nat.reduceMul] at h0 h1 h2 h3
        rw [h0, h1, h2, h3, h20]
        repeat (
          refine congrArg₂ List.cons ?_ ?_
          · first
            | rfl
            | exact congrArg (SymVal.val ∘ Val.v128) (Encaps1SampleBase.zero_eq_dualLane_colState0 seed r 0 1 _ (by decide) (by decide) (by decide)))
        rfl
      rw [hArgsEq]
      refine hCont (applyPatches (ab 0) ps' stack) (applyPatches_len hLen hB')
        (knownOk_append hKC (knownOk_mono hKT (by simp [target])))
        ?_ (fun pr hpr => applyPatches_disjoint hLen hB' (List.all_eq_true.mp hPresD pr hpr))
      intro p hp
      simp only [cfgL1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · have h := (hKT (1536, .w128, .val (.v128 0#128)) (by simp [target])).2.2
        rw [← Encaps1SampleBase.zero_eq_dualLane_colState0 seed r 0 1 7 (by decide) (by decide) (by decide)]
        simpa [SymVal.eval, val_encodeLE_w128_eq] using h
      · have h := (hKT (1776, .w128, .val (.v128 0#128)) (by simp [target])).2.2
        rw [← Encaps1SampleBase.zero_eq_dualLane_colState0 seed r 0 1 8 (by decide) (by decide) (by decide)]
        simpa [SymVal.eval, val_encodeLE_w128_eq] using h
      · have h := (hKT (1808, .w128, .val (.v128 0#128)) (by simp [target])).2.2
        rw [← Encaps1SampleBase.zero_eq_dualLane_colState0 seed r 0 1 9 (by decide) (by decide) (by decide)]
        simpa [SymVal.eval, val_encodeLE_w128_eq] using h
      · have h := (hKT (1872, .w128, .val (.v128 (ab0Lane4Const r))) (by simp [target])).2.2
        rw [← ab0Lane4Const_eq seed hr]
        simpa [SymVal.eval, val_encodeLE_w128_eq] using h

private theorem step_b13_to_b14
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {seed stack : List (BitVec 8)} {sA1 sB1 : KeccakState}
    {extra : List BufCell}
    (hr : r < 3) (hLen : stack.length = 16896)
    (hK : KnownOk (ab 0) stack (constKnown seed ++ [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]))
    (hL1Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL1.exitSpills (dualLane sA1 sB1)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' ([(40, .w64, .ptr 0 3528), (88, .w64, .ptr 0 2235)] ++ kAB1_b13 sA1 sB1 ++ loopSpillKnown cfgL1.exitSpills (dualLane sA1 sB1)) →
      (∀ p ∈ cfgL2.spills, (stack'.drop p.1).take 16 =
        leBytes128 (dualLane (Encaps1SampleBase.colState0 seed r 2) (Encaps1SampleBase.colState0 seed r 2) p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 14
        ((mkLoopSymArgs cfgL2 (scSymInit rcPtr r) 0
          (dualLane (Encaps1SampleBase.colState0 seed r 2) (Encaps1SampleBase.colState0 seed r 2))).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 13
      ((mkLoopExitSymArgs cfgL1 (scSymInit rcPtr r) (dualLane sA1 sB1)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let keep := [(40, .w64, .ptr 0 3528), (88, .w64, .ptr 0 2235)] ++ loopSpillKnown cfgL1.exitSpills (dualLane sA1 sB1)
  let tgt := kAB1_b13 sA1 sB1 ++ [(1744, .w128, .val (.v128 (c0Lane4Const r)))]
  let b14RawSargs : List SymVal :=
    [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
      .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
      .ptr 0 14280, .ptr 0 14016, .val (.int .w64 0#64), .ptr 0 14027, .val (.int .w64 256#64),
      .val (.v128 0#128), .val (.v128 (dup2x64 (word64OfBytesLE seed 24))),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128), .val (.v128 (dup2x64 (word64OfBytesLE seed 0))),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0x80000000000000008000000000000000#128),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128),
      .val (.v128 (dup2x64 (word64OfBytesLE seed 8))),
      .val (.v128 (dup2x64 (word64OfBytesLE seed 16))),
      .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
      .val (.v128 0#128) ]
  have hKeep0 : KnownOk (ab 0) stack keep :=
    knownOk_append (knownOk_mono hK (by intro q hq; simp [constKnown] at hq ⊢; rcases hq with rfl | rfl <;> simp)) hL1Sp
  have hRun : runPatchBrChainWith mlkemV5Encaps1_l1
      (constKnown seed ++ [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]) stack [13] 13
      (mkLoopExitSymArgs cfgL1 (scSymInit rcPtr r) (dualLane sA1 sB1)) tgt keep initPresRanges =
      some (14, b14RawSargs, tgt.map fun q => q.2.2, true) := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rfl
  refine bufReaches_runPatchBrChainWith hLen hK hKeep0 hRun ?_
  intro st' hL' hKT hKK hP
  have hArgsEq : b14RawSargs =
      mkLoopSymArgs cfgL2 (scSymInit rcPtr r) 0
        (dualLane (Encaps1SampleBase.colState0 seed r 2) (Encaps1SampleBase.colState0 seed r 2)) := by
    simp only [b14RawSargs, mkLoopSymArgs, cfgL2, sc9, lanesOf, scSymInit, List.map, List.getD,
      Nat.reduceMul]
    have h0 := dup2x64_seed_eq_dualLane seed r 2 2 0 (by decide)
    have h1 := dup2x64_seed_eq_dualLane seed r 2 2 1 (by decide)
    have h2 := dup2x64_seed_eq_dualLane seed r 2 2 2 (by decide)
    have h3 := dup2x64_seed_eq_dualLane seed r 2 2 3 (by decide)
    have h20 := fneg0_const_eq seed r 2 2
    simp only [Nat.reduceMul] at h0 h1 h2 h3
    rw [h0, h1, h2, h3, h20]
    repeat (
      refine congrArg₂ List.cons ?_ ?_
      · first
        | rfl
        | exact congrArg (SymVal.val ∘ Val.v128) (Encaps1SampleBase.zero_eq_dualLane_colState0 seed r 2 2 _ (by decide) (by decide) (by decide)))
    rfl
  rw [hArgsEq]
  obtain ⟨hKAB1, hC04⟩ := knownOk_append_elim hKT
  obtain ⟨hPtrs, hL1'⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append (knownOk_append hPtrs hKAB1) hL1') ?_ hP
  intro p hp
  simp only [cfgL2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  have h := (hC04 (1744, .w128, .val (.v128 (c0Lane4Const r))) List.mem_cons_self).2.2
  rw [← c0Lane4Const_eq seed hr]
  simpa [SymVal.eval, val_encodeLE_w128_eq] using h

private theorem step_b18_to_b19
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)} {sA1 sB1 sC1 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hK : KnownOk (ab 0) stack ([(40, .w64, .ptr 0 3528), (88, .w64, .ptr 0 2235)] ++ kAB1_b13 sA1 sB1 ++ loopSpillKnown cfgL1.exitSpills (dualLane sA1 sB1)))
    (hL2Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_b18 sC1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1)) →
      (∀ p ∈ cfgL3.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sA1 sB1 p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 19
        ((mkLoopSymArgs cfgL3 (scSymInit rcPtr r) 0 (dualLane sA1 sB1)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 18
      ((mkLoopExitSymArgs cfgL2 (scSymInit rcPtr r) (dualLane sC1 sC1)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kL3 := spill128 sA1 sB1 cfgL3.spills
  let tgt := kC1_b18 sC1 ++ kL3
  let keep := [(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1)
  have hKeep0 : KnownOk (ab 0) stack keep := by
    obtain ⟨h1, hL1⟩ := knownOk_append_elim hK
    obtain ⟨hPtrs, hAB1⟩ := knownOk_append_elim h1
    refine knownOk_append (knownOk_append ?_ ?_) hL2Sp
    · exact knownOk_mono hPtrs (by intro q hq; simp at hq; subst hq; simp)
    · exact knownOk_spill128_sub2 (knownOk_append hAB1 hL1) (by decide)
  refine bufReaches_runPatchBrChainWith (blks := [18]) (nb := 19)
    (sargs' := mkLoopSymArgs cfgL3 (scSymInit rcPtr r) 0 (dualLane sA1 sB1))
    (target := tgt) (keep := keep) (presRanges := initPresRanges) hLen hK hKeep0 rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hKC1, hKL3⟩ := knownOk_append_elim hKT
  obtain ⟨hK1, hKL2'⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append (knownOk_append hK1 hKC1) hKL2') ?_ hP
  intro p hp
  have h := (hKL3 (p.1, .w128, .val (.v128 (dualLane sA1 sB1 p.2)))
    (List.mem_map.mpr ⟨p, hp, rfl⟩)).2.2
  simpa [SymVal.eval, val_encodeLE_w128_eq] using h

private theorem step_b23_to_b24
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)} {sA1 sB1 sC1 sA2 sB2 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_b18 sC1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1)))
    (hL3Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL3.exitSpills (dualLane sA2 sB2)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_b18 sC1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1) ++ kAB2_21 sA2 sB2) →
      (∀ p ∈ cfgL4.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sA2 sB2 p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 24
        ((mkLoopSymArgs cfgL4 (scSymInit rcPtr r) 0 (dualLane sA2 sB2)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 23
      ((mkLoopExitSymArgs cfgL3 (scSymInit rcPtr r) (dualLane sA2 sB2)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let keep := [(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_b18 sC1 ++
              loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1) ++
              loopSpillKnown cfgL3.exitSpills (dualLane sA2 sB2)
  refine bufReaches_runPatchBrChainWith (blks := [23]) (nb := 24)
    (sargs' := mkLoopSymArgs cfgL4 (scSymInit rcPtr r) 0 (dualLane sA2 sB2))
    (target := kAB2_b23 sA2 sB2) (keep := keep) (presRanges := initPresRanges) hLen hL3Sp (knownOk_append hKeepIn hL3Sp) rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hPre, hL3'⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append hPre (knownOk_spill128_sub2 (knownOk_append hKT hL3') (by decide))) ?_ hP
  intro p hp
  have hMem : (p.1, .w128, .val (.v128 (dualLane sA2 sB2 p.2))) ∈ kAB2_b23 sA2 sB2 := by
    simp only [cfgL4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [kAB2_b23, spill128]
  simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKT _ hMem).2.2

private theorem step_b28_to_b29
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)} {sA1 sB1 sC1 sA2 sB2 sA3 sB3 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_b18 sC1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1) ++ kAB2_21 sA2 sB2))
    (hL4Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL4.exitSpills (dualLane sA3 sB3)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3) →
      (∀ p ∈ cfgL5.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sC1 sC1 p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 29
        ((mkLoopSymArgs cfgL5 (scSymInit rcPtr r) 0 (dualLane sC1 sC1)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 28
      ((mkLoopExitSymArgs cfgL4 (scSymInit rcPtr r) (dualLane sA3 sB3)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kC1Read := kC1_b18 sC1 ++ loopSpillKnown cfgL2.exitSpills (dualLane sC1 sC1)
  have hC1Read : KnownOk (ab 0) stack kC1Read := by
    obtain ⟨h1, _⟩ := knownOk_append_elim hKeepIn
    obtain ⟨h2, hL2⟩ := knownOk_append_elim h1
    obtain ⟨_, hC1⟩ := knownOk_append_elim h2
    exact knownOk_append hC1 hL2
  let kL5 := spill128 sC1 sC1 [(1328, 3), (1712, 7), (1728, 8)]
  let tgt := kAB3_b28 sA3 sB3 ++ kL5
  let keep := [(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++
              loopSpillKnown cfgL4.exitSpills (dualLane sA3 sB3) ++
              [(2208, .w128, .val (.v128 (dualLane sC1 sC1 23)))]
  have hKeep0 : KnownOk (ab 0) stack keep := by
    obtain ⟨h1, hAB2⟩ := knownOk_append_elim hKeepIn
    obtain ⟨h2, hL2⟩ := knownOk_append_elim h1
    obtain ⟨h3, hC1⟩ := knownOk_append_elim h2
    have hC1_21 : KnownOk (ab 0) stack (kC1_21 sC1) :=
      knownOk_spill128_sub2 (knownOk_append hC1 hL2) (by decide)
    have h2208 : KnownOk (ab 0) stack [(2208, .w128, .val (.v128 (dualLane sC1 sC1 23)))] :=
      knownOk_mono hC1 (by intro q hq; simp at hq; subst hq; simp [kC1_b18, spill128])
    exact knownOk_append (knownOk_append (knownOk_append (knownOk_append h3 hC1_21) hAB2) hL4Sp) h2208
  refine bufReaches_runPatchBrChainWith (blks := [28]) (nb := 29)
    (sargs' := mkLoopSymArgs cfgL5 (scSymInit rcPtr r) 0 (dualLane sC1 sC1))
    (target := tgt) (keep := keep) (presRanges := initPresRanges) hLen hC1Read hKeep0 rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hKAB3, hKL5⟩ := knownOk_append_elim hKT
  obtain ⟨hKK1, h2208'⟩ := knownOk_append_elim hKK
  obtain ⟨hKK2, hL4'⟩ := knownOk_append_elim hKK1
  refine hCont st' hL' (knownOk_append hKK2 (knownOk_append hKAB3 hL4')) ?_ hP
  intro p hp
  simp only [cfgL5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL5 (1328, .w128, .val (.v128 (dualLane sC1 sC1 3))) (by simp [kL5, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL5 (1712, .w128, .val (.v128 (dualLane sC1 sC1 7))) (by simp [kL5, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL5 (1728, .w128, .val (.v128 (dualLane sC1 sC1 8))) (by simp [kL5, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (h2208' (2208, .w128, .val (.v128 (dualLane sC1 sC1 23))) List.mem_cons_self).2.2

private theorem step_b33_to_b34
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)} {sA1 sB1 sC1 sA2 sB2 sA3 sB3 sC2 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3))
    (hL5Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL5.exitSpills (dualLane sC2 sC2)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3 ++ kC2_21 sC2) →
      (∀ p ∈ cfgL6.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sC2 sC2 p.2)) →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 34
        ((mkLoopSymArgs cfgL6 (scSymInit rcPtr r) 0 (dualLane sC2 sC2)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 33
      ((mkLoopExitSymArgs cfgL5 (scSymInit rcPtr r) (dualLane sC2 sC2)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kL6 := spill128 sC2 sC2 [(1568,10),(1584,5),(1600,6),(1616,7),(1648,13),(1664,3),(1920,8),(2000,1)]
  let tgt := kC2_b33 sC2 ++ kL6
  let keep := [(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3 ++
              loopSpillKnown cfgL5.exitSpills (dualLane sC2 sC2)
  refine bufReaches_runPatchBrChainWith (blks := [33]) (nb := 34)
    (sargs' := mkLoopSymArgs cfgL6 (scSymInit rcPtr r) 0 (dualLane sC2 sC2))
    (target := tgt) (keep := keep) (presRanges := initPresRanges) hLen hL5Sp (knownOk_append hKeepIn hL5Sp) rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hKC2, hKL6⟩ := knownOk_append_elim hKT
  obtain ⟨hPre, hL5'⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append hPre (knownOk_append hKC2
    (knownOk_spill128_sub hL5' (by decide)))) ?_ hP
  intro p hp
  simp only [cfgL6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1568, .w128, .val (.v128 (dualLane sC2 sC2 10))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1584, .w128, .val (.v128 (dualLane sC2 sC2 5))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1600, .w128, .val (.v128 (dualLane sC2 sC2 6))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1616, .w128, .val (.v128 (dualLane sC2 sC2 7))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1648, .w128, .val (.v128 (dualLane sC2 sC2 13))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1664, .w128, .val (.v128 (dualLane sC2 sC2 3))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (1920, .w128, .val (.v128 (dualLane sC2 sC2 8))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hKL6 (2000, .w128, .val (.v128 (dualLane sC2 sC2 1))) (by simp [kL6, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hL5' (2208, .w128, .val (.v128 (dualLane sC2 sC2 23))) (by simp [loopSpillKnown, cfgL5])).2.2

private def kC3_b38_part (sC3 : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC3 sC3 [(1152,21),(1184,22),(1312,20),(1456,0),(1488,15),(1632,2),(1712,16),
                    (1728,11),(1744,12),(1984,24),(2048,18),(2064,14),(2080,9)]

private def kZipC_b38 (sC1 sC2 : KeccakState) : List (Nat × MemW × SymVal) :=
  [(752, 18, 19), (1440, 16, 17), (1472, 14, 15), (2032, 12, 13)].map (fun t =>
    (t.1, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 t.2.1) (dualLane sC1 sC1 t.2.2))))) ++
  [(704, 10, 11), (720, 14, 15), (736, 6, 7), (1200, 12, 13), (1232, 8, 9), (1248, 18, 19),
   (1296, 16, 17), (1328, 4, 5), (1424, 2, 3), (2176, 0, 1)].map (fun t =>
    (t.1, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 t.2.1) (dualLane sC2 sC2 t.2.2)))))

private def sqz38Part (sA1 sB1 sA2 sB2 sC1 sC2 : KeccakState) : List (Nat × MemW × SymVal) :=
  (List.range 10).map (fun k =>
    (2224 + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 (2 * k)) (dualLane sA1 sB1 (2 * k + 1)))))) ++
  (List.range 10).map (fun k =>
    (2392 + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 (2 * k)) (dualLane sA2 sB2 (2 * k + 1)))))) ++
  (List.range 6).map (fun k =>
    (3232 + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 (2 * k)) (dualLane sC1 sC1 (2 * k + 1)))))) ++
  [ (3392, .w64, .val (.int .w64 ((dualLane sC1 sC1 20).truncate 64))),
    (3560, .w64, .val (.int .w64 ((dualLane sC2 sC2 20).truncate 64))) ]

private def sqz41Part (sA1 sB1 sA2 sB2 sA3 sB3 sC1 sC2 sC3 : KeccakState) : List (Nat × MemW × SymVal) :=
  [ (2384, .w64, .val (.int .w64 ((dualLane sA1 sB1 20).truncate 64))),
    (2552, .w64, .val (.int .w64 ((dualLane sA2 sB2 20).truncate 64))) ] ++
  sqz168Known0 2560 sA3 sB3 ++
  sqz168Known1Init 2728 sA1 sB1 ++ sqz168Known1Init 2896 sA2 sB2 ++ sqz168Known1Init 3064 sA3 sB3 ++
  [6, 7, 8, 9].map (fun k =>
    (3232 + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 (2 * k)) (dualLane sC1 sC1 (2 * k + 1)))))) ++
  (List.range 10).map (fun k =>
    (3400 + 16 * k, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 (2 * k)) (dualLane sC2 sC2 (2 * k + 1)))))) ++
  sqz168Known0 3568 sC3 sC3

private def b41Sargs (rcPtr : BitVec 64) (r : Nat) (sA1 sB1 sA3 sB3 sC3 : KeccakState) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016,
    .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sA3 sB3 0) (dualLane sA3 sB3 1))),
    .val (.int .w64 (BitVec.ofNat 64 r + 1#64)), .ptr 0 14027, .val (.int .w64 256#64),
    .val (.v128 (dualLane sA3 sB3 7)), .val (.v128 (dualLane sA1 sB1 8)),
    .val (.v128 (dualLane sC3 sC3 4)), .val (.v128 (dualLane sA3 sB3 3)),
    .val (.v128 (dualLane sA3 sB3 9)), .val (.v128 (dualLane sA1 sB1 15)),
    .val (.v128 (dualLane sC3 sC3 17)), .val (.v128 (dualLane sA3 sB3 1)),
    .val (.v128 (dualLane sA3 sB3 8)), .val (.v128 (dualLane sA3 sB3 0)),
    .val (.v128 (dualLane sA3 sB3 14)), .val (.v128 (dualLane sA1 sB1 17)),
    .val (.v128 (dualLane sA3 sB3 16)), .val (.v128 (dualLane sA3 sB3 13)),
    .val (.v128 (dualLane sA3 sB3 11)), .val (.v128 (dualLane sA3 sB3 4)),
    .val (.v128 (dualLane sA3 sB3 19)), .val (.v128 (dualLane sA1 sB1 9)),
    .val (.v128 (dualLane sA1 sB1 10)), .val (.v128 (dualLane sC3 sC3 19)),
    .val (.int .w64 0#64),
    .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sA3 sB3 2) (dualLane sA3 sB3 3))),
    .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane sA1 sB1 0) (dualLane sA1 sB1 1))),
    .val (.v128 (dualLane sA1 sB1 16)), .val (.v128 (dualLane sA3 sB3 12)),
    .val (.v128 (dualLane sA3 sB3 5)), .val (.v128 (dualLane sA1 sB1 2)),
    .val (.v128 (dualLane sA1 sB1 12)), .val (.v128 (dualLane sA3 sB3 18)),
    .val (.v128 (dualLane sA3 sB3 10)), .ptr 0 2235 ]

private def b41PresRanges : List (Nat × Nat) :=
  [(2224, 160), (2392, 160), (3232, 96), (3392, 8), (3560, 8)] ++ initPresRanges

set_option maxHeartbeats 800000 in
private theorem step_b38_to_b41
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3 ++ kC2_21 sC2))
    (hL6Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3)))
    (hCont : ∀ st1 : List (BitVec 8),
      st1.length = 16896 →
      KnownOk (ab 0) st1 (sqz38Part sA1 sB1 sA2 sB2 sC1 sC2) →
      KnownOk (ab 0) st1 (kC3_b38_part sC3) →
      KnownOk (ab 0) st1 (kZipC_b38 sC1 sC2) →
      KnownOk (ab 0) st1 (kAB1_21 sA1 sB1 ++ kAB2_21 sA2 sB2) →
      KnownOk (ab 0) st1 (spill128 sA3 sB3 [(1008,20),(1120,17),(1136,6),(1168,21),(1824,15),(1904,23),(2016,2),(2112,22),(2160,24)]) →
      KnownOk (ab 0) st1 (loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3)) →
      (∀ pr ∈ initPresRanges, (st1.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 41
        ((b41Sargs rcPtr r sA1 sB1 sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full st1 :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 38
      ((mkLoopExitSymArgs cfgL6 (scSymInit rcPtr r) (dualLane sC3 sC3)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kAB3Keep := spill128 sA3 sB3 [(1008,20),(1120,17),(1136,6),(1168,21),(1824,15),(1904,23),(2016,2),(2112,22),(2160,24)]
  let keep38 := kAB1_21 sA1 sB1 ++ kAB2_21 sA2 sB2 ++ kAB3Keep ++ loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3)
  let tgt38 := sqz38Part sA1 sB1 sA2 sB2 sC1 sC2 ++ kC3_b38_part sC3 ++ kZipC_b38 sC1 sC2
  have hKeep38 : KnownOk (ab 0) stack keep38 := by
    obtain ⟨h1, _⟩ := knownOk_append_elim hKeepIn
    obtain ⟨h2, hAB3⟩ := knownOk_append_elim h1
    obtain ⟨h3, hAB2⟩ := knownOk_append_elim h2
    obtain ⟨h4, _⟩ := knownOk_append_elim h3
    obtain ⟨_, hAB1⟩ := knownOk_append_elim h4
    refine knownOk_append (knownOk_append (knownOk_append hAB1 hAB2) ?_) hL6Sp
    exact knownOk_spill128_sub2 hAB3 (by decide)
  refine bufReaches_runPatchBrChainWith (blks := [38, 39, 40]) (nb := 41)
    (sargs' := b41Sargs rcPtr r sA1 sB1 sA3 sB3 sC3)
    (target := tgt38) (keep := keep38) (presRanges := initPresRanges)
    hLen (knownOk_append hKeepIn hL6Sp) hKeep38 rfl ?_
  intro st1 hL1 hKT1 hKK1 hP1
  obtain ⟨hSqC3, hKZipC⟩ := knownOk_append_elim hKT1
  obtain ⟨hSq38, hKC3Part⟩ := knownOk_append_elim hSqC3
  obtain ⟨hK1, hL6'⟩ := knownOk_append_elim hKK1
  obtain ⟨hK2, hAB3K⟩ := knownOk_append_elim hK1
  exact hCont st1 hL1 hSq38 hKC3Part hKZipC hK2 hAB3K hL6' hP1

set_option maxHeartbeats 800000 in
private theorem step_b41_to_b45
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {st1 : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {extra : List BufCell}
    (hL1 : st1.length = 16896)
    (hK2 : KnownOk (ab 0) st1 (kAB1_21 sA1 sB1 ++ kAB2_21 sA2 sB2))
    (hAB3K : KnownOk (ab 0) st1 (spill128 sA3 sB3 [(1008,20),(1120,17),(1136,6),(1168,21),(1824,15),(1904,23),(2016,2),(2112,22),(2160,24)]))
    (hL6' : KnownOk (ab 0) st1 (loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3)))
    (hKC3Part : KnownOk (ab 0) st1 (kC3_b38_part sC3))
    (hKZipC : KnownOk (ab 0) st1 (kZipC_b38 sC1 sC2))
    (hCont : ∀ st' : List (BitVec 8),
      st'.length = 16896 →
      KnownOk (ab 0) st' (sqz41Part sA1 sB1 sA2 sB2 sA3 sB3 sC1 sC2 sC3) →
      KnownOk (ab 0) st' [(1872, .w128, .val (.v128 (dualLane sC3 sC3 17)))] →
      KnownOk (ab 0) st' (kC3_b38_part sC3) →
      KnownOk (ab 0) st' (spill128 sA3 sB3 [(1008,20),(1120,17),(1136,6),(1168,21),(1824,15),(1904,23),(2016,2),(2112,22),(2160,24)]) →
      KnownOk (ab 0) st' (spill128 sC3 sC3 [(1568,10),(1584,5),(1600,6),(1616,7),(1920,8),(2000,1),(2208,23)]) →
      (∀ pr ∈ b41PresRanges, (st'.drop pr.1).take pr.2 = (st1.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
        ((b45Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full st' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 41
      ((b41Sargs rcPtr r sA1 sB1 sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full st1 :: extra) arm64BufRawSem := by
  let kAB3Keep := spill128 sA3 sB3 [(1008,20),(1120,17),(1136,6),(1168,21),(1824,15),(1904,23),(2016,2),(2112,22),(2160,24)]
  let kC3Keep := spill128 sC3 sC3 [(1568,10),(1584,5),(1600,6),(1616,7),(1920,8),(2000,1),(2208,23)]
  let kIn41 := kAB1_21 sA1 sB1 ++ kAB2_21 sA2 sB2 ++ kAB3Keep ++
               loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3) ++ kC3_b38_part sC3 ++ kZipC_b38 sC1 sC2
  let tgt41 := sqz41Part sA1 sB1 sA2 sB2 sA3 sB3 sC1 sC2 sC3 ++ [(1872, .w128, .val (.v128 (dualLane sC3 sC3 17)))]
  let keep41 := kC3_b38_part sC3 ++ kAB3Keep ++ kC3Keep
  have hKIn41 : KnownOk (ab 0) st1 kIn41 :=
    knownOk_append (knownOk_append (knownOk_append (knownOk_append hK2 hAB3K) hL6') hKC3Part) hKZipC
  have hKeep41 : KnownOk (ab 0) st1 keep41 :=
    knownOk_append (knownOk_append hKC3Part hAB3K) (knownOk_spill128_sub hL6' (by decide))
  refine bufReaches_runPatchBrChainWith (blks := [41, 42, 43]) (nb := 45)
    (sargs' := (b45Sargs rcPtr r sA3 sB3 sC3).set 10 (.val (.int .w64 (BitVec.ofNat 64 r + 1#64))))
    (target := tgt41) (keep := keep41) (presRanges := b41PresRanges)
    hL1 hKIn41 hKeep41 rfl ?_
  intro st' hL' hKT2 hKK2 hP2
  have hAdd1 : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by rw [← BitVec.ofNat_add]
  have hSetEq : (b45Sargs rcPtr r sA3 sB3 sC3).set 10 (.val (.int .w64 (BitVec.ofNat 64 r + 1#64))) =
      b45Sargs rcPtr r sA3 sB3 sC3 := by
    rw [hAdd1]; rfl
  rw [hSetEq]
  obtain ⟨hSq41, hC317⟩ := knownOk_append_elim hKT2
  obtain ⟨hKK2_1, hC3K'⟩ := knownOk_append_elim hKK2
  obtain ⟨hKC3Part', hAB3K'⟩ := knownOk_append_elim hKK2_1
  exact hCont st' hL' hSq41 hC317 hKC3Part' hAB3K' hC3K' hP2

private theorem step_b38_to_b45
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {stack : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack ([(88, .w64, .ptr 0 2235)] ++ kAB1_21 sA1 sB1 ++ kC1_21 sC1 ++ kAB2_21 sA2 sB2 ++ kAB3_all sA3 sB3 ++ kC2_21 sC2))
    (hL6Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL6.exitSpills (dualLane sC3 sC3)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (b88Spills sA3 sB3 sC3 ++ b83ExtraSpills sA3 sB3 sC3) →
      (stack'.drop 2224).take 168 = keccakExtractRate 21 sA1 →
      (stack'.drop 2392).take 168 = keccakExtractRate 21 sA2 →
      (stack'.drop 2560).take 168 = keccakExtractRate 21 sA3 →
      (stack'.drop 2728).take 168 = keccakExtractRate 21 sB1 →
      (stack'.drop 2896).take 168 = keccakExtractRate 21 sB2 →
      (stack'.drop 3064).take 168 = keccakExtractRate 21 sB3 →
      (stack'.drop 3232).take 168 = keccakExtractRate 21 sC1 →
      (stack'.drop 3400).take 168 = keccakExtractRate 21 sC2 →
      (stack'.drop 3568).take 168 = keccakExtractRate 21 sC3 →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
        ((b45Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 38
      ((mkLoopExitSymArgs cfgL6 (scSymInit rcPtr r) (dualLane sC3 sC3)).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  refine step_b38_to_b41 hLen hKeepIn hL6Sp ?_
  intro st1 hL1 hSq38 hKC3Part hKZipC hK2 hAB3K hL6' hP1
  refine step_b41_to_b45 hL1 hK2 hAB3K hL6' hKC3Part hKZipC ?_
  intro st' hL' hSq41 hC317 hKC3Part' hAB3K' hC3K' hP2
  have hSubSlice : ∀ (base len o l : Nat), base ≤ o → o + l ≤ base + len →
      (st'.drop base).take len = (st1.drop base).take len →
      (st'.drop o).take l = (st1.drop o).take l := by
    intro base len o l hGe hLe hEq
    have hE : ∀ xs : List (BitVec 8), (xs.drop o).take l = (((xs.drop base).take len).drop (o - base)).take l := by
      intro xs; rw [List.drop_take, List.drop_drop, List.take_take, show base + (o - base) = o by omega, Nat.min_eq_left (by omega)]
    rw [hE st', hE st1, hEq]
  have hSq38' : KnownOk (ab 0) st' (sqz38Part sA1 sB1 sA2 sB2 sC1 sC2) := by
    intro q hq
    have hQ := hSq38 q hq
    refine ⟨hQ.1, hQ.2.1, ?_⟩
    simp only [sqz38Part, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | (rfl | rfl))
    · exact (hSubSlice 2224 160 (2224 + 16 * k) 16 (by omega) (by omega) (hP2 (2224, 160) (by simp [b41PresRanges]))).trans hQ.2.2
    · exact (hSubSlice 2392 160 (2392 + 16 * k) 16 (by omega) (by omega) (hP2 (2392, 160) (by simp [b41PresRanges]))).trans hQ.2.2
    · exact (hSubSlice 3232 96 (3232 + 16 * k) 16 (by omega) (by omega) (hP2 (3232, 96) (by simp [b41PresRanges]))).trans hQ.2.2
    · exact (hP2 (3392, 8) (by simp [b41PresRanges])).trans hQ.2.2
    · exact (hP2 (3560, 8) (by simp [b41PresRanges])).trans hQ.2.2
  obtain ⟨hS41_1, hSqC3⟩ := knownOk_append_elim hSq41
  obtain ⟨hS41_2, hSqC2_10⟩ := knownOk_append_elim hS41_1
  obtain ⟨hS41_3, hSqC1_hi⟩ := knownOk_append_elim hS41_2
  obtain ⟨hS41_4, hSqB3⟩ := knownOk_append_elim hS41_3
  obtain ⟨hS41_5, hSqB2⟩ := knownOk_append_elim hS41_4
  obtain ⟨hS41_6, hSqB1⟩ := knownOk_append_elim hS41_5
  obtain ⟨hS41_w64, hSqA3⟩ := knownOk_append_elim hS41_6
  obtain ⟨hS38_1, hS38_w64⟩ := knownOk_append_elim hSq38'
  obtain ⟨hS38_2, hSqC1_lo⟩ := knownOk_append_elim hS38_1
  obtain ⟨hSqA1_10, hSqA2_10⟩ := knownOk_append_elim hS38_2
  have hSqA1 : KnownOk (ab 0) st' (sqz168Known0 2224 sA1 sB1) :=
    knownOk_append hSqA1_10 (knownOk_mono hS41_w64 (by intro q hq; simp at hq ⊢; exact Or.inl hq))
  have hSqA2 : KnownOk (ab 0) st' (sqz168Known0 2392 sA2 sB2) :=
    knownOk_append hSqA2_10 (knownOk_mono hS41_w64 (by intro q hq; simp at hq ⊢; exact Or.inr hq))
  have hSqC1 : KnownOk (ab 0) st' (sqz168Known0 3232 sC1 sC1) := by
    refine knownOk_append ?_ (knownOk_mono hS38_w64 (by intro q hq; simp at hq ⊢; exact Or.inl hq))
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    rcases hq with ⟨k, hk, rfl⟩
    by_cases h6 : k < 6
    · exact hSqC1_lo _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h6, rfl⟩)
    · have hk4 : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      exact hSqC1_hi _ (List.mem_map.mpr ⟨k, by rcases hk4 with rfl | rfl | rfl | rfl <;> decide, rfl⟩)
  have hSqC2 : KnownOk (ab 0) st' (sqz168Known0 3400 sC2 sC2) :=
    knownOk_append hSqC2_10 (knownOk_mono hS38_w64 (by intro q hq; simp at hq ⊢; exact Or.inr hq))
  refine hCont st' hL' ?_
    (extract_sqz168Known0 hSqA1) (extract_sqz168Known0 hSqA2) (extract_sqz168Known0 hSqA3)
    (extract_sqz168Known1Init hSqB1) (extract_sqz168Known1Init hSqB2) (extract_sqz168Known1Init hSqB3)
    (extract_sqz168Known0 hSqC1) (extract_sqz168Known0 hSqC2) (extract_sqz168Known0 hSqC3)
    (fun pr hpr => (hP2 pr (List.mem_append_right _ hpr)).trans (hP1 pr hpr))
  have hC3All : KnownOk (ab 0) st' (kC3_b38_part sC3 ++ spill128 sC3 sC3 [(1872, 17)] ++
      spill128 sC3 sC3 [(1568,10),(1584,5),(1600,6),(1616,7),(1920,8),(2000,1),(2208,23)]) :=
    knownOk_append (knownOk_append hKC3Part' hC317) hC3K'
  exact knownOk_append
    (knownOk_append (knownOk_spill128_sub hAB3K' (by decide)) (knownOk_spill128_sub3 hC3All (by decide)))
    (knownOk_append (knownOk_spill128_sub hAB3K' (by decide)) (knownOk_spill128_sub3 hC3All (by decide)))

private theorem eq_of_drop0_take16896 {a b : List (BitVec 8)}
    (ha : a.length = 16896) (hb : b.length = 16896)
    (h : (a.drop 0).take 16896 = (b.drop 0).take 16896) : a = b := by
  have h1 : (a.drop 0).take 16896 = a := by rw [List.drop_zero, ← ha, List.take_length]
  have h2 : (b.drop 0).take 16896 = b := by rw [List.drop_zero, ← hb, List.take_length]
  rw [h1, h2] at h; exact h

private theorem clampSampled_le_256 (s : Nat) : clampSampled s ≤ 256 := by
  unfold clampSampled; split <;> omega

private theorem clampSampled_lt_of_ne {s : Nat} (h : clampSampled s ≠ 256) : clampSampled s < 256 := by
  have hle := clampSampled_le_256 s; omega

private theorem clampSampled_eq_of_not_lt {s : Nat} (h : ¬ clampSampled s < 256) : clampSampled s = 256 := by
  have hle := clampSampled_le_256 s; omega

private theorem step_b87_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r s0 : Nat} {sA sB sC : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hs0 : s0 ≤ 271) (hLen : stack.length = 16896)
    (hToB5 : clampSampled s0 = 256 →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack :: extra) arm64BufRawSem)
    (hToB88 : clampSampled s0 < 256 →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r sA sB sC).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 87
      ((b87Sargs rcPtr r s0 sA sB sC).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  refine bufReaches_condBrWith (b := 87) (tb := 5) (eb := 88)
    (cv := .val (.bool ((255#64).ule (BitVec.ofNat 64 s0) && !(BitVec.ofNat 64 s0 - 255#64 == 0#64))))
    (tSargs := b5Sargs rcPtr r) (eSargs := b88Sargs rcPtr r sA sB sC)
    (known := []) (target := []) (keep := [])
    (presRanges := [(0, 16896)]) (cond := decide (clampSampled s0 = 256))
    hLen (fun _ h => by cases h) (fun _ h => by cases h) rfl
    (by simp only [SymVal.eval, cond_hi255_v5 hs0]) ?_
  intro st' hL' _ _ hP
  have hStEq : st' = stack := eq_of_drop0_take16896 hL' hLen (hP (0, 16896) List.mem_cons_self)
  subst hStEq
  by_cases h256 : clampSampled s0 = 256
  · simp only [h256, decide_true, ↓reduceIte]; exact hToB5 h256
  · simp only [h256, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hToB88 (clampSampled_lt_of_ne h256)

private def stepPatchClampRouter (fn : V4Fn) (known : List (Nat × MemW × SymVal))
    (bStart bLt2 bGe2 bLt1 : BlockId) (sargs : List SymVal)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    Option (SymVal × SymVal × List SymVal × List SymVal × List SymVal × List SymVal × Bool) :=
  match stepPatchCondBrWith fn known [] bStart sargs target keep presRanges with
  | none => none
  | some (cv2, tb2, tArgs2, eb2, eArgs2, vals, ok1) =>
      if tb2 == bLt2 && eb2 == bGe2 then
        let lt2Res :=
          if bLt2 == 88 then some tArgs2
          else match runPatchBrChainWith fn keep [] [bLt2] bLt2 tArgs2 [] [] [(0, 16896)] with
               | some (88, a88, [], true) => some a88
               | _ => none
        match lt2Res with
        | none => none
        | some a88_lt2 =>
            match stepPatchCondBrWith fn keep [] bGe2 eArgs2 [] [] [(0, 16896)] with
            | some (cv1, 87, a87, eb1, eArgs1, [], true) =>
                if eb1 == bLt1 then
                  match runPatchBrChainWith fn keep [] [bLt1] bLt1 eArgs1 [] [] [(0, 16896)] with
                  | some (88, a88_lt1, [], true) =>
                      some (cv2, cv1, a88_lt2, a88_lt1, a87, vals, ok1)
                  | _ => none
                else none
            | _ => none
      else none

private theorem patchLookup_orig_irrel (ps known : List (Nat × MemW × SymVal))
    (orig1 orig2 : List (BitVec 8)) (w : MemW) (off : Nat) :
    patchLookup ps known orig1 w off = patchLookup ps known orig2 w off := rfl

private theorem stepPatchOps_orig_irrel (known : List (Nat × MemW × SymVal))
    (orig1 orig2 : List (BitVec 8)) (ops : List Op) (senv : List SymVal)
    (ps : List (Nat × MemW × SymVal)) :
    stepPatchOps known orig1 ops senv ps = stepPatchOps known orig2 ops senv ps := by
  induction ops generalizing senv ps with
  | nil => rfl
  | cons op rest ih =>
    have hOp : stepPatchOp known orig1 op senv ps = stepPatchOp known orig2 op senv ps := by
      cases op <;> rfl
    simp only [stepPatchOps, hOp]
    cases stepPatchOp known orig2 op senv ps with
    | none => rfl
    | some p => exact ih p.1 p.2

private theorem runPatchBrChainWith_orig_irrel (fn : V4Fn) (known : List (Nat × MemW × SymVal))
    (orig1 orig2 : List (BitVec 8)) (blks : List BlockId) (b : BlockId) (sargs : List SymVal)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    runPatchBrChainWith fn known orig1 blks b sargs target keep presRanges =
      runPatchBrChainWith fn known orig2 blks b sargs target keep presRanges := by
  have hChain : ∀ blks b sargs ps,
      runPatchBrChain fn known orig1 blks b sargs ps = runPatchBrChain fn known orig2 blks b sargs ps := by
    intro blks; induction blks with
    | nil => intros; rfl
    | cons b0 rest ih =>
      intro b sargs ps
      simp only [runPatchBrChain]
      split
      · have hStep : stepPatchBlockBr fn known orig1 b sargs ps = stepPatchBlockBr fn known orig2 b sargs ps := by
          simp only [stepPatchBlockBr, stepPatchOps_orig_irrel (orig2 := orig2)]
        rw [hStep]
        cases stepPatchBlockBr fn known orig2 b sargs ps with
        | none => rfl
        | some r => exact ih r.1 r.2.1 r.2.2
      · rfl
  unfold runPatchBrChainWith
  rw [hChain]
  rfl

private theorem stepPatchCondBrWith_orig_irrel (fn : V4Fn) (known : List (Nat × MemW × SymVal))
    (orig1 orig2 : List (BitVec 8)) (b : BlockId) (sargs : List SymVal)
    (target keep : List (Nat × MemW × SymVal)) (presRanges : List (Nat × Nat)) :
    stepPatchCondBrWith fn known orig1 b sargs target keep presRanges =
      stepPatchCondBrWith fn known orig2 b sargs target keep presRanges := by
  simp only [stepPatchCondBrWith, stepPatchOps_orig_irrel (orig2 := orig2)]
  rfl

private theorem bufReaches_clampRouter
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bStart bLt2 bGe2 bLt1 : BlockId} {cond2 cond1 : Bool} {cv2 cv1 : SymVal}
    {known target keep : List (Nat × MemW × SymVal)} {presRanges : List (Nat × Nat)}
    {orig : List (BitVec 8)} {extra : List BufCell}
    {sargs a88 a87 : List SymVal}
    (hLen : orig.length = 16896)
    (hK : KnownOk (ab 0) orig known) (hKeep : KnownOk (ab 0) orig keep)
    (hStep : stepPatchClampRouter fn known bStart bLt2 bGe2 bLt1 sargs target keep presRanges =
             some (cv2, cv1, a88, a88, a87, target.map fun q => q.2.2, true))
    (hCond2 : cv2.eval (fun _ => ab 0) = .bool cond2)
    (hCond1 : cv1.eval (fun _ => ab 0) = .bool cond1)
    (hPost : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' target →
      KnownOk (ab 0) stack' keep →
      (∀ pr ∈ presRanges, (stack'.drop pr.1).take pr.2 = (orig.drop pr.1).take pr.2) →
      if cond2 then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop 88
          (a88.map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem
      else if cond1 then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop 87
          (a87.map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop 88
          (a88.map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bStart
      (sargs.map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full orig :: extra) arm64BufRawSem := by
  unfold stepPatchClampRouter at hStep
  cases h0 : stepPatchCondBrWith fn known [] bStart sargs target keep presRanges with
  | none => simp only [h0] at hStep; cases hStep
  | some r0 =>
    rcases r0 with ⟨cv2', tb2, tArgs2, eb2, eArgs2, vals, ok1⟩
    simp only [h0] at hStep
    split at hStep
    · rename_i hBMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hBMatch
      rcases hBMatch with ⟨rfl, rfl⟩
      cases hLt : (if tb2 == 88 then some tArgs2
          else match runPatchBrChainWith fn keep [] [tb2] tb2 tArgs2 [] [] [(0, 16896)] with
            | some (88, a88, [], true) => some a88 | _ => none) with
      | none => simp only [hLt] at hStep; cases hStep
      | some a88_lt2 =>
        simp only [hLt] at hStep
        split at hStep
        · rename_i cv1' a87' eb1 eArgs1 hGe
          split at hStep
          · rename_i hEb1Eq
            simp only [beq_iff_eq] at hEb1Eq
            split at hStep
            · rename_i a88_lt1 hLt1
              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rw [stepPatchCondBrWith_orig_irrel (orig2 := orig)] at h0
              refine bufReaches_condBrWith hLen hK hKeep h0 hCond2 ?_
              intro st' hL' hKT hKK hP
              have hPost' := hPost st' hL' hKT hKK hP
              cases cond2
              · -- false branch -> eb2
                simp only [Bool.false_eq_true, ↓reduceIte] at hPost' ⊢
                rw [stepPatchCondBrWith_orig_irrel (orig2 := st')] at hGe
                refine bufReaches_condBrWith (keep := []) hL' hKK (fun _ h => by cases h) hGe hCond1 ?_
                intro st2 hL2 _ _ hP2
                have hEq2 : st2 = st' := eq_of_drop0_take16896 hL2 hL' (hP2 (0, 16896) List.mem_cons_self)
                subst st2
                cases cond1
                · simp only [Bool.false_eq_true, ↓reduceIte] at hPost' ⊢
                  rw [hEb1Eq]
                  rw [runPatchBrChainWith_orig_irrel (orig2 := st')] at hLt1
                  refine bufReaches_runPatchBrChainWith (keep := []) hL' hKK (fun _ h => by cases h) hLt1 ?_
                  intro st3 hL3 _ _ hP3
                  have hEq3 : st3 = st' := eq_of_drop0_take16896 hL3 hL' (hP3 (0, 16896) List.mem_cons_self)
                  subst st3; exact hPost'
                · simp only [↓reduceIte] at hPost' ⊢; exact hPost'
              · -- true branch -> tb2 (88 or b86->88)
                simp only [↓reduceIte] at hPost' ⊢
                by_cases hIs88 : tb2 = 88
                · subst hIs88
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLt
                  subst hLt; exact hPost'
                · have hNe88 : (tb2 == 88) = false := beq_false_of_ne hIs88
                  simp only [hNe88, Bool.false_eq_true, ↓reduceIte] at hLt
                  split at hLt
                  · rename_i a86 hRun86
                    simp only [Option.some.injEq] at hLt; subst hLt
                    rw [runPatchBrChainWith_orig_irrel (orig2 := st')] at hRun86
                    refine bufReaches_runPatchBrChainWith (keep := []) hL' hKK (fun _ h => by cases h) hRun86 ?_
                    intro st2 hL2 _ _ hP2
                    have hEq2 : st2 = st' := eq_of_drop0_take16896 hL2 hL' (hP2 (0, 16896) List.mem_cons_self)
                    subst st2; exact hPost'
                  · cases hLt
            · cases hStep
          · cases hStep
        · cases hStep
    · cases hStep

private def clampedCountsKnown (c0 c1 c2 : Nat) : List (Nat × MemW × SymVal) :=
  [ (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 c0))),
    (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 c1))),
    (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 c2))) ]

private def clampExprKnown (s0 s1 s2 : Nat) : List (Nat × MemW × SymVal) :=
  [ (12480, .w64, .val (.int .w64 (clampExprBv s0))),
    (12488, .w64, .val (.int .w64 (clampExprBv s1))),
    (12496, .w64, .val (.int .w64 (clampExprBv s2))) ]

private theorem clampExprKnown_eq {s0 s1 s2 : Nat} (hs0 : s0 ≤ 271) (hs1 : s1 ≤ 271) (hs2 : s2 ≤ 271) :
    clampExprKnown s0 s1 s2 = clampedCountsKnown (clampSampled s0) (clampSampled s1) (clampSampled s2) := by
  simp only [clampExprKnown, clampedCountsKnown, clamp_val_v5 hs0, clamp_val_v5 hs1, clamp_val_v5 hs2]

private def clampPresRanges : List (Nat × Nat) :=
  [(0, 96), (336, 80), (4304, 1632), (6800, 4672)]

private theorem step_b83_to_b5_or_b88
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r s0 s1 s2 : Nat} {sA3 sB3 sC3 : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hs0 : s0 ≤ 271) (hs1 : s1 ≤ 271) (hs2 : s2 ≤ 271) (hLen : stack.length = 16896)
    (hSp : KnownOk (ab 0) stack (b88Spills sA3 sB3 sC3 ++ b83ExtraSpills sA3 sB3 sC3))
    (hCnt : KnownOk (ab 0) stack (clampedCountsKnown s0 s1 s2))
    (hToB5 : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      clampSampled s0 = 256 → clampSampled s1 = 256 → clampSampled s2 = 256 →
      (∀ pr ∈ clampPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem)
    (hToB88 : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256) →
      KnownOk (ab 0) stack' (b88Spills sA3 sB3 sC3) →
      KnownOk (ab 0) stack' (clampedCountsKnown (clampSampled s0) (clampSampled s1) (clampSampled s2)) →
      (∀ pr ∈ clampPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 83
      ((b83Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let k83 := b83ExtraSpills sA3 sB3 sC3 ++ clampedCountsKnown s0 s1 s2
  let keep83 := b88Spills sA3 sB3 sC3 ++ b83ExtraSpills sA3 sB3 sC3
  have hK83 : KnownOk (ab 0) stack k83 := knownOk_append (knownOk_append_elim hSp).2 hCnt
  refine bufReaches_clampRouter (bStart := 83) (bLt2 := 86) (bGe2 := 84) (bLt1 := 85)
    (cv2 := .val (.bool (!((256#64).ule (BitVec.ofNat 64 s2)))))
    (cv1 := .val (.bool ((256#64).ule (BitVec.ofNat 64 s1))))
    (target := clampExprKnown s0 s1 s2) (keep := keep83) (presRanges := clampPresRanges)
    (cond2 := decide (clampSampled s2 < 256)) (cond1 := decide (clampSampled s1 = 256))
    (a88 := b88Sargs rcPtr r sA3 sB3 sC3) (a87 := b87Sargs rcPtr r s0 sA3 sB3 sC3)
    hLen hK83 hSp rfl
    (by simp only [SymVal.eval, cond_not_uge256_v5 hs2])
    (by simp only [SymVal.eval, cond_uge256_v5 hs1]) ?_
  intro st' hL' hKT hKK hP
  rw [clampExprKnown_eq hs0 hs1 hs2] at hKT
  have hB88Sp : KnownOk (ab 0) st' (b88Spills sA3 sB3 sC3) := (knownOk_append_elim hKK).1
  by_cases h2 : clampSampled s2 < 256
  · simp only [h2, decide_true, ↓reduceIte]
    exact hToB88 st' hL' (Or.inr (Or.inr h2)) hB88Sp hKT hP
  · have h2Eq : clampSampled s2 = 256 := clampSampled_eq_of_not_lt h2
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : clampSampled s1 = 256
    · simp only [h1, decide_true, ↓reduceIte]
      exact step_b87_ok hs0 hL'
        (fun h0Eq => hToB5 st' hL' h0Eq h1 h2Eq hP)
        (fun h0Lt => hToB88 st' hL' (Or.inl h0Lt) hB88Sp hKT hP)
    · have h1Lt : clampSampled s1 < 256 := clampSampled_lt_of_ne h1
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hToB88 st' hL' (Or.inr (Or.inl h1Lt)) hB88Sp hKT hP

private theorem step_b8_post_to_b45
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {seed rcBytes stack : List (BitVec 8)}
    (hr : r < 3) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hSeedLen : seed.length = 32) (hLen : stack.length = 16896)
    (hConst : KnownOk (ab 0) stack (constKnown seed))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (b88Spills
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 1))
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 2)) ++
        b83ExtraSpills
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 1))
        (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 2))) →
      (stack'.drop 2224).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3 →
      (stack'.drop 2728).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3 →
      (stack'.drop 3232).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3 →
      (∀ pr ∈ initPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
        ((b45Sargs rcPtr r
          (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 0))
          (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 1))
          (keccakPermuteN 2 (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes]
      (evalPromotedOps symAddr ab tls (b8PostOps.map .orig)
        ((b8Senv18 rcPtr r).map (SymVal.eval fun _ => ab 0)) rs
        fun env' rs' => evalPromotedTerm (.br 9 b8Args9) env' rs')
      (fun out m => match out with
        | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m arm64BufRawSem
        | .ret _ _ => False)
      arm64BufRawSem := by
  have hAbs : ∀ c : Nat, keccakF1600 (Encaps1SampleBase.colState0 seed r c) = Encaps1SampleBase.sAbs seed r c := by
    intro c
    simpa [Encaps1SampleBase.colState0, Encaps1SampleBase.sAbs] using
      (SampleNttLoopDefs.keccakAbsorb_shake128_seed34 (b0 := BitVec.ofNat 8 r) (b1 := BitVec.ofNat 8 c) hSeedLen).symm
  have hSc := scSymInit_eval (ab 0) rcPtr r
  have hPresLoop : ∀ (cfg : KeccakLoopCfg) (st st' : List (BitVec 8)),
      st.length = 16896 → st'.length = 16896 →
      (∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ cfg.clobbers → (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      initPresRanges.all (fun pr => cfg.clobbers.all fun c => MlKemV5BufSim.disjointRange c 16 pr.1 pr.2) = true →
      ∀ pr ∈ initPresRanges, (st'.drop pr.1).take pr.2 = (st.drop pr.1).take pr.2 := by
    intro cfg st st' hL hL' hPr hD pr hpr
    have hBd : pr.1 + pr.2 ≤ 16896 := by
      simp only [initPresRanges, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact slice_preserved_of_keccakLoop hL hL' hBd hPr (List.all_eq_true.mp hD pr hpr)
  -- Step b8[18..69] -> b9
  refine step_b8_post_to_b9 hr hLen hConst ?_
  intro st1 hL1 hK1 hSp1 hP1
  -- Step L1: b9 -> b13
  rw [mkLoopSymArgs_eval cfgL1 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop1_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL1 hSp1 ?_
  intro st2 hL2 hEx2 hPr2
  rw [hAbs 0, hAbs 1] at hEx2 ⊢
  rw [← mkLoopExitSymArgs_eval cfgL1 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP2 : ∀ pr ∈ initPresRanges, (st2.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL1 st1 st2 hL1 hL2 hPr2 (by decide) pr hpr).trans (hP1 pr hpr)
  have hK2 : KnownOk (ab 0) st2 (constKnown seed ++ [(2176, .w128, .val (.v128 (BitVec.ofNat 128 r)))]) :=
    knownOk_preserved_of_keccakLoop hL1 hL2 hK1 hPr2 rfl
  have hL1Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx2
  -- Step b13 -> b14
  refine step_b13_to_b14 hr hL2 hK2 hL1Sp ?_
  intro st3 hL3 hK3 hSp3 hP3
  -- Step L2: b14 -> b18
  rw [mkLoopSymArgs_eval cfgL2 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop2_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL3 hSp3 ?_
  intro st4 hL4 hEx4 hPr4
  rw [hAbs 2] at hEx4 ⊢
  rw [← mkLoopExitSymArgs_eval cfgL2 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP4 : ∀ pr ∈ initPresRanges, (st4.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL2 st3 st4 hL3 hL4 hPr4 (by decide) pr hpr).trans ((hP3 pr hpr).trans (hP2 pr hpr))
  have hK4 := knownOk_preserved_of_keccakLoop hL3 hL4 hK3 hPr4 rfl
  have hL2Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx4
  -- Step b18 -> b19
  refine step_b18_to_b19 hL4 hK4 hL2Sp ?_
  intro st5 hL5 hK5 hSp5 hP5
  -- Step L3: b19 -> b23
  rw [mkLoopSymArgs_eval cfgL3 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop3_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL5 hSp5 ?_
  intro st6 hL6 hEx6 hPr6
  rw [← mkLoopExitSymArgs_eval cfgL3 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP6 : ∀ pr ∈ initPresRanges, (st6.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL3 st5 st6 hL5 hL6 hPr6 (by decide) pr hpr).trans ((hP5 pr hpr).trans (hP4 pr hpr))
  have hK6 := knownOk_preserved_of_keccakLoop hL5 hL6 hK5 hPr6 rfl
  have hL3Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx6
  -- Step b23 -> b24
  refine step_b23_to_b24 hL6 hK6 hL3Sp ?_
  intro st7 hL7 hK7 hSp7 hP7
  -- Step L4: b24 -> b28
  rw [mkLoopSymArgs_eval cfgL4 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop4_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL7 hSp7 ?_
  intro st8 hL8 hEx8 hPr8
  rw [← mkLoopExitSymArgs_eval cfgL4 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP8 : ∀ pr ∈ initPresRanges, (st8.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL4 st7 st8 hL7 hL8 hPr8 (by decide) pr hpr).trans ((hP7 pr hpr).trans (hP6 pr hpr))
  have hK8 := knownOk_preserved_of_keccakLoop hL7 hL8 hK7 hPr8 rfl
  have hL4Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx8
  -- Step b28 -> b29
  refine step_b28_to_b29 hL8 hK8 hL4Sp ?_
  intro st9 hL9 hK9 hSp9 hP9
  -- Step L5: b29 -> b33
  rw [mkLoopSymArgs_eval cfgL5 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop5_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL9 hSp9 ?_
  intro st10 hL10 hEx10 hPr10
  rw [← mkLoopExitSymArgs_eval cfgL5 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP10 : ∀ pr ∈ initPresRanges, (st10.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL5 st9 st10 hL9 hL10 hPr10 (by decide) pr hpr).trans ((hP9 pr hpr).trans (hP8 pr hpr))
  have hK10 := knownOk_preserved_of_keccakLoop hL9 hL10 hK9 hPr10 rfl
  have hL5Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx10
  -- Step b33 -> b34
  refine step_b33_to_b34 hL10 hK10 hL5Sp ?_
  intro st11 hL11 hK11 hSp11 hP11
  -- Step L6: b34 -> b38
  rw [mkLoopSymArgs_eval cfgL6 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop6_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL11 hSp11 ?_
  intro st12 hL12 hEx12 hPr12
  rw [← mkLoopExitSymArgs_eval cfgL6 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP12 : ∀ pr ∈ initPresRanges, (st12.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL6 st11 st12 hL11 hL12 hPr12 (by decide) pr hpr).trans ((hP11 pr hpr).trans (hP10 pr hpr))
  have hK12 := knownOk_preserved_of_keccakLoop hL11 hL12 hK11 hPr12 rfl
  have hL6Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx12
  -- Step b38..b43 -> b45
  refine step_b38_to_b45 hL12 hK12 hL6Sp ?_
  intro st13 hL13 hK13 hA1 hA2 hA3 hB1 hB2 hB3 hC1 hC2 hC3 hP13
  have hPAll : ∀ pr ∈ initPresRanges, (st13.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hP13 pr hpr).trans (hP12 pr hpr)
  exact hCont st13 hL13 hK13
    (keccak_block_3_cat hA1 hA2 hA3)
    (keccak_block_3_cat hB1 hB2 hB3)
    (keccak_block_3_cat hC1 hC2 hC3)
    hPAll

/-! ### 6C. Refill Loop (`b88..b142 → b5 | b88`) & Row Termination -/

private def refillPresRanges : List (Nat × Nat) :=
  [(0, 96), (336, 80), (4304, 1632), (6800, 4672), (12480, 24)]

private def refillClampPresRanges : List (Nat × Nat) :=
  [(0, 96), (336, 80), (4304, 1632), (6800, 4672)]

private def b102Pre28Sym (rcPtr : BitVec 64) (r : Nat) (sC' : KeccakState) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 2488, .val (.int .w64 544#64),
    .ptr 0 14280, .ptr 0 14016, .val (.v128 (dualLane sC' sC' 3)),
    .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    .val (.v128 (dualLane sC' sC' 19)), .val (.v128 (dualLane sC' sC' 21)),
    .val (.v128 (dualLane sC' sC' 10)), .val (.v128 (dualLane sC' sC' 14)),
    .val (.v128 (dualLane sC' sC' 4)), .val (.v128 (dualLane sC' sC' 8)),
    .val (.v128 (dualLane sC' sC' 0)), .val (.v128 (dualLane sC' sC' 24)),
    .val (.v128 (dualLane sC' sC' 17)), .val (.v128 (dualLane sC' sC' 11)),
    .val (.v128 (dualLane sC' sC' 16)), .val (.v128 (dualLane sC' sC' 20)),
    .val (.v128 (dualLane sC' sC' 7)), .val (.v128 (dualLane sC' sC' 22)),
    .val (.v128 (dualLane sC' sC' 15)) ]

private def b102Mid4Sym (sC' : KeccakState) : List SymVal :=
  [ .val (.v128 (dualLane sC' sC' 18)), .val (.v128 (dualLane sC' sC' 12)),
    .val (.v128 (dualLane sC' sC' 13)), .val (.v128 (dualLane sC' sC' 9)) ]

private def b102Sargs (rcPtr : BitVec 64) (r : Nat) (sC' : KeccakState) : List SymVal :=
  b102Pre28Sym rcPtr r sC' ++ [.ptr 0 14027] ++ b102Mid4Sym sC' ++ [.val (.int .w64 0#64)]

private def b140Sargs (rcPtr : BitVec 64) (r : Nat) (sC' : KeccakState) : List SymVal :=
  b102Pre28Sym rcPtr r sC' ++ b102Mid4Sym sC'

private def kB88_C_new (sC : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC sC [(1152,21),(1184,22),(1648,13),(1664,3),(1856,4),(1984,24),(2032,19),(2048,18)]

private def kB88_C_keep (sC : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC sC [(1312,20),(1456,0),(1488,15),(1568,10),(1584,5),(1600,6),(1616,7),(1632,2),
                  (1712,16),(1728,11),(1744,12),(1872,17),(1920,8),(2000,1),(2064,14),(2080,9),(2208,23)]

private def kAB_b93 (sA' sB' : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sA' sB' [(1008,20),(1024,0),(1040,10),(1056,5),(1072,16),(1088,11),(1104,12),(1120,17),
                    (1136,6),(1168,21),(1680,1),(1696,13),(1824,15),(1888,7),(1904,23),(1936,18),
                    (1952,8),(1968,9),(2096,19),(2112,22),(2144,14),(2160,24)]

private def kZipAB_b93 (sA' sB' : KeccakState) : List (Nat × MemW × SymVal) :=
  [(1248, 18, 19), (1264, 16, 17), (1280, 14, 15), (1296, 12, 13), (1328, 10, 11),
   (1344, 8, 9), (1360, 6, 7), (1376, 4, 5), (1392, 2, 3), (1408, 0, 1)].map (fun t =>
    (t.1, .w128, .val (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane sA' sB' t.2.1) (dualLane sA' sB' t.2.2))))) ++
  [(1424, 18, 19), (1440, 16, 17), (1472, 14, 15), (1504, 12, 13), (1520, 10, 11),
   (1536, 8, 9), (1552, 6, 7), (1776, 4, 5), (1808, 2, 3), (1840, 0, 1)].map (fun t =>
    (t.1, .w128, .val (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane sA' sB' t.2.1) (dualLane sA' sB' t.2.2)))))

private def kC_b99 (sC' : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC' sC' [(1584,5),(1600,6),(1632,2)]

private def kC_b140 (sC' : KeccakState) : List (Nat × MemW × SymVal) :=
  spill128 sC' sC' [(1312,20),(1456,0),(1488,15),(1568,10),(1616,7),(1712,16),
                    (1728,11),(1744,12),(1872,17),(1920,8),(2064,14),(2080,9)]

private theorem step_b88_to_b89
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {sA sB sC : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hSp : KnownOk (ab 0) stack (b88Spills sA sB sC))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (kB88_C_new sC ++ kB88_C_keep sC) →
      (∀ p ∈ cfgL7.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sA sB p.2)) →
      (∀ pr ∈ refillPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 89
        ((mkLoopSymArgs cfgL7 (scSymInit rcPtr r) 0 (dualLane sA sB)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
      ((b88Sargs rcPtr r sA sB sC).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kL7New := spill128 sA sB [(2128, 3), (2192, 4)]
  let tgt := kB88_C_new sC ++ kL7New
  let keep := kB88_C_keep sC ++ [(2016, .w128, .val (.v128 (dualLane sA sB 2)))]
  have hKeep0 : KnownOk (ab 0) stack keep :=
    knownOk_append (knownOk_append_elim hSp).2
      (knownOk_mono (knownOk_append_elim hSp).1 (by intro q hq; simp at hq; subst hq; simp [spill128]))
  refine bufReaches_runPatchBrChainWith (blks := [88]) (nb := 89)
    (sargs' := mkLoopSymArgs cfgL7 (scSymInit rcPtr r) 0 (dualLane sA sB))
    (target := tgt) (keep := keep) (presRanges := refillPresRanges) hLen hSp hKeep0 rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hCNew, hL7N⟩ := knownOk_append_elim hKT
  obtain ⟨hCKeep, h2016⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append hCNew hCKeep) ?_ hP
  intro p hp
  simp only [cfgL7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (h2016 (2016, .w128, .val (.v128 (dualLane sA sB 2))) List.mem_cons_self).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hL7N (2128, .w128, .val (.v128 (dualLane sA sB 3))) (by simp [kL7New, spill128])).2.2
  · simpa [SymVal.eval, val_encodeLE_w128_eq] using (hL7N (2192, .w128, .val (.v128 (dualLane sA sB 4))) (by simp [kL7New, spill128])).2.2

private theorem step_b93_to_b95
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {sC sA' sB' : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hCSp : KnownOk (ab 0) stack (kB88_C_new sC ++ kB88_C_keep sC))
    (hL7Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL7.exitSpills (dualLane sA' sB')))
    (hCont : ∀ stack' : List (BitVec 8),
      let x9 := lane64 (dualLane sA' sB' 20) 1
      let x10 := (dualLane sA' sB' 20).truncate 64
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++ kZipAB_b93 sA' sB') →
      (∀ p ∈ cfgL8.spills, (stack'.drop p.1).take 16 = leBytes128 (dualLane sC sC p.2)) →
      (∀ pr ∈ refillPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 95
        ((mkLoopSymArgs cfgL8 (scSymInit rcPtr r ++ [.val (.int .w64 x9), .val (.int .w64 x10)]) 0
          (dualLane sC sC)).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 93
      ((mkLoopExitSymArgs cfgL7 (scSymInit rcPtr r) (dualLane sA' sB')).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let kIn := kB88_C_new sC ++ kB88_C_keep sC ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB')
  let tgt := kAB_b93 sA' sB' ++ kZipAB_b93 sA' sB'
  let keep := loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++ [(2208, .w128, .val (.v128 (dualLane sC sC 23)))]
  have hKeep0 : KnownOk (ab 0) stack keep :=
    knownOk_append hL7Sp (knownOk_mono (knownOk_append_elim hCSp).2 (by intro q hq; simp at hq; subst hq; simp [kB88_C_keep, spill128]))
  refine bufReaches_runPatchBrChainWith (blks := [93, 94]) (nb := 95)
    (sargs' := mkLoopSymArgs cfgL8 (scSymInit rcPtr r ++
      [.val (.int .w64 (lane64 (dualLane sA' sB' 20) 1)),
       .val (.int .w64 ((dualLane sA' sB' 20).truncate 64))]) 0 (dualLane sC sC))
    (target := tgt) (keep := keep) (presRanges := refillPresRanges) hLen (knownOk_append hCSp hL7Sp) hKeep0 rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hKAB, hKZip⟩ := knownOk_append_elim hKT
  obtain ⟨hL7', h2208⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append (knownOk_append hKAB hL7') hKZip) ?_ hP
  intro p hp
  simp only [cfgL8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simpa [SymVal.eval, val_encodeLE_w128_eq] using (h2208 (2208, .w128, .val (.v128 (dualLane sC sC 23))) List.mem_cons_self).2.2

private theorem step_b99_to_b102
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {sA' sB' sC' : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hLen : stack.length = 16896)
    (hKeepIn : KnownOk (ab 0) stack (kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++ kZipAB_b93 sA' sB'))
    (hL8Sp : KnownOk (ab 0) stack (loopSpillKnown cfgL8.exitSpills (dualLane sC' sC')))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++
        kC_b99 sC' ++ loopSpillKnown cfgL8.exitSpills (dualLane sC' sC')) →
      (stack'.drop 14016).take 168 = keccakExtractRate 21 sA' →
      (stack'.drop 14184).take 168 = keccakExtractRate 21 sB' →
      (stack'.drop 14352).take 168 = keccakExtractRate 21 sC' →
      (∀ pr ∈ refillPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102
        ((b102Sargs rcPtr r sC').map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    let x9 := lane64 (dualLane sA' sB' 20) 1
    let x10 := (dualLane sA' sB' 20).truncate 64
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 99
      ((mkLoopExitSymArgs cfgL8 (scSymInit rcPtr r ++ [.val (.int .w64 x9), .val (.int .w64 x10)])
        (dualLane sC' sC')).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  intro x9 x10
  let kIn := kZipAB_b93 sA' sB'
  let tgt := sqz168Known0 14016 sA' sB' ++ sqz168Known1Refill 14184 sA' sB' ++
             sqz168Known0 14352 sC' sC' ++ kC_b99 sC'
  let keep := kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++
              loopSpillKnown cfgL8.exitSpills (dualLane sC' sC')
  have hKIn : KnownOk (ab 0) stack kIn := (knownOk_append_elim hKeepIn).2
  have hKeep0 : KnownOk (ab 0) stack keep :=
    knownOk_append (knownOk_append_elim hKeepIn).1 hL8Sp
  refine bufReaches_runPatchBrChainWith (blks := [99, 100]) (nb := 102)
    (sargs' := b102Sargs rcPtr r sC')
    (target := tgt) (keep := keep) (presRanges := refillPresRanges) hLen hKIn hKeep0 rfl ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hSq, hKC99⟩ := knownOk_append_elim hKT
  obtain ⟨hSq01, hSq2⟩ := knownOk_append_elim hSq
  obtain ⟨hSq0, hSq1⟩ := knownOk_append_elim hSq01
  obtain ⟨hKAB, hL8'⟩ := knownOk_append_elim hKK
  refine hCont st' hL' (knownOk_append (knownOk_append hKAB hKC99) hL8')
    (extract_sqz168Known0 hSq0) (extract_sqz168Known1Refill hSq1) (extract_sqz168Known0 hSq2) hP

private theorem step_b140_to_b5_or_b88
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r s0 s1 s2 : Nat} {sA' sB' sC' : KeccakState}
    {stack : List (BitVec 8)} {extra : List BufCell}
    (hs0 : s0 ≤ 271) (hs1 : s1 ≤ 271) (hs2 : s2 ≤ 271) (hLen : stack.length = 16896)
    (hSp : KnownOk (ab 0) stack (kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++
        kC_b99 sC' ++ loopSpillKnown cfgL8.exitSpills (dualLane sC' sC')))
    (hCnt : KnownOk (ab 0) stack (clampedCountsKnown s0 s1 s2))
    (hToB5 : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      clampSampled s0 = 256 → clampSampled s1 = 256 → clampSampled s2 = 256 →
      (∀ pr ∈ refillClampPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem)
    (hToB88 : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256) →
      KnownOk (ab 0) stack' (b88Spills sA' sB' sC') →
      KnownOk (ab 0) stack' (clampedCountsKnown (clampSampled s0) (clampSampled s1) (clampSampled s2)) →
      (∀ pr ∈ refillClampPresRanges, (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r sA' sB' sC').map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 140
      ((b140Sargs rcPtr r sC').map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  let k140 := kAB_b93 sA' sB' ++ loopSpillKnown cfgL7.exitSpills (dualLane sA' sB') ++ clampedCountsKnown s0 s1 s2
  let tgt := kC_b140 sC' ++ clampExprKnown s0 s1 s2
  let keep := spill128 sA' sB' [(1008,20),(1120,17),(1136,6),(1824,15),(2016,2)] ++
              kC_b99 sC' ++ loopSpillKnown cfgL8.exitSpills (dualLane sC' sC')
  have hK140 : KnownOk (ab 0) stack k140 :=
    knownOk_append (knownOk_append_elim (knownOk_append_elim hSp).1).1 hCnt
  have hKeep0 : KnownOk (ab 0) stack keep := by
    obtain ⟨h1, hL8⟩ := knownOk_append_elim hSp
    obtain ⟨hAB, hC99⟩ := knownOk_append_elim h1
    exact knownOk_append (knownOk_append (knownOk_spill128_sub2 hAB (by decide)) hC99) hL8
  refine bufReaches_clampRouter (bStart := 140) (bLt2 := 88) (bGe2 := 141) (bLt1 := 142)
    (cv2 := .val (.bool (!((256#64).ule (BitVec.ofNat 64 s2)))))
    (cv1 := .val (.bool ((256#64).ule (BitVec.ofNat 64 s1))))
    (target := tgt) (keep := keep) (presRanges := refillClampPresRanges)
    (cond2 := decide (clampSampled s2 < 256)) (cond1 := decide (clampSampled s1 = 256))
    (a88 := b88Sargs rcPtr r sA' sB' sC') (a87 := b87Sargs rcPtr r s0 sA' sB' sC')
    hLen hK140 hKeep0 rfl
    (by simp only [SymVal.eval, cond_not_uge256_v5 hs2])
    (by simp only [SymVal.eval, cond_uge256_v5 hs1]) ?_
  intro st' hL' hKT hKK hP
  obtain ⟨hKC140, hCnt'⟩ := knownOk_append_elim hKT
  rw [clampExprKnown_eq hs0 hs1 hs2] at hCnt'
  have hB88Sp : KnownOk (ab 0) st' (b88Spills sA' sB' sC') := by
    obtain ⟨hKK1, hL8'⟩ := knownOk_append_elim hKK
    obtain ⟨hAB', hC99'⟩ := knownOk_append_elim hKK1
    exact knownOk_append hAB' (knownOk_spill128_sub3 (knownOk_append (knownOk_append hKC140 hC99') hL8') (by decide))
  by_cases h2 : clampSampled s2 < 256
  · simp only [h2, decide_true, ↓reduceIte]
    exact hToB88 st' hL' (Or.inr (Or.inr h2)) hB88Sp hCnt' hP
  · have h2Eq : clampSampled s2 = 256 := clampSampled_eq_of_not_lt h2
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : clampSampled s1 = 256
    · simp only [h1, decide_true, ↓reduceIte]
      exact step_b87_ok hs0 hL'
        (fun h0Eq => hToB5 st' hL' h0Eq h1 h2Eq hP)
        (fun h0Lt => hToB88 st' hL' (Or.inl h0Lt) hB88Sp hCnt' hP)
    · have h1Lt : clampSampled s1 < 256 := clampSampled_lt_of_ne h1
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hToB88 st' hL' (Or.inr (Or.inl h1Lt)) hB88Sp hCnt' hP

private theorem rejSlotRawInv_le_271 {cands : List Nat} {s : Nat} {hws : List (BitVec 16)}
    (h : RejSlotRawInv cands s hws) : s ≤ 271 := by
  rcases h.2.1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega

private theorem step_b88_iter
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r extraBlocks : Nat} {seed rcBytes stack : List (BitVec 8)}
    {s0 s1 s2 : Nat} {h0 h1 h2 : List (BitVec 16)}
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hLen : stack.length = 16896)
    (hSp : KnownOk (ab 0) stack (b88Spills
      (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 0))
      (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 1))
      (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 2))))
    (hCnt : KnownOk (ab 0) stack (clampedCountsKnown s0 s1 s2))
    (hH0 : (stack.drop 4304).take 544 = packHalfwordsLE h0)
    (hH1 : (stack.drop 4848).take 544 = packHalfwordsLE h1)
    (hH2 : (stack.drop 5392).take 544 = packHalfwordsLE h2)
    (hI0 : RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraBlocks + 3))) s0 h0)
    (hI1 : RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraBlocks + 3))) s1 h1)
    (hI2 : RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraBlocks + 3))) s2 h2)
    (hToB5 : ∀ (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
      (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
      (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraBlocks + 4))) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraBlocks + 4))) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraBlocks + 4))) 256 h2' →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
        (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem)
    (hToB88 : ∀ (s0' s1' s2' : Nat) (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (s0' < 256 ∨ s1' < 256 ∨ s2' < 256) →
      KnownOk (ab 0) stack' (b88Spills
        (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 1))
        (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))) →
      KnownOk (ab 0) stack' (clampedCountsKnown s0' s1' s2') →
      (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
      (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
      (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraBlocks + 4))) s0' h0' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraBlocks + 4))) s1' h1' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraBlocks + 4))) s2' h2' →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
        (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r
          (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 0))
          (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 1))
          (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0))
        rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
      ((b88Sargs rcPtr r
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 1))
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0))
      rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  have hSc := scSymInit_eval (ab 0) rcPtr r
  have hPresLoop : ∀ (cfg : KeccakLoopCfg) (st st' : List (BitVec 8)),
      st.length = 16896 → st'.length = 16896 →
      (∀ k, 16 * k + 16 ≤ 16896 → 16 * k ∉ cfg.clobbers → (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      refillPresRanges.all (fun pr => cfg.clobbers.all fun c => MlKemV5BufSim.disjointRange c 16 pr.1 pr.2) = true →
      ∀ pr ∈ refillPresRanges, (st'.drop pr.1).take pr.2 = (st.drop pr.1).take pr.2 := by
    intro cfg st st' hL hL' hPr hD pr hpr
    have hBd : pr.1 + pr.2 ≤ 16896 := by
      simp only [refillPresRanges, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact slice_preserved_of_keccakLoop hL hL' hBd hPr (List.all_eq_true.mp hD pr hpr)
  -- Step b88 -> b89
  refine step_b88_to_b89 hLen hSp ?_
  intro st1 hL1 hK1 hSp1 hP1
  -- Step L7: b89 -> b93
  rw [mkLoopSymArgs_eval cfgL7 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) 0 _ hSc]
  refine keccakLoop7_ok (sc := scInit (ab 0) rcPtr r) hRcLen hRcAll hL1 hSp1 ?_
  intro st2 hL2 hEx2 hPr2
  rw [Encaps1SampleBase.keccakF1600_permuteN, Encaps1SampleBase.keccakF1600_permuteN,
      show extraBlocks + 2 + 1 = extraBlocks + 3 by omega] at hEx2 ⊢
  rw [← mkLoopExitSymArgs_eval cfgL7 (ab 0) (scInit (ab 0) rcPtr r) (scSymInit rcPtr r) _ hSc]
  have hP2 : ∀ pr ∈ refillPresRanges, (st2.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL7 st1 st2 hL1 hL2 hPr2 (by decide) pr hpr).trans (hP1 pr hpr)
  have hK2 := knownOk_preserved_of_keccakLoop hL1 hL2 hK1 hPr2 rfl
  have hL7Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx2
  -- Step b93..94 -> b95
  refine step_b93_to_b95 hL2 hK2 hL7Sp ?_
  intro st3 x9 x10 hL3 hK3 hSp3 hP3
  -- Step L8: b95 -> b99
  have hSc8 := scSymRefill_eval (ab 0) rcPtr r x9 x10
  rw [mkLoopSymArgs_eval cfgL8 (ab 0) (scInit (ab 0) rcPtr r ++ [x9, x10])
    (scSymInit rcPtr r ++ [SymVal.val (.int .w64 x9), SymVal.val (.int .w64 x10)]) 0 _ hSc8]
  refine keccakLoop8_ok (sc := scInit (ab 0) rcPtr r ++ [x9, x10]) hRcLen hRcAll hL3 hSp3 ?_
  intro st4 hL4 hEx4 hPr4
  rw [Encaps1SampleBase.keccakF1600_permuteN, show extraBlocks + 2 + 1 = extraBlocks + 3 by omega] at hEx4 ⊢
  rw [← mkLoopExitSymArgs_eval cfgL8 (ab 0) (scInit (ab 0) rcPtr r ++ [x9, x10])
    (scSymInit rcPtr r ++ [SymVal.val (.int .w64 x9), SymVal.val (.int .w64 x10)]) _ hSc8]
  have hP4 : ∀ pr ∈ refillPresRanges, (st4.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hPresLoop cfgL8 st3 st4 hL3 hL4 hPr4 (by decide) pr hpr).trans ((hP3 pr hpr).trans (hP2 pr hpr))
  have hK4 := knownOk_preserved_of_keccakLoop hL3 hL4 hK3 hPr4 rfl
  have hL8Sp := knownOk_loopSpill (ab0 := ab 0) (by decide) hEx4
  -- Step b99..100 -> b102
  refine step_b99_to_b102 hL4 hK4 hL8Sp ?_
  intro st5 hL5 hK5 hSq0 hSq1 hSq2 hP5
  have hP5All : ∀ pr ∈ refillPresRanges, (st5.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 :=
    fun pr hpr => (hP5 pr hpr).trans (hP4 pr hpr)
  have hBlkEq : ∀ c : Nat, keccakExtractRate 21 (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r c)) =
      CryptoGames.SHA3.shake128BlockAt (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extraBlocks + 3) := by
    intro c; rw [SampleNttLoopDefs.shake128BlockAt_eq_extract]; rfl
  rw [hBlkEq 0] at hSq0; rw [hBlkEq 1] at hSq1; rw [hBlkEq 2] at hSq2
  -- Extract preserved hws & counts into st5
  have hPresHws : (st5.drop 4304).take 1632 = (stack.drop 4304).take 1632 :=
    hP5All (4304, 1632) (by simp [refillPresRanges])
  have hPresCnt : (st5.drop 12480).take 24 = (stack.drop 12480).take 24 :=
    hP5All (12480, 24) (by simp [refillPresRanges])
  have hSubSlice : ∀ (base len o l : Nat), base ≤ o → o + l ≤ base + len →
      (st5.drop base).take len = (stack.drop base).take len →
      (st5.drop o).take l = (stack.drop o).take l := by
    intro base len o l hGe hLe hEq
    have hE : ∀ xs : List (BitVec 8), (xs.drop o).take l = (((xs.drop base).take len).drop (o - base)).take l := by
      intro xs; rw [List.drop_take, List.drop_drop, List.take_take, show base + (o - base) = o by omega, Nat.min_eq_left (by omega)]
    rw [hE st5, hE stack, hEq]
  -- Step rejSlotLoop_refill_ok: b102 -> b140
  have hB102Split : (b102Sargs rcPtr r (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) =
      (b102Pre28Sym rcPtr r (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) ++
      [.int .w64 (ab 0 + 14027#64)] ++
      (b102Mid4Sym (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) ++
      [.int .w64 0#64] := by
    simp only [b102Sargs, List.map_append, List.map_cons, List.map_nil, SymVal.eval]
  rw [hB102Split]
  refine rejSlotLoop_refill_ok rfl rfl rfl rfl rfl
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128BlockAt_length _ _)
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128BlockAt_length _ _)
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128BlockAt_length _ _)
    hL5 hSq0 hSq1 hSq2
    ((hSubSlice 4304 1632 4304 544 (by omega) (by omega) hPresHws).trans hH0)
    ((hSubSlice 4304 1632 4848 544 (by omega) (by omega) hPresHws).trans hH1)
    ((hSubSlice 4304 1632 5392 544 (by omega) (by omega) hPresHws).trans hH2)
    ((hSubSlice 12480 24 12480 8 (by omega) (by omega) hPresCnt).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt (12480, .w64, .val (.int .w64 (BitVec.ofNat 64 s0))) (by simp [clampedCountsKnown])).2.2))
    ((hSubSlice 12480 24 12488 8 (by omega) (by omega) hPresCnt).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt (12488, .w64, .val (.int .w64 (BitVec.ofNat 64 s1))) (by simp [clampedCountsKnown])).2.2))
    ((hSubSlice 12480 24 12496 8 (by omega) (by omega) hPresCnt).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt (12496, .w64, .val (.int .w64 (BitVec.ofNat 64 s2))) (by simp [clampedCountsKnown])).2.2))
    hI0.1 hI1.1 hI2.1 ?_
  intro s0' s1' s2' h0' h1' h2' st6 hL6 hD6 hH0' hH1' hH2' hS0' hS1' hS2' hR0' hR1' hR2'
  rw [← LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ] at hR0' hR1' hR2'
  have hB140Eq : (b102Pre28Sym rcPtr r (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) ++
      (b102Mid4Sym (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) =
      (b140Sargs rcPtr r (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0) := by
    simp only [b140Sargs, List.map_append]
  rw [hB140Eq]
  have hK6 : KnownOk (ab 0) st6 (kAB_b93 (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 0))
      (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 1)) ++
      loopSpillKnown cfgL7.exitSpills (dualLane (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 1))) ++
      kC_b99 (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2)) ++
      loopSpillKnown cfgL8.exitSpills (dualLane (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2))
        (keccakPermuteN (extraBlocks + 3) (Encaps1SampleBase.sAbs seed r 2)))) := by
    intro q hq
    have hQ := hK5 q hq
    have hLt4304 : q.1 + q.2.1.bytes ≤ 4304 := by
      simp only [kAB_b93, loopSpillKnown, cfgL7, kC_b99, cfgL8, spill128,
        List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl <;> (dsimp only; decide)
    refine ⟨hQ.1, hQ.2.1, (hD6 q.1 q.2.1.bytes (Or.inl hLt4304) (Or.inl (by omega))).trans hQ.2.2⟩
  have hCnt6 : KnownOk (ab 0) st6 (clampedCountsKnown s0' s1' s2') := by
    intro q hq; simp only [clampedCountsKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS0'⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS1'⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS2'⟩
  -- Step b140..142 -> b5 | b88
  refine step_b140_to_b5_or_b88 (rejSlotRawInv_le_271 hR0') (rejSlotRawInv_le_271 hR1')
    (rejSlotRawInv_le_271 hR2') hL6 hK6 hCnt6 ?_ ?_
  · intro st7 hL7 hC0 hC1 hC2 hP7
    have hPresH7 : (st7.drop 4304).take 1632 = (st6.drop 4304).take 1632 :=
      hP7 (4304, 1632) (by simp [refillClampPresRanges])
    have hSub7 : ∀ o l, 4304 ≤ o → o + l ≤ 5936 → (st7.drop o).take l = (st6.drop o).take l := by
      intro o l hGe hLe
      have hE : ∀ xs : List (BitVec 8), (xs.drop o).take l = (((xs.drop 4304).take 1632).drop (o - 4304)).take l := by
        intro xs; rw [List.drop_take, List.drop_drop, List.take_take, show 4304 + (o - 4304) = o by omega, Nat.min_eq_left (by omega)]
      rw [hE st7, hE st6, hPresH7]
    have hI0' := hR0'.clamp; rw [hC0] at hI0'
    have hI1' := hR1'.clamp; rw [hC1] at hI1'
    have hI2' := hR2'.clamp; rw [hC2] at hI2'
    refine hToB5 h0' h1' h2' st7 hL7
      ((hSub7 4304 544 (by omega) (by omega)).trans hH0')
      ((hSub7 4848 544 (by omega) (by omega)).trans hH1')
      ((hSub7 5392 544 (by omega) (by omega)).trans hH2')
      hI0' hI1' hI2' ?_
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact (hP7 (0, 96) (by simp [refillClampPresRanges])).trans
        ((hD6 0 96 (by omega) (by omega)).trans (hP5All (0, 96) (by simp [refillPresRanges])))
    · exact (hP7 (336, 80) (by simp [refillClampPresRanges])).trans
        ((hD6 336 80 (by omega) (by omega)).trans (hP5All (336, 80) (by simp [refillPresRanges])))
    · exact (hP7 (6800, 4672) (by simp [refillClampPresRanges])).trans
        ((hD6 6800 4672 (by omega) (by omega)).trans (hP5All (6800, 4672) (by simp [refillPresRanges])))
  · intro st7 hL7 hLt hSp7 hCnt7 hP7
    have hPresH7 : (st7.drop 4304).take 1632 = (st6.drop 4304).take 1632 :=
      hP7 (4304, 1632) (by simp [refillClampPresRanges])
    have hSub7 : ∀ o l, 4304 ≤ o → o + l ≤ 5936 → (st7.drop o).take l = (st6.drop o).take l := by
      intro o l hGe hLe
      have hE : ∀ xs : List (BitVec 8), (xs.drop o).take l = (((xs.drop 4304).take 1632).drop (o - 4304)).take l := by
        intro xs; rw [List.drop_take, List.drop_drop, List.take_take, show 4304 + (o - 4304) = o by omega, Nat.min_eq_left (by omega)]
      rw [hE st7, hE st6, hPresH7]
    refine hToB88 (clampSampled s0') (clampSampled s1') (clampSampled s2') h0' h1' h2' st7 hL7 hLt hSp7 hCnt7
      ((hSub7 4304 544 (by omega) (by omega)).trans hH0')
      ((hSub7 4848 544 (by omega) (by omega)).trans hH1')
      ((hSub7 5392 544 (by omega) (by omega)).trans hH2')
      hR0'.clamp hR1'.clamp hR2'.clamp ?_
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact (hP7 (0, 96) (by simp [refillClampPresRanges])).trans
        ((hD6 0 96 (by omega) (by omega)).trans (hP5All (0, 96) (by simp [refillPresRanges])))
    · exact (hP7 (336, 80) (by simp [refillClampPresRanges])).trans
        ((hD6 336 80 (by omega) (by omega)).trans (hP5All (336, 80) (by simp [refillPresRanges])))
    · exact (hP7 (6800, 4672) (by simp [refillClampPresRanges])).trans
        ((hD6 6800 4672 (by omega) (by omega)).trans (hP5All (6800, 4672) (by simp [refillPresRanges])))

private theorem step_b88_loop_aux
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r maxExtra : Nat} {seed rcBytes : List (BitVec 8)}
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hTerm0 : 256 ≤ (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (maxExtra + 3))).length)
    (hTerm1 : 256 ≤ (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (maxExtra + 3))).length)
    (hTerm2 : 256 ≤ (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (maxExtra + 3))).length) :
    ∀ (fuel extraBlocks s0 s1 s2 : Nat) (h0 h1 h2 : List (BitVec 16)) (stack : List (BitVec 8)),
      maxExtra ≤ extraBlocks + fuel →
      stack.length = 16896 →
      (s0 < 256 ∨ s1 < 256 ∨ s2 < 256) →
      KnownOk (ab 0) stack (b88Spills
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 0))
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 1))
        (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 2))) →
      KnownOk (ab 0) stack (clampedCountsKnown s0 s1 s2) →
      (stack.drop 4304).take 544 = packHalfwordsLE h0 →
      (stack.drop 4848).take 544 = packHalfwordsLE h1 →
      (stack.drop 5392).take 544 = packHalfwordsLE h2 →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extraBlocks + 3))) s0 h0 →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extraBlocks + 3))) s1 h1 →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extraBlocks + 3))) s2 h2 →
      (∀ (extra' : Nat) (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
        stack'.length = 16896 →
        (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
        (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
        (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
        RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra' + 3))) 256 h0' →
        RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra' + 3))) 256 h1' →
        RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra' + 3))) 256 h2' →
        (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
          (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
          ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r
          (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 0))
          (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 1))
          (keccakPermuteN (extraBlocks + 2) (Encaps1SampleBase.sAbs seed r 2))).map (SymVal.eval fun _ => ab 0))
        rs [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes] arm64BufRawSem := by
  intro fuel
  induction fuel with
  | zero =>
    intro extraBlocks s0 s1 s2 h0 h1 h2 stack hLe _ hLt _ _ _ _ _ hI0 hI1 hI2 _
    have hG0 := Nat.le_trans hTerm0 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : maxExtra + 3 ≤ extraBlocks + 3))
    have hG1 := Nat.le_trans hTerm1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : maxExtra + 3 ≤ extraBlocks + 3))
    have hG2 := Nat.le_trans hTerm2 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : maxExtra + 3 ≤ extraBlocks + 3))
    rcases hLt with h | h | h
    · exact absurd ((hI0.lt256_iff).mp h) (by omega)
    · exact absurd ((hI1.lt256_iff).mp h) (by omega)
    · exact absurd ((hI2.lt256_iff).mp h) (by omega)
  | succ fuel' ih =>
    intro extraBlocks s0 s1 s2 h0 h1 h2 stack hLe hLen hLt hSp hCnt hH0 hH1 hH2 hI0 hI1 hI2 hExit
    refine step_b88_iter hRcLen hRcAll hLen hSp hCnt hH0 hH1 hH2 hI0 hI1 hI2
      (fun h0' h1' h2' st' hL' hH0' hH1' hH2' hI0' hI1' hI2' hP' =>
        hExit (extraBlocks + 1) h0' h1' h2' st' hL' hH0' hH1' hH2' hI0' hI1' hI2' hP')
      (fun s0' s1' s2' h0' h1' h2' st' hL' hLt' hSp' hCnt' hH0' hH1' hH2' hI0' hI1' hI2' hP' =>
        have ih' := ih (extraBlocks + 1) s0' s1' s2' h0' h1' h2' st' (by omega) hL' hLt'
        by
          rw [show extraBlocks + 1 + 2 = extraBlocks + 3 by omega,
              show extraBlocks + 1 + 3 = extraBlocks + 4 by omega] at ih'
          exact ih' hSp' hCnt' hH0' hH1' hH2' hI0' hI1' hI2'
            (fun ex2 h0'' h1'' h2'' st'' hL'' hH0'' hH1'' hH2'' hI0'' hI1'' hI2'' hP'' =>
              hExit ex2 h0'' h1'' h2'' st'' hL'' hH0'' hH1'' hH2'' hI0'' hI1'' hI2''
                (fun pr hpr => (hP'' pr hpr).trans (hP' pr hpr))))

private theorem packHalfwordsLE_replicate_zero (n : Nat) :
    packHalfwordsLE (List.replicate n 0#16) = List.replicate (2 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold packHalfwordsLE at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rfl

private theorem step_b45_to_b5_or_b88
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {sA3 sB3 sC3 : KeccakState}
    {bs0 bs1 bs2 stack st1 : List (BitVec 8)} {extra : List BufCell}
    (hLen : st1.length = 16896)
    (hB0Len : bs0.length = 504) (hB1Len : bs1.length = 504) (hB2Len : bs2.length = 504)
    (hSp1 : KnownOk (ab 0) st1 (b88Spills sA3 sB3 sC3 ++ b83ExtraSpills sA3 sB3 sC3))
    (hSq0 : (st1.drop 2224).take 504 = bs0)
    (hSq1 : (st1.drop 2728).take 504 = bs1)
    (hSq2 : (st1.drop 3232).take 504 = bs2)
    (hHws0 : (stack.drop 4304).take 1632 = List.replicate 1632 0#8)
    (hCnt0 : KnownOk (ab 0) stack (clampedCountsKnown 0 0 0))
    (hP1 : ∀ pr ∈ initPresRanges, (st1.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2)
    (hToB5 : ∀ (h0' h1' h2' : List (BitVec 16)) (st3 : List (BitVec 8)),
      st3.length = 16896 →
      (st3.drop 4304).take 544 = packHalfwordsLE h0' →
      (st3.drop 4848).take 544 = packHalfwordsLE h1' →
      (st3.drop 5392).take 544 = packHalfwordsLE h2' →
      RejSlotClampedInv (parseRej12Candidates bs0) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates bs1) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates bs2) 256 h2' →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
        (st3.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full st3 :: extra) arm64BufRawSem)
    (hToB88 : ∀ (s0' s1' s2' : Nat) (h0' h1' h2' : List (BitVec 16)) (st3 : List (BitVec 8)),
      st3.length = 16896 →
      (s0' < 256 ∨ s1' < 256 ∨ s2' < 256) →
      KnownOk (ab 0) st3 (b88Spills sA3 sB3 sC3) →
      KnownOk (ab 0) st3 (clampedCountsKnown s0' s1' s2') →
      (st3.drop 4304).take 544 = packHalfwordsLE h0' →
      (st3.drop 4848).take 544 = packHalfwordsLE h1' →
      (st3.drop 5392).take 544 = packHalfwordsLE h2' →
      RejSlotClampedInv (parseRej12Candidates bs0) s0' h0' →
      RejSlotClampedInv (parseRej12Candidates bs1) s1' h1' →
      RejSlotClampedInv (parseRej12Candidates bs2) s2' h2' →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
        (st3.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 88
        ((b88Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0)) rs (.init (ab 0) .full st3 :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 45
      ((b45Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full st1 :: extra) arm64BufRawSem := by
  have hZero544 : packHalfwordsLE (List.replicate 272 0#16) = List.replicate 544 0#8 :=
    (packHalfwordsLE_replicate_zero 272).trans (congrArg (fun n => List.replicate n 0#8) (by decide : 2 * 272 = 544))
  have hPresH1 : (st1.drop 4304).take 1632 = List.replicate 1632 0#8 :=
    (hP1 (4304, 1632) (by simp [initPresRanges])).trans hHws0
  have hPresC1 : (st1.drop 12480).take 24 = (stack.drop 12480).take 24 :=
    hP1 (12480, 24) (by simp [initPresRanges])
  have hSubSlice : ∀ (xs ys : List (BitVec 8)) (base len o l : Nat), base ≤ o → o + l ≤ base + len →
      (xs.drop base).take len = (ys.drop base).take len →
      (xs.drop o).take l = (ys.drop o).take l := by
    intro xs ys base len o l hGe hLe hEq
    have hE : ∀ zs : List (BitVec 8), (zs.drop o).take l = (((zs.drop base).take len).drop (o - base)).take l := by
      intro zs; rw [List.drop_take, List.drop_drop, List.take_take, show base + (o - base) = o by omega, Nat.min_eq_left (by omega)]
    rw [hE xs, hE ys, hEq]
  have hRep544 : ∀ o, 4304 ≤ o → o + 544 ≤ 5936 → (st1.drop o).take 544 = packHalfwordsLE (List.replicate 272 0#16) := by
    intro o hGe hLe
    rw [hZero544]
    have hE : (st1.drop o).take 544 = (((st1.drop 4304).take 1632).drop (o - 4304)).take 544 := by
      rw [List.drop_take, List.drop_drop, List.take_take, show 4304 + (o - 4304) = o by omega, Nat.min_eq_left (by omega)]
    rw [hE, hPresH1, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hB45Split : (b45Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) =
      (b45Pre27Sym rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) ++ [.int .w64 0#64] ++
      (b45Mid6Sym sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) ++ [.int .w64 (ab 0 + 2235#64)] := by
    simp only [b45Sargs, List.map_append, List.map_cons, List.map_nil, SymVal.eval]
  rw [hB45Split]
  refine rejSlotLoop_init_ok rfl rfl rfl rfl rfl hB0Len hB1Len hB2Len hLen hSq0 hSq1 hSq2
    (hRep544 4304 (by omega) (by omega)) (hRep544 4848 (by omega) (by omega)) (hRep544 5392 (by omega) (by omega))
    ((hSubSlice st1 stack 12480 24 12480 8 (by omega) (by omega) hPresC1).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt0 (12480, .w64, .val (.int .w64 0#64)) (by simp [clampedCountsKnown])).2.2))
    ((hSubSlice st1 stack 12480 24 12488 8 (by omega) (by omega) hPresC1).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt0 (12488, .w64, .val (.int .w64 0#64)) (by simp [clampedCountsKnown])).2.2))
    ((hSubSlice st1 stack 12480 24 12496 8 (by omega) (by omega) hPresC1).trans
      (by simpa [SymVal.eval, val_encodeLE_w64_eq] using (hCnt0 (12496, .w64, .val (.int .w64 0#64)) (by simp [clampedCountsKnown])).2.2))
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejSlotClampedInv_init.1
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejSlotClampedInv_init.1
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejSlotClampedInv_init.1 ?_
  intro s0' s1' s2' h0' h1' h2' st2 hL2 hD2 hH0' hH1' hH2' hS0' hS1' hS2' hR0' hR1' hR2'
  simp only [List.nil_append] at hR0' hR1' hR2'
  have hB83Eq : (b45Pre27Sym rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) ++
      (b45Mid6Sym sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) =
      (b83Sargs rcPtr r sA3 sB3 sC3).map (SymVal.eval fun _ => ab 0) := by
    simp only [b83Sargs, List.map_append]
  rw [hB83Eq]
  have hSp2 : KnownOk (ab 0) st2 (b88Spills sA3 sB3 sC3 ++ b83ExtraSpills sA3 sB3 sC3) := by
    intro q hq
    have hQ := hSp1 q hq
    have hLt4304 : q.1 + q.2.1.bytes ≤ 4304 := by
      simp only [b88Spills, b83ExtraSpills, spill128, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      · rcases hp with rfl | rfl | rfl <;> (dsimp only; decide)
    refine ⟨hQ.1, hQ.2.1, (hD2 q.1 q.2.1.bytes (Or.inl hLt4304) (Or.inl (by omega))).trans hQ.2.2⟩
  have hCnt2 : KnownOk (ab 0) st2 (clampedCountsKnown s0' s1' s2') := by
    intro q hq; simp only [clampedCountsKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS0'⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS1'⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hS2'⟩
  refine step_b83_to_b5_or_b88 (rejSlotRawInv_le_271 hR0') (rejSlotRawInv_le_271 hR1')
    (rejSlotRawInv_le_271 hR2') hL2 hSp2 hCnt2 ?_ ?_
  · intro st3 hL3 hC0 hC1 hC2 hP3
    have hPresH3 := hP3 (4304, 1632) (by simp [clampPresRanges])
    have hI0' := hR0'.clamp; rw [hC0] at hI0'
    have hI1' := hR1'.clamp; rw [hC1] at hI1'
    have hI2' := hR2'.clamp; rw [hC2] at hI2'
    refine hToB5 h0' h1' h2' st3 hL3
      ((hSubSlice st3 st2 4304 1632 4304 544 (by omega) (by omega) hPresH3).trans hH0')
      ((hSubSlice st3 st2 4304 1632 4848 544 (by omega) (by omega) hPresH3).trans hH1')
      ((hSubSlice st3 st2 4304 1632 5392 544 (by omega) (by omega) hPresH3).trans hH2')
      hI0' hI1' hI2' ?_
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact (hP3 (0, 96) (by simp [clampPresRanges])).trans
        ((hD2 0 96 (by omega) (by omega)).trans (hP1 (0, 96) (by simp [initPresRanges])))
    · exact (hP3 (336, 80) (by simp [clampPresRanges])).trans
        ((hD2 336 80 (by omega) (by omega)).trans (hP1 (336, 80) (by simp [initPresRanges])))
    · exact (hP3 (6800, 4672) (by simp [clampPresRanges])).trans
        ((hD2 6800 4672 (by omega) (by omega)).trans (hP1 (6800, 4672) (by simp [initPresRanges])))
  · intro st3 hL3 hLt hSp3 hCnt3 hP3
    have hPresH3 := hP3 (4304, 1632) (by simp [clampPresRanges])
    refine hToB88 (clampSampled s0') (clampSampled s1') (clampSampled s2') h0' h1' h2' st3 hL3 hLt hSp3 hCnt3
      ((hSubSlice st3 st2 4304 1632 4304 544 (by omega) (by omega) hPresH3).trans hH0')
      ((hSubSlice st3 st2 4304 1632 4848 544 (by omega) (by omega) hPresH3).trans hH1')
      ((hSubSlice st3 st2 4304 1632 5392 544 (by omega) (by omega) hPresH3).trans hH2')
      hR0'.clamp hR1'.clamp hR2'.clamp ?_
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact (hP3 (0, 96) (by simp [clampPresRanges])).trans
        ((hD2 0 96 (by omega) (by omega)).trans (hP1 (0, 96) (by simp [initPresRanges])))
    · exact (hP3 (336, 80) (by simp [clampPresRanges])).trans
        ((hD2 336 80 (by omega) (by omega)).trans (hP1 (336, 80) (by simp [initPresRanges])))
    · exact (hP3 (6800, 4672) (by simp [clampPresRanges])).trans
        ((hD2 6800 4672 (by omega) (by omega)).trans (hP1 (6800, 4672) (by simp [initPresRanges])))

private theorem step_b8_post_to_b5
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {seed rcBytes stack : List (BitVec 8)}
    (hr : r < 3) (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hSeedLen : seed.length = 32) (hTerm : Shake128MatrixTerminates seed 3)
    (hLen : stack.length = 16896)
    (hConst : KnownOk (ab 0) stack (constKnown seed))
    (hHws0 : (stack.drop 4304).take 1632 = List.replicate 1632 0#8)
    (hCnt0 : KnownOk (ab 0) stack (clampedCountsKnown 0 0 0))
    (hExit : ∀ (extra' : Nat) (h0' h1' h2' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 16896 →
      (stack'.drop 4304).take 544 = packHalfwordsLE h0' →
      (stack'.drop 4848).take 544 = packHalfwordsLE h1' →
      (stack'.drop 5392).take 544 = packHalfwordsLE h2' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) (extra' + 3))) 256 h0' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) (extra' + 3))) 256 h1' →
      RejSlotClampedInv (parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) (extra' + 3))) 256 h2' →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 4672)] : List (Nat × Nat)),
        (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
        ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0)) rs [.init (ab 0) .full stack', .init rcPtr .discarded rcBytes] arm64BufRawSem) :
    BufFuncMReaches [.init (ab 0) .full stack, .init rcPtr .discarded rcBytes]
      (evalPromotedOps symAddr ab tls (b8PostOps.map .orig)
        ((b8Senv18 rcPtr r).map (SymVal.eval fun _ => ab 0)) rs
        fun env' rs' => evalPromotedTerm (.br 9 b8Args9) env' rs')
      (fun out m => match out with
        | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m arm64BufRawSem
        | .ret _ _ => False)
      arm64BufRawSem := by
  obtain ⟨e0, he0⟩ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hSeedLen hr (by decide : 0 < 3)
  obtain ⟨e1, he1⟩ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hSeedLen hr (by decide : 1 < 3)
  obtain ⟨e2, he2⟩ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.Shake128MatrixTerminates_seed_len32 hTerm hSeedLen hr (by decide : 2 < 3)
  let maxE := max (max e0 e1) e2
  have hT0 := Nat.le_trans he0 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : e0 + 3 ≤ maxE + 3))
  have hT1 := Nat.le_trans he1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : e1 + 3 ≤ maxE + 3))
  have hT2 := Nat.le_trans he2 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono (by omega : e2 + 3 ≤ maxE + 3))
  rw [show BitVec.ofNat 8 0 = 0#8 from rfl] at hT0
  rw [show BitVec.ofNat 8 1 = 1#8 from rfl] at hT1
  rw [show BitVec.ofNat 8 2 = 2#8 from rfl] at hT2
  refine step_b8_post_to_b45 hr hRcLen hRcAll hSeedLen hLen hConst ?_
  intro st1 hL1 hSp1 hSq0 hSq1 hSq2 hP1
  refine step_b45_to_b5_or_b88 hL1
    ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length _ 3).trans (by decide : 168 * 3 = 504))
    ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length _ 3).trans (by decide : 168 * 3 = 504))
    ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_length _ 3).trans (by decide : 168 * 3 = 504))
    hSp1 hSq0 hSq1 hSq2 hHws0 hCnt0 hP1 ?_ ?_
  · intro h0' h1' h2' st3 hL3 hH0' hH1' hH2' hI0' hI1' hI2' hP3
    have hEx0 := hExit 0 h0' h1' h2' st3 hL3
    simp only [Nat.zero_add] at hEx0
    exact hEx0 hH0' hH1' hH2' hI0' hI1' hI2' hP3
  · intro s0' s1' s2' h0' h1' h2' st3 hL3 hLt hSp3 hCnt3 hH0' hH1' hH2' hI0' hI1' hI2' hP3
    have hLoop0 := step_b88_loop_aux (symAddr := symAddr) (ab := ab) (tls := tls) (Stop := Stop)
      (rs := rs) (rcPtr := rcPtr) hRcLen hRcAll hT0 hT1 hT2 maxE 0 s0' s1' s2' h0' h1' h2' st3
      (by omega) hL3 hLt
    simp only [Nat.zero_add] at hLoop0
    exact hLoop0 hSp3 hCnt3 hH0' hH1' hH2' hI0' hI1' hI2'
      (fun ex' h0'' h1'' h2'' st4 hL4 hH0'' hH1'' hH2'' hI0'' hI1'' hI2'' hP4 =>
        hExit ex' h0'' h1'' h2'' st4 hL4 hH0'' hH1'' hH2'' hI0'' hI1'' hI2''
          (fun pr hpr => (hP4 pr hpr).trans (hP3 pr hpr)))

/-! ## 7. Row Copy (`b5..b7 → b8 | b143`), `b8` Memset Lifting, & Top-Level `encaps1V5_phase2_ok` -/

private def hwsChunks (base : Nat) (bs : List (BitVec 8)) (ks : List Nat) :
    List (Nat × MemW × SymVal) :=
  ks.map fun k => (base + 16 * k, .w128, .val (.v128 (word128OfBytesLE bs (16 * k))))

private def b6Sargs (rcPtr : BitVec 64) (r : Nat) (h1 : List (BitVec 8)) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
    .val (.v128 (word128OfBytesLE h1 (16 * 6))),
    .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    .ptr 0 (6864 + 1536 * r),
    .val (.v128 (word128OfBytesLE h1 (16 * 7))),
    .val (.bool (decide (r = 2))) ]

private def b7Sargs (rcPtr : BitVec 64) (r : Nat) (h2 : List (BitVec 8)) : List SymVal :=
  [ .ptr 0 16960, .val (.int .w64 rcPtr), .ptr 0 4304, .ptr 0 12480,
    .ptr 0 2488, .val (.int .w64 544#64), .ptr 0 14280, .ptr 0 14016,
    .val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ptr 0 14027, .val (.int .w64 256#64),
    .ptr 0 (6864 + 1536 * r),
    .val (.v128 (word128OfBytesLE h2 (16 * 13))),
    .val (.bool (decide (r = 2))) ]

private theorem knownOk_hwsChunks {ab0 : BitVec 64} {st bs : List (BitVec 8)}
    {base : Nat} {ks : List Nat}
    (hBs : bs.length = 512)
    (hBase : base + 512 ≤ 16896) (hKs : ∀ k ∈ ks, k < 32)
    (hSlice : (st.drop base).take 512 = bs) :
    KnownOk ab0 st (hwsChunks base bs ks) := by
  intro q hq
  simp only [hwsChunks, List.mem_map] at hq
  rcases hq with ⟨k, hk, rfl⟩
  have hk32 := hKs k hk
  refine ⟨by dsimp only [MemW.bytes]; omega, rfl, ?_⟩
  dsimp only [SymVal.eval]
  have hE : (st.drop (base + 16 * k)).take 16 = (((st.drop base).take 512).drop (16 * k)).take 16 := by
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  rw [hE, hSlice, chunk16_of_bytes bs k (by omega)]

private theorem chunk_of_knownOk_hwsChunks {ab0 : BitVec 64} {st bs : List (BitVec 8)}
    {dst k : Nat} {ks : List Nat} (hBs : bs.length = 512) (hk32 : k < 32)
    (hk : k ∈ ks) (hK : KnownOk ab0 st (hwsChunks dst bs ks)) :
    (st.drop (dst + 16 * k)).take 16 = (bs.drop (16 * k)).take 16 := by
  have hMem : (dst + 16 * k, .w128, .val (.v128 (word128OfBytesLE bs (16 * k)))) ∈ hwsChunks dst bs ks :=
    List.mem_map.mpr ⟨k, hk, rfl⟩
  have hEq := (hK _ hMem).2.2
  dsimp only [SymVal.eval] at hEq
  rw [hEq, ← chunk16_of_bytes bs k (by omega)]

private theorem extract_512_from_chunks32 {st bs : List (BitVec 8)} {dst : Nat}
    (hBs : bs.length = 512)
    (hChunks : ∀ k < 32, (st.drop (dst + 16 * k)).take 16 = (bs.drop (16 * k)).take 16) :
    (st.drop dst).take 512 = bs := by
  have hAux : ∀ n ≤ 32, (st.drop dst).take (16 * n) = bs.take (16 * n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hChunks n (by omega)
      have hCat : (st.drop dst).take (16 * n + 16) =
          (st.drop dst).take (16 * n) ++ (st.drop (dst + 16 * n)).take 16 := by
        rw [List.take_add, List.drop_drop]
      have hCatB : bs.take (16 * n + 16) = bs.take (16 * n) ++ (bs.drop (16 * n)).take 16 := by
        rw [List.take_add]
      rw [show 16 * (n + 1) = 16 * n + 16 by omega, hCat, hCatB, h1, h2]
  have h32 := hAux 32 (Nat.le_refl 32)
  have hR : bs.take (16 * 32) = bs := by rw [show 16 * 32 = bs.length by omega, List.take_length]
  rw [hR] at h32; exact h32

private theorem slice_sub_eq {xs ys : List (BitVec 8)} {base len o l : Nat}
    (hGe : base ≤ o) (hLe : o + l ≤ base + len)
    (hEq : (xs.drop base).take len = (ys.drop base).take len) :
    (xs.drop o).take l = (ys.drop o).take l := by
  have hE : ∀ zs : List (BitVec 8),
      (zs.drop o).take l = (((zs.drop base).take len).drop (o - base)).take l := by
    intro zs
    rw [List.drop_take, List.drop_drop, List.take_take, show base + (o - base) = o by omega,
        Nat.min_eq_left (by omega)]
  rw [hE xs, hE ys, hEq]

private theorem step_b5_to_b6
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {h0 h1 stack : List (BitVec 8)} {extra : List BufCell}
    (hr : r < 3) (hLen : stack.length = 16896)
    (hK : KnownOk (ab 0) stack (hwsChunks 4304 h0 (List.range 32) ++ hwsChunks 4848 h1 (List.range 8)))
    (hCont : ∀ st1 : List (BitVec 8),
      st1.length = 16896 →
      KnownOk (ab 0) st1 (hwsChunks (6864 + 1536 * r) h0 (List.range 32) ++
                          hwsChunks (6864 + 1536 * r + 512) h1 (List.range 6)) →
      (∀ pr ∈ ([(0, 96), (336, 80), (4304, 1632), (6800, 64 + 1536 * r)] : List (Nat × Nat)),
        (st1.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 6
        ((b6Sargs rcPtr r h1).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full st1 :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
      ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · refine bufReaches_runPatchBrChainWith (blks := [5]) (nb := 6) (sargs' := b6Sargs rcPtr 0 h1)
      (target := hwsChunks 6864 h0 (List.range 32) ++ hwsChunks 7376 h1 (List.range 6))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 64)])
      hLen hK (fun _ h => by cases h) rfl
      (fun st1 hL1 hT1 _ hP1 => hCont st1 hL1 hT1 hP1)
  · refine bufReaches_runPatchBrChainWith (blks := [5]) (nb := 6) (sargs' := b6Sargs rcPtr 1 h1)
      (target := hwsChunks 8400 h0 (List.range 32) ++ hwsChunks 8912 h1 (List.range 6))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 1600)])
      hLen hK (fun _ h => by cases h) rfl
      (fun st1 hL1 hT1 _ hP1 => hCont st1 hL1 hT1 hP1)
  · refine bufReaches_runPatchBrChainWith (blks := [5]) (nb := 6) (sargs' := b6Sargs rcPtr 2 h1)
      (target := hwsChunks 9936 h0 (List.range 32) ++ hwsChunks 10448 h1 (List.range 6))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 3136)])
      hLen hK (fun _ h => by cases h) rfl
      (fun st1 hL1 hT1 _ hP1 => hCont st1 hL1 hT1 hP1)

private theorem step_b6_to_b7
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {h1 h2 st1 : List (BitVec 8)} {extra : List BufCell}
    (hr : r < 3) (hL1 : st1.length = 16896)
    (hK : KnownOk (ab 0) st1 (hwsChunks 4848 h1 ((List.range 24).map (· + 8)) ++
                              hwsChunks 5392 h2 (List.range 14)))
    (hCont : ∀ st2 : List (BitVec 8),
      st2.length = 16896 →
      KnownOk (ab 0) st2 (hwsChunks (6864 + 1536 * r + 512) h1 ((List.range 26).map (· + 6)) ++
                          hwsChunks (6864 + 1536 * r + 1024) h2 (List.range 13)) →
      (∀ pr ∈ ([(0, 96), (336, 80), (4304, 1632), (6800, 64 + 1536 * r + 608)] : List (Nat × Nat)),
        (st2.drop pr.1).take pr.2 = (st1.drop pr.1).take pr.2) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 7
        ((b7Sargs rcPtr r h2).map (SymVal.eval fun _ => ab 0))
        rs (.init (ab 0) .full st2 :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 6
      ((b6Sargs rcPtr r h1).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full st1 :: extra) arm64BufRawSem := by
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · refine bufReaches_runPatchBrChainWith (blks := [6]) (nb := 7) (sargs' := b7Sargs rcPtr 0 h2)
      (target := hwsChunks 7376 h1 ((List.range 26).map (· + 6)) ++ hwsChunks 7888 h2 (List.range 13))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 672)])
      hL1 hK (fun _ h => by cases h) rfl
      (fun st2 hL2 hT2 _ hP2 => hCont st2 hL2 hT2 hP2)
  · refine bufReaches_runPatchBrChainWith (blks := [6]) (nb := 7) (sargs' := b7Sargs rcPtr 1 h2)
      (target := hwsChunks 8912 h1 ((List.range 26).map (· + 6)) ++ hwsChunks 9424 h2 (List.range 13))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 2208)])
      hL1 hK (fun _ h => by cases h) rfl
      (fun st2 hL2 hT2 _ hP2 => hCont st2 hL2 hT2 hP2)
  · refine bufReaches_runPatchBrChainWith (blks := [6]) (nb := 7) (sargs' := b7Sargs rcPtr 2 h2)
      (target := hwsChunks 10448 h1 ((List.range 26).map (· + 6)) ++ hwsChunks 10960 h2 (List.range 13))
      (keep := []) (presRanges := [(0, 96), (336, 80), (4304, 1632), (6800, 3744)])
      hL1 hK (fun _ h => by cases h) rfl
      (fun st2 hL2 hT2 _ hP2 => hCont st2 hL2 hT2 hP2)

private theorem step_b7_to_next
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {h2 st2 : List (BitVec 8)} {extra : List BufCell}
    (hr : r < 3) (hL2 : st2.length = 16896)
    (hK : KnownOk (ab 0) st2 (hwsChunks 5392 h2 ((List.range 18).map (· + 14))))
    (hCont : ∀ st3 : List (BitVec 8),
      st3.length = 16896 →
      KnownOk (ab 0) st3 (hwsChunks (6864 + 1536 * r + 1024) h2 ((List.range 19).map (· + 13))) →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 64 + 1536 * r + 1232)] : List (Nat × Nat)),
        (st3.drop pr.1).take pr.2 = (st2.drop pr.1).take pr.2) →
      if r = 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 143
          (b143Args (ab 0)) rs (.init (ab 0) .full st3 :: extra) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 8
          ((b8Sargs rcPtr (r + 1)).map (SymVal.eval fun _ => ab 0))
          rs (.init (ab 0) .full st3 :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 7
      ((b7Sargs rcPtr r h2).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full st2 :: extra) arm64BufRawSem := by
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl
  · refine bufReaches_condBrWith (b := 7) (tb := 143) (eb := 8)
      (cv := .val (.bool false)) (tSargs := [.ptr 0 16960]) (eSargs := b8Sargs rcPtr 1)
      (target := hwsChunks 7888 h2 ((List.range 19).map (· + 13))) (keep := [])
      (presRanges := [(0, 96), (336, 80), (6800, 1296)]) (cond := false)
      hL2 hK (fun _ h => by cases h) rfl rfl ?_
    intro st3 hL3 hT3 _ hP3
    simpa using hCont st3 hL3 hT3 hP3
  · refine bufReaches_condBrWith (b := 7) (tb := 143) (eb := 8)
      (cv := .val (.bool false)) (tSargs := [.ptr 0 16960]) (eSargs := b8Sargs rcPtr 2)
      (target := hwsChunks 9424 h2 ((List.range 19).map (· + 13))) (keep := [])
      (presRanges := [(0, 96), (336, 80), (6800, 2832)]) (cond := false)
      hL2 hK (fun _ h => by cases h) rfl rfl ?_
    intro st3 hL3 hT3 _ hP3
    simpa using hCont st3 hL3 hT3 hP3
  · refine bufReaches_condBrWith (b := 7) (tb := 143) (eb := 8)
      (cv := .val (.bool true)) (tSargs := [.ptr 0 16960]) (eSargs := b8Sargs rcPtr 3)
      (target := hwsChunks 10960 h2 ((List.range 19).map (· + 13))) (keep := [])
      (presRanges := [(0, 96), (336, 80), (6800, 4368)]) (cond := true)
      hL2 hK (fun _ h => by cases h) rfl rfl ?_
    intro st3 hL3 hT3 _ hP3
    simpa [b143Args, SymVal.eval] using hCont st3 hL3 hT3 hP3

private theorem step_b5_to_next
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {rcPtr : BitVec 64} {r : Nat} {h0 h1 h2 stack : List (BitVec 8)} {extra : List BufCell}
    (hr : r < 3) (hLen : stack.length = 16896)
    (hL0 : h0.length = 512) (hL1 : h1.length = 512) (hL2 : h2.length = 512)
    (hS0 : (stack.drop 4304).take 512 = h0)
    (hS1 : (stack.drop 4848).take 512 = h1)
    (hS2 : (stack.drop 5392).take 512 = h2)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (stack'.drop (6864 + 1536 * r)).take 512 = h0 →
      (stack'.drop (6864 + 1536 * r + 512)).take 512 = h1 →
      (stack'.drop (6864 + 1536 * r + 1024)).take 512 = h2 →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 64 + 1536 * r)] : List (Nat × Nat)),
        (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      if r = 2 then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 143
          (b143Args (ab 0)) rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 8
          ((b8Sargs rcPtr (r + 1)).map (SymVal.eval fun _ => ab 0))
          rs (.init (ab 0) .full stack' :: extra) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 5
      ((b5Sargs rcPtr r).map (SymVal.eval fun _ => ab 0))
      rs (.init (ab 0) .full stack :: extra) arm64BufRawSem := by
  have hK5 : KnownOk (ab 0) stack (hwsChunks 4304 h0 (List.range 32) ++ hwsChunks 4848 h1 (List.range 8)) :=
    knownOk_append
      (knownOk_hwsChunks hL0 (by omega) (fun k hk => List.mem_range.mp hk) hS0)
      (knownOk_hwsChunks hL1 (by omega) (fun k hk => by have := List.mem_range.mp hk; omega) hS1)
  refine step_b5_to_b6 hr hLen hK5 ?_
  intro st1 hLen1 hT1 hP1
  obtain ⟨hT1_0, hT1_1⟩ := knownOk_append_elim hT1
  have hPresH1 : (st1.drop 4304).take 1632 = (stack.drop 4304).take 1632 :=
    hP1 (4304, 1632) (by simp)
  have hS1_1 : (st1.drop 4848).take 512 = h1 :=
    (slice_sub_eq (base := 4304) (len := 1632) (by omega) (by omega) hPresH1).trans hS1
  have hS2_1 : (st1.drop 5392).take 512 = h2 :=
    (slice_sub_eq (base := 4304) (len := 1632) (by omega) (by omega) hPresH1).trans hS2
  have hK6 : KnownOk (ab 0) st1 (hwsChunks 4848 h1 ((List.range 24).map (· + 8)) ++
                                  hwsChunks 5392 h2 (List.range 14)) :=
    knownOk_append
      (knownOk_hwsChunks hL1 (by omega) (fun k hk => by
        simp only [List.mem_map, List.mem_range] at hk; rcases hk with ⟨m, hm, rfl⟩; omega) hS1_1)
      (knownOk_hwsChunks hL2 (by omega) (fun k hk => by have := List.mem_range.mp hk; omega) hS2_1)
  refine step_b6_to_b7 hr hLen1 hK6 ?_
  intro st2 hLen2 hT2 hP2
  obtain ⟨hT2_1, hT2_2⟩ := knownOk_append_elim hT2
  have hPresH2 : (st2.drop 4304).take 1632 = (st1.drop 4304).take 1632 :=
    hP2 (4304, 1632) (by simp)
  have hS2_2 : (st2.drop 5392).take 512 = h2 :=
    (slice_sub_eq (base := 4304) (len := 1632) (by omega) (by omega) hPresH2).trans hS2_1
  have hK7 : KnownOk (ab 0) st2 (hwsChunks 5392 h2 ((List.range 18).map (· + 14))) :=
    knownOk_hwsChunks hL2 (by omega) (fun k hk => by
      simp only [List.mem_map, List.mem_range] at hk; rcases hk with ⟨m, hm, rfl⟩; omega) hS2_2
  refine step_b7_to_next hr hLen2 hK7 ?_
  intro st3 hLen3 hT3 hP3
  have hPres2 : (st2.drop 6800).take (64 + 1536 * r + 608) = (st1.drop 6800).take (64 + 1536 * r + 608) :=
    hP2 (6800, 64 + 1536 * r + 608) (by simp)
  have hPres3 : (st3.drop 6800).take (64 + 1536 * r + 1232) = (st2.drop 6800).take (64 + 1536 * r + 1232) :=
    hP3 (6800, 64 + 1536 * r + 1232) (by simp)
  have hOut0 : (st3.drop (6864 + 1536 * r)).take 512 = h0 := by
    refine extract_512_from_chunks32 hL0 fun k hk => ?_
    have hE32 := slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 1232) (o := 6864 + 1536 * r + 16 * k) (l := 16) (by omega) (by omega) hPres3
    have hE21 := slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 608) (o := 6864 + 1536 * r + 16 * k) (l := 16) (by omega) (by omega) hPres2
    exact (hE32.trans hE21).trans (chunk_of_knownOk_hwsChunks hL0 hk (List.mem_range.mpr hk) hT1_0)
  have hOut1 : (st3.drop (6864 + 1536 * r + 512)).take 512 = h1 := by
    refine extract_512_from_chunks32 hL1 fun k hk => ?_
    have hE32 := slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 1232) (o := 6864 + 1536 * r + 512 + 16 * k) (l := 16) (by omega) (by omega) hPres3
    by_cases h6 : k < 6
    · have hE21 := slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 608) (o := 6864 + 1536 * r + 512 + 16 * k) (l := 16) (by omega) (by omega) hPres2
      exact (hE32.trans hE21).trans (chunk_of_knownOk_hwsChunks hL1 hk (List.mem_range.mpr h6) hT1_1)
    · have hMem : k ∈ (List.range 26).map (· + 6) :=
        List.mem_map.mpr ⟨k - 6, List.mem_range.mpr (by omega), by omega⟩
      exact hE32.trans (chunk_of_knownOk_hwsChunks hL1 hk hMem hT2_1)
  have hOut2 : (st3.drop (6864 + 1536 * r + 1024)).take 512 = h2 := by
    refine extract_512_from_chunks32 hL2 fun k hk => ?_
    by_cases h13 : k < 13
    · have hE32 := slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 1232) (o := 6864 + 1536 * r + 1024 + 16 * k) (l := 16) (by omega) (by omega) hPres3
      exact hE32.trans (chunk_of_knownOk_hwsChunks hL2 hk (List.mem_range.mpr h13) hT2_2)
    · have hMem : k ∈ (List.range 19).map (· + 13) :=
        List.mem_map.mpr ⟨k - 13, List.mem_range.mpr (by omega), by omega⟩
      exact chunk_of_knownOk_hwsChunks hL2 hk hMem hT3
  refine hCont st3 hLen3 hOut0 hOut1 hOut2 ?_
  intro pr hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · exact (hP3 (0, 96) (by simp)).trans ((hP2 (0, 96) (by simp)).trans (hP1 (0, 96) (by simp)))
  · exact (hP3 (336, 80) (by simp)).trans ((hP2 (336, 80) (by simp)).trans (hP1 (336, 80) (by simp)))
  · exact (slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 1232) (by omega) (by omega) hPres3).trans
      ((slice_sub_eq (base := 6800) (len := 64 + 1536 * r + 608) (by omega) (by omega) hPres2).trans
        (hP1 (6800, 64 + 1536 * r) (by simp)))

private theorem parseRej12Candidates_lt_3329 {bs : List (BitVec 8)} {c : Nat}
    (hc : c ∈ CryptoGames.MLKEM.parseRej12Candidates bs) : c < 3329 := by
  unfold CryptoGames.MLKEM.parseRej12Candidates at hc
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨l, ⟨t, _, rfl⟩, hcl⟩
  simp only [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · split at h1 <;> simp_all [CryptoGames.MLKEM.mlkemQ]
  · split at h2 <;> simp_all [CryptoGames.MLKEM.mlkemQ]

private theorem rejSlot_exit_poly_spec_3328 {seed : List (BitVec 8)} {r j extra : Nat}
    {hws : List (BitVec 16)} (hseed : seed.length = 32) (hr : r < 3) (hj : j < 3)
    (hcl : RejSlotClampedInv
      (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3)))
      256 hws) :
    PolyBounded16 3328 (bytesToPoly16 ((packHalfwordsLE hws).take 512)) ∧
    PolyRepresents (bytesToPoly16 ((packHalfwordsLE hws).take 512))
      (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j zeroPoly) := by
  have hBase := Encaps1SampleRowCopy.rejSlot_exit_poly_spec hseed hr hj hcl
  refine ⟨?_, hBase.2⟩
  have hPoly := hcl.bytesToPoly16_take512 rfl
  have hLenCands : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3))).length :=
    hcl.eq256_iff.mp rfl
  rw [hPoly]
  refine ⟨by simp [Nat.min_eq_left hLenCands], fun k hk => ?_⟩
  have hk' : k < ((CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3))).take 256).length := by
    simp [Nat.min_eq_left hLenCands, hk]
  have hGet : ((((CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3))).take 256).toArray.map (BitVec.ofNat 16)).getD k 0#16) =
      BitVec.ofNat 16 (((CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 j]) (extra + 3))).take 256)[k]'hk') := by
    simp [Array.getD, hk, Nat.lt_of_lt_of_le hk hLenCands]
  rw [hGet]
  have hMem := List.mem_of_mem_take (List.getElem_mem hk')
  have hLt := parseRej12Candidates_lt_3329 hMem
  unfold BitVec.toInt
  simp only [BitVec.toNat_ofNat]
  split <;> omega

private def b8PrePatches : List (Nat × MemW × SymVal) :=
  [(12480, .w128, .val (.v128 0#128)), (12496, .w64, .val (.int .w64 0#64))]

private theorem stepPatchOps_b8Pre (rcPtr : BitVec 64) (r : Nat) (hr : r < 3) (orig : List (BitVec 8)) :
    stepPatchOps [] orig b8PreOps (b8Sargs rcPtr r).reverse [] =
      some ((b8Senv18 rcPtr r).tail, b8PrePatches) := by
  rw [stepPatchOps_orig_irrel (orig2 := [])]
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl <;> rfl

private theorem ptsTo_split_4304_5936 (base : BitVec 64) (st : List (BitVec 8))
    (hLen : st.length = 16896) :
    ptsTo base .full st =
      (ptsTo base .full (st.take 4304) ∗
       ptsTo (base + 4304#64) .full ((st.drop 4304).take 1632) ∗
       ptsTo (base + 5936#64) .full (st.drop 5936)) := by
  have h1 : st = st.take 4304 ++ st.drop 4304 := (List.take_append_drop 4304 st).symm
  have h2 : st.drop 4304 = (st.drop 4304).take 1632 ++ st.drop 5936 := by
    have h := (List.take_append_drop 1632 (st.drop 4304)).symm
    rwa [List.drop_drop] at h
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hLen])]
  have hL1 : (st.take 4304).length = 4304 := by simp [hLen]
  rw [hL1]
  conv_lhs => rw [h2]
  rw [ptsTo_append (by simp [hLen])]
  have hL2 : ((st.drop 4304).take 1632).length = 1632 := by simp [hLen]
  rw [hL2, BitVec.add_assoc]
  rfl

private theorem sep_pure_elim_r {P Q : SepProp} {φ : Prop} (h : φ → (P ⊢ Q)) :
    (P ∗ ⌜φ⌝) ⊢ Q :=
  AtomSep.Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem arm64WpFuncM_bind {α β : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {post : β → SepProp} {tailPost : List Val → SepProp}
    (m : FuncM α) (f : α → FuncM β) :
    arm64WpFuncM envCtx cfg onExit post tailPost (m.bind f) =
      arm64WpFuncM envCtx cfg onExit
        (fun a => arm64WpFuncM envCtx cfg onExit post tailPost (f a)) tailPost m :=
  ProofLib.Core.V5.wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) post tailPost m f

private theorem arm64WpFuncM_of_bufFuncMReaches {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    {F : SepProp} {post : α → SepProp} {tailPost : List Val → SepProp}
    (hReach : BufFuncMReaches m prog Q arm64BufRawSem)
    (hPost : ∀ a m', Q a m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post a) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit post tailPost prog :=
  ProofLib.Core.V5.wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach hPost

private theorem interpBufMem_two (a1 : BitVec 64) (dq1 : Dfrac) (b1 : List (BitVec 8))
    (a2 : BitVec 64) (dq2 : Dfrac) (b2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init a1 dq1 b1, .init a2 dq2 b2] =
      (ptsTo a1 dq1 b1 ∗ (ptsTo a2 dq2 b2 ∗ emp)) := rfl

private theorem step_row_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {r : Nat} {seed rcBytes stack : List (BitVec 8)} {F : SepProp}
    (hr : r < 3) (hMemset : Encaps1Memset1632Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSeedLen : seed.length = 32) (hTerm : Shake128MatrixTerminates seed 3)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hLen : stack.length = 16896)
    (hConst : KnownOk (ab 0) stack (constKnown seed))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      KnownOk (ab 0) stack' (constKnown seed) →
      (∀ j : Fin 3,
        PolyBounded16 3328 (bytesToPoly16 ((stack'.drop (6864 + 1536 * r + 512 * j.val)).take 512)) ∧
        PolyRepresents (bytesToPoly16 ((stack'.drop (6864 + 1536 * r + 512 * j.val)).take 512))
          (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j.val zeroPoly)) →
      (∀ pr ∈ ([(0, 96), (336, 80), (6800, 64 + 1536 * r)] : List (Nat × Nat)),
        (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2) →
      if r = 2 then
        (ptsTo (ab 0) .full stack' ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 143 (b143Args (ab 0)) []
      else
        (ptsTo (ab 0) .full stack' ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 8 ((b8Sargs (envCtx.symAddr 5) (r + 1)).map (SymVal.eval fun _ => ab 0)) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 8 ((b8Sargs (envCtx.symAddr 5) r).map (SymVal.eval fun _ => ab 0)) [] := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
  have hStepB8 : evalPromotedBlockStep (promoteFn mlkemV5Encaps1_l1 (keptAllocaPlan 16896))
      envCtx.symAddr ab cfg.tlsBase 8
      ((b8Sargs (envCtx.symAddr 5) r).map (SymVal.eval fun _ => ab 0)) [] =
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase
        (b8PreOps.map .orig ++ ([.orig (Op.call 1 1 [7, 9, 5])] ++ b8PostOps.map .orig))
        (((b8Sargs (envCtx.symAddr 5) r).reverse).map (SymVal.eval fun _ => ab 0)) []
        (fun env' rs' => evalPromotedTerm (.br 9 b8Args9) env' rs') := by
    obtain ⟨ps, hBlk8⟩ := blk_8_post_eq
    rw [evalPromotedBlockStep_of_eq mlkemV5Encaps1_l1 (keptAllocaPlan 16896) _ _ _ 8 hBlk8]
    simp only [promoteBlock, keptAllocaPlan, promoteOps_empty, List.map_append, List.map_cons,
               List.map_nil, List.append_assoc, List.map_reverse]
  rw [hStepB8, MlKemV5BufSim.evalPromotedOps_append_bind, arm64WpFuncM_bind]
  -- Step 1: b8PreOps (17 ops, zeroing 12480..12504) via bufFuncMReaches_of_stepPatchOps
  have hPreReach : BufFuncMReaches [.init (ab 0) .full stack, .init (envCtx.symAddr 5) .discarded rcBytes]
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (b8PreOps.map .orig)
        (((b8Sargs (envCtx.symAddr 5) r).reverse).map (SymVal.eval fun _ => ab 0)) []
        (fun e rs => .ret (e, rs)))
      (fun p m => p = (((b8Senv18 (envCtx.symAddr 5) r).tail).map (SymVal.eval fun _ => ab 0), []) ∧
                  m = [.init (ab 0) .full (applyPatches (ab 0) b8PrePatches stack),
                       .init (envCtx.symAddr 5) .discarded rcBytes])
      arm64BufRawSem := by
    have hApp : b8PreOps.map PromotedOp.orig = b8PreOps.map PromotedOp.orig ++ [] := (List.append_nil _).symm
    rw [hApp]
    exact bufFuncMReaches_of_stepPatchOps (ps := []) hLen (fun _ h => by cases h) (fun _ h => by cases h)
      (stepPatchOps_b8Pre (envCtx.symAddr 5) r hr stack)
      (BufFuncMReachesAux.ret ⟨rfl, rfl⟩)
  refine AtomSep.Entails.trans
    (by rw [interpBufMem_two]; sep_perm :
      (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack, .init (envCtx.symAddr 5) .discarded rcBytes] ∗ F))
    (arm64WpFuncM_of_bufFuncMReaches hPreReach ?_)
  intro p m' ⟨hpEq, hmEq⟩
  subst hpEq; subst hmEq
  -- Step 2: Op.call 1 1 [7, 9, 5] = memset(ab 0 + 4304, 0, 1632)
  let st1 := applyPatches (ab 0) b8PrePatches stack
  have hPreB : patchesBounded b8PrePatches := by
    intro q hq; simp only [b8PrePatches, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, rfl⟩
  have hL1 : st1.length = 16896 := applyPatches_len hLen hPreB
  have hPres0_12480 : (st1.drop 0).take 12480 = (stack.drop 0).take 12480 :=
    applyPatches_disjoint hLen hPreB rfl
  have hZero12480 : (st1.drop 12480).take 16 = leBytes128 0#128 := by
    simpa [SymVal.eval, val_encodeLE_w128_eq] using
      applyPatches_read_eq (ab0 := ab 0) (w := .w128) (off := 12480) (sv := .val (.v128 0#128)) hLen hPreB rfl
  have hZero12496 : (st1.drop 12496).take 8 = leBytes64 0#64 := by
    simpa [SymVal.eval, val_encodeLE_w64_eq] using
      applyPatches_read_eq (ab0 := ab 0) (w := .w64) (off := 12496) (sv := .val (.int .w64 0#64)) hLen hPreB rfl
  have hCallArgs : envGetList (((b8Senv18 (envCtx.symAddr 5) r).tail).map (SymVal.eval fun _ => ab 0)) [7, 9, 5] =
      [.int .w64 (ab 0 + 4304#64), .int .w64 0#64, .int .w64 1632#64] := by
    simp [b8Senv18, envGetList, envGet, SymVal.eval]
  simp only [List.singleton_append, evalPromotedOps]
  rw [hCallArgs]
  obtain ⟨spec, hCall, hPreM, hPostM⟩ := hMemset ((st1.drop 4304).take 1632) (by simp [hL1])
  have hDstBd : (ab 0 + 4304#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine arm64WpFuncM_call spec hCall
    (F := ptsTo (ab 0) .full (st1.take 4304) ∗ ptsTo (ab 0 + 5936#64) .full (st1.drop 5936) ∗
          ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ?_ ?_
  · refine AtomSep.Entails.trans
      (by rw [interpBufMem_two, ptsTo_split_4304_5936 (ab 0) st1 hL1]; sep_perm)
      (AtomSep.sepConj_mono_left _ (hPreM (ab 0 + 4304#64) hDstBd))
  · intro rets
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (hPostM (ab 0 + 4304#64) rets)) ?_
    refine AtomSep.Entails.trans
      (by sep_perm :
        ((ptsTo (ab 0) .full (st1.take 4304) ∗ ptsTo (ab 0 + 5936#64) .full (st1.drop 5936) ∗
          ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ∗
         (ptsTo (ab 0 + 4304#64) .full (List.replicate 1632 0#8) ∗ ⌜rets = [.int .w64 (ab 0 + 4304#64)]⌝)) ⊢
        ((ptsTo (ab 0) .full (st1.take 4304) ∗
          ptsTo (ab 0 + 4304#64) .full (List.replicate 1632 0#8) ∗
          ptsTo (ab 0 + 5936#64) .full (st1.drop 5936)) ∗
         ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ∗ ⌜rets = [.int .w64 (ab 0 + 4304#64)]⌝)
      (sep_pure_elim_r fun hRets => ?_)
    subst hRets
    let st2 := st1.take 4304 ++ List.replicate 1632 0#8 ++ st1.drop 5936
    have hL1T : (st1.take 4304).length = 4304 := by rw [List.length_take, hL1]; decide
    have hL1D : (st1.drop 5936).length = 10960 := by rw [List.length_drop, hL1]
    have hL2 : st2.length = 16896 := by
      dsimp only [st2]; rw [List.length_append, List.length_append, hL1T, List.length_replicate, hL1D]
    have hT2 : st2.take 4304 = st1.take 4304 := by
      dsimp only [st2]
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hM2 : (st2.drop 4304).take 1632 = List.replicate 1632 0#8 := by
      dsimp only [st2]
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          hL1T, Nat.sub_self, List.drop_zero,
          List.take_append_of_le_length (by rw [List.length_replicate]),
          List.take_of_length_le (by rw [List.length_replicate])]
    have hD2 : st2.drop 5936 = st1.drop 5936 := by
      dsimp only [st2]
      have hL12 : (st1.take 4304 ++ List.replicate 1632 0#8).length = 5936 := by
        rw [List.length_append, hL1T, List.length_replicate]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL12, Nat.sub_self, List.drop_zero]
    have hJoin2 : ptsTo (ab 0) .full st2 =
        (ptsTo (ab 0) .full (st1.take 4304) ∗
         ptsTo (ab 0 + 4304#64) .full (List.replicate 1632 0#8) ∗
         ptsTo (ab 0 + 5936#64) .full (st1.drop 5936)) := by
      have hSp := ptsTo_split_4304_5936 (ab 0) st2 hL2
      rwa [hT2, hM2, hD2] at hSp
    have hSt2Lo : ∀ o l, o + l ≤ 4304 → (st2.drop o).take l = (stack.drop o).take l := by
      intro o l hLe
      have h21 : (st2.drop o).take l = (st1.drop o).take l :=
        slice_sub_eq (base := 0) (len := 4304) (o := o) (l := l) (by omega) (by omega) (by simpa using hT2)
      exact h21.trans (slice_sub_eq (base := 0) (len := 12480) (o := o) (l := l) (by omega) (by omega) hPres0_12480)
    have hSt2Hi : ∀ o l, 5936 ≤ o → (st2.drop o).take l = (st1.drop o).take l := by
      intro o l hGe
      have hE : ∀ xs : List (BitVec 8), xs.drop o = (xs.drop 5936).drop (o - 5936) := by
        intro xs; rw [List.drop_drop, show 5936 + (o - 5936) = o by omega]
      rw [hE st2, hE st1, hD2]
    have hConst2 : KnownOk (ab 0) st2 (constKnown seed) := by
      intro q hq
      have hQ := hConst q hq
      have hLt : q.1 + q.2.1.bytes ≤ 4304 := by
        simp only [constKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      exact ⟨hQ.1, hQ.2.1, (hSt2Lo q.1 q.2.1.bytes hLt).trans hQ.2.2⟩
    have hHws2 : (st2.drop 4304).take 1632 = List.replicate 1632 0#8 := hM2
    have hCnt2 : KnownOk (ab 0) st2 (clampedCountsKnown 0 0 0) := by
      intro q hq
      simp only [clampedCountsKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · refine ⟨by decide, rfl, ?_⟩
        rw [hSt2Hi 12480 8 (by omega)]
        have hE : (st1.drop 12480).take 8 = ((st1.drop 12480).take 16).take 8 := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hE, hZero12480]; simp only [SymVal.eval, val_encodeLE_w64_eq]; decide
      · refine ⟨by decide, rfl, ?_⟩
        rw [hSt2Hi 12488 8 (by omega)]
        have hE : (st1.drop 12488).take 8 = (((st1.drop 12480).take 16).drop 8).take 8 := by
          rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
        rw [hE, hZero12480]; simp only [SymVal.eval, val_encodeLE_w64_eq]; decide
      · refine ⟨by decide, rfl, ?_⟩
        rw [hSt2Hi 12496 8 (by omega), hZero12496]
        simp [SymVal.eval, val_encodeLE_w64_eq]
    -- Step 3: b8PostOps..b7 -> b8 (r+1) | b143 via step_b8_post_to_b5 + step_b5_to_next
    let StopRow : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ stack' : List (BitVec 8),
        m' = [.init (ab 0) .full stack', .init (envCtx.symAddr 5) .discarded rcBytes] ∧
        out = (if r = 2 then .jump 143 (b143Args (ab 0)) []
               else .jump 8 ((b8Sargs (envCtx.symAddr 5) (r + 1)).map (SymVal.eval fun _ => ab 0)) []) ∧
        stack'.length = 16896 ∧
        KnownOk (ab 0) stack' (constKnown seed) ∧
        (∀ j : Fin 3,
          PolyBounded16 3328 (bytesToPoly16 ((stack'.drop (6864 + 1536 * r + 512 * j.val)).take 512)) ∧
          PolyRepresents (bytesToPoly16 ((stack'.drop (6864 + 1536 * r + 512 * j.val)).take 512))
            (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j.val zeroPoly)) ∧
        (∀ pr ∈ ([(0, 96), (336, 80), (6800, 64 + 1536 * r)] : List (Nat × Nat)),
          (stack'.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2)
    have hPostReach : BufFuncMReaches [.init (ab 0) .full st2, .init (envCtx.symAddr 5) .discarded rcBytes]
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (b8PostOps.map .orig)
          ((b8Senv18 (envCtx.symAddr 5) r).map (SymVal.eval fun _ => ab 0)) []
          (fun env' rs' => evalPromotedTerm (.br 9 b8Args9) env' rs'))
        (fun out m => match out with
          | .jump nb nvs nrs =>
              BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase StopRow nb nvs nrs m arm64BufRawSem
          | .ret _ _ => False)
        arm64BufRawSem := by
      refine step_b8_post_to_b5 hr hRcLen hRcAll hSeedLen hTerm hL2 hConst2 hHws2 hCnt2 ?_
      intro ex' h0' h1' h2' st3 hL3 hH0' hH1' hH2' hI0' hI1' hI2' hP3
      have hLenH0 : (packHalfwordsLE h0').length = 544 := by
        have h := congrArg List.length hH0'; rw [List.length_take, List.length_drop, hL3] at h; exact h.symm
      have hLenH1 : (packHalfwordsLE h1').length = 544 := by
        have h := congrArg List.length hH1'; rw [List.length_take, List.length_drop, hL3] at h; exact h.symm
      have hLenH2 : (packHalfwordsLE h2').length = 544 := by
        have h := congrArg List.length hH2'; rw [List.length_take, List.length_drop, hL3] at h; exact h.symm
      have hTake512 : ∀ (off : Nat) (hws : List (BitVec 16)),
          (st3.drop off).take 544 = packHalfwordsLE hws →
          (st3.drop off).take 512 = (packHalfwordsLE hws).take 512 := by
        intro off hws hEq
        have hE : (st3.drop off).take 512 = ((st3.drop off).take 544).take 512 := by
          rw [List.take_take]; rfl
        rw [hE, hEq]
      refine step_b5_to_next hr hL3
        (by simp [hLenH0]) (by simp [hLenH1]) (by simp [hLenH2])
        (hTake512 4304 h0' hH0') (hTake512 4848 h1' hH1') (hTake512 5392 h2' hH2') ?_
      intro st4 hL4 hRow0 hRow1 hRow2 hP4
      have hPAll : ∀ pr ∈ ([(0, 96), (336, 80), (6800, 64 + 1536 * r)] : List (Nat × Nat)),
          (st4.drop pr.1).take pr.2 = (stack.drop pr.1).take pr.2 := by
        intro pr hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · exact (hP4 (0, 96) (by simp)).trans ((hP3 (0, 96) (by simp)).trans (hSt2Lo 0 96 (by omega)))
        · exact (hP4 (336, 80) (by simp)).trans ((hP3 (336, 80) (by simp)).trans (hSt2Lo 336 80 (by omega)))
        · exact (hP4 (6800, 64 + 1536 * r) (by simp)).trans
            ((slice_sub_eq (base := 6800) (len := 4672) (by omega) (by omega) (hP3 (6800, 4672) (by simp))).trans
              ((hSt2Hi 6800 (64 + 1536 * r) (by omega)).trans
                (slice_sub_eq (base := 0) (len := 12480) (by omega) (by omega) hPres0_12480)))
      have hConst4 : KnownOk (ab 0) st4 (constKnown seed) := by
        intro q hq
        have hQ := hConst q hq
        refine ⟨hQ.1, hQ.2.1, ?_⟩
        simp only [constKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) (hPAll (0, 96) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) (hPAll (0, 96) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) (hPAll (0, 96) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) (hPAll (0, 96) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 336) (len := 80) (by omega) (by omega) (hPAll (336, 80) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 336) (len := 80) (by omega) (by omega) (hPAll (336, 80) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 336) (len := 80) (by omega) (by omega) (hPAll (336, 80) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 336) (len := 80) (by omega) (by omega) (hPAll (336, 80) (by simp))).trans hQ.2.2
        · dsimp only [MemW.bytes]; exact (slice_sub_eq (base := 336) (len := 80) (by omega) (by omega) (hPAll (336, 80) (by simp))).trans hQ.2.2
      have hPolys : ∀ j : Fin 3,
          PolyBounded16 3328 (bytesToPoly16 ((st4.drop (6864 + 1536 * r + 512 * j.val)).take 512)) ∧
          PolyRepresents (bytesToPoly16 ((st4.drop (6864 + 1536 * r + 512 * j.val)).take 512))
            (((sampleMatrixWith sampleNtt 3 seed false).getD r #[]).getD j.val zeroPoly) := by
        intro ⟨j, hj⟩
        have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj3 with rfl | rfl | rfl
        · simpa [hRow0] using rejSlot_exit_poly_spec_3328 hSeedLen hr (by omega : 0 < 3) hI0'
        · simpa [hRow1] using rejSlot_exit_poly_spec_3328 hSeedLen hr (by omega : 1 < 3) hI1'
        · simpa [hRow2] using rejSlot_exit_poly_spec_3328 hSeedLen hr (by omega : 2 < 3) hI2'
      by_cases hr2 : r = 2
      · simp only [hr2, ↓reduceIte]
        exact BufReaches.done _ _ _ _ ⟨st4, rfl, by simp [hr2], hL4, hConst4, hPolys, hPAll⟩
      · simp only [hr2, ↓reduceIte]
        exact BufReaches.done _ _ _ _ ⟨st4, rfl, by simp [hr2], hL4, hConst4, hPolys, hPAll⟩
    have hEnv18 : [.int .w64 (ab 0 + 4304#64)].reverse ++
        ((b8Senv18 (envCtx.symAddr 5) r).tail).map (SymVal.eval fun _ => ab 0) =
        (b8Senv18 (envCtx.symAddr 5) r).map (SymVal.eval fun _ => ab 0) := by
      simp [b8Senv18, SymVal.eval]
    rw [hEnv18]
    refine AtomSep.Entails.trans
      (by rw [← hJoin2, interpBufMem_two]; sep_perm :
        ((ptsTo (ab 0) .full (st1.take 4304) ∗
          ptsTo (ab 0 + 4304#64) .full (List.replicate 1632 0#8) ∗
          ptsTo (ab 0 + 5936#64) .full (st1.drop 5936)) ∗
         ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st2, .init (envCtx.symAddr 5) .discarded rcBytes] ∗ F))
      (arm64WpFuncM_of_bufFuncMReaches hPostReach ?_)
    intro out m2 hOut
    cases out with
    | ret _ _ => exact False.elim hOut
    | jump nb nvs nrs =>
      refine arm64WpPromotedBlock_of_bufReaches encaps1V5_keptPlan_valid (bufReaches_keptAllocaPlan hOut) ?_ ?_
      · intro nb' nvs' nrs' m3 hStop
        rcases hStop with ⟨st4, rfl, hOutEq, hL4, hConst4, hPolys, hPAll⟩
        have hCont4 := hCont st4 hL4 hConst4 hPolys hPAll
        by_cases hr2 : r = 2
        · simp only [hr2, ↓reduceIte] at hOutEq hCont4
          cases hOutEq
          exact AtomSep.Entails.trans (by rw [interpBufMem_two]; sep_perm) hCont4
        · simp only [hr2, ↓reduceIte] at hOutEq hCont4
          cases hOutEq
          exact AtomSep.Entails.trans (by rw [interpBufMem_two]; sep_perm) hCont4
      · intro _ _ _ hStop
        rcases hStop with ⟨_, _, hOutEq, _⟩
        split at hOutEq <;> cases hOutEq

/-- Phase 2 of `mlkem768::incremental::encapsulate1_serialized` (`b8`, `b9..b142`, `b5..b7` → `b143`)
    under `keptAllocaPlan 16896`: computes all 9 entries of the 3×3 matrix `A^T` at `stack[0x1ad0..0x2cd0)`
    using inlined NEON Keccak-f[1600] + rejection sampling, preserves saved arguments and `(ss, coins)`,
    and hands off to block `143` with `b143Args (ab 0)` and `Encaps1Phase2Stack`. -/
theorem encaps1V5_phase2_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {sretPtr randPtr esPtr esLen ssPtr : BitVec 64}
    {hdr64 randBytes rcBytes stack : List (BitVec 8)} {F : SepProp}
    (hMemset : Encaps1Memset1632Ok envCtx)
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hHdr : hdr64.length = 64)
    (hTerm : Shake128MatrixTerminates (hdr64.take 32) 3)
    (hRcLen : rcBytes.length = 192)
    (hRcAll : ∀ i < 24, (rcBytes.drop (8 * i)).take 8 = leBytes64 (keccakRoundConstants.getD i 0#64))
    (hP1 : Encaps1Phase1Stack (ab 0) sretPtr randPtr esPtr esLen ssPtr hdr64 randBytes
             encaps1SampleRo0Bytes encaps1SampleRo10Bytes encaps1SampleRo20Bytes stack)
    (hCont : ∀ stack' : List (BitVec 8),
      Encaps1Phase2Stack (ab 0) sretPtr randPtr esPtr esLen ssPtr hdr64 randBytes stack' →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 143 (b143Args (ab 0)) []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (envCtx.symAddr 5) .discarded rcBytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 8 (b8Args (ab 0) (envCtx.symAddr 5)) [] := by
  have hSeedLen : (hdr64.take 32).length = 32 := by simp [hHdr]
  have hConst0 : KnownOk (ab 0) stack (constKnown (hdr64.take 32)) := by
    intro q hq
    simp only [constKnown, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hP1.ptrDc8_eq⟩
    · exact ⟨by decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo20Bytes] using hP1.ro20_eq⟩
    · exact ⟨by decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo10Bytes] using hP1.ro10_eq⟩
    · exact ⟨by decide, rfl, by simpa [SymVal.eval, val_encodeLE_w64_eq] using hP1.ptr8bb_eq⟩
    · exact ⟨by decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq, encaps1SampleRo0Bytes] using hP1.ro0_eq⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup3_eq⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup2_eq⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup1_eq⟩
    · exact ⟨by dsimp only; decide, rfl, by simpa [SymVal.eval, val_encodeLE_w128_eq] using hP1.seedDup0_eq⟩
  have hB8Entry : b8Args (ab 0) (envCtx.symAddr 5) =
      (b8Sargs (envCtx.symAddr 5) 0).map (SymVal.eval fun _ => ab 0) := rfl
  rw [hB8Entry]
  -- Row 0 -> Row 1
  refine step_row_ok (r := 0) (by decide) hMemset hab hSeedLen hTerm hRcLen hRcAll hP1.len hConst0 ?_
  intro st1 hL1 hC1 hRow0 hPres1
  simp only [show (0 : Nat) = 2 ↔ False by decide, ↓reduceIte]
  -- Row 1 -> Row 2
  refine step_row_ok (r := 1) (by decide) hMemset hab hSeedLen hTerm hRcLen hRcAll hL1 hC1 ?_
  intro st2 hL2 hC2 hRow1 hPres2
  simp only [show (1 : Nat) = 2 ↔ False by decide, ↓reduceIte]
  -- Row 2 -> b143
  refine step_row_ok (r := 2) (by decide) hMemset hab hSeedLen hTerm hRcLen hRcAll hL2 hC2 ?_
  intro st3 hL3 _ hRow2 hPres3
  simp only [↓reduceIte]
  have hP0_96 : (st3.drop 0).take 96 = (stack.drop 0).take 96 :=
    (hPres3 (0, 96) (by simp)).trans ((hPres2 (0, 96) (by simp)).trans (hPres1 (0, 96) (by simp)))
  have hP6800_64 : (st3.drop 6800).take 64 = (stack.drop 6800).take 64 :=
    (slice_sub_eq (base := 6800) (len := 3136) (by omega) (by omega) (hPres3 (6800, 3136) (by simp))).trans
      ((slice_sub_eq (base := 6800) (len := 1600) (by omega) (by omega) (hPres2 (6800, 1600) (by simp))).trans
        (hPres1 (6800, 64) (by simp)))
  have hRowAll : ∀ i j : Fin 3,
      PolyBounded16 3328 (bytesToPoly16 ((st3.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512)) ∧
      PolyRepresents (bytesToPoly16 ((st3.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512))
        (((sampleMatrixWith sampleNtt 3 (hdr64.take 32) false).getD i.val #[]).getD j.val zeroPoly) := by
    intro ⟨i, hi⟩ j
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · have hEq : (st3.drop (0x1ad0 + 1536 * 0 + 512 * j.val)).take 512 =
          (st1.drop (6864 + 1536 * 0 + 512 * j.val)).take 512 :=
        (slice_sub_eq (base := 6800) (len := 3136) (by omega) (by omega) (hPres3 (6800, 3136) (by simp))).trans
          (slice_sub_eq (base := 6800) (len := 1600) (by omega) (by omega) (hPres2 (6800, 1600) (by simp)))
      rw [hEq]; exact hRow0 j
    · have hEq : (st3.drop (0x1ad0 + 1536 * 1 + 512 * j.val)).take 512 =
          (st2.drop (6864 + 1536 * 1 + 512 * j.val)).take 512 :=
        slice_sub_eq (base := 6800) (len := 3136) (by omega) (by omega) (hPres3 (6800, 3136) (by simp))
      rw [hEq]; exact hRow1 j
    · exact hRow2 j
  refine hCont st3 ⟨hL3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i j => (hRowAll i j).1, fun i j => (hRowAll i j).2⟩
  · exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) hP0_96).trans hP1.ssPtr_eq
  · exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) hP0_96).trans hP1.sretPtr_eq
  · exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) hP0_96).trans hP1.randPtr_eq
  · exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) hP0_96).trans hP1.esPtr_eq
  · exact (slice_sub_eq (base := 0) (len := 96) (by omega) (by omega) hP0_96).trans hP1.esLen_eq
  · exact (slice_sub_eq (base := 6800) (len := 64) (by omega) (by omega) hP6800_64).trans hP1.ss_eq
  · exact (slice_sub_eq (base := 6800) (len := 64) (by omega) (by omega) hP6800_64).trans hP1.coins_eq

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample
