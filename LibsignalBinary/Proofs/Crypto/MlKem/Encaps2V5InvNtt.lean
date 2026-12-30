/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5Encaps2DecompShards.Meta -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
meta import Lean

/-!
# ProofLib V5 Phase 3: InvNTT Layers `len ∈ {8, 16, 32, 64, 128}` + Final Barrett + `memcpy` #4

Verifies straight-line blocks `b27..b50` and `b51` (`1,560` instructions, zero branches, zero loops,
one `memcpy(ab 0 + 0xd70, ab 0 + 0xb70, 512)` call at `b51` op `#27`) of
`GeneratedLean.VDec.MlKemV5Encaps2Decomp.mlkemV5Encaps2_l1` using `MlKemV5BufSim.stepMlKemOps`
with per-block algebraic folding via `Encaps2InvNttPure` (`st0 → st1 → st2 → st3 → st4 → st5 → stOut`).

Exports:
- `encaps2_v5_b27_to_b51_after_memcpy_s2` / `encaps2_v5_b27_to_b51_after_memcpy` (seam right after
  `b51`'s `Op.call 1 1` at `b51.ops.drop 28`)
- `encaps2_v5_b27_to_b52` (full handoff into `b52` with 11 clean entry arguments)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5InvNtt

public section

open AtomSep (
  SepProp Entails emp ptsTo pure_true sepConj_emp emp_sepConj ptsTo_append
  pure_elim sepImp_elim sepImp_intro
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open AsmCore.Process (ProcessOutcome)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 vec128ToPoly16 polyVec128_vec128ToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdMla8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h_eq_mla)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  poly16ToBytes poly16ToBytes_length word128_eq_polyVec128 polyVec128_bytesToPoly16_poly16ToBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 st1 st2 st3 st4 st5 stOut polyVec128_eq_st0 fold_stOut stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBufsMatch symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim
  symBufsMatch_nil_elim symEnvGet lookupNat stepMlKemOps
  bufReaches_br_of_stepMlKemOps bufFuncMReaches_of_stepMlKemOps
)
open GeneratedLean.VDec.MlKemV5Encaps2Decomp (mlkemV5Encaps2_l1)

/-! ## 1. Pure Constant, Chunk, & `Poly16` Byte-Slice Bridges -/

private theorem const128_eq_dup_182 : 945012447998944081030505509309251766#128 = dup8x16 (BitVec.ofNat 16 182) := by decide
private theorem const128_eq_dup_202 : 1048859969757069804220670949892686026#128 = dup8x16 (BitVec.ofNat 16 202) := by decide
private theorem const128_eq_dup_1024 : 5316993114016037027336470557871834112#128 = dup8x16 1024#16 := by decide
private theorem const128_eq_dup_62207 : 323002139300386343124531078118684750591#128 = dup8x16 0xf2ff#16 := by decide
private theorem const128_eq_dup_65331 : 339223122199005581086834919937817182003#128 = dup8x16 (BitVec.ofNat 16 65331) := by decide
private theorem const128_eq_dup_65365 : 339399662985994394816258201186809020245#128 = dup8x16 (BitVec.ofNat 16 65365) := by decide
private theorem const128_eq_dup_65406 : 339612550405598552548798040340005060478#128 = dup8x16 (BitVec.ofNat 16 65406) := by decide
private theorem bv16_ofNat_3329 : BitVec.ofNat 16 3329 = 3329#16 := rfl
private theorem bv16_ofNat_20159 : BitVec.ofNat 16 20159 = 20159#16 := rfl

private theorem list_take_16_eq_encodeLE_word128 (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE bs off)) := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w128, AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice h]; rfl

private theorem poly16ToBytes_chunk16 (p : Poly16) (j : Nat) (hj : j < 32) :
    ((poly16ToBytes p).drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (st0 p j)) := by
  have hLen := poly16ToBytes_length p
  rw [list_take_16_eq_encodeLE_word128 _ _ (by omega)]
  have hW := word128_eq_polyVec128 (poly16ToBytes p) ⟨j, hj⟩
  rw [polyVec128_bytesToPoly16_poly16ToBytes, polyVec128_eq_st0 p j hj] at hW; rw [hW]

private theorem slice_eq_of_chunks16 {bs1 bs2 : List (BitVec 8)} (a n : Nat)
    (h1 : 16 * (a + n) ≤ bs1.length) (h2 : 16 * (a + n) ≤ bs2.length)
    (hChunk : ∀ j < n, (bs1.drop (16 * (a + j))).take 16 = (bs2.drop (16 * (a + j))).take 16) :
    (bs1.drop (16 * a)).take (16 * n) = (bs2.drop (16 * a)).take (16 * n) := by
  induction n generalizing a with
  | zero => simp
  | succ m ih =>
      rw [show 16 * (m + 1) = 16 + 16 * m by omega, List.take_add, List.take_add, List.drop_drop, List.drop_drop]
      have hHead := hChunk 0 (by omega); simp only [Nat.add_zero] at hHead; rw [hHead]
      congr 1; rw [show 16 * a + 16 = 16 * (a + 1) by omega]
      exact ih (a + 1) (by omega) (by omega) fun j hj => by
        simpa [show a + (j + 1) = a + 1 + j by omega] using hChunk (j + 1) (by omega)

private theorem slice512_eq_poly16ToBytes_of_chunks {bs : List (BitVec 8)} {off : Nat} {vecs : Nat → BitVec 128}
    (hLen : off + 512 ≤ bs.length)
    (hChunks : ∀ j < 32, (bs.drop (off + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (vecs j))) :
    (bs.drop off).take 512 = poly16ToBytes (vec128ToPoly16 (fun i => vecs i.val)) := by
  have hpLen := poly16ToBytes_length (vec128ToPoly16 (fun i => vecs i.val))
  have hMain := slice_eq_of_chunks16 (bs1 := bs.drop off) (bs2 := poly16ToBytes (vec128ToPoly16 (fun i => vecs i.val)))
    0 32 (by simp; omega) (by omega) fun j hj => by
      simp only [Nat.zero_add, List.drop_drop]
      rw [hChunks j hj, poly16ToBytes_chunk16 _ j hj, ← polyVec128_eq_st0 _ j hj, polyVec128_vec128ToPoly16]
  simp only [Nat.mul_zero, List.drop_zero, show (16 * 32 : Nat) = 512 from rfl] at hMain
  rw [List.take_of_length_le (by omega : (poly16ToBytes (vec128ToPoly16 fun i => vecs ↑i)).length ≤ 512)] at hMain
  exact hMain

private theorem poly16ToBytes_stOut_eq_neonInvNtt {dot : Poly16} (hdot : dot.size = 256) :
    let s2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1
    poly16ToBytes (vec128ToPoly16 (fun i => stOut s2 i.val)) = poly16ToBytes (neonInvNttMontgomery16 dot) := by
  dsimp only
  have hL1 := poly16ToBytes_length (vec128ToPoly16 fun i => stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 i.val)
  have hL2 := poly16ToBytes_length (neonInvNttMontgomery16 dot)
  have hMain := slice_eq_of_chunks16
    (bs1 := poly16ToBytes (vec128ToPoly16 fun i => stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 i.val))
    (bs2 := poly16ToBytes (neonInvNttMontgomery16 dot)) 0 32 (by omega) (by omega) fun j hj => by
      simp only [Nat.zero_add]
      rw [poly16ToBytes_chunk16 _ j hj, poly16ToBytes_chunk16 _ j hj, ← polyVec128_eq_st0 _ j hj,
        ← polyVec128_eq_st0 _ j hj, polyVec128_vec128ToPoly16, stOut_eq_inv_polyVec128 hdot j hj]
  simp only [Nat.mul_zero, List.drop_zero, show (16 * 32 : Nat) = 512 from rfl] at hMain
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hMain

private def isPureMemRawOpB : Op → Bool
  | .pure _ _ | .load _ _ | .store _ _ _ | .isaRaw _ _ => true
  | _ => false

private theorem evalPromotedOps_append_bind {α : Type}
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ops1 : List Op) (ops2 : List PromotedOp) (hSimple : ops1.all isPureMemRawOpB = true)
    (env : List Val) (regs : RegEnv) (k : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (ops1.map .orig ++ ops2) env regs k =
    (evalPromotedOps symAddr ab tls (ops1.map .orig) env regs (fun e r => .ret (e, r))).bind
      (fun p => evalPromotedOps symAddr ab tls ops2 p.1 p.2 k) := by
  induction ops1 generalizing env regs with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hSimple
      cases op with
      | pure _ _ => exact ih hSimple.2 _ regs
      | load _ _ => simp only [List.map_cons, List.cons_append, evalPromotedOps, FuncM.bind]; congr 1; funext v; exact ih hSimple.2 (v :: env) regs
      | store _ _ _ => simp only [List.map_cons, List.cons_append, evalPromotedOps, FuncM.bind]; congr 1; funext _; exact ih hSimple.2 env regs
      | isaRaw _ _ => simp only [List.map_cons, List.cons_append, evalPromotedOps, FuncM.bind]; congr 1; funext outs; exact ih hSimple.2 (outs.reverse ++ env) regs
      | _ => simp [isPureMemRawOpB] at hSimple

/-! ## 2. Symbolic Block Stepper & Per-Block `Encaps2InvNttPure` Folder -/

private def invAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private theorem stepMlKemOps_append
    {ops1 ops2 : List Op} {senv senv1 senv2 : List SymVal} {sbufs sbufs1 sbufs2 : List SymBuf}
    (h1 : stepMlKemOps (fun _ => none) invAllocaMap ops1 senv sbufs = some (senv1, sbufs1))
    (h2 : stepMlKemOps (fun _ => none) invAllocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2)) :
    stepMlKemOps (fun _ => none) invAllocaMap (ops1 ++ ops2) senv sbufs = some (senv2, sbufs2) := by
  induction ops1 generalizing senv sbufs with
  | nil =>
      simp only [List.nil_append, stepMlKemOps, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
      rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons op rest ih =>
      simp only [List.cons_append, stepMlKemOps, Option.bind_eq_some_iff] at h1 ⊢
      rcases h1 with ⟨⟨senvMid, sbufsMid⟩, hOp, hRest⟩
      exact ⟨(senvMid, sbufsMid), hOp, ih hRest⟩

private theorem step_br_folded
    {Stop : StepOutcome → BufMem → Prop} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs sargsRaw sargs' senv' : List SymVal} {sb sbRaw sb' : SymBuf} {m : BufMem}
    (hBlk : mlkemV5Encaps2_l1.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBase : sb.base = ab 0)
    (hOps : stepMlKemOps (fun _ => none) invAllocaMap blk.ops sargs.reverse [sb] = some (senv', [sbRaw]))
    (hNextArgs : nextArgs.map (symEnvGet senv') = sargsRaw) (hArgs : sargsRaw = sargs') (hBuf : sbRaw = sb')
    (hMatch : SymBufsMatch [sb] m)
    (hNext : ∀ m', SymBufsMatch [sb'] m' →
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk (sargs'.map (SymVal.eval (fun _ => ab 0))) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval (fun _ => ab 0))) [] m arm64BufRawSem := by
  refine bufReaches_br_of_stepMlKemOps hBlk hTerm (bases := fun _ => ab 0)
    (fun i _ hi => by cases i with | zero => simp at hi; subst hi; exact hBase | succ _ => simp at hi)
    (fun _ _ h => by cases h)
    (fun slot _ h => by cases slot with | zero => simp [invAllocaMap] at h; subst h; rfl | succ _ => simp [invAllocaMap] at h)
    hOps hMatch fun m' hM' => ?_
  rw [hNextArgs, hArgs]; rw [hBuf] at hM'; exact hNext m' hM'

private theorem step_ops1_folded {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List Op} {rest : List PromotedOp} {senv senvRaw senv' : List SymVal}
    {sb sbRaw sb' : SymBuf} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hBase : sb.base = ab 0)
    (hOps : stepMlKemOps (fun _ => none) invAllocaMap ops senv [sb] = some (senvRaw, [sbRaw]))
    (hEnv : senvRaw = senv') (hBuf : sbRaw = sb') (hMatch : SymBufsMatch [sb] m)
    (hCont : ∀ m', SymBufsMatch [sb'] m' →
      BufFuncMReaches m'
        (evalPromotedOps symAddr ab tls rest (senv'.map (SymVal.eval (fun _ => ab 0))) [] k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (SymVal.eval (fun _ => ab 0))) [] k)
      Q arm64BufRawSem := by
  refine bufFuncMReaches_of_stepMlKemOps (bases := fun _ => ab 0)
    (fun i _ hi => by cases i with | zero => simp at hi; subst hi; exact hBase | succ _ => simp at hi)
    (fun _ _ h => by cases h)
    (fun slot _ h => by cases slot with | zero => simp [invAllocaMap] at h; subst h; rfl | succ _ => simp [invAllocaMap] at h)
    hOps hMatch fun m' hM' => ?_
  rw [hEnv]; rw [hBuf] at hM'; exact hCont m' hM'

private def sbInit (ab0 : BitVec 64) (stack : List (BitVec 8)) (s2 : Poly16) : SymBuf :=
  { base := ab0, len := 6000, dq := .full, constBytes := none,
    chunk16 := some (fun k => AsmCore.word128OfBytesLE stack (16 * k)),
    cache16 := (List.range 32).map fun j => (2928 + 16 * j, st0 s2 j), cache8 := [] }

private theorem sbInit_matches (ab0 : BitVec 64) {stack : List (BitVec 8)} {s2 : Poly16}
    (hLen : stack.length = 6000) (hS2 : (stack.drop 0xb70).take 512 = poly16ToBytes s2) :
    (sbInit ab0 stack s2).Matches (.init ab0 .full stack) := by
  dsimp only [SymBuf.Matches, sbInit]
  refine ⟨stack, rfl, hLen, (by decide), (fun _ h => by cases h), ?_, (fun _ _ h => by cases h), ?_⟩
  · intro off v hLk
    have hMem : ∀ (l : List Nat),
        lookupNat (l.map fun j => (2928 + 16 * j, st0 s2 j)) off = some v →
        ∃ j ∈ l, off = 2928 + 16 * j ∧ v = st0 s2 j := fun l => by
      induction l with
      | nil => intro h; cases h
      | cons j rest ih =>
          intro h; simp only [List.map_cons, lookupNat] at h; split at h
          · rename_i heq; injection h with hv
            exact ⟨j, List.Mem.head _, (Nat.beq_eq.mp heq).symm, hv.symm⟩
          · rcases ih h with ⟨j', hj', ho, hv⟩; exact ⟨j', List.Mem.tail _ hj', ho, hv⟩
    rcases hMem (List.range 32) hLk with ⟨j, hj, rfl, rfl⟩
    have hjLt : j < 32 := List.mem_range.mp hj
    refine ⟨by omega, by omega, ?_⟩
    have hSlice : (stack.drop (2928 + 16 * j)).take 16 = (((stack.drop 0xb70).take 512).drop (16 * j)).take 16 := by
      rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (512 - 16 * j) = 16 by omega]
    rw [hSlice, hS2]; exact poly16ToBytes_chunk16 s2 j hjLt
  · intro f k hCh _ hLt; injection hCh with hf; subst hf
    exact list_take_16_eq_encodeLE_word128 stack (16 * k) (by omega)

section MetaHelpers
open Lean Meta Elab Tactic

private meta def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e' ← whnf e
  return e'.rawNatLit?.orElse fun _ => e'.nat?

private meta def whnfNat (e : Expr) : MetaM Expr := do
  match ← getNatLit? e with | some n => return mkNatLit n | none => whnf e

private meta def normClosedBv (w : Nat) (e : Expr) : MetaM Expr := do
  if e.hasFVar || e.hasMVar then return e
  match ← getNatLit? (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e) with
  | some n => return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  | none => return e

private meta partial def normDup16 (e : Expr) : MetaM Expr := do
  let (fn, args) := (e.getAppFn, e.getAppArgs)
  if fn.isConstOf ``dup8x16 && args.size == 1 then
    return mkApp fn (← normClosedBv 16 args[0]!)
  else if (#[``simdAdd8h, ``simdSub8h, ``simdMul8h, ``simdSqdmulh8h].any fn.isConstOf) && args.size == 2 then
    return mkApp2 fn (← normDup16 args[0]!) (← normDup16 args[1]!)
  else if fn.isConstOf ``simdMla8h && args.size == 3 then
    return mkApp3 fn (← normDup16 args[0]!) (← normDup16 args[1]!) (← normDup16 args[2]!)
  else if fn.isConstOf ``simdSshr8h && args.size == 2 then
    return mkApp2 fn (← normDup16 args[0]!) args[1]!
  else if fn.isConstOf ``HOr.hOr && args.size == 6 then
    return mkAppN fn (args.set! 4 (← normDup16 args[4]!) |>.set! 5 (← normDup16 args[5]!))
  else return e

private meta def normValExpr (e : Expr) : MetaM Expr := do
  let e' ← whnf e; let (fn, args) := (e'.getAppFn, e'.getAppArgs)
  if fn.isConstOf ``ProofLib.V4.Val.v128 && args.size == 1 then
    return mkApp fn (← normDup16 args[0]!)
  else if fn.isConstOf ``ProofLib.V4.Val.int && args.size == 2 then
    let wE ← whnf args[0]!
    let wBits := if wE.isConstOf ``ProofLib.V4.W.w64 then some 64 else if wE.isConstOf ``ProofLib.V4.W.w32 then some 32
      else if wE.isConstOf ``ProofLib.V4.W.w16 then some 16 else if wE.isConstOf ``ProofLib.V4.W.w8 then some 8 else none
    let arg1 ← match wBits with | some wb => normClosedBv wb args[1]! | none => pure args[1]!
    return mkApp2 fn wE arg1
  else return e'

private meta def normSymValExpr (e : Expr) : MetaM Expr := do
  let e' ← whnf e; let (fn, args) := (e'.getAppFn, e'.getAppArgs)
  if fn.isConstOf ``MlKemV5BufSim.SymVal.val && args.size == 1 then return mkApp fn (← normValExpr args[0]!)
  else if fn.isConstOf ``MlKemV5BufSim.SymVal.ptr && args.size == 2 then return mkApp2 fn (← whnfNat args[0]!) (← whnfNat args[1]!)
  else return e'

private meta partial def normSymValList (lim : Option Nat := none) (e : Expr) : MetaM Expr := do
  if lim == some 0 then return e
  let e' ← whnf e; let (fn, args) := (e'.getAppFn, e'.getAppArgs)
  if fn.isConstOf ``List.cons && args.size == 3 then
    return mkApp3 fn args[0]! (← normSymValExpr args[1]!) (← normSymValList (lim.map (· - 1)) args[2]!)
  else return e'

private meta partial def normCache16List (e : Expr) : MetaM Expr := do
  let e' ← whnf e; let (fn, args) := (e'.getAppFn, e'.getAppArgs)
  if fn.isConstOf ``List.cons && args.size == 3 then
    let p ← whnf args[1]!; let pArgs := p.getAppArgs
    let pNorm ← if p.getAppFn.isConstOf ``Prod.mk && pArgs.size == 4 then
      pure (mkApp4 p.getAppFn pArgs[0]! pArgs[1]! (← whnfNat pArgs[2]!) (← normDup16 pArgs[3]!)) else pure p
    return mkApp3 fn args[0]! pNorm (← normCache16List args[2]!)
  else return e'

private meta def normSymBufExpr (e : Expr) : MetaM Expr := do
  let e' ← whnf e; let (fn, args) := (e'.getAppFn, e'.getAppArgs)
  if fn.isConstOf ``MlKemV5BufSim.SymBuf.mk && args.size == 7 then
    return mkAppN fn #[← whnf args[0]!, ← whnfNat args[1]!, ← whnf args[2]!, ← whnf args[3]!,
      ← whnf args[4]!, ← normCache16List args[5]!, ← whnf args[6]!]
  else return e'

private meta def mkInvNttSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for nm in #[``const128_eq_dup_182, ``const128_eq_dup_202, ``const128_eq_dup_1024,
      ``const128_eq_dup_62207, ``const128_eq_dup_65331, ``const128_eq_dup_65365,
      ``const128_eq_dup_65406, ``bv16_ofNat_3329, ``bv16_ofNat_20159,
      ``BitVec.or_self, ``simdBarrett8h_eq_mla, ``fold_stOut] do
    thms ← thms.addConst nm
  let pureNs : Name := `LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
  for k in [1:32] do thms ← thms.addConst (pureNs ++ Name.mkSimple s!"mont_k{k}")
  for i in [0:32] do thms ← thms.addConst (pureNs ++ Name.mkSimple s!"st1_{i}")
  for (s, step) in #[(2, 2), (3, 4), (4, 8), (5, 16)] do
    for i in [0:32] do
      thms ← thms.addConst (pureNs ++ Name.mkSimple (if i % (2 * step) < step then s!"st{s}_{i}_c" else s!"st{s}_{i}"))
  Simp.mkContext (config := { zeta := false, beta := false, eta := false, iota := false, proj := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def simpBv128 (ctx : Simp.Context) (v : Expr) : MetaM (Expr × Option Expr) := do
  if #[``st0, ``st1, ``st2, ``st3, ``st4, ``st5, ``stOut].any v.getAppFn.isConstOf then return (v, none)
  let (res, _) ← Lean.Meta.simp v ctx
  return (res.expr, res.proof?)

private meta partial def simpListBy (f : Expr → MetaM (Expr × Option Expr)) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let (fn, args) := (e.getAppFn, e.getAppArgs)
  if !fn.isConstOf ``List.cons || args.size != 3 then return (e, none)
  let (hd', hPf?) ← f args[1]!; let (tl', tPf?) ← simpListBy f args[2]!
  let e' := mkApp3 fn args[0]! hd' tl'
  match hPf?, tPf? with
  | none, none => return (e, none)
  | some hPf, none => return (e', some (← mkCongrArg (.lam `h args[0]! (mkApp3 fn args[0]! (mkBVar 0) tl') .default) hPf))
  | none, some tPf => return (e', some (← mkCongrArg (.lam `t (mkApp (mkConst ``List [0]) args[0]!) (mkApp3 fn args[0]! hd' (mkBVar 0)) .default) tPf))
  | some hPf, some tPf => return (e', some (← mkCongr (← mkCongrArg (mkApp fn args[0]!) hPf) tPf))

private meta def simpSymVal (ctx : Simp.Context) (sv : Expr) : MetaM (Expr × Option Expr) := do
  let (fn, args) := (sv.getAppFn, sv.getAppArgs)
  if fn.isConstOf ``MlKemV5BufSim.SymVal.val && args.size == 1 then
    let v := args[0]!
    if v.getAppFn.isConstOf ``ProofLib.V4.Val.v128 && v.getAppArgs.size == 1 then
      if let (bv', some pf) ← simpBv128 ctx v.getAppArgs[0]! then
        let lam := Expr.lam `x (mkApp (mkConst ``BitVec) (mkNatLit 128)) (mkApp fn (mkApp v.getAppFn (mkBVar 0))) .default
        return (mkApp fn (mkApp v.getAppFn bv'), some (← mkCongrArg lam pf))
  return (sv, none)

private meta def simpCache16Elem (ctx : Simp.Context) (p : Expr) : MetaM (Expr × Option Expr) := do
  let pArgs := p.getAppArgs
  if p.getAppFn.isConstOf ``Prod.mk && pArgs.size == 4 then
    if let (bv', some pf) ← simpBv128 ctx pArgs[3]! then
      let lam := Expr.lam `x (mkApp (mkConst ``BitVec) (mkNatLit 128))
        (mkApp4 p.getAppFn pArgs[0]! pArgs[1]! pArgs[2]! (mkBVar 0)) .default
      return (mkApp4 p.getAppFn pArgs[0]! pArgs[1]! pArgs[2]! bv', some (← mkCongrArg lam pf))
  return (p, none)

private meta def simpSymValListEq (ctx : Simp.Context) (e : Expr) : MetaM (Expr × Expr) := do
  match ← simpListBy (simpSymVal ctx) e with
  | (e', some pf) => return (e', pf) | _ => return (e, ← mkEqRefl e)

private meta def simpSymBufCache16 (ctx : Simp.Context) (sbExpr : Expr) : MetaM (Expr × Expr) := do
  let args := sbExpr.getAppArgs
  if sbExpr.getAppFn.isConstOf ``MlKemV5BufSim.SymBuf.mk && args.size == 7 then
    if let (c16', some hC16) ← simpListBy (simpCache16Elem ctx) args[5]! then
      let lam := Expr.lam `c (← inferType c16') (mkAppN sbExpr.getAppFn (args.set! 5 (mkBVar 0))) .default
      return (mkAppN sbExpr.getAppFn (args.set! 5 c16'), ← mkCongrArg lam hC16)
  return (sbExpr, ← mkEqRefl sbExpr)

private meta def extractBlocksArray : MetaM (Array Expr) := do
  let mut cur ← whnf (mkProj ``ProofLib.V4.V4Fn 3 (mkConst ``mlkemV5Encaps2_l1))
  let mut arr : Array Expr := #[]
  while cur.getAppFn.isConstOf ``List.cons && cur.getAppArgs.size == 3 do
    arr := arr.push cur.getAppArgs[1]!; cur ← whnf cur.getAppArgs[2]!
  return arr

private meta def mkOpListExpr (ops : Array Expr) : Expr :=
  ops.foldr (fun op acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Op) op acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``ProofLib.V4.Op))

private meta def splitOpsByStore (opsExpr : Expr) : MetaM (Array (Expr × Nat)) := do
  let mut cur ← whnf opsExpr; let mut chunks : Array (Expr × Nat) := #[]
  let mut curOps : Array Expr := #[]; let mut curPush : Nat := 0
  while cur.getAppFn.isConstOf ``List.cons && cur.getAppArgs.size == 3 do
    let op := cur.getAppArgs[1]!; curOps := curOps.push op
    if op.getAppFn.isConstOf ``ProofLib.V4.Op.store then
      chunks := chunks.push (mkOpListExpr curOps, curPush); curOps := #[]; curPush := 0
    else
      curPush := curPush + 1
      if curOps.size >= 16 then
        chunks := chunks.push (mkOpListExpr curOps, curPush); curOps := #[]; curPush := 0
    cur ← whnf cur.getAppArgs[2]!
  if !curOps.isEmpty || chunks.isEmpty then chunks := chunks.push (mkOpListExpr curOps, curPush)
  return chunks

private meta def mkSingletonSymBuf (sb : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [0]) (mkConst ``SymBuf) sb (mkApp (mkConst ``List.nil [0]) (mkConst ``SymBuf))

private meta def proveStepMlKemOpsChunked (opsExpr senv0 sb0 : Expr) : MetaM (Expr × Expr × Expr) := do
  let chunks ← splitOpsByStore opsExpr
  let symNone := Expr.lam `_ (mkConst ``ProofLib.V4.SymId) (mkApp (mkConst ``Option.none [0]) (mkConst ``SymVal)) .default
  let senvTy := mkApp (mkConst ``List [0]) (mkConst ``SymVal)
  let sbufsTy := mkApp (mkConst ``List [0]) (mkConst ``SymBuf)
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) senvTy sbufsTy
  let mut curSenv := senv0; let mut curSb := sb0
  let mut triples : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  for (cOps, nPush) in chunks do
    let outOpt ← whnf (mkApp5 (mkConst ``stepMlKemOps) symNone (mkConst ``invAllocaMap) cOps curSenv (mkSingletonSymBuf curSb))
    if !outOpt.getAppFn.isConstOf ``Option.some then throwError "proveStepMlKemOpsChunked: stepMlKemOps failed"
    let pairE ← whnf outOpt.getAppArgs[1]!
    let nextSenv ← normSymValList (some nPush) pairE.getAppArgs[2]!
    let nextSb ← normSymBufExpr (← whnf pairE.getAppArgs[3]!).getAppArgs[1]!
    let somePair := mkApp2 (mkConst ``Option.some [0]) pairTy (mkApp4 (mkConst ``Prod.mk [0, 0]) senvTy sbufsTy nextSenv (mkSingletonSymBuf nextSb))
    triples := triples.push (cOps, curSenv, curSb, nextSenv, nextSb, ← mkEqRefl somePair)
    curSenv := nextSenv; curSb := nextSb
  let last := triples.back!
  let mut accOps := last.1; let mut accPf := last.2.2.2.2.2
  let (finalSenv, finalSb) := (last.2.2.2.1, last.2.2.2.2.1)
  let mut idx := triples.size - 1
  while idx > 0 do
    idx := idx - 1
    let (cOps, sIn, sbIn, sMid, sbMid, cPf) := triples[idx]!
    accPf ← mkAppOptM ``stepMlKemOps_append #[
      some cOps, some accOps, some sIn, some sMid, some finalSenv,
      some (mkSingletonSymBuf sbIn), some (mkSingletonSymBuf sbMid), some (mkSingletonSymBuf finalSb),
      some cPf, some accPf]
    accOps ← mkAppM ``HAppend.hAppend #[cOps, accOps]
  return (finalSenv, finalSb, accPf)

private meta def mkStepContGoal (sbFold abE sList : Expr) (mkBody : Expr → Expr → Expr) : MetaM Expr :=
  mkFreshExprSyntheticOpaqueMVar =<<
    withLocalDeclD `m' (mkConst ``ProofLib.Core.V5.BufMem) fun m' =>
      withLocalDeclD `hM' (mkApp2 (mkConst ``SymBufsMatch) (mkSingletonSymBuf sbFold) m') fun hM' => do
        let evalFn := mkApp (mkConst ``SymVal.eval) (Expr.lam `_ (mkConst ``Nat) (mkApp abE (mkNatLit 0)) .default)
        let evalVals := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``SymVal) (mkConst ``ProofLib.V4.Val) evalFn sList
        mkForallFVars #[m', hM'] (mkBody m' evalVals)

end MetaHelpers

open Lean Meta Elab Tactic in
local elab "step_invntt_br_blocks " n:num : tactic => do
  let ctx ← mkInvNttSimpCtx; let blocksArr ← extractBlocksArray
  for _ in [:n.getNat] do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let (.forallE _ _ (.forallE _ hMatchTy reachTy _) _) ← instantiateMVars (← mvarId.getType)
        | throwError "step_invntt_br_blocks: unexpected goal shape"
      let sbExpr := hMatchTy.getAppArgs[0]!.getAppArgs[1]!
      let reachArgs := reachTy.getAppArgs
      let bNat := (← getNatLit? reachArgs[5]!).getD 0
      let blkExpr := blocksArr[bNat]!
      let termExpr ← whnf (mkProj ``ProofLib.V4.V4Block 2 blkExpr)
      let nextBlkExpr ← whnfNat termExpr.getAppArgs[0]!; let nextArgsExpr := termExpr.getAppArgs[1]!
      let sargsExpr := reachArgs[6]!.getAppArgs[3]!
      let (senvFinal, sbRaw, hOpsPf) ← proveStepMlKemOpsChunked (mkProj ``ProofLib.V4.V4Block 1 blkExpr)
        (← normSymValList none (← mkAppM ``List.reverse #[sargsExpr])) sbExpr
      let sargsRaw ← normSymValList none (← mkAppM ``List.map #[mkApp (mkConst ``symEnvGet) senvFinal, nextArgsExpr])
      let (sargsFold, hArgsPf) ← simpSymValListEq ctx sargsRaw
      let (sbFold, hBufPf) ← simpSymBufCache16 ctx sbRaw
      let (mFVar, mvarId1) ← mvarId.intro1P; let (hMFVar, mvarId2) ← mvarId1.intro1P
      mvarId2.withContext do
        let hNextGoal ← mkStepContGoal sbFold reachArgs[2]! sargsFold fun m' nextVals =>
          mkAppN reachTy.getAppFn (reachArgs.set! 5 nextBlkExpr |>.set! 6 nextVals |>.set! 8 m')
        let blkOptE := mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) blkExpr
        let pf ← mkAppOptM ``step_br_folded #[
          some reachArgs[4]!, some reachArgs[1]!, some reachArgs[2]!, some reachArgs[3]!,
          some (mkNatLit bNat), some nextBlkExpr, some blkExpr, some nextArgsExpr,
          some sargsExpr, some sargsRaw, some sargsFold, some senvFinal,
          some sbExpr, some sbRaw, some sbFold, some (mkFVar mFVar),
          some (← mkEqRefl blkOptE), some (← mkEqRefl termExpr),
          some (← mkEqRefl (mkApp reachArgs[2]! (mkNatLit 0))),
          some hOpsPf, some (← mkEqRefl sargsRaw), some hArgsPf, some hBufPf,
          some (mkFVar hMFVar), some hNextGoal]
        mvarId2.assign pf; replaceMainGoal [hNextGoal.mvarId!]

open Lean Meta Elab Tactic in
local elab "step_invntt_ops1" : tactic => do
  let ctx ← mkInvNttSimpCtx; let mvarId ← getMainGoal
  mvarId.withContext do
    let (.forallE _ _ (.forallE _ hMatchTy reachTy _) _) ← instantiateMVars (← mvarId.getType)
      | throwError "step_invntt_ops1: unexpected goal shape"
    let sbExpr := hMatchTy.getAppArgs[0]!.getAppArgs[1]!
    let reachArgs := reachTy.getAppArgs; let evalExpr := reachArgs[2]!; let evalArgs := evalExpr.getAppArgs
    let appendExpr := evalArgs[4]!
    let opsExpr ← whnf appendExpr.getAppArgs[4]!.getAppArgs[3]!; let restExpr := appendExpr.getAppArgs[5]!
    let senvExpr := evalArgs[5]!.getAppArgs[3]!
    let (senvRaw, sbRaw, hOpsPf) ← proveStepMlKemOpsChunked opsExpr (← normSymValList none senvExpr) sbExpr
    let (senvFold, hEnvPf) ← simpSymValListEq ctx senvRaw
    let (sbFold, hBufPf) ← simpSymBufCache16 ctx sbRaw
    let (mFVar, mvarId1) ← mvarId.intro1P; let (hMFVar, mvarId2) ← mvarId1.intro1P
    mvarId2.withContext do
      let abE := evalArgs[2]!
      let hContGoal ← mkStepContGoal sbFold abE senvFold fun m' nextEnv =>
        mkAppN reachTy.getAppFn (reachArgs.set! 1 m' |>.set! 2 (mkAppN evalExpr.getAppFn (evalArgs.set! 4 restExpr |>.set! 5 nextEnv)))
      let pf ← mkAppOptM ``step_ops1_folded #[
        some reachArgs[0]!, some evalArgs[1]!, some abE, some evalArgs[3]!,
        some opsExpr, some restExpr, some senvExpr, some senvRaw, some senvFold,
        some sbExpr, some sbRaw, some sbFold, some evalArgs[7]!, some reachArgs[3]!,
        some (mkFVar mFVar), some (← mkEqRefl (mkApp abE (mkNatLit 0))),
        some hOpsPf, some hEnvPf, some hBufPf, some (mkFVar hMFVar), some hContGoal]
      mvarId2.assign pf; replaceMainGoal [hContGoal.mvarId!]

/-! ## 3. Core Straight-Line `b27..b50` & `b51` Pre-`memcpy` Verification -/

private theorem cache16_post_extract {ab0 : BitVec 64} {stack stack' : List (BitVec 8)}
    {s2 : Poly16} {c16 : List (Nat × BitVec 128)} (hLen0 : stack.length = 6000)
    (hM : SymBuf.Matches
      { base := ab0, len := 6000, dq := .full, constBytes := none,
        chunk16 := some (fun k => AsmCore.word128OfBytesLE stack (16 * k)), cache16 := c16, cache8 := [] }
      (.init ab0 .full stack'))
    (h60 : lookupNat c16 0x60 = some (dup8x16 20159#16))
    (hB0 : lookupNat c16 0xb0 = some (dup8x16 3329#16))
    (hOut : ∀ j < 32, lookupNat c16 (2928 + 16 * j) = some (stOut s2 j))
    (hMiss : ∀ k, 13 ≤ k → k < 183 → lookupNat c16 (16 * k) = none) :
    stack'.length = 6000 ∧
    (stack'.drop 0x60).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) ∧
    (stack'.drop 0xb0).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) ∧
    (stack'.drop 0xd0).take 2080 = (stack.drop 0xd0).take 2080 ∧
    (stack'.drop 0x8f0).take 128 = (stack.drop 0x8f0).take 128 ∧
    (stack'.drop 0x970).take 512 = (stack.drop 0x970).take 512 ∧
    (stack'.drop 0xb70).take 512 = poly16ToBytes (vec128ToPoly16 (fun i => stOut s2 i.val)) := by
  have hLen' : stack'.length = 6000 := by rcases hM with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hChunkEq : ∀ k, 13 ≤ k → k < 183 → (stack'.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 :=
    fun k hk1 hk2 => by
      rw [hM.get_chunk16 rfl (hMiss k hk1 hk2) (by dsimp only; omega),
        list_take_16_eq_encodeLE_word128 stack (16 * k) (by omega)]
  refine ⟨hLen',
    by simpa [ProofLib.V4.Tactics.val_encodeLE_w128] using (hM.get_cache16 h60).2.2,
    by simpa [ProofLib.V4.Tactics.val_encodeLE_w128] using (hM.get_cache16 hB0).2.2,
    slice_eq_of_chunks16 13 130 (by omega) (by omega) fun j hj => hChunkEq (13 + j) (by omega) (by omega),
    slice_eq_of_chunks16 143 8 (by omega) (by omega) fun j hj => hChunkEq (143 + j) (by omega) (by omega),
    slice_eq_of_chunks16 151 32 (by omega) (by omega) fun j hj => hChunkEq (151 + j) (by omega) (by omega),
    slice512_eq_poly16ToBytes_of_chunks (by omega) fun j hj => (hM.get_cache16 (hOut j hj)).2.2⟩

private theorem lookupNat_none_of_keys {α : Type} {l : List (Nat × α)} {k : Nat}
    (h : ∀ p ∈ l, p.1 ≠ k) : lookupNat l k = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
      simp only [lookupNat]
      have hbf : Nat.beq p.1 k = false := by
        cases hb : Nat.beq p.1 k
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) (h p (List.Mem.head _))
      rw [hbf]; exact ih fun q hq => h q (List.Mem.tail _ hq)

set_option maxHeartbeats 400000 in
private theorem b27_to_b51_step_all
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {sretPtr : BitVec 64} {stack : List (BitVec 8)} {s2 : Poly16}
    (hLen : stack.length = 6000) (hS2 : (stack.drop 0xb70).take 512 = poly16ToBytes s2) :
    BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls
      (fun out m1 => ∃ stack1 vs51, out = .jump 51 vs51 [] ∧ m1 = [.init (ab 0) .full stack1] ∧
        BufFuncMReaches m1
          (evalPromotedOps symAddr ab tls (((mlkemV5Encaps2_l1.blocks[51]!).ops.take 27).map .orig)
            vs51.reverse [] (fun env' regs' => .ret (env', regs')))
          (fun p m2 => ∃ stack2 envPreCall, p = (envPreCall, []) ∧ m2 = [.init (ab 0) .full stack2] ∧
            envGetList envPreCall [38, 37, 18] =
              [.int .w64 (ab 0 + 0xd70#64), .int .w64 (ab 0 + 0xb70#64), .int .w64 512#64] ∧
            envGet envPreCall 36 = .int .w64 sretPtr ∧ envGet envPreCall 35 = .int .w64 (ab 0 + 0xd70#64) ∧
            stack2.length = 6000 ∧
            (stack2.drop 0x60).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) ∧
            (stack2.drop 0xb0).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) ∧
            (stack2.drop 0xd0).take 2080 = (stack.drop 0xd0).take 2080 ∧
            (stack2.drop 0x8f0).take 128 = (stack.drop 0x8f0).take 128 ∧
            (stack2.drop 0x970).take 512 = (stack.drop 0x970).take 512 ∧
            (stack2.drop 0xb70).take 512 = poly16ToBytes (vec128ToPoly16 (fun i => stOut s2 i.val)))
          arm64BufRawSem)
      27 [.int .w64 sretPtr] [] [.init (ab 0) .full stack] arm64BufRawSem := by
  suffices hGen : ∀ m, SymBufsMatch [sbInit (ab 0) stack s2] m →
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls _
        27 (([SymVal.val (.int .w64 sretPtr)]).map (SymVal.eval (fun _ => ab 0))) [] m arm64BufRawSem from
    hGen _ (symBufsMatch_cons (sbInit_matches (ab 0) hLen hS2) symBufsMatch_nil)
  step_invntt_br_blocks 24
  intro m51 hM51; apply BufReaches.done
  rcases symBufsMatch_cons_elim hM51 with ⟨_, _, rfl, hC51, hNil51⟩; rw [symBufsMatch_nil_elim hNil51]
  rcases hC51 with ⟨stack1, rfl, hLen1, hB1, hCb1, hC16_1, hC8_1, hCh1⟩; dsimp only
  refine ⟨stack1, _, rfl, rfl, ?_⟩
  rw [← List.map_reverse]
  suffices hPre : ∀ m, SymBufsMatch [_] m →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls
        (((mlkemV5Encaps2_l1.blocks[51]!).ops.take 27).map .orig ++ [])
        (List.map (SymVal.eval (fun _ => ab 0)) _) [] (fun env' regs' => .ret (env', regs'))) _ arm64BufRawSem by
    simpa only [List.append_nil] using hPre _ (symBufsMatch_cons ⟨stack1, rfl, hLen1, hB1, hCb1, hC16_1, hC8_1, hCh1⟩ symBufsMatch_nil)
  step_invntt_ops1
  intro m52 hM52; apply BufFuncMReaches.ret
  rcases symBufsMatch_cons_elim hM52 with ⟨_, _, rfl, hC52, hNil52⟩; rw [symBufsMatch_nil_elim hNil52]
  rcases hC52 with ⟨stack2, rfl, hLen2, hB2, hCb2, hC16_2, hC8_2, hCh2⟩; dsimp only
  have hExt := cache16_post_extract (s2 := s2) hLen ⟨stack2, rfl, hLen2, hB2, hCb2, hC16_2, hC8_2, hCh2⟩ rfl rfl
    (fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
      | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
      | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
      | _ + 32, h => omega)
    (fun k hk1 hk2 => lookupNat_none_of_keys fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  exact ⟨stack2, _, rfl, rfl, rfl, rfl, rfl, hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1,
    hExt.2.2.2.2.1, hExt.2.2.2.2.2.1, hExt.2.2.2.2.2.2⟩

/-! ## 4. Public Phase-3 Seam Theorems (`b27 → b51` Post-`memcpy` & `b27 → b52`) -/

private theorem ptsTo_join4_stack {ab0 : BitVec 64} {pre mid1 mid2 suf : List (BitVec 8)}
    (h1 : pre.length = 2928) (h2 : mid1.length = 512) (h3 : mid2.length = 512) (h4 : suf.length = 2048) :
    (ptsTo ab0 .full pre ∗ ptsTo (ab0 + 0xb70#64) .full mid1 ∗
     ptsTo (ab0 + 0xd70#64) .full mid2 ∗ ptsTo (ab0 + 0xf70#64) .full suf) =
    ptsTo ab0 .full (pre ++ mid1 ++ mid2 ++ suf) := by
  rw [List.append_assoc, List.append_assoc, ptsTo_append (by simp [h1, h2, h3, h4]), h1,
    show ab0 + BitVec.ofNat 64 2928 = ab0 + 0xb70#64 by bv_solve,
    ptsTo_append (by simp [h2, h3, h4]), h2,
    show ab0 + 0xb70#64 + BitVec.ofNat 64 512 = ab0 + 0xd70#64 by bv_solve,
    ptsTo_append (by simp [h3, h4]), h3,
    show ab0 + 0xd70#64 + BitVec.ofNat 64 512 = ab0 + 0xf70#64 by bv_solve]

private theorem ptsTo_split4_stack {ab0 : BitVec 64} {stack : List (BitVec 8)} (hLen : stack.length = 6000) :
    ptsTo ab0 .full stack =
      (ptsTo ab0 .full (stack.take 2928) ∗ ptsTo (ab0 + 0xb70#64) .full ((stack.drop 0xb70).take 512) ∗
       ptsTo (ab0 + 0xd70#64) .full ((stack.drop 0xd70).take 512) ∗ ptsTo (ab0 + 0xf70#64) .full (stack.drop 0xf70)) := by
  rw [ptsTo_join4_stack (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)]
  congr 1
  have ha := (List.take_append_drop 2928 stack).symm
  have hb : stack.drop 2928 = (stack.drop 2928).take 512 ++ stack.drop 3440 := by
    simpa [List.drop_drop] using (List.take_append_drop 512 (stack.drop 2928)).symm
  have hc : stack.drop 3440 = (stack.drop 3440).take 512 ++ stack.drop 3952 := by
    simpa [List.drop_drop] using (List.take_append_drop 512 (stack.drop 3440)).symm
  rw [List.append_assoc, List.append_assoc, ← hc, ← hb, ← ha]

private theorem slice_prefix_append {a b : List (BitVec 8)} {off len : Nat} (h : off + len ≤ a.length) :
    ((a ++ b).drop off).take len = (a.drop off).take len := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem arm64WpFuncM_bind {α β : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {post : β → SepProp} {tailPost : List Val → SepProp}
    (m : FuncM α) (f : α → FuncM β) :
    arm64WpFuncM envCtx cfg onExit post tailPost (m.bind f) =
      arm64WpFuncM envCtx cfg onExit (fun a => arm64WpFuncM envCtx cfg onExit post tailPost (f a)) tailPost m :=
  ProofLib.Core.V5.wpFuncM_bind arm64V4Arch envCtx cfg (fun out _ => onExit out) post tailPost m f

private theorem arm64WpFuncM_of_bufFuncMReaches {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    {F : SepProp} {post : α → SepProp} {tailPost : List Val → SepProp}
    (hReach : BufFuncMReaches m prog Q arm64BufRawSem)
    (hPost : ∀ a m', Q a m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post a) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit post tailPost prog :=
  ProofLib.Core.V5.wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun out _ => onExit out) hReach hPost

private theorem sep_pure_elim_l {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) : (⌜φ⌝ ∗ P) ⊢ Q :=
  sepImp_elim (pure_elim fun hφ => sepImp_intro (by rw [emp_sepConj]; exact h hφ))

/-- `Mem2RegPlan` keeping the full 6000-byte stack frame (slot 0) in memory (`planPadsRes = emp`). -/
@[expose] def encaps2Plan : Mem2RegPlan :=
  { kept := [{ slot := 0, off := 0, len := 6000 }] }

private theorem checkMem2Reg_encaps2Plan :
    checkMem2Reg mlkemV5Encaps2_l1 encaps2Plan = true := by decide

private theorem bufReaches_of_blocks_eq {pfn₁ pfn₂ : PromotedFn}
    (hBlocks : pfn₁.blocks = pfn₂.blocks)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val}
    {rs : RegEnv} {m : BufMem}
    (h : BufReaches pfn₁ symAddr ab tls Stop b vs rs m arm64BufRawSem) :
    BufReaches pfn₂ symAddr ab tls Stop b vs rs m arm64BufRawSem := by
  induction h with
  | done b vs rs m h => exact .done b vs rs m h
  | stepMid b vs rs m Mid hStep hRet _ ih =>
      refine .stepMid b vs rs m Mid ?_ hRet ih
      simpa [evalPromotedBlockStep, hBlocks] using hStep

private theorem promoteFn_encaps2Plan_blocks :
    (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty).blocks =
      (promoteFn mlkemV5Encaps2_l1 encaps2Plan).blocks := by
  simp only [promoteFn, promoteBlock, entryAbsAt, encaps2Plan, Mem2RegPlan.empty]

/-- Phase 3 seam stopping right after `b51`'s `Op.call 1 1` (`memcpy(ab 0 + 0xd70, ab 0 + 0xb70, 512)`),
    handing off to `b51.ops.drop 28` for arbitrary `s2 : Poly16`. -/
theorem encaps2_v5_b27_to_b51_after_memcpy_s2
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    (hAb : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 1 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    {sretPtr : BitVec 64} {stack es : List (BitVec 8)} {msgPoly s2 : Poly16}
    (hStackLen : stack.length = 6000) (hEs : (stack.drop 0xd0).take 2080 = es)
    (hZero : (stack.drop 0x8f0).take 128 = List.replicate 128 0#8)
    (hMsg : (stack.drop 0x970).take 512 = poly16ToBytes msgPoly)
    (hS2 : (stack.drop 0xb70).take 512 = poly16ToBytes s2)
    (hCont : ∀ (stack' : List (BitVec 8)) (envAfter : List Val),
      envGet envAfter 37 = .int .w64 sretPtr → envGet envAfter 36 = .int .w64 (ab 0 + 0xd70#64) →
      stack'.length = 6000 →
      (stack'.drop 0x60).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) →
      (stack'.drop 0xb0).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) →
      (stack'.drop 0xd0).take 2080 = es → (stack'.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack'.drop 0x970).take 512 = poly16ToBytes msgPoly →
      (stack'.drop 0xd70).take 512 = poly16ToBytes (vec128ToPoly16 (fun i => stOut s2 i.val)) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nb nvs nrs
            | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ post vals))
          (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ tailPost vals))
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((mlkemV5Encaps2_l1.blocks[51]!).ops.drop 28).map .orig)
            envAfter [] (fun env' regs' => evalPromotedTerm (mlkemV5Encaps2_l1.blocks[51]!).term env' regs'))) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan
        post tailPost 27 [.int .w64 sretPtr] [] := by
  have hReach := bufReaches_of_blocks_eq promoteFn_encaps2Plan_blocks
    (b27_to_b51_step_all (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase) (sretPtr := sretPtr) hStackLen hS2)
  have hPreBuf : (ptsTo (ab 0) .full stack ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPreBuf.trans (arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps2Plan hReach ?_
    (fun _ _ _ h => by rcases h with ⟨_, _, hEq, _⟩; cases hEq))
  intro nb nvs nrs m1 hStop
  rcases hStop with ⟨stack1, vs51, hOut, rfl, hStep51⟩
  injection hOut with hNb hNvs hNrs; subst hNb hNvs hNrs
  refine Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_encaps2Plan)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ _ (show mlkemV5Encaps2_l1.blocks[51]? = some (mlkemV5Encaps2_l1.blocks[51]!) from rfl)]
  have hOps51 : (promoteBlock encaps2Plan 51 (mlkemV5Encaps2_l1.blocks[51]!)).ops =
      ((mlkemV5Encaps2_l1.blocks[51]!).ops.take 27).map .orig ++
      (.orig (.call 1 1 [38, 37, 18]) :: ((mlkemV5Encaps2_l1.blocks[51]!).ops.drop 28).map .orig) := by
    rw [promoteBlock_ops_empty _ _ _ rfl rfl]
    have hSplit : (mlkemV5Encaps2_l1.blocks[51]!).ops = (mlkemV5Encaps2_l1.blocks[51]!).ops.take 27 ++
        (.call 1 1 [38, 37, 18] :: (mlkemV5Encaps2_l1.blocks[51]!).ops.drop 28) := by decide
    conv_lhs => rw [hSplit]
    simp [List.map_append]
  rw [hOps51, evalPromotedOps_append_bind _ _ _ _ _ (by decide), arm64WpFuncM_bind]
  refine arm64WpFuncM_of_bufFuncMReaches hStep51 ?_
  intro p m2 ⟨stack2, envPreCall, hP, hM2, hCallArgs, hX19, hX20, hLen2, h60, hB0, hEs2, hZero2, hMsg2, hInv2⟩
  subst hP hM2; dsimp only [evalPromotedOps]; rw [hCallArgs]
  let srcBs := poly16ToBytes (vec128ToPoly16 (fun i => stOut s2 i.val))
  let dstBs := (stack2.drop 0xd70).take 512
  have hSrcLen : srcBs.length = 512 := poly16ToBytes_length _
  have hDstLen : dstBs.length = 512 := by simp [dstBs]; omega
  have hDstVa : (ab 0 + 0xd70#64).toNat + 512 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hSrcVa : (ab 0 + 0xb70#64).toNat + 512 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine arm64WpFuncM_call (memcpyFullV4Spec 1 .full dstBs srcBs)
    (F := ptsTo (ab 0) .full (stack2.take 2928) ∗ ptsTo (ab 0 + 0xf70#64) .full (stack2.drop 0xf70) ∗ F)
    (hMemcpy dstBs srcBs) ?_ ?_
  · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp, memcpyFullV4Spec,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [ptsTo_split4_stack hLen2, hInv2,
      eq_true (⟨by simpa using hDstLen, by simpa using hSrcLen, by simpa using hDstVa, by simpa using hSrcVa⟩ :
        dstBs.length = (512#64 : BitVec 64).toNat ∧ srcBs.length = (512#64 : BitVec 64).toNat ∧
        (ab 0 + 0xd70#64).toNat + (512#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        (ab 0 + 0xb70#64).toNat + (512#64 : BitVec 64).toNat ≤ 2 ^ 64),
      pure_true, emp_sepConj]
    sep_perm
  · intro rets
    simp only [memcpyFullV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine Entails.trans (by sep_perm)
      (sep_pure_elim_l (φ := rets = [.int .w64 (ab 0 + 0xd70#64)])
        (P := ptsTo (ab 0) .full (stack2.take 2928) ∗ ptsTo (ab 0 + 0xf70#64) .full (stack2.drop 0xf70) ∗ F ∗
          ptsTo (ab 0 + 0xd70#64) .full srcBs ∗ ptsTo (ab 0 + 0xb70#64) .full srcBs)
        fun hRets => ?_)
    subst hRets
    let stack' := stack2.take 2928 ++ srcBs ++ srcBs ++ stack2.drop 0xf70
    have hPreLen : (stack2.take 2928).length = 2928 := by simp; omega
    have hSufLen : (stack2.drop 0xf70).length = 2048 := by simp; omega
    have hJoin : (ptsTo (ab 0) .full (stack2.take 2928) ∗ ptsTo (ab 0 + 0xf70#64) .full (stack2.drop 0xf70) ∗ F ∗
        ptsTo (ab 0 + 0xd70#64) .full srcBs ∗ ptsTo (ab 0 + 0xb70#64) .full srcBs) ⊢ (ptsTo (ab 0) .full stack' ∗ F) := by
      rw [← ptsTo_join4_stack hPreLen hSrcLen hSrcLen hSufLen]; sep_perm
    have hPreSlice : ∀ off len, off + len ≤ 2928 → (stack'.drop off).take len = (stack2.drop off).take len := fun off len hB => by
      rw [show stack' = stack2.take 2928 ++ (srcBs ++ srcBs ++ stack2.drop 0xf70) by simp [stack', List.append_assoc],
        slice_prefix_append (by omega), List.drop_take, List.take_take, show min len (2928 - off) = len by omega]
    have hD70 : (stack'.drop 0xd70).take 512 = srcBs := by
      have hL12 : (stack2.take 2928 ++ srcBs).length = 0xd70 := by simp [hPreLen, hSrcLen]
      rw [show stack' = (stack2.take 2928 ++ srcBs) ++ (srcBs ++ stack2.drop 0xf70) by dsimp only [stack']; rw [List.append_assoc],
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL12, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by omega)]
      simp [hSrcLen]
    exact hJoin.trans (hCont stack' (.int .w64 (ab 0 + 0xd70#64) :: envPreCall)
      (by simpa [envGet] using hX19) (by simpa [envGet] using hX20) (by simp [stack', hPreLen, hSrcLen, hSufLen])
      (by rw [hPreSlice 0x60 16 (by decide), h60]) (by rw [hPreSlice 0xb0 16 (by decide), hB0])
      (by rw [hPreSlice 0xd0 2080 (by decide), hEs2, hEs]) (by rw [hPreSlice 0x8f0 128 (by decide), hZero2, hZero])
      (by rw [hPreSlice 0x970 512 (by decide), hMsg2, hMsg]) hD70)

/-- Phase 3 seam stopping right after `b51`'s `Op.call 1 1` (`memcpy`), specialized to
    `s2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1` and producing
    `poly16ToBytes (neonInvNttMontgomery16 dot)` at `stack'[0xd70..0xf70]`. -/
theorem encaps2_v5_b27_to_b51_after_memcpy
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    (hAb : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 1 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    {sretPtr : BitVec 64} {stack es : List (BitVec 8)} {msgPoly dot : Poly16}
    (hStackLen : stack.length = 6000) (hdot : dot.size = 256) (hEs : (stack.drop 0xd0).take 2080 = es)
    (hZero : (stack.drop 0x8f0).take 128 = List.replicate 128 0#8)
    (hMsg : (stack.drop 0x970).take 512 = poly16ToBytes msgPoly)
    (hS2 : (stack.drop 0xb70).take 512 =
      poly16ToBytes (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hCont : ∀ (stack' : List (BitVec 8)) (envAfter : List Val),
      envGet envAfter 37 = .int .w64 sretPtr → envGet envAfter 36 = .int .w64 (ab 0 + 0xd70#64) →
      stack'.length = 6000 →
      (stack'.drop 0x60).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) →
      (stack'.drop 0xb0).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) →
      (stack'.drop 0xd0).take 2080 = es → (stack'.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack'.drop 0x970).take 512 = poly16ToBytes msgPoly →
      (stack'.drop 0xd70).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost nb nvs nrs
            | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ post vals))
          (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5Encaps2_l1.allocas encaps2Plan ab ∗ tailPost vals))
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (((mlkemV5Encaps2_l1.blocks[51]!).ops.drop 28).map .orig)
            envAfter [] (fun env' regs' => evalPromotedTerm (mlkemV5Encaps2_l1.blocks[51]!).term env' regs'))) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan
        post tailPost 27 [.int .w64 sretPtr] [] :=
  encaps2_v5_b27_to_b51_after_memcpy_s2 hAb hMemcpy hStackLen hEs hZero hMsg hS2 fun stack' envAfter h37 h36 hLen' h60 hB0 hEs' hZero' hMsg' hD70 =>
    hCont stack' envAfter h37 h36 hLen' h60 hB0 hEs' hZero' hMsg' (by rwa [poly16ToBytes_stOut_eq_neonInvNtt hdot] at hD70)

/-- Phase 3 complete handoff `b27 → b52`: executes all 24 straight-line InvNTT blocks `b27..b50`,
    `b51`'s final Barrett stores, `memcpy(ab 0 + 0xd70, ab 0 + 0xb70, 512)`, and the 20 post-call
    setup ops of `b51`, arriving at `b52` with its exact 11 entry arguments. -/
theorem encaps2_v5_b27_to_b52
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    (hAb : (ab 0).toNat + 6000 ≤ 2 ^ 64)
    (hMemcpy : ∀ dstBs srcBs, envCtx.calls 1 1 (memcpyFullV4Spec 1 .full dstBs srcBs))
    {sretPtr : BitVec 64} {stack es : List (BitVec 8)} {msgPoly dot : Poly16}
    (hStackLen : stack.length = 6000) (hdot : dot.size = 256) (hEs : (stack.drop 0xd0).take 2080 = es)
    (hZero : (stack.drop 0x8f0).take 128 = List.replicate 128 0#8)
    (hMsg : (stack.drop 0x970).take 512 = poly16ToBytes msgPoly)
    (hS2 : (stack.drop 0xb70).take 512 =
      poly16ToBytes (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 6000 →
      (stack'.drop 0x60).take 16 = AsmCore.leBytes128 (dup8x16 20159#16) →
      (stack'.drop 0xb0).take 16 = AsmCore.leBytes128 (dup8x16 3329#16) →
      (stack'.drop 0xd0).take 2080 = es → (stack'.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack'.drop 0x970).take 512 = poly16ToBytes msgPoly →
      (stack'.drop 0xd70).take 512 = poly16ToBytes (neonInvNttMontgomery16 dot) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan post tailPost 52
          [ .int .w64 (ab 0 + 0xd80#64), .int .w64 (ab 0 + 0x980#64), .int .w64 sretPtr,
            .int .w64 (ab 0 + 0x6e0#64), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
            .v128 5316993114016037027336470557871834112#128, .v128 323002139300386343124531078118684750591#128,
            .int .w64 1441#64, .int .w64 16#64, .int .w64 55457#64 ] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps2_l1 encaps2Plan
        post tailPost 27 [.int .w64 sretPtr] [] := by
  refine encaps2_v5_b27_to_b51_after_memcpy hAb hMemcpy hStackLen hdot hEs hZero hMsg hS2 ?_
  intro stack' envAfter h37 h36 hLen' h60 hB0 hEs' hZero' hMsg' hD70
  have hPreBuf : (ptsTo (ab 0) .full stack' ∗ F) ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack'] ∗ F) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.rfl
  refine hPreBuf.trans (arm64WpFuncM_of_bufFuncMReaches (Q := fun out m' =>
    m' = [.init (ab 0) .full stack'] ∧ out = .jump 52
      [ .int .w64 (ab 0 + 0xd80#64), .int .w64 (ab 0 + 0x980#64), .int .w64 sretPtr,
        .int .w64 (ab 0 + 0x6e0#64), .v128 (dup8x16 3329#16), .v128 (dup8x16 20159#16),
        .v128 5316993114016037027336470557871834112#128, .v128 323002139300386343124531078118684750591#128,
        .int .w64 1441#64, .int .w64 16#64, .int .w64 55457#64 ] []) ?_ ?_)
  · have hDrop28 : ((mlkemV5Encaps2_l1.blocks[51]!).ops.drop 28).map PromotedOp.orig =
        [ .orig (.pure (.const128 5316993114016037027336470557871834112#128) []),
          .orig (.pure (.const128 323002139300386343124531078118684750591#128) []),
          .orig (.pure (.allocaAddr 0 96) []), .orig (.load .w128 0),
          .orig (.pure (.allocaAddr 0 176) []), .orig (.load .w128 0),
          .orig (.pure (.allocaAddr 0 2416) []), .orig (.pure (.allocaAddr 0 208) []),
          .orig (.pure (.const .w64 16#64) []), .orig (.pure (.bin .add .w64) [45, 0]),
          .orig (.pure (.const .w64 16#64) []), .orig (.pure (.bin .add .w64) [4, 0]),
          .orig (.pure (.const .w64 1552#64) []), .orig (.pure (.bin .add .w64) [5, 0]),
          .orig (.pure (.const .w32 16#32) []), .orig (.pure (.zext .w32 .w64) [0]),
          .orig (.pure (.const .w32 1441#32) []), .orig (.pure (.zext .w32 .w64) [0]),
          .orig (.pure (.const .w32 55457#32) []), .orig (.pure (.zext .w32 .w64) [0]) ] := rfl
    rw [hDrop28, show (mlkemV5Encaps2_l1.blocks[51]!).term = .br 52 [10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0] from rfl]
    have hRd60 : BufCell.read (.init (ab 0) .full stack') (ab 0 + 96#64) .w128 = some (.v128 (dup8x16 20159#16)) := by
      simpa only [MemW.bytes, h60, ProofLib.Core.V5.val_decodeLE_leBytes128] using
        ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack' 96 .w128 (by omega) (by dsimp [MemW.bytes]; omega)
    have hRdB0 : BufCell.read (.init (ab 0) .full stack') (ab 0 + 176#64) .w128 = some (.v128 (dup8x16 3329#16)) := by
      simpa only [MemW.bytes, hB0, ProofLib.Core.V5.val_decodeLE_leBytes128] using
        ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack' 176 .w128 (by omega) (by dsimp [MemW.bytes]; omega)
    refine buf_step_pure_val (v := .v128 5316993114016037027336470557871834112#128) rfl
      (buf_step_pure_val (v := .v128 323002139300386343124531078118684750591#128) rfl
      (buf_step_pure_val (v := .int .w64 (ab 0 + 96#64)) rfl (buf_step_load_at 0 rfl rfl hRd60
      (buf_step_pure_val (v := .int .w64 (ab 0 + 176#64)) rfl (buf_step_load_at 0 rfl rfl hRdB0
      (buf_step_pure_val (v := .int .w64 (ab 0 + 2416#64)) rfl (buf_step_pure_val (v := .int .w64 (ab 0 + 208#64)) rfl
      (buf_step_pure_val (v := .int .w64 16#64) rfl ?_))))))))
    let env9 : List Val :=
      Val.int .w64 16#64 :: Val.int .w64 (ab 0 + 208#64) :: Val.int .w64 (ab 0 + 2416#64) ::
      Val.v128 (dup8x16 3329#16) :: Val.int .w64 (ab 0 + 176#64) :: Val.v128 (dup8x16 20159#16) ::
      Val.int .w64 (ab 0 + 96#64) :: Val.v128 323002139300386343124531078118684750591#128 ::
      Val.v128 5316993114016037027336470557871834112#128 :: envAfter
    have hAdd1 : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .add .w64) (envGetList env9 [45, 0]) = .int .w64 (ab 0 + 0xd80#64) := by
      have h45 : envGet env9 45 = .int .w64 (ab 0 + 0xd70#64) := by simpa [env9, envGet] using h36
      simp only [envGetList, List.map, h45, env9, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, evalBinOp, Val.asInt, argAt]
      exact congrArg (Val.int .w64) (by bv_solve)
    refine buf_step_pure_val hAdd1 (buf_step_pure_val (v := .int .w64 16#64) rfl ?_)
    let env11 : List Val := Val.int .w64 16#64 :: Val.int .w64 (ab 0 + 0xd80#64) :: env9
    have hAdd2 : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .add .w64) (envGetList env11 [4, 0]) = .int .w64 (ab 0 + 0x980#64) := by
      simp only [envGetList, List.map, env11, env9, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, evalBinOp, Val.asInt, argAt]
      exact congrArg (Val.int .w64) (by bv_solve)
    refine buf_step_pure_val hAdd2 (buf_step_pure_val (v := .int .w64 1552#64) rfl ?_)
    let env13 : List Val := Val.int .w64 1552#64 :: Val.int .w64 (ab 0 + 0x980#64) :: env11
    have hAdd3 : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .add .w64) (envGetList env13 [5, 0]) = .int .w64 (ab 0 + 0x6e0#64) := by
      simp only [envGetList, List.map, env13, env11, env9, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, evalBinOp, Val.asInt, argAt]
      exact congrArg (Val.int .w64) (by bv_solve)
    refine buf_step_pure_val hAdd3
      (buf_step_pure_val (v := .int .w32 16#32) rfl (buf_step_pure_val (v := .int .w64 16#64) rfl
      (buf_step_pure_val (v := .int .w32 1441#32) rfl (buf_step_pure_val (v := .int .w64 1441#64) rfl
      (buf_step_pure_val (v := .int .w32 55457#32) rfl (buf_step_pure_val (v := .int .w64 55457#64) rfl ?_))))))
    refine buf_step_term_br ?_ ⟨rfl, rfl⟩
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    rw [show envAfter.getD 37 (.int .w64 0#64) = .int .w64 sretPtr from h37]
  · intro out m' ⟨hM', hOut⟩; subst hM' hOut
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    exact hCont stack' hLen' h60 hB0 hEs' hZero' hMsg' hD70

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5InvNtt
