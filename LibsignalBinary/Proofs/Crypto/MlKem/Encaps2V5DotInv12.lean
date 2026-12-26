/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps2DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase

/-!
# ProofLib V5 Phase 2 (`b10` post-`memcpy` → `b27`) for `mlkem768::incremental::encapsulate2`
Pure Tier-1 `BufFuncMReaches` / `BufReaches` proof (zero separation logic, zero external calls) covering
`P4` (`b10` ops 12..end → `b14`: 1-bit `msgPoly` decompression), `P5` (`b15..b22`: 3-poly NEON NTT MAC),
and `P6..P7` (`b23..b26`: in-place NEON InvNTT layers 1 & 2 exiting to `b27 [.int .w64 sretPtr]`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5DotInv12

public section

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5Encaps2Decomp (mlkemV5Encaps2_l1)
open LibsignalBinary.Generated.Crypto (lanon_20fd3809e27370e8d94213001821c248_0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (cst3b70Vec cst3b80Vec cst3b90Vec cst3ba0Vec cst3bb0Vec poly16ToBytes poly16ToBytes_length zetas_atom_length zetas_read_u16 zetas_read_u16_ne_0x8000 word128_eq_polyVec128 polyVec128_bytesToPoly16_poly16ToBytes decompress1ByteVec decompress1ByteVec_eq_polyVec128 layer1_tbl_zeta_eq layer2_tbl_zeta_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (unshufflePair nttMulChunkVecs nttMulChunkVecs_eq_polyVec128 dotFold3_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (SymVal SymBuf SymBufsMatch symEnvGet lookupNat stepMlKemOp stepMlKemOps symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim bufFuncMReaches_of_stepMlKemOps)
open CryptoGames.MLKEM (Poly16 bytesToPoly16 neonPolyNttMul16 neonInvNttStage16 decodeAndDecompress)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16 pack8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdSshl8h simdCmeqZero8h simdTbl16b simdTrn1_4s simdTrn2_4s simdTrn1_8h simdTrn2_8h simdSmull4s simdSmlal4s simdExt16b)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdZip1_2d simdZip2_2d simdIns16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (invNttLayer2VecPair_eq_polyVec128 invNttLayer4VecPair_eq_polyVec128 zip1_2d_eq_pack zip2_2d_eq_pack)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (hwBarrett8h hwBarrett8h_eq hwMontMulVec8h hwMontMulVec8h_eq neonInvNttStage16_size)
open AsmCore (leBytes128 word16OfBytesLE word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep.Pure (readSlice)

/-! ## 0. Context Bundle, 10-Cell `BufMem`, Stack Chunk Utilities, & Linear Stepper -/

private def zetasBytes : List (BitVec 8) := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes

private structure E2Ctx where
  symAddr : SymId → BitVec 64
  ab : AllocaId → BitVec 64
  tls : BitVec 64
  Stop : StepOutcome → BufMem → Prop
  sretPtr : BitVec 64
  esPtr : BitVec 64
  ekPtr : BitVec 64
  ro0 : BitVec 64
  ro2 : BitVec 64
  ro4 : BitVec 64
  ro6 : BitVec 64
  ro8 : BitVec 64
  zetasPtr : BitVec 64
  dqEs : AtomSep.Dfrac
  dqEk : AtomSep.Dfrac
  sretBytes : List (BitVec 8)
  esBytes : List (BitVec 8)
  ekBytes : List (BitVec 8)
  hSym2 : symAddr 2 = ro2
  hSym3 : symAddr 3 = zetasPtr + 134#64
  hSym4 : symAddr 4 = ro4
  hSym5 : symAddr 5 = zetasPtr + 248#64
  hSym6 : symAddr 6 = ro6
  hSym7 : symAddr 7 = zetasPtr + 124#64
  hSretLen : sretBytes.length = 128
  hEsBytesLen : esBytes.length = 2080
  hEkBytesLen : ekBytes.length = 1152

private def E2Ctx.mem (ctx : E2Ctx) (stack : List (BitVec 8)) : BufMem :=
  [ .init ctx.sretPtr .full ctx.sretBytes, .init ctx.esPtr ctx.dqEs ctx.esBytes, .init ctx.ekPtr ctx.dqEk ctx.ekBytes,
    .init (ctx.ab 0) .full stack, .init ctx.ro0 .discarded (leBytes128 cst3b70Vec), .init ctx.ro2 .discarded (leBytes128 cst3b80Vec),
    .init ctx.ro4 .discarded (leBytes128 cst3b90Vec), .init ctx.ro6 .discarded (leBytes128 cst3ba0Vec),
    .init ctx.ro8 .discarded (leBytes128 cst3bb0Vec), .init ctx.zetasPtr .discarded zetasBytes ]

private def E2Ctx.bases (ctx : E2Ctx) : Nat → BitVec 64
  | 0 => ctx.sretPtr | 1 => ctx.esPtr | 2 => ctx.ekPtr | 3 => ctx.ab 0 | 4 => ctx.ro0
  | 5 => ctx.ro2 | 6 => ctx.ro4 | 7 => ctx.ro6 | 8 => ctx.ro8 | 9 => ctx.zetasPtr | _ => 0#64

private def ro16Buf (base : BitVec 64) (v : BitVec 128) : SymBuf :=
  { base := base, len := 16, dq := .discarded, constBytes := some (leBytes128 v), chunk16 := some (fun _ => v) }
private def E2Ctx.sbufs (ctx : E2Ctx) (f : Nat → BitVec 128) (c16 : List (Nat × BitVec 128)) : List SymBuf :=
  [{ base := ctx.sretPtr, len := ctx.sretBytes.length, dq := .full, constBytes := some ctx.sretBytes },
   { base := ctx.esPtr, len := ctx.esBytes.length, dq := ctx.dqEs, constBytes := some ctx.esBytes },
   { base := ctx.ekPtr, len := ctx.ekBytes.length, dq := ctx.dqEk, constBytes := some ctx.ekBytes },
   { base := ctx.ab 0, len := 6000, dq := .full, chunk16 := some f, cache16 := c16 },
   ro16Buf ctx.ro0 cst3b70Vec, ro16Buf ctx.ro2 cst3b80Vec, ro16Buf ctx.ro4 cst3b90Vec, ro16Buf ctx.ro6 cst3ba0Vec, ro16Buf ctx.ro8 cst3bb0Vec,
   { base := ctx.zetasPtr, len := 256, dq := .discarded, constBytes := some zetasBytes }]

private def E2Ctx.reaches (ctx : E2Ctx) (b : BlockId) (sargs : List SymVal) (stack : List (BitVec 8)) : Prop :=
  BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls ctx.Stop
    b (sargs.map (SymVal.eval ctx.bases)) [] (ctx.mem stack) arm64BufRawSem
private def encaps2SymMap : SymId → Option SymVal
  | 2 => some (.ptr 5 0) | 3 => some (.ptr 9 134) | 4 => some (.ptr 6 0)
  | 5 => some (.ptr 9 248) | 6 => some (.ptr 7 0) | 7 => some (.ptr 9 124) | _ => none
private def encaps2AllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 3 0) | _ => none

private theorem encodeLE_w128_eq_leBytes128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := ProofLib.V4.Tactics.val_encodeLE_w128 v
private theorem decodeLE_w128_eq_word128 (bs : List (BitVec 8)) (off : Nat) : Val.decodeLE .w128 ((bs.drop off).take 16) = .v128 (word128OfBytesLE bs off) := by
  have hg : ∀ i < 16, ((bs.drop off).take 16).getD i 0#8 = bs.getD (off + i) 0#8 := fun i hi => by simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]
  simp only [Val.decodeLE, word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega),
    hg 8 (by omega), hg 9 (by omega), hg 10 (by omega), hg 11 (by omega), hg 12 (by omega), hg 13 (by omega), hg 14 (by omega), hg 15 (by omega), Nat.zero_add, Nat.add_zero, Nat.add_assoc]
private theorem stack_chunk16_eq_encodeLE (bs : List (BitVec 8)) (k : Nat) (hk : 16 * k + 16 ≤ bs.length) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs (16 * k))) := by
  rw [← decodeLE_w128_eq_word128 bs (16 * k)]; exact (Val.encodeLE_decodeLE .w128 (by simp; omega)).symm
private theorem take16_mul_eq_of_chunks {a b : List (BitVec 8)} :
    ∀ (n base : Nat), base + 16 * n ≤ a.length → base + 16 * n ≤ b.length →
      (∀ k < n, (a.drop (base + 16 * k)).take 16 = (b.drop (base + 16 * k)).take 16) → (a.drop base).take (16 * n) = (b.drop base).take (16 * n)
  | 0, _, _, _, _ => by simp
  | n + 1, base, ha, hb, h => by
      have h0 := h 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
      have hrest := take16_mul_eq_of_chunks (a := a) (b := b) n (base + 16) (by omega) (by omega) (fun k hk => by rw [show base + 16 + 16 * k = base + 16 * (k + 1) by omega]; exact h (k + 1) (by omega))
      have hsplit : ∀ (l : List (BitVec 8)), (l.drop base).take (16 * (n + 1)) = (l.drop base).take 16 ++ (l.drop (base + 16)).take (16 * n) := fun l => by
        rw [show 16 * (n + 1) = 16 + 16 * n by omega, List.take_add, List.drop_drop, show base + 16 = 16 + base by omega]
      rw [hsplit a, hsplit b, h0, hrest]
private theorem poly16ToBytes_chunk16 (p : Poly16) (k : Nat) (hk : k < 32) : ((poly16ToBytes p).drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨k, hk⟩)) := by
  have hlen : (poly16ToBytes p).length = 512 := poly16ToBytes_length p
  rw [stack_chunk16_eq_encodeLE (poly16ToBytes p) k (by omega), word128_eq_polyVec128 (poly16ToBytes p) ⟨k, hk⟩, polyVec128_bytesToPoly16_poly16ToBytes p ⟨k, hk⟩]
private theorem slice_eq_poly16ToBytes_of_chunks {stack : List (BitVec 8)} {base : Nat} {p : Poly16}
    (hlen : base + 512 ≤ stack.length) (h : ∀ k (hk : k < 32), word128OfBytesLE stack (base + 16 * k) = PolyVec128 p ⟨k, hk⟩) : (stack.drop base).take 512 = poly16ToBytes p := by
  have h512 : (poly16ToBytes p).length = 512 := poly16ToBytes_length p
  have hDropLen : 0 + 16 * 32 ≤ (stack.drop base).length := by rw [List.length_drop]; omega
  have hEq := take16_mul_eq_of_chunks (a := stack.drop base) (b := poly16ToBytes p) 32 0 hDropLen (by omega) fun k hk => by
    simp only [Nat.zero_add, List.drop_drop]
    have hL : (stack.drop (base + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE stack (base + 16 * k))) := by
      rw [← decodeLE_w128_eq_word128 stack (base + 16 * k)]
      exact (Val.encodeLE_decodeLE .w128 (by simp; omega)).symm
    rw [hL, h k hk, poly16ToBytes_chunk16 p k hk]
  have hR : (poly16ToBytes p).take 512 = poly16ToBytes p := List.take_of_length_le (by omega)
  rw [List.drop_zero, List.drop_zero, show (16 * 32 : Nat) = 512 from rfl, hR] at hEq
  exact hEq
private theorem lookupNat_filter_ne {α : Type} (off key : Nat) (hNe : Nat.beq off key = false) :
    ∀ l : List (Nat × α), lookupNat (l.filter (fun p => !Nat.beq p.1 off)) key = lookupNat l key
  | [] => rfl
  | (a, v) :: rest => by
      simp only [List.filter_cons]; cases hEq : Nat.beq a off with
      | true => have ha : a = off := Nat.eq_of_beq_eq_true hEq; subst ha; simp only [Bool.not_true, lookupNat, hNe]; exact lookupNat_filter_ne a key hNe rest
      | false => simp only [Bool.not_false, ↓reduceIte, lookupNat]; cases Nat.beq a key <;> [exact lookupNat_filter_ne off key hNe rest; rfl]
private theorem E2Ctx.sbufsMatch_drop_filter (ctx : E2Ctx) {f : Nat → BitVec 128} {off : Nat} {v : BitVec 128} {c16 : List (Nat × BitVec 128)} {m : BufMem}
    (h : SymBufsMatch (ctx.sbufs f ((off, v) :: c16.filter (fun p => !Nat.beq p.1 off))) m) : SymBufsMatch (ctx.sbufs f ((off, v) :: c16)) m := by
  refine ⟨h.1, fun i sb hi => ?_⟩
  have hSame : ∀ k, lookupNat ((off, v) :: c16.filter (fun p => !Nat.beq p.1 off)) k = lookupNat ((off, v) :: c16) k := fun k => by simp only [lookupNat]; cases hEq : Nat.beq off k <;> [exact lookupNat_filter_ne off k hEq c16; rfl]
  match i with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 => cases hi; exact h.2 _ _ rfl
  | 3 => cases hi; rcases h.2 3 _ rfl with ⟨c, hM, bs, rfl, hL, hB, hConst, hC16, hC8, hCh⟩
         exact ⟨_, hM, bs, rfl, hL, hB, hConst, fun k w hLk => hC16 k w (by rw [hSame]; exact hLk), hC8, fun g k hG hLk hLt => hCh g k hG (by rw [hSame]; exact hLk) hLt⟩
  | _ + 10 => cases hi

private def stepStackOp (msg : Option (List (BitVec 8))) (zetas : List (BitVec 8)) (f : Nat → BitVec 128)
    (op : Op) (senv : List SymVal) (c16 : List (Nat × BitVec 128)) : Option (List SymVal × List (Nat × BitVec 128)) :=
  match op with
  | .pure p argVars => match MlKemV5BufSim.stepMlKemPure encaps2SymMap encaps2AllocaMap p (argVars.map (symEnvGet senv)) with
      | some sv => some (sv :: senv, c16)
      | none => match p, argVars.map (symEnvGet senv) with
          | .bin .or .w64, [.val (.int .w64 0#64), .ptr i off] | .bin .or .w64, [.ptr i off, .val (.int .w64 0#64)] => some (.ptr i off :: senv, c16)
          | _, _ => none
  | .isaRaw id argVars => match MlKemV5BufSim.extractVals (argVars.map (symEnvGet senv)) with
      | some vals => match MlKemV5BufSim.evalMlKemRaw id vals with
          | some [out] => some (.val out :: senv, c16) | some outs => some (outs.reverse.map .val ++ senv, c16) | none => none
      | none => none
  | .load .w8 addrVar => match msg, symEnvGet senv addrVar with
      | some m, .ptr 3 off => if Nat.ble 2256 off && Nat.ble (off + 1) 2288 && Option.isNone (lookupNat c16 (16 * (off / 16))) then
          some (.val (.int .w8 (m.getD (off - 2256) 0#8)) :: senv, c16) else none
      | _, _ => none
  | .load .w16 addrVar => match symEnvGet senv addrVar with
      | .ptr 9 off => if Nat.ble (off + 2) 256 then some (.val (Val.decodeLE .w16 ((zetas.drop off).take 2)) :: senv, c16) else none | _ => none
  | .load .w32 addrVar => match symEnvGet senv addrVar with
      | .ptr 9 off => if Nat.ble (off + 4) 256 then some (.val (Val.decodeLE .w32 ((zetas.drop off).take 4)) :: senv, c16) else none | _ => none
  | .load .w64 addrVar => match symEnvGet senv addrVar with
      | .ptr 9 off => if Nat.ble (off + 8) 256 then some (.val (Val.decodeLE .w64 ((zetas.drop off).take 8)) :: senv, c16) else none | _ => none
  | .load .w128 addrVar => match symEnvGet senv addrVar with
      | .ptr 3 off => if Nat.ble (off + 16) 6000 && Nat.beq (off % 16) 0 then
          some (.val (.v128 (match lookupNat c16 off with | some v => v | none => f (off / 16))) :: senv, c16) else none
      | .ptr 5 0 => some (.val (.v128 cst3b80Vec) :: senv, c16) | .ptr 6 0 => some (.val (.v128 cst3b90Vec) :: senv, c16)
      | .ptr 7 0 => some (.val (.v128 cst3ba0Vec) :: senv, c16) | _ => none
  | .store .w128 addrVar valVar => match symEnvGet senv addrVar, symEnvGet senv valVar with
      | .ptr 3 off, .val (.v128 v) => if Nat.ble (off + 16) 6000 && Nat.beq (off % 16) 0 then some (senv, (off, v) :: c16) else none | _, _ => none
  | _ => none

private def stepStackOps (msg : Option (List (BitVec 8))) (zetas : List (BitVec 8)) (f : Nat → BitVec 128) :
    List Op → List SymVal → List (Nat × BitVec 128) → Option (List SymVal × List (Nat × BitVec 128))
  | [], senv, c16 => some (senv, c16)
  | op :: rest, senv, c16 => match stepStackOp msg zetas f op senv c16 with
      | some (senv', c16') => stepStackOps msg zetas f rest senv' c16' | none => none
private theorem stepStackOps_append {msg : Option (List (BitVec 8))} {zetas : List (BitVec 8)} {f : Nat → BitVec 128}
    {ops1 ops2 : List Op} {e0 e1 e2 : List SymVal} {c0 c1 c2 : List (Nat × BitVec 128)}
    (h1 : stepStackOps msg zetas f ops1 e0 c0 = some (e1, c1)) (h2 : stepStackOps msg zetas f ops2 e1 c1 = some (e2, c2)) :
    stepStackOps msg zetas f (ops1 ++ ops2) e0 c0 = some (e2, c2) := by
  induction ops1 generalizing e0 c0 with
  | nil => simp only [stepStackOps, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons op tl ih => simp only [List.cons_append, stepStackOps] at h1 ⊢; cases hOne : stepStackOp msg zetas f op e0 c0 with
      | none => rw [hOne] at h1; cases h1 | some p => rcases p with ⟨ea, ca⟩; rw [hOne] at h1; exact ih h1
private theorem envGet_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) (v : VarId) :
    envGet (senv.map (SymVal.eval bases)) v = (symEnvGet senv v).eval bases := by
  simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]; cases senv[v]? <;> rfl
private theorem envGetList_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) :
    ∀ (vs : List VarId), envGetList (senv.map (SymVal.eval bases)) vs = (vs.map (symEnvGet senv)).map (SymVal.eval bases)
  | [] => rfl
  | v :: vs => by simp only [envGetList, List.map_cons, envGetList_map_symVal bases senv vs, List.cons.injEq, and_true]; exact envGet_map_symVal bases senv v
private theorem E2Ctx.bases_agree (ctx : E2Ctx) (f : Nat → BitVec 128) (c16 : List (Nat × BitVec 128)) :
    ∀ i sb, (ctx.sbufs f c16)[i]? = some sb → sb.base = ctx.bases i := fun i sb hi => by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hi; rfl | _ + 10 => cases hi

private theorem E2Ctx.bufFuncMReaches_of_stepStackOps (ctx : E2Ctx) {α : Type} {msg : Option (List (BitVec 8))} {f : Nat → BitVec 128}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List SymVal} {c16 c16' : List (Nat × BitVec 128)}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop} {m : BufMem}
    (hMsg : ∀ m0, msg = some m0 → m0.length = 32 ∧ ∀ q, (q = 141 ∨ q = 142) → Val.encodeLE .w128 (.v128 (f q)) = (m0.drop (16 * (q - 141))).take 16)
    (hStep : stepStackOps msg zetasBytes f ops senv c16 = some (senv', c16')) (hMatch : SymBufsMatch (ctx.sbufs f c16) m)
    (hCont : ∀ m', SymBufsMatch (ctx.sbufs f c16') m' → BufFuncMReaches m' (evalPromotedOps ctx.symAddr ctx.ab ctx.tls rest (senv'.map (SymVal.eval ctx.bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps ctx.symAddr ctx.ab ctx.tls (ops.map .orig ++ rest) (senv.map (SymVal.eval ctx.bases)) regs k) Q arm64BufRawSem := by
  have hSym : ∀ s sv, encaps2SymMap s = some sv → sv.eval ctx.bases = .int .w64 (ctx.symAddr s) := fun s sv h => by
    match s with
    | 2 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym2] | 3 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym3]
    | 4 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym4] | 5 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym5]
    | 6 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym6] | 7 => cases h; simp [E2Ctx.bases, SymVal.eval, ctx.hSym7]
    | 0 | 1 | _ + 8 => cases h
  have hAlloca : ∀ slot sv, encaps2AllocaMap slot = some sv → sv.eval ctx.bases = .int .w64 (ctx.ab slot) := fun slot sv h => by
    match slot with | 0 => cases h; rfl | _ + 1 => cases h
  induction ops generalizing senv c16 m with
  | nil => simp only [stepStackOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont m hMatch
  | cons op tl ih =>
      simp only [stepStackOps] at hStep
      cases hOne : stepStackOp msg zetasBytes f op senv c16 with
      | none => rw [hOne] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv1, c16_1⟩; rw [hOne] at hStep; have hBases := ctx.bases_agree f c16
          rw [show (op :: tl).map PromotedOp.orig ++ rest = [op].map PromotedOp.orig ++ (tl.map PromotedOp.orig ++ rest) from rfl]
          cases op with
          | pure pop argVars =>
              have hOrPtr : ∀ {i off : Nat}, pop = .bin .or .w64 →
                  (argVars.map (symEnvGet senv) = [.val (.int .w64 0#64), .ptr i off] ∨ argVars.map (symEnvGet senv) = [.ptr i off, .val (.int .w64 0#64)]) →
                  senv1 = .ptr i off :: senv → c16_1 = c16 → BufFuncMReaches m (evalPromotedOps ctx.symAddr ctx.ab ctx.tls
                    ([Op.pure pop argVars].map PromotedOp.orig ++ (tl.map PromotedOp.orig ++ rest)) (senv.map (SymVal.eval ctx.bases)) regs k) Q arm64BufRawSem := by
                intro i off hp hArgs hs1 hc1; subst hp hs1 hc1
                have hEv : evalCorePureOp ctx.symAddr ctx.ab ctx.tls (.bin .or .w64) (envGetList (senv.map (SymVal.eval ctx.bases)) argVars) = (SymVal.ptr i off).eval ctx.bases := by
                  rw [envGetList_map_symVal]; rcases hArgs with hA | hA <;> rw [hA] <;> cases off <;> simp [SymVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_or]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalPromotedOps, hEv]; exact ih hStep hMatch
              simp only [stepStackOp] at hOne
              cases hP : MlKemV5BufSim.stepMlKemPure encaps2SymMap encaps2AllocaMap pop (argVars.map (symEnvGet senv)) with
              | some sv => rw [hP] at hOne; cases hOne; exact bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca (by simp [stepMlKemOps, stepMlKemOp, hP]) hMatch (fun _ hM1 => ih hStep hM1)
              | none =>
                  rw [hP] at hOne; simp only at hOne; split at hOne
                  · cases hOne; exact hOrPtr rfl (Or.inl (by assumption)) rfl rfl
                  · cases hOne; exact hOrPtr rfl (Or.inr (by assumption)) rfl rfl
                  · cases hOne
          | isaRaw id argVars =>
              refine bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca ?_ hMatch (fun _ hM1 => ih hStep hM1); simp only [stepStackOp] at hOne
              cases hE : MlKemV5BufSim.extractVals (argVars.map (symEnvGet senv)) with
              | none => rw [hE] at hOne; cases hOne
              | some vals =>
                  rw [hE] at hOne; simp only at hOne; cases hR : MlKemV5BufSim.evalMlKemRaw id vals with
                  | none => rw [hR] at hOne; cases hOne
                  | some outs => rw [hR] at hOne; cases outs with | nil => cases hOne; simp [stepMlKemOps, stepMlKemOp, hE, hR] | cons _ os => cases os <;> (cases hOne; simp [stepMlKemOps, stepMlKemOp, hE, hR])
          | load w addrVar => cases w with
              | w8 =>
                  simp only [stepStackOp] at hOne
                  cases hM : msg with
                  | none => rw [hM] at hOne; cases hOne
                  | some m0 =>
                      rw [hM] at hOne
                      cases hA : symEnvGet senv addrVar with
                      | ptr idx off =>
                          rw [hA] at hOne; match idx with
                          | 3 =>
                              by_cases hCond : (Nat.ble 2256 off && Nat.ble (off + 1) 2288 && Option.isNone (lookupNat c16 (16 * (off / 16)))) = true
                              · simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOne; rcases hOne with ⟨rfl, rfl⟩
                                rcases hMsg m0 hM with ⟨hMsgLen, hMsgChunk⟩; simp only [Bool.and_eq_true, Nat.ble_eq, Option.isNone_iff_eq_none] at hCond; rcases hCond with ⟨⟨hLo, hHi⟩, hNone⟩
                                rcases hMatch.2 3 _ rfl with ⟨_, hM3, bs, rfl, hBsLen, _, _, _, _, hChunkM⟩
                                have hTake16 : (bs.drop (16 * (off / 16))).take 16 = (m0.drop (16 * (off / 16 - 141))).take 16 := by rw [hChunkM f (off / 16) rfl hNone (by dsimp only; omega), hMsgChunk (off / 16) (by omega)]
                                have hByte : (bs.drop off).take 1 = [m0.getD (off - 2256) 0#8] := by
                                  have hDrop : (bs.drop off).take 1 = (((bs.drop (16 * (off / 16))).take 16).drop (off % 16)).take 1 := by
                                    rw [List.drop_take, List.drop_drop, show 16 * (off / 16) + off % 16 = off by omega, List.take_take, Nat.min_eq_left (by omega)]
                                  rw [hDrop, hTake16, List.drop_take, List.drop_drop, show 16 * (off / 16 - 141) + off % 16 = off - 2256 by omega, List.take_take, Nat.min_eq_left (by omega), List.take_one_drop_eq_of_lt_length (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                                have hAddr : (envGet (senv.map (SymVal.eval ctx.bases)) addrVar).as64 = ctx.ab 0 + BitVec.ofNat 64 off := by rw [envGet_map_symVal, hA]; cases off <;> simp [SymVal.eval, Val.as64, E2Ctx.bases]
                                have hRead : (BufCell.init (ctx.ab 0) .full bs).read (ctx.ab 0 + BitVec.ofNat 64 off) .w8 = some (.int .w8 (m0.getD (off - 2256) 0#8)) := by
                                  have hSub : ((ctx.ab 0 + BitVec.ofNat 64 off) - ctx.ab 0).toNat = off := by rw [show (ctx.ab 0 + BitVec.ofNat 64 off) - ctx.ab 0 = BitVec.ofNat 64 off by bv_solve]; simp; omega
                                  simp only [BufCell.read, hSub, hBsLen, MemW.bytes]; rw [ite_eq_left (by omega), hByte]; simp [Val.decodeLE]
                                exact buf_step_load_at 3 hAddr hM3 hRead (ih hStep hMatch)
                              · simp only [hCond] at hOne; cases hOne
                          | 0 | 1 | 2 | _ + 4 => cases hOne
                      | _ => rw [hA] at hOne; cases hOne
              | w16 | w32 | w64 =>
                  refine bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca ?_ hMatch (fun _ hM1 => ih hStep hM1); simp only [stepStackOp] at hOne
                  cases hA : symEnvGet senv addrVar with
                  | ptr idx off =>
                      rw [hA] at hOne; match idx with
                      | 9 => simp only at hOne; split at hOne <;> [(cases hOne; simp only [Nat.ble_eq] at *; simp [stepMlKemOps, stepMlKemOp, hA, E2Ctx.sbufs, MlKemV5BufSim.symBufLoad, MemW.bytes, lookupNat]; omega); cases hOne]
                      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 10 => cases hOne
                  | _ => rw [hA] at hOne; cases hOne
              | w128 =>
                  refine bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca ?_ hMatch (fun _ hM1 => ih hStep hM1); simp only [stepStackOp] at hOne
                  cases hA : symEnvGet senv addrVar with
                  | ptr idx off =>
                      rw [hA] at hOne; match idx with
                      | 3 =>
                          by_cases hCond : (Nat.ble (off + 16) 6000 && Nat.beq (off % 16) 0) = true
                          · simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOne; rcases hOne with ⟨rfl, rfl⟩; simp only [Bool.and_eq_true] at hCond
                            simp only [stepMlKemOps, stepMlKemOp, hA, E2Ctx.sbufs, MlKemV5BufSim.symBufLoad, MemW.bytes, hCond.1, hCond.2, ite_true, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]; cases lookupNat c16 off <;> rfl
                          · simp only [hCond] at hOne; cases hOne
                      | 5 | 6 | 7 => cases off with | zero => cases hOne; simp [stepMlKemOps, stepMlKemOp, hA, E2Ctx.sbufs, ro16Buf, MlKemV5BufSim.symBufLoad, MemW.bytes, lookupNat] | succ _ => cases hOne
                      | 0 | 1 | 2 | 4 | _ + 8 => cases hOne
                  | _ => rw [hA] at hOne; cases hOne
          | store w addrVar valVar => cases w with
              | w128 =>
                  simp only [stepStackOp] at hOne
                  cases hA : symEnvGet senv addrVar with
                  | ptr idx off =>
                      rw [hA] at hOne; match idx with
                      | 3 =>
                          cases hV : symEnvGet senv valVar with
                          | val v =>
                              rw [hV] at hOne; cases v with
                              | v128 v128 =>
                                  simp only at hOne; by_cases hCond : (Nat.ble (off + 16) 6000 && Nat.beq (off % 16) 0) = true
                                  · simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOne; rcases hOne with ⟨rfl, rfl⟩; simp only [Bool.and_eq_true] at hCond
                                    have hOne' : stepMlKemOps encaps2SymMap encaps2AllocaMap [.store .w128 addrVar valVar] senv (ctx.sbufs f c16) =
                                        some (senv, ctx.sbufs f ((off, v128) :: c16.filter (fun p => !Nat.beq p.1 off))) := by
                                      simp [stepMlKemOps, stepMlKemOp, hA, hV, E2Ctx.sbufs, MlKemV5BufSim.symBufStore, MlKemV5BufSim.isDfracFull, MemW.bytes, hCond.2]; refine ⟨rfl, by simp only [Nat.ble_eq] at hCond; omega⟩
                                    exact bufFuncMReaches_of_stepMlKemOps hBases hSym hAlloca hOne' hMatch (fun _ hM1 => ih hStep (ctx.sbufsMatch_drop_filter hM1))
                                  · simp only [hCond] at hOne; cases hOne
                              | _ => cases hOne
                          | _ => rw [hV] at hOne; cases hOne
                      | 0 | 1 | 2 | _ + 4 => cases hOne
                  | _ => rw [hA] at hOne; cases hOne
              | _ => simp only [stepStackOp] at hOne; cases hOne
          | _ => simp only [stepStackOp] at hOne; cases hOne

private theorem symBuf_ro16_matches (base : BitVec 64) (v : BitVec 128) :
    MlKemV5BufSim.SymBuf.Matches (ro16Buf base v) (.init base .discarded (leBytes128 v)) := by
  refine ⟨leBytes128 v, rfl, by simp [ro16Buf], (by decide : 16 ≤ 2 ^ 64), (fun _ h => by cases h; rfl), (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun f k hCh _ hLt => ?_⟩
  cases hCh; dsimp only [ro16Buf] at hLt; have hk0 : k = 0 := (by omega); subst hk0; simp [encodeLE_w128_eq_leBytes128]
private theorem E2Ctx.sbufs_match (ctx : E2Ctx) {stack : List (BitVec 8)} (hStackLen : stack.length = 6000) :
    SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE stack (16 * k)) []) (ctx.mem stack) := by
  have hzl : zetasBytes.length = 256 := zetas_atom_length
  refine symBufsMatch_cons (MlKemV5BufSim.SymBuf.Matches.init_constBytes (by rw [ctx.hSretLen]; decide)) (symBufsMatch_cons (MlKemV5BufSim.SymBuf.Matches.init_constBytes (by rw [ctx.hEsBytesLen]; decide))
    (symBufsMatch_cons (MlKemV5BufSim.SymBuf.Matches.init_constBytes (by rw [ctx.hEkBytesLen]; decide)) (symBufsMatch_cons ?_
      (symBufsMatch_cons (symBuf_ro16_matches ctx.ro0 cst3b70Vec) (symBufsMatch_cons (symBuf_ro16_matches ctx.ro2 cst3b80Vec)
        (symBufsMatch_cons (symBuf_ro16_matches ctx.ro4 cst3b90Vec) (symBufsMatch_cons (symBuf_ro16_matches ctx.ro6 cst3ba0Vec)
          (symBufsMatch_cons (symBuf_ro16_matches ctx.ro8 cst3bb0Vec) (symBufsMatch_cons ?_ symBufsMatch_nil)))))))))
  · exact ⟨stack, rfl, hStackLen, (by decide : 6000 ≤ 2 ^ 64), (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun _ k hCh _ hLt => by cases hCh; dsimp only at hLt; exact stack_chunk16_eq_encodeLE stack k (by rw [hStackLen]; exact hLt)⟩
  · simpa [hzl] using (MlKemV5BufSim.SymBuf.Matches.init_constBytes (base := ctx.zetasPtr) (dq := .discarded) (bs := zetasBytes) (by rw [hzl]; decide))
private theorem symBufsMatch_const_elim {sb : SymBuf} {sbufs : List SymBuf} {m : BufMem} {cb : List (BitVec 8)}
    (hCb : sb.constBytes = some cb) (h : SymBufsMatch (sb :: sbufs) m) : ∃ rest, m = .init sb.base sb.dq cb :: rest ∧ SymBufsMatch sbufs rest := by
  rcases symBufsMatch_cons_elim h with ⟨_, rest, rfl, ⟨bs, rfl, _, _, hC, _⟩, hT⟩; exact ⟨rest, by rw [hC cb hCb], hT⟩
private theorem E2Ctx.sbufs_elim (ctx : E2Ctx) {f : Nat → BitVec 128} {c16 : List (Nat × BitVec 128)} {m' : BufMem}
    (hMatch : SymBufsMatch (ctx.sbufs f c16) m') :
    ∃ stack' : List (BitVec 8), m' = ctx.mem stack' ∧ stack'.length = 6000 ∧
      MlKemV5BufSim.SymBuf.Matches { base := ctx.ab 0, len := 6000, dq := .full, chunk16 := some f, cache16 := c16 } (.init (ctx.ab 0) .full stack') := by
  simp only [E2Ctx.sbufs, ro16Buf] at hMatch
  rcases symBufsMatch_const_elim rfl hMatch with ⟨_, rfl, h1⟩; rcases symBufsMatch_const_elim rfl h1 with ⟨_, rfl, h2⟩; rcases symBufsMatch_const_elim rfl h2 with ⟨_, rfl, h3⟩
  rcases symBufsMatch_cons_elim h3 with ⟨_, _, rfl, ⟨stack', rfl, hLen, hBnd, hConst, hC16, hC8, hCh⟩, h4⟩
  rcases symBufsMatch_const_elim rfl h4 with ⟨_, rfl, h5⟩; rcases symBufsMatch_const_elim rfl h5 with ⟨_, rfl, h6⟩; rcases symBufsMatch_const_elim rfl h6 with ⟨_, rfl, h7⟩
  rcases symBufsMatch_const_elim rfl h7 with ⟨_, rfl, h8⟩; rcases symBufsMatch_const_elim rfl h8 with ⟨_, rfl, h9⟩; rcases symBufsMatch_const_elim rfl h9 with ⟨_, rfl, h10⟩
  have hNil := symBufsMatch_nil_elim h10; subst hNil; exact ⟨stack', rfl, hLen, stack', rfl, hLen, hBnd, hConst, hC16, hC8, hCh⟩
private theorem E2Ctx.step_br (ctx : E2Ctx) {msg : Option (List (BitVec 8))} {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {sargs senv' : List SymVal} {c16' : List (Nat × BitVec 128)} {stack : List (BitVec 8)}
    (hLen : stack.length = 6000) (hBlk : mlkemV5Encaps2_l1.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hMsg : ∀ m0, msg = some m0 → m0.length = 32 ∧ ∀ q, (q = 141 ∨ q = 142) → Val.encodeLE .w128 (.v128 (word128OfBytesLE stack (16 * q))) = (m0.drop (16 * (q - 141))).take 16)
    (hStep : stepStackOps msg zetasBytes (fun k => word128OfBytesLE stack (16 * k)) blk.ops sargs.reverse [] = some (senv', c16'))
    (hNext : ∀ stack', stack'.length = 6000 →
      MlKemV5BufSim.SymBuf.Matches { base := ctx.ab 0, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE stack (16 * k)), cache16 := c16' } (.init (ctx.ab 0) .full stack') →
      ctx.reaches nextBlk (nextArgs.map (symEnvGet senv')) stack') : ctx.reaches b sargs stack := by
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
  rw [← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
  exact ctx.bufFuncMReaches_of_stepStackOps hMsg hStep (ctx.sbufs_match hLen) fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm]; refine BufFuncMReaches.ret ?_; rw [envGetList_map_symVal]
    rcases ctx.sbufs_elim hM' with ⟨stack', rfl, hLen', hMs'⟩; exact hNext stack' hLen' hMs'
private theorem E2Ctx.step_condBr (ctx : E2Ctx) {b tb eb : BlockId} {blk : V4Block} {condVar : VarId} {tArgs eArgs : List VarId} {cond : Bool}
    {sargs senv' : List SymVal} {c16' : List (Nat × BitVec 128)} {stack : List (BitVec 8)}
    (hLen : stack.length = 6000) (hBlk : mlkemV5Encaps2_l1.blocks[b]? = some blk) (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hStep : stepStackOps none zetasBytes (fun k => word128OfBytesLE stack (16 * k)) blk.ops sargs.reverse [] = some (senv', c16'))
    (hCond : (symEnvGet senv' condVar).eval ctx.bases = .bool cond)
    (hNext : ∀ stack', stack'.length = 6000 →
      MlKemV5BufSim.SymBuf.Matches { base := ctx.ab 0, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE stack (16 * k)), cache16 := c16' } (.init (ctx.ab 0) .full stack') →
      if cond then ctx.reaches tb (tArgs.map (symEnvGet senv')) stack' else ctx.reaches eb (eArgs.map (symEnvGet senv')) stack') : ctx.reaches b sargs stack := by
  refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
  rw [← List.map_reverse, ← List.append_nil (blk.ops.map PromotedOp.orig)]
  exact ctx.bufFuncMReaches_of_stepStackOps (msg := none) (fun _ h => nomatch h) hStep (ctx.sbufs_match hLen) fun m' hM' => by
    simp only [evalPromotedOps, hTerm, evalPromotedTerm, envGet_map_symVal, hCond]
    rcases ctx.sbufs_elim hM' with ⟨stack', rfl, hLen', hMs'⟩; have hN := hNext stack' hLen' hMs'
    cases cond <;> (simp only [Val.asBool, ite_true] at hN ⊢; refine BufFuncMReaches.ret ?_; rw [envGetList_map_symVal]; exact hN)

private theorem lookupNat_none_of_not_mem {α : Type} : ∀ (l : List (Nat × α)) (k : Nat), k ∉ l.map Prod.fst → lookupNat l k = none
  | [], _, _ => rfl
  | (a, _) :: rest, k, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [lookupNat]
      have hne : Nat.beq a k = false := by cases hEq : Nat.beq a k <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hEq).symm h.1]
      rw [hne]; exact lookupNat_none_of_not_mem rest k h.2
private theorem addPtrU64_small (i off n : Nat) (hn : n < 2 ^ 63) : MlKemV5BufSim.addPtrU64 i off (BitVec.ofNat 64 n) = .ptr i (off + n) := by
  simp only [MlKemV5BufSim.addPtrU64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hf : Nat.ble 0x8000000000000000 n = false := by cases h : Nat.ble 0x8000000000000000 n <;> [rfl; (rw [Nat.ble_eq] at h; omega)]
  rw [hf]; rfl
private theorem addPtrU64_neg (i off k : Nat) (hk0 : 0 < k) (hk : k ≤ off) (hk63 : k ≤ 2 ^ 63) :
    MlKemV5BufSim.addPtrU64 i off (BitVec.ofNat 64 (2 ^ 64 - k)) = .ptr i (off - k) := by
  simp only [MlKemV5BufSim.addPtrU64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  rw [show Nat.ble 0x8000000000000000 (2 ^ 64 - k) = true by simp [Nat.ble_eq]; omega,
      show 0x10000000000000000 - (2 ^ 64 - k) = k by omega, show Nat.ble k off = true by simp [Nat.ble_eq]; omega]; rfl
private theorem decodeLE_w16_eq_word16 (bs : List (BitVec 8)) (off : Nat) : Val.decodeLE .w16 ((bs.drop off).take 2) = .int .w16 (word16OfBytesLE (readSlice bs off 2) 0) := rfl
private theorem decodeLE_w32_eq_word32 (bs : List (BitVec 8)) (off : Nat) : Val.decodeLE .w32 ((bs.drop off).take 4) = .int .w32 (word32OfBytesLE (readSlice bs off 4) 0) := rfl
private theorem decodeLE_w64_eq_word64 (bs : List (BitVec 8)) (off : Nat) : Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (word64OfBytesLE (readSlice bs off 8) 0) := rfl
private theorem word128_eq_of_take16_encodeLE {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (h : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) : word128OfBytesLE bs off = v := by
  have hD := congrArg (Val.decodeLE .w128) h; rw [decodeLE_w128_eq_word128, Val.decodeLE_encodeLE .w128 rfl] at hD; exact Val.v128.inj hD
private theorem stack_chunk_of_matches_some {stackPtr : BitVec 64} {f : Nat → BitVec 128} {c : List (Nat × BitVec 128)}
    {stack' : List (BitVec 8)} {k : Nat} {v : BitVec 128}
    (hM : MlKemV5BufSim.SymBuf.Matches { base := stackPtr, len := 6000, dq := .full, chunk16 := some f, cache16 := c } (.init stackPtr .full stack'))
    (hLk : lookupNat c (16 * k) = some v) : word128OfBytesLE stack' (16 * k) = v :=
  word128_eq_of_take16_encodeLE (MlKemV5BufSim.SymBuf.Matches.get_cache16 hM hLk).2.2
private theorem stack_chunk_of_matches_none {stackPtr : BitVec 64} {f : Nat → BitVec 128} {c : List (Nat × BitVec 128)}
    {stack' : List (BitVec 8)} {k : Nat}
    (hM : MlKemV5BufSim.SymBuf.Matches { base := stackPtr, len := 6000, dq := .full, chunk16 := some f, cache16 := c } (.init stackPtr .full stack'))
    (hLk : lookupNat c (16 * k) = none) (hk : k < 375) : word128OfBytesLE stack' (16 * k) = f k :=
  word128_eq_of_take16_encodeLE (MlKemV5BufSim.SymBuf.Matches.get_chunk16 hM rfl hLk (by dsimp only; omega))
private theorem stack_slice_preserved {stack stack' : List (BitVec 8)} {base k0 n : Nat}
    (hLen : stack.length = 6000) (hLen' : stack'.length = 6000) (hBase : base = 16 * k0) (hBnd : k0 + n ≤ 375)
    (hChunks : ∀ k < n, word128OfBytesLE stack' (16 * (k0 + k)) = word128OfBytesLE stack (16 * (k0 + k))) :
    (stack'.drop base).take (16 * n) = (stack.drop base).take (16 * n) := by
  subst hBase; refine take16_mul_eq_of_chunks n (16 * k0) (by omega) (by omega) fun k hk => ?_
  rw [show 16 * k0 + 16 * k = 16 * (k0 + k) by omega, stack_chunk16_eq_encodeLE stack' (k0 + k) (by omega), stack_chunk16_eq_encodeLE stack (k0 + k) (by omega), hChunks k hk]
private def stepBlk (msg : Option (List (BitVec 8))) (zetas : List (BitVec 8)) (f : Nat → BitVec 128)
    (ops : List Op) (targs : List VarId) (senv : List SymVal) : Option (List SymVal × List (Nat × BitVec 128)) :=
  (stepStackOps msg zetas f ops senv []).map fun (e', c16') => (targs.map (symEnvGet e'), c16')
private theorem stepBlk_elim {msg : Option (List (BitVec 8))} {zetas : List (BitVec 8)} {f : Nat → BitVec 128}
    {ops : List Op} {targs : List VarId} {senv a' : List SymVal} {c' : List (Nat × BitVec 128)}
    (h : stepBlk msg zetas f ops targs senv = some (a', c')) :
    ∃ e', stepStackOps msg zetas f ops senv [] = some (e', c') ∧ targs.map (symEnvGet e') = a' := by
  simp only [stepBlk] at h; cases hS : stepStackOps msg zetas f ops senv [] with
  | none => rw [hS] at h; cases h
  | some p => rcases p with ⟨e', c''⟩; rw [hS] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨e', rfl, rfl⟩

/-! ## 1. Phase `P4`: `b10` (ops 12..end) → `b14` → `b15` (`msgPoly` Decompression) -/

private def p4Z (b : BitVec 8) : BitVec 64 := b.zeroExtend 64
private def p4Dup (b : BitVec 8) : BitVec 128 := dup8x16 ((p4Z b).truncate 16)
private def p4Shl (b : BitVec 8) : BitVec 128 := simdSshl8h (p4Dup b) cst3b80Vec
private def p4And (b : BitVec 8) : BitVec 128 := p4Shl b &&& 5192376087906286159508272029171713#128
private def p4Eqz (b : BitVec 8) : BitVec 128 := simdCmeqZero8h (p4And b)
private def rawDecomp1 (b : BitVec 8) : BitVec 128 := dup8x16 ((BitVec.zeroExtend 64 1665#32).truncate 16) &&& ~~~(p4Eqz b)
private theorem rawDecomp1_eq (b : BitVec 8) : rawDecomp1 b = decompress1ByteVec b := by
  have h1 : (5192376087906286159508272029171713#128 : BitVec 128) = dup8x16 1#16 := by decide
  simp only [rawDecomp1, p4Eqz, p4And, p4Shl, p4Dup, p4Z, decompress1ByteVec, h1, show (BitVec.zeroExtend 64 1665#32).truncate 16 = 1665#16 from rfl]

private def b10TermArgs : List VarId := [5, 103, 102, 92, 3, 57, 77, 73, 10, 0, 9, 14, 8, 39, 15, 13, 2, 25]
private def b11TermArgs : List VarId := [60, 98, 97, 96, 10, 94, 93, 92, 2, 0, 14, 8, 6, 27, 1, 9, 3]
private def b12TermArgs : List VarId := [101, 15, 100, 99, 98, 4, 96, 95, 94, 6, 5, 13, 21, 0, 9, 3, 1, 10]
private def b13TermArgs : List VarId := [91, 68, 89, 88, 87, 31, 0, 2, 27, 63, 33, 75, 71]
private def b14TermArgs : List VarId := [105, 104, 103, 102, 101, 2, 97, 96, 94, 93, 34, 37, 40, 43, 46, 49, 52, 55, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31]
private def p4Sargs11 (msg : List (BitVec 8)) (sretPtr : BitVec 64) : List SymVal :=
  let b := fun i => msg.getD i 0#8; let v := fun x => SymVal.val (.v128 x)
  [.val (.int .w64 (p4Z (b 12))), .val (.int .w64 sretPtr), .ptr 3 3952, .ptr 3 5488, v (p4Shl (b 8)), v (dup8x16 ((BitVec.zeroExtend 64 1665#32).truncate 16)),
   v cst3b80Vec, v 5192376087906286159508272029171713#128, .val (.int .w64 (p4Z (b 13))), v (p4Dup (b 11)), v (rawDecomp1 (b 2)), v (rawDecomp1 (b 3)),
   v (p4And (b 4)), v (p4Dup (b 5)), v (p4Shl (b 6)), v (p4And (b 7)), v (p4Shl (b 9)), v (p4Dup (b 10))]
private def p4Sargs12 (msg : List (BitVec 8)) (sretPtr : BitVec 64) : List SymVal :=
  let b := fun i => msg.getD i 0#8; let v := fun x => SymVal.val (.v128 x)
  [.val (.int .w64 0#64), .val (.int .w64 sretPtr), .ptr 3 3952, .ptr 3 5488, v (p4Eqz (b 12)), v (dup8x16 ((BitVec.zeroExtend 64 1665#32).truncate 16)),
   v cst3b80Vec, v 5192376087906286159508272029171713#128, v (rawDecomp1 (b 13)), v (p4And (b 14)), v (p4Shl (b 15)), v (p4Shl (b 16)),
   v (p4Dup (b 17)), v (p4Dup (b 18)), v (p4Dup (b 19)), v (p4Dup (b 20)), .val (.int .w64 (p4Z (b 21)))]
private def p4Sargs13 (msg : List (BitVec 8)) (sretPtr : BitVec 64) : List SymVal :=
  let b := fun i => msg.getD i 0#8; let v := fun x => SymVal.val (.v128 x)
  [.val (.int .w64 0#64), .val (.int .w64 (p4Z (b 30))), .val (.int .w64 sretPtr), .ptr 3 3952, .ptr 3 5488, v (p4And (b 23)),
   v (dup8x16 ((BitVec.zeroExtend 64 1665#32).truncate 16)), v cst3b80Vec, v 5192376087906286159508272029171713#128, .val (.int .w64 (p4Z (b 31))),
   v (p4Shl (b 24)), v (p4Dup (b 25)), v (p4And (b 22)), v (p4Shl (b 26)), v (p4Dup (b 27)), v (p4Dup (b 28)), .val (.int .w64 (BitVec.zeroExtend 64 3329#32)), .val (.int .w64 (p4Z (b 29)))]
private def p4Sargs14 (msg : List (BitVec 8)) (sretPtr : BitVec 64) : List SymVal :=
  let b := fun i => msg.getD i 0#8
  [.val (.int .w64 0#64), .ptr 9 134, .val (.int .w64 sretPtr), .ptr 3 3952, .ptr 3 5488, .val (.v128 (rawDecomp1 (b 29))), .val (.v128 0#128),
   .val (.v128 0#128), .val (.v128 0#128), .ptr 3 208, .val (.v128 (rawDecomp1 (b 28))), .val (.int .w64 (BitVec.zeroExtend 64 3329#32)), .val (.int .w64 (BitVec.zeroExtend 64 62209#32))]
private def p4Sargs15 (sretPtr : BitVec 64) : List SymVal :=
  [.val (.int .w64 0#64), .ptr 9 134, .val (.int .w64 sretPtr), .ptr 3 3952, .ptr 3 5488, .val (.v128 0#128), .val (.v128 0#128),
   .ptr 3 208, .val (.int .w64 (BitVec.zeroExtend 64 3329#32)), .val (.int .w64 (BitVec.zeroExtend 64 62209#32))] ++ List.replicate 18 (.val (.v128 0#128))
private def p4B10Cache (msg : List (BitVec 8)) : List (Nat × BitVec 128) := [(2432, rawDecomp1 (msg.getD 1 0#8)), (2416, rawDecomp1 (msg.getD 0 0#8))]
private def p4B11Cache (msg : List (BitVec 8)) : List (Nat × BitVec 128) :=
  let d := fun i => rawDecomp1 (msg.getD i 0#8)
  [(2560, d 9), (2512, d 6), (2592, d 11), (2496, d 5), (2544, d 8), (2576, d 10), (2480, d 4), (2528, d 7), (2464, d 3), (2448, d 2)]
private def p4B12Cache (msg : List (BitVec 8)) : List (Nat × BitVec 128) :=
  let d := fun i => rawDecomp1 (msg.getD i 0#8)
  [(2752, d 21), (2688, d 17), (2720, d 19), (2736, d 20), (2704, d 18), (2672, d 16), (2656, d 15), (2640, d 14), (2608, d 12), (2624, d 13)]
private def p4B13Cache (msg : List (BitVec 8)) : List (Nat × BitVec 128) :=
  let d := fun i => rawDecomp1 (msg.getD i 0#8)
  [(160, 0#128), (144, 0#128), (2992, 0#128), (3008, 0#128), (192, 0#128), (176, 0#128), (2960, 0#128), (2976, 0#128), (2928, 0#128), (2944, 0#128),
   (2912, d 31), (2896, d 30), (2848, d 27), (2816, d 25), (2832, d 26), (2800, d 24), (2768, d 22), (2784, d 23)]
private def p4B14Cache (msg : List (BitVec 8)) : List (Nat × BitVec 128) :=
  let d := fun i => rawDecomp1 (msg.getD i 0#8)
  [(2880, d 29), (2864, d 28), (0, 0#128)] ++ ((List.range 19).map fun k => (3136 + 16 * k, 0#128)) ++
  [(32, 0#128), (16, 0#128), (3120, 0#128), (64, 0#128), (48, 0#128), (3088, 0#128), (3104, 0#128), (96, 0#128), (80, 0#128), (3056, 0#128), (3072, 0#128), (128, 0#128), (112, 0#128), (3024, 0#128), (3040, 0#128)]
private def p4Senv10 (sretPtr : BitVec 64) (v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Val) : List SymVal :=
  [.val v0, .ptr 3 5488, .val v2, .val v3, .val v4, .val v5, .val v6, .val v7, .val v8, .val v9, .val v10, .ptr 3 3952, .val (.int .w64 sretPtr)]
private theorem p4B10Cache_keys (msg : List (BitVec 8)) : (p4B10Cache msg).map Prod.fst = [2432, 2416] := rfl
private theorem p4B11Cache_keys (msg : List (BitVec 8)) : (p4B11Cache msg).map Prod.fst = [2560, 2512, 2592, 2496, 2544, 2576, 2480, 2528, 2464, 2448] := rfl
private theorem p4B12Cache_keys (msg : List (BitVec 8)) : (p4B12Cache msg).map Prod.fst = [2752, 2688, 2720, 2736, 2704, 2672, 2656, 2640, 2608, 2624] := rfl
private theorem p4B13Cache_keys (msg : List (BitVec 8)) : (p4B13Cache msg).map Prod.fst = [160, 144, 2992, 3008, 192, 176, 2960, 2976, 2928, 2944, 2912, 2896, 2848, 2816, 2832, 2800, 2768, 2784] := rfl
private theorem p4B14Cache_keys (msg : List (BitVec 8)) : (p4B14Cache msg).map Prod.fst = [2880, 2864, 0, 3136, 3152, 3168, 3184, 3200, 3216, 3232, 3248, 3264, 3280, 3296, 3312, 3328, 3344, 3360, 3376, 3392, 3408, 3424, 32, 16, 3120, 64, 48, 3088, 3104, 96, 80, 3056, 3072, 128, 112, 3024, 3040] := rfl
private theorem p4Step_b10_eq (msg zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) (v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Val) :
    stepBlk (some msg) zetas f (mlkemV5Encaps2_l1.blocks[10]!.ops.drop 12) b10TermArgs (p4Senv10 sretPtr v0 v2 v3 v4 v5 v6 v7 v8 v9 v10) = some (p4Sargs11 msg sretPtr, p4B10Cache msg) := rfl
private theorem p4Step_b11_eq (msg zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) : stepBlk (some msg) zetas f mlkemV5Encaps2_l1.blocks[11]!.ops b11TermArgs (p4Sargs11 msg sretPtr).reverse = some (p4Sargs12 msg sretPtr, p4B11Cache msg) := rfl
private theorem p4Step_b12_eq (msg zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) : stepBlk (some msg) zetas f mlkemV5Encaps2_l1.blocks[12]!.ops b12TermArgs (p4Sargs12 msg sretPtr).reverse = some (p4Sargs13 msg sretPtr, p4B12Cache msg) := rfl
private theorem p4Step_b13_eq (msg zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) : stepBlk (some msg) zetas f mlkemV5Encaps2_l1.blocks[13]!.ops b13TermArgs (p4Sargs13 msg sretPtr).reverse = some (p4Sargs14 msg sretPtr, p4B13Cache msg) := rfl
private theorem p4Step_b14_eq (msg zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) : stepBlk (some msg) zetas f mlkemV5Encaps2_l1.blocks[14]!.ops b14TermArgs (p4Sargs14 msg sretPtr).reverse = some (p4Sargs15 sretPtr, p4B14Cache msg) := rfl

set_option maxHeartbeats 400000 in
private theorem step_p4_b10_to_b15 (ctx : E2Ctx) {stack es : List (BitVec 8)} {tHat0 tHat1 tHat2 : Poly16} {env10 : List Val}
    (hStackLen : stack.length = 6000) (hEsLen : es.length = 2080) (hStackEs : (stack.drop 0xd0).take 2080 = es)
    (hStackZeros : (stack.drop 0x8f0).take 128 = List.replicate 128 0#8) (hStackTHat0 : (stack.drop 0xf70).take 512 = poly16ToBytes tHat0)
    (hStackTHat1 : (stack.drop 0x1170).take 512 = poly16ToBytes tHat1) (hStackTHat2 : (stack.drop 0x1370).take 512 = poly16ToBytes tHat2)
    (hEnvLen : env10.length = 13) (hEnv1 : env10.getD 1 (.int .w64 0#64) = .int .w64 (ctx.ab 0 + 5488#64))
    (hEnv11 : env10.getD 11 (.int .w64 0#64) = .int .w64 (ctx.ab 0 + 3952#64)) (hEnv12 : env10.getD 12 (.int .w64 0#64) = .int .w64 ctx.sretPtr)
    (hCont : ∀ stack15 : List (BitVec 8),
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      stack15.length = 6000 → (stack15.drop 0xd0).take 2080 = es → (stack15.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack15.drop 0x970).take 512 = poly16ToBytes msgPoly → (stack15.drop 0xf70).take 512 = poly16ToBytes tHat0 →
      (stack15.drop 0x1170).take 512 = poly16ToBytes tHat1 → (stack15.drop 0x1370).take 512 = poly16ToBytes tHat2 →
      (∀ k : Fin 13, word128OfBytesLE stack15 (16 * k.val) = 0#128) → ctx.reaches 15 (p4Sargs15 ctx.sretPtr) stack15) :
    BufFuncMReaches (ctx.mem stack)
      (evalPromotedOps ctx.symAddr ctx.ab ctx.tls ((mlkemV5Encaps2_l1.blocks[10]!.ops.drop 12).map .orig) env10 []
        (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[10]!.term env' regs'))
      (fun out m₁ => match out with | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls ctx.Stop nb nvs nrs m₁ arm64BufRawSem | _ => False)
      arm64BufRawSem := by
  let msg := (es.drop 2048).take 32; have hMsgLen : msg.length = 32 := by simp [msg, hEsLen]
  have hMsgOf : ∀ (st : List (BitVec 8)), st.length = 6000 → (st.drop 0xd0).take 2080 = es →
      ∀ m0, some msg = some m0 → m0.length = 32 ∧ ∀ q, (q = 141 ∨ q = 142) → Val.encodeLE .w128 (.v128 (word128OfBytesLE st (16 * q))) = (m0.drop (16 * (q - 141))).take 16 := by
    intro st hStLen hStEs m0 hm; cases hm; refine ⟨hMsgLen, fun q hq => ?_⟩
    rw [← stack_chunk16_eq_encodeLE st q (by omega), show (st.drop (16 * q)).take 16 = (((st.drop 0xd0).take 2080).drop (16 * q - 208)).take 16 by
      rw [List.drop_take, List.drop_drop, show 0xd0 + (16 * q - 208) = 16 * q by omega, List.take_take, Nat.min_eq_left (by omega)], hStEs]
    simp only [msg, List.drop_take, List.drop_drop, List.take_take]; rw [show 2048 + 16 * (q - 141) = 16 * q - 208 by omega, Nat.min_eq_left (by omega)]
  let d := fun i => env10.getD i (.int .w64 0#64); let senv10 := p4Senv10 ctx.sretPtr (d 0) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 10)
  have hEnv10Eq : senv10.map (SymVal.eval ctx.bases) = env10 := by
    refine List.ext_getElem (by simp [senv10, p4Senv10, hEnvLen]) fun i hi1 hi2 => ?_
    rw [show env10[i] = d i by simp [d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]]
    match i with | 1 => rw [show d 1 = _ from hEnv1]; rfl | 11 => rw [show d 11 = _ from hEnv11]; rfl | 12 => rw [show d 12 = _ from hEnv12]; rfl
                 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl | _ + 13 => omega
  rcases stepBlk_elim (p4Step_b10_eq msg zetasBytes (fun k => word128OfBytesLE stack (16 * k)) ctx.sretPtr (d 0) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (d 10)) with ⟨_, h10, hA10⟩
  rw [← hEnv10Eq, ← List.append_nil ((mlkemV5Encaps2_l1.blocks[10]!.ops.drop 12).map PromotedOp.orig)]
  refine ctx.bufFuncMReaches_of_stepStackOps (hMsgOf stack hStackLen hStackEs) h10 (ctx.sbufs_match hStackLen) fun m10 hM10 => ?_
  simp only [evalPromotedOps, show mlkemV5Encaps2_l1.blocks[10]!.term = .br 11 b10TermArgs from rfl, evalPromotedTerm]; refine BufFuncMReaches.ret ?_; rw [envGetList_map_symVal, hA10]
  rcases ctx.sbufs_elim hM10 with ⟨st11, rfl, hLen11, hMs11⟩
  have hEsStep : ∀ {s1 s2 : List (BitVec 8)} {c : List (Nat × BitVec 128)}, s1.length = 6000 → s2.length = 6000 → (s1.drop 0xd0).take 2080 = es →
      MlKemV5BufSim.SymBuf.Matches { base := ctx.ab 0, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE s1 (16 * k)), cache16 := c } (.init (ctx.ab 0) .full s2) →
      (∀ k < 130, 16 * (13 + k) ∉ c.map Prod.fst) → (s2.drop 0xd0).take 2080 = es := fun h1 h2 hE hM hNot => by
    rw [← hE]; exact stack_slice_preserved h1 h2 (k0 := 13) (n := 130) rfl (by omega) fun k hk => stack_chunk_of_matches_none hM (lookupNat_none_of_not_mem _ _ (hNot k hk)) (by omega)
  have hEs11 := hEsStep hStackLen hLen11 hStackEs hMs11 (fun k hk => by rw [p4B10Cache_keys]; simp; omega)
  rcases stepBlk_elim (p4Step_b11_eq msg zetasBytes (fun k => word128OfBytesLE st11 (16 * k)) ctx.sretPtr) with ⟨_, h11, hA11⟩
  refine ctx.step_br hLen11 (b := 11) (blk := mlkemV5Encaps2_l1.blocks[11]!) (nextArgs := b11TermArgs) rfl rfl (hMsgOf st11 hLen11 hEs11) h11 fun st12 hLen12 hMs12 => ?_; rw [hA11]
  have hEs12 := hEsStep hLen11 hLen12 hEs11 hMs12 (fun k hk => by rw [p4B11Cache_keys]; simp; omega)
  rcases stepBlk_elim (p4Step_b12_eq msg zetasBytes (fun k => word128OfBytesLE st12 (16 * k)) ctx.sretPtr) with ⟨_, h12, hA12⟩
  refine ctx.step_br hLen12 (b := 12) (blk := mlkemV5Encaps2_l1.blocks[12]!) (nextArgs := b12TermArgs) rfl rfl (hMsgOf st12 hLen12 hEs12) h12 fun st13 hLen13 hMs13 => ?_; rw [hA12]
  have hEs13 := hEsStep hLen12 hLen13 hEs12 hMs13 (fun k hk => by rw [p4B12Cache_keys]; simp; omega)
  rcases stepBlk_elim (p4Step_b13_eq msg zetasBytes (fun k => word128OfBytesLE st13 (16 * k)) ctx.sretPtr) with ⟨_, h13, hA13⟩
  refine ctx.step_br hLen13 (b := 13) (blk := mlkemV5Encaps2_l1.blocks[13]!) (nextArgs := b13TermArgs) rfl rfl (hMsgOf st13 hLen13 hEs13) h13 fun st14 hLen14 hMs14 => ?_; rw [hA13]
  have hEs14 := hEsStep hLen13 hLen14 hEs13 hMs14 (fun k hk => by rw [p4B13Cache_keys]; simp; omega)
  rcases stepBlk_elim (p4Step_b14_eq msg zetasBytes (fun k => word128OfBytesLE st14 (16 * k)) ctx.sretPtr) with ⟨_, h14, hA14⟩
  refine ctx.step_br hLen14 (b := 14) (blk := mlkemV5Encaps2_l1.blocks[14]!) (nextArgs := b14TermArgs) rfl rfl (hMsgOf st14 hLen14 hEs14) h14 fun st15 hLen15 hMs15 => ?_; rw [hA14]
  have hUntouched : ∀ k < 375, ((13 ≤ k ∧ k < 151) ∨ (247 ≤ k ∧ k < 343)) → word128OfBytesLE st15 (16 * k) = word128OfBytesLE stack (16 * k) := fun k hk hRng => by
    rw [stack_chunk_of_matches_none hMs15 (lookupNat_none_of_not_mem _ _ (by rw [p4B14Cache_keys]; simp; omega)) hk, stack_chunk_of_matches_none hMs14 (lookupNat_none_of_not_mem _ _ (by rw [p4B13Cache_keys]; simp; omega)) hk,
        stack_chunk_of_matches_none hMs13 (lookupNat_none_of_not_mem _ _ (by rw [p4B12Cache_keys]; simp; omega)) hk, stack_chunk_of_matches_none hMs12 (lookupNat_none_of_not_mem _ _ (by rw [p4B11Cache_keys]; simp; omega)) hk,
        stack_chunk_of_matches_none hMs11 (lookupNat_none_of_not_mem _ _ (by rw [p4B10Cache_keys]; simp; omega)) hk]
  have hPres : ∀ {base k0 n : Nat}, base = 16 * k0 → ((13 ≤ k0 ∧ k0 + n ≤ 151) ∨ (247 ≤ k0 ∧ k0 + n ≤ 343)) →
      (st15.drop base).take (16 * n) = (stack.drop base).take (16 * n) := fun hB hR => stack_slice_preserved hStackLen hLen15 hB (by omega) fun k hk => hUntouched _ (by omega) (by omega)
  have hMsgPoly15 : (st15.drop 0x970).take 512 = poly16ToBytes ((decodeAndDecompress 1 msg).map (BitVec.ofNat 16 ·)) := by
    refine slice_eq_poly16ToBytes_of_chunks (by omega) fun k hk => ?_
    rw [← decompress1ByteVec_eq_polyVec128 msg ⟨k, hk⟩ hMsgLen, ← rawDecomp1_eq, show 0x970 + 16 * k = 16 * (151 + k) by omega]
    have hStepBack : ∀ i : Fin 32, word128OfBytesLE st15 (16 * (151 + i.val)) = rawDecomp1 (msg.getD i.val 0#8) := fun i => by
      fin_cases i; all_goals first | exact stack_chunk_of_matches_some hMs15 rfl | (rw [stack_chunk_of_matches_none hMs15 rfl (by omega)]; first | exact stack_chunk_of_matches_some hMs14 rfl | (rw [stack_chunk_of_matches_none hMs14 rfl (by omega)]; first | exact stack_chunk_of_matches_some hMs13 rfl | (rw [stack_chunk_of_matches_none hMs13 rfl (by omega)]; first | exact stack_chunk_of_matches_some hMs12 rfl | (rw [stack_chunk_of_matches_none hMs12 rfl (by omega)]; exact stack_chunk_of_matches_some hMs11 rfl))))
    exact hStepBack ⟨k, hk⟩
  have hSpill15 : ∀ k : Fin 13, word128OfBytesLE st15 (16 * k.val) = 0#128 := fun k => by
    fin_cases k; all_goals first | exact stack_chunk_of_matches_some hMs15 rfl | (rw [stack_chunk_of_matches_none hMs15 rfl (by omega)]; exact stack_chunk_of_matches_some hMs14 rfl)
  exact hCont st15 hLen15 (by rw [← hStackEs]; exact hPres (k0 := 13) (n := 130) rfl (by omega)) (by rw [← hStackZeros]; exact hPres (k0 := 143) (n := 8) rfl (by omega)) hMsgPoly15
    (by rw [← hStackTHat0]; exact hPres (k0 := 247) (n := 32) rfl (by omega)) (by rw [← hStackTHat1]; exact hPres (k0 := 279) (n := 32) rfl (by omega)) (by rw [← hStackTHat2]; exact hPres (k0 := 311) (n := 32) rfl (by omega)) hSpill15

/-! ## 2. Phase `P5`: `b15..b22` → `b23` (3-Poly NEON NTT Multiply-Accumulate) -/

private def p5Sargs15 (sretPtr j : BitVec 64) (tOff rOff : Nat) (acc : Fin 32 → BitVec 128) : List SymVal :=
  let a := fun k => SymVal.val (.v128 (acc k))
  [.val (.int .w64 j), .ptr 9 134, .val (.int .w64 sretPtr), .ptr 3 tOff, .ptr 3 5488, a ⟨31, by omega⟩, .val (.v128 0#128),
   .ptr 3 rOff, .val (.int .w64 (BitVec.zeroExtend 64 3329#32)), .val (.int .w64 (BitVec.zeroExtend 64 62209#32)),
   a ⟨23, by omega⟩, a ⟨24, by omega⟩, a ⟨25, by omega⟩, a ⟨26, by omega⟩, a ⟨27, by omega⟩, a ⟨28, by omega⟩, a ⟨29, by omega⟩, a ⟨30, by omega⟩,
   a ⟨13, by omega⟩, a ⟨14, by omega⟩, a ⟨15, by omega⟩, a ⟨16, by omega⟩, a ⟨17, by omega⟩, a ⟨18, by omega⟩, a ⟨19, by omega⟩, a ⟨20, by omega⟩, a ⟨21, by omega⟩, a ⟨22, by omega⟩]
private theorem stack_eq_of_empty_cache {ptr : BitVec 64} {s1 s2 : List (BitVec 8)} (h1 : s1.length = 6000) (h2 : s2.length = 6000)
    (hM : MlKemV5BufSim.SymBuf.Matches { base := ptr, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE s1 (16 * k)), cache16 := [] } (.init ptr .full s2)) : s2 = s1 := by
  have hEq := stack_slice_preserved h1 h2 (base := 0) (k0 := 0) (n := 375) rfl (by omega) fun k hk => stack_chunk_of_matches_none hM rfl (by omega)
  rw [show 16 * 375 = 6000 from rfl, List.drop_zero, List.drop_zero, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hEq; exact hEq
private def p5B15TermArgs : List VarId := [34, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 32]
private def p5B15Cache : List (Nat × BitVec 128) := (List.range 32).map fun k => (5488 + 16 * k, 0#128)
private theorem p5Step_b15_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr j : BitVec 64) (tOff rOff : Nat) (acc : Fin 32 → BitVec 128) :
    stepBlk none zetas f mlkemV5Encaps2_l1.blocks[15]!.ops p5B15TermArgs (p5Sargs15 sretPtr j tOff rOff acc).reverse =
      some (p5Sargs15 sretPtr (j + 1#64) tOff rOff acc ++ [.val (.int .w64 0#64), .ptr 9 134], p5B15Cache) := rfl
private theorem p5B15Cache_keys : p5B15Cache.map Prod.fst = (List.range 32).map fun k => 5488 + 16 * k := by simp [p5B15Cache, List.map_map, Function.comp_def]
private def p5B16Tail (z : BitVec 16) : List SymVal :=
  let z64 := z.zeroExtend 64; let z32 := z64.truncate 32; let d := z32 - 32768#32
  [.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.ovf .subS .w32) [.int .w32 z32, .int .w32 32768#32]),
   .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .uge .w32) [.int .w32 z32, .int .w32 32768#32]),
   .val (.bool (d == 0#32)), .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.cmp .slt .w32) [.int .w32 d, .int .w32 0#32]),
   .val (.int .w32 0#32), .val (.int .w32 d), .val (.int .w32 32768#32), .val (.int .w32 z32), .val (.int .w64 z64)]
private theorem p5B16_19_tail_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (z : BitVec 16) (rest : List SymVal) :
    stepStackOps none zetas f (mlkemV5Encaps2_l1.blocks[16]!.ops.drop 3) (.val (.int .w16 z) :: rest) [] = some (p5B16Tail z ++ .val (.int .w16 z) :: rest, []) := rfl
private theorem bv32_sub_eq_zero_false {x : BitVec 32} (h : x ≠ 32768#32) : (x - 32768#32 == 0#32) = false := by
  cases hc : (x - 32768#32 == 0#32) <;> [rfl; (exfalso; apply h; simp only [beq_iff_eq] at hc; bv_solve)]
private theorem lookupNat_pair_lo {α : Type} {a b k : Nat} {v1 v0 : α} (h1 : a ≠ k) (h0 : b = k) : lookupNat [(a, v1), (b, v0)] k = some v0 := by
  have ha : Nat.beq a k = false := by cases h : Nat.beq a k <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true h) h1]
  simp only [lookupNat, ha, show Nat.beq b k = true by rw [Nat.beq_eq]; exact h0, Bool.false_eq_true, ↓reduceIte]
private theorem lookupNat_pair_hi {α : Type} {a b k : Nat} {v1 v0 : α} (h1 : a = k) : lookupNat [(a, v1), (b, v0)] k = some v1 := by
  rw [lookupNat, show Nat.beq a k = true by rw [Nat.beq_eq]; exact h1]; rfl
private theorem step_loadPair128 {zetas : List (BitVec 8)} {f : Nat → BitVec 128} {pIdx off : Nat} {e : List SymVal}
    (hP : symEnvGet e pIdx = .ptr 3 off) (hB : off + 32 ≤ 6000) (hA : off % 16 = 0) :
    stepStackOps none zetas f [.load .w128 pIdx, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [pIdx + 2, 0], .load .w128 0] e [] =
      some (.val (.v128 (f ((off + 16) / 16))) :: .ptr 3 (off + 16) :: .val (.int .w64 16#64) :: .val (.v128 (f (off / 16))) :: e, []) := by
  have h1 : (Nat.ble (off + 16) 6000 && Nat.beq (off % 16) 0) = true := by simp [Nat.ble_eq, Nat.beq_eq]; omega
  have h2 : (Nat.ble (off + 16 + 16) 6000 && Nat.beq ((off + 16) % 16) 0) = true := by simp [Nat.ble_eq, Nat.beq_eq]; omega
  have hP2 : symEnvGet (.val (.int .w64 16#64) :: .val (.v128 (f (off / 16))) :: e) (pIdx + 2) = .ptr 3 off := hP
  simp only [stepStackOps, stepStackOp, hP, h1, ↓reduceIte, lookupNat, List.map_nil, List.map_cons, MlKemV5BufSim.stepMlKemPure, MlKemV5BufSim.extractVals, evalCorePureOp_const, Option.map_some, hP2]
  simp only [symEnvGet, List.getD_cons_zero, addPtrU64_small 3 off 16 (by omega), h2, ↓reduceIte, lookupNat]

private theorem step_isaRaw5153 {zetas : List (BitVec 8)} {f : Nat → BitVec 128} {idx : Nat} {x : BitVec 64} {e : List SymVal}
    (hX : symEnvGet e idx = .val (.int .w64 x)) :
    stepStackOps none zetas f [.isaRaw 5153 [idx]] e [] =
      some (.val (.v128 (dup8x16 (x.truncate 16))) :: e, []) := by
  simp only [stepStackOps, stepStackOp, List.map_cons, List.map_nil, hX,
    MlKemV5BufSim.extractVals, MlKemV5BufSim.evalMlKemRaw, Option.map_some]

private theorem stepStackOps_addPtr {zetas : List (BitVec 8)} {f : Nat → BitVec 128} {a b idx off n : Nat} {e : List SymVal} {c : List (Nat × BitVec 128)}
    (hA : symEnvGet e a = .ptr idx off) (hB : symEnvGet e b = .val (.int .w64 (BitVec.ofNat 64 n))) (hn : n < 2 ^ 63) :
    stepStackOps none zetas f [.pure (.bin .add .w64) [a, b]] e c = some (.ptr idx (off + n) :: e, c) := by
  simp only [stepStackOps, stepStackOp, List.map_cons, List.map_nil, hA, hB, MlKemV5BufSim.stepMlKemPure]; rw [addPtrU64_small idx off n hn]
private theorem step_storePair_boolNot (zetas : List (BitVec 8)) (f : Nat → BitVec 128)
    {pIdx cIdx pOff : Nat} {out0 out1 : BitVec 128} {b : Bool} {e : List SymVal}
    (hP : symEnvGet e pIdx = .ptr 3 pOff) (h0 : symEnvGet e 1 = .val (.v128 out0))
    (h1 : symEnvGet e 0 = .val (.v128 out1)) (hC : symEnvGet e cIdx = .val (.bool b)) (hB : pOff + 32 ≤ 6000) (hA : pOff % 16 = 0) :
    stepStackOps none zetas f [.store .w128 pIdx 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [pIdx + 1, 0],
      .store .w128 0 2, .pure .boolNot [cIdx + 2]] e [] =
      some (.val (.bool (!b)) :: .ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e, [(pOff + 16, out1), (pOff, out0)]) := by
  have hB1 : (Nat.ble (pOff + 16) 6000 && Nat.beq (pOff % 16) 0) = true := by simp [Nat.ble_eq, Nat.beq_eq]; omega
  have hB2 : (Nat.ble (pOff + 16 + 16) 6000 && Nat.beq ((pOff + 16) % 16) 0) = true := by simp [Nat.ble_eq, Nat.beq_eq]; omega
  refine stepStackOps_append (ops1 := [.store .w128 pIdx 1, .pure (.const .w64 16#64) []])
    (e1 := .val (.int .w64 16#64) :: e) (c1 := [(pOff, out0)])
    (by simp only [stepStackOps, stepStackOp, hP, h0, hB1, ↓reduceIte, List.map_nil, MlKemV5BufSim.stepMlKemPure, MlKemV5BufSim.extractVals, evalCorePureOp_const, Option.map_some])
    (stepStackOps_append (ops1 := [.pure (.bin .add .w64) [pIdx + 1, 0]])
      (e1 := .ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e) (c1 := [(pOff, out0)])
      (stepStackOps_addPtr hP (by rfl) (by omega))
      (by have hG2 : symEnvGet (.ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e) 2 = .val (.v128 out1) := h1
          have hGC : symEnvGet (.ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e) (cIdx + 2) = .val (.bool b) := hC
          simp only [stepStackOps, stepStackOp, show symEnvGet (.ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e) 0 = .ptr 3 (pOff + 16) from rfl, hG2, hB2, ↓reduceIte, List.map_cons, List.map_nil, hGC]; rfl))
private def evalMidTail (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (midOps : List Op) (pIdx cIdx : VarId)
    (tArgs eArgs : List VarId) (senv : List SymVal) (pOff : Nat) : Option (SymVal × SymVal × SymVal × SymVal × List SymVal × List SymVal) :=
  match stepStackOps none zetas f midOps senv [] with
  | some (e, []) => match symEnvGet e cIdx with
      | .val (.bool b) => let e' := .val (.bool (!b)) :: .ptr 3 (pOff + 16) :: .val (.int .w64 16#64) :: e
          some (symEnvGet e pIdx, symEnvGet e 1, symEnvGet e 0, .val (.bool b), tArgs.map (symEnvGet e'), eArgs.map (symEnvGet e'))
      | _ => none
  | _ => none
private theorem stepStackOps_of_evalMidTail {zetas : List (BitVec 8)} {f : Nat → BitVec 128}
    {fullOps preOps midOps : List Op} {pIdx cIdx pOff : Nat} {tArgs eArgs : List VarId}
    {senv0 senvMid tSargs eSargs : List SymVal} {o0 o1 : BitVec 128} {b : Bool}
    (hSplit : fullOps = preOps ++ (midOps ++ [.store .w128 pIdx 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [pIdx + 1, 0], .store .w128 0 2, .pure .boolNot [cIdx + 2]]))
    (hPre : stepStackOps none zetas f preOps senv0 [] = some (senvMid, []))
    (hMid : evalMidTail zetas f midOps pIdx cIdx tArgs eArgs senvMid pOff = some (.ptr 3 pOff, .val (.v128 o0), .val (.v128 o1), .val (.bool b), tSargs, eSargs))
    (hB : pOff + 32 ≤ 6000) (hA : pOff % 16 = 0) :
    ∃ eFinal, stepStackOps none zetas f fullOps senv0 [] = some (eFinal, [(pOff + 16, o1), (pOff, o0)]) ∧
      symEnvGet eFinal 0 = .val (.bool (!b)) ∧ tArgs.map (symEnvGet eFinal) = tSargs ∧ eArgs.map (symEnvGet eFinal) = eSargs := by
  simp only [evalMidTail] at hMid; cases hM : stepStackOps none zetas f midOps senvMid [] with
  | none => rw [hM] at hMid; cases hMid
  | some p =>
      rcases p with ⟨e, c⟩; rw [hM] at hMid; cases c with
      | cons _ _ => cases hMid
      | nil =>
          dsimp only at hMid; cases hC : symEnvGet e cIdx with
          | val vb => cases vb with
              | bool bCond =>
                  rw [hC] at hMid; simp only [Option.some.injEq, Prod.mk.injEq] at hMid; rcases hMid with ⟨hP, hO0, hO1, hBVal, hT, hE⟩
                  have hbEq : bCond = b := Val.bool.inj (SymVal.val.inj hBVal); subst hbEq
                  exact ⟨_, by rw [hSplit]; exact stepStackOps_append hPre (stepStackOps_append hM (step_storePair_boolNot zetas f hP hO0 hO1 hC hB hA)), rfl, hT, hE⟩
              | _ => rw [hC] at hMid; cases hMid
          | _ => rw [hC] at hMid; cases hMid
private theorem pair_store_pres_lt {ptr : BitVec 64} {st st' : List (BitVec 8)} {k0 c : Nat} {v0 v1 : BitVec 128}
    (hM : MlKemV5BufSim.SymBuf.Matches { base := ptr, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE st (16 * k)), cache16 := [(16 * k0 + 32 * c + 16, v1), (16 * k0 + 32 * c, v0)] } (.init ptr .full st'))
    (hk0 : k0 ≤ 375) : ∀ k < k0, word128OfBytesLE st' (16 * k) = word128OfBytesLE st (16 * k) := fun k hk =>
  stack_chunk_of_matches_none hM (lookupNat_none_of_not_mem _ _ (by simp; omega)) (by omega)
private theorem pair_store_done {ptr : BitVec 64} {st st' : List (BitVec 8)} {k0 c : Nat} {v0 v1 : BitVec 128} {tgt : Poly16}
    (hM : MlKemV5BufSim.SymBuf.Matches { base := ptr, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE st (16 * k)), cache16 := [(16 * k0 + 32 * c + 16, v1), (16 * k0 + 32 * c, v0)] } (.init ptr .full st'))
    (hk0 : k0 + 32 ≤ 375) (hc : c < 16) (hOut : (v0, v1) = (PolyVec128 tgt ⟨2 * c, by omega⟩, PolyVec128 tgt ⟨2 * c + 1, by omega⟩))
    (hDone : ∀ m (hm : m < c), word128OfBytesLE st (16 * k0 + 32 * m) = PolyVec128 tgt ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st (16 * k0 + 32 * m + 16) = PolyVec128 tgt ⟨2 * m + 1, by omega⟩) :
    ∀ m (hm : m < c + 1), word128OfBytesLE st' (16 * k0 + 32 * m) = PolyVec128 tgt ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st' (16 * k0 + 32 * m + 16) = PolyVec128 tgt ⟨2 * m + 1, by omega⟩ := fun m hm => by
  by_cases hmc : m = c
  · subst hmc; rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
    exact ⟨by rw [show 16 * k0 + 32 * m = 16 * (k0 + 2 * m) by omega]; exact stack_chunk_of_matches_some hM (lookupNat_pair_lo (by omega) (by omega)),
           by rw [show 16 * k0 + 32 * m + 16 = 16 * (k0 + 2 * m + 1) by omega]; exact stack_chunk_of_matches_some hM (lookupNat_pair_hi (by omega))⟩
  · have h0 := stack_chunk_of_matches_none hM (k := k0 + 2 * m) (lookupNat_none_of_not_mem _ _ (by simp; omega)) (by omega)
    have h1 := stack_chunk_of_matches_none hM (k := k0 + 2 * m + 1) (lookupNat_none_of_not_mem _ _ (by simp; omega)) (by omega)
    rw [show 16 * (k0 + 2 * m) = 16 * k0 + 32 * m by omega] at h0; rw [show 16 * (k0 + 2 * m + 1) = 16 * k0 + 32 * m + 16 by omega] at h1
    exact ⟨h0.trans (hDone m (by omega)).1, h1.trans (hDone m (by omega)).2⟩
private theorem pair_store_rem {ptr : BitVec 64} {st st' : List (BitVec 8)} {k0 c : Nat} {v0 v1 : BitVec 128} {src : Poly16}
    (hM : MlKemV5BufSim.SymBuf.Matches { base := ptr, len := 6000, dq := .full, chunk16 := some (fun k => word128OfBytesLE st (16 * k)), cache16 := [(16 * k0 + 32 * c + 16, v1), (16 * k0 + 32 * c, v0)] } (.init ptr .full st'))
    (hk0 : k0 + 32 ≤ 375)
    (hRem : ∀ m, c ≤ m → (hm16 : m < 16) → word128OfBytesLE st (16 * k0 + 32 * m) = PolyVec128 src ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st (16 * k0 + 32 * m + 16) = PolyVec128 src ⟨2 * m + 1, by omega⟩) :
    ∀ m, c + 1 ≤ m → (hm16 : m < 16) → word128OfBytesLE st' (16 * k0 + 32 * m) = PolyVec128 src ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st' (16 * k0 + 32 * m + 16) = PolyVec128 src ⟨2 * m + 1, by omega⟩ := fun m hm hm16 => by
  have h0 := stack_chunk_of_matches_none hM (k := k0 + 2 * m) (lookupNat_none_of_not_mem _ _ (by simp; omega)) (by omega)
  have h1 := stack_chunk_of_matches_none hM (k := k0 + 2 * m + 1) (lookupNat_none_of_not_mem _ _ (by simp; omega)) (by omega)
  rw [show 16 * (k0 + 2 * m) = 16 * k0 + 32 * m by omega] at h0; rw [show 16 * (k0 + 2 * m + 1) = 16 * k0 + 32 * m + 16 by omega] at h1
  exact ⟨h0.trans (hRem m (by omega) hm16).1, h1.trans (hRem m (by omega) hm16).2⟩
private theorem poly16_from_pairs {st : List (BitVec 8)} {base : Nat} {p : Poly16}
    (h : ∀ m (hm : m < 16), word128OfBytesLE st (base + 32 * m) = PolyVec128 p ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st (base + 32 * m + 16) = PolyVec128 p ⟨2 * m + 1, by omega⟩) :
    ∀ k : Fin 32, word128OfBytesLE st (base + 16 * k.val) = PolyVec128 p k := fun k => by
  have hp := h (k.val / 2) (by omega)
  by_cases hev : k.val % 2 = 0
  · rw [show base + 16 * k.val = base + 32 * (k.val / 2) by omega, hp.1]; congr 1; ext; dsimp only; omega
  · rw [show base + 16 * k.val = base + 32 * (k.val / 2) + 16 by omega, hp.2]; congr 1; ext; dsimp only; omega

private theorem step_p5_b16_to_b20 (ctx : E2Ctx) {st : List (BitVec 8)} {sretPtr j1 : BitVec 64} {tOff rOff c : Nat} {acc : Fin 32 → BitVec 128}
    (hLen : st.length = 6000) (hc : c < 16)
    (hCont : ctx.reaches 20 (p5Sargs15 sretPtr j1 tOff rOff acc ++
      [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 9 (142 + 8 * c), .val (.int .w64 ((zetaTableAt (64 + 4 * c)).zeroExtend 64)),
       .val (.int .w64 ((zetaTableAt (64 + 4 * c + 2)).zeroExtend 64)), .val (.int .w64 ((zetaTableAt (64 + 4 * c + 1)).zeroExtend 64)),
       .val (.int .w64 ((zetaTableAt (64 + 4 * c + 3)).zeroExtend 64))]) st) :
    ctx.reaches 16 (p5Sargs15 sretPtr j1 tOff rOff acc ++ [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 9 (134 + 8 * c)]) st := by
  have hStep : ∀ {b nextB panicB : BlockId} {pArgs eArgs : List VarId} {delta : BitVec 64} {pVar lVar zOff' rdOff k : Nat} {sargs nextSargs : List SymVal},
      mlkemV5Encaps2_l1.blocks[b]? = some mlkemV5Encaps2_l1.blocks[b]! → mlkemV5Encaps2_l1.blocks[b]!.term = .condBr 2 panicB pArgs nextB eArgs →
      mlkemV5Encaps2_l1.blocks[b]!.ops.take 3 = [.pure (.const .w64 delta) [], .pure (.bin .add .w64) [pVar, 0], .load .w16 lVar] →
      mlkemV5Encaps2_l1.blocks[b]!.ops.drop 3 = mlkemV5Encaps2_l1.blocks[16]!.ops.drop 3 →
      symEnvGet (.val (.int .w64 delta) :: sargs.reverse) pVar = .ptr 9 (134 + 8 * c) → MlKemV5BufSim.addPtrU64 9 (134 + 8 * c) delta = .ptr 9 zOff' →
      symEnvGet (.ptr 9 zOff' :: .val (.int .w64 delta) :: sargs.reverse) lVar = .ptr 9 rdOff → rdOff = 2 * k → k < 128 →
      eArgs.map (symEnvGet (p5B16Tail (zetaTableAt k) ++ .val (.int .w16 (zetaTableAt k)) :: .ptr 9 zOff' :: .val (.int .w64 delta) :: sargs.reverse)) = nextSargs →
      ctx.reaches nextB nextSargs st → ctx.reaches b sargs st := by
    intro b nextB panicB pArgs eArgs delta pVar lVar zOff' rdOff k sargs nextSargs hBlk hTerm hTk hDr hPv hAdd hLv hRd hk hNEq hN
    have hPre : stepStackOps none zetasBytes (fun q => word128OfBytesLE st (16 * q)) mlkemV5Encaps2_l1.blocks[b]!.ops sargs.reverse [] =
        some (p5B16Tail (zetaTableAt k) ++ .val (.int .w16 (zetaTableAt k)) :: .ptr 9 zOff' :: .val (.int .w64 delta) :: sargs.reverse, []) := by
      rw [← List.take_append_drop 3 mlkemV5Encaps2_l1.blocks[b]!.ops, hTk, hDr]
      refine stepStackOps_append (stepStackOps_append (ops1 := [.pure (.const .w64 delta) [], .pure (.bin .add .w64) [pVar, 0]]) (ops2 := [.load .w16 lVar]) (e1 := .ptr 9 zOff' :: .val (.int .w64 delta) :: sargs.reverse) (c1 := []) ?_ ?_) (p5B16_19_tail_eq zetasBytes _ (zetaTableAt k) _)
      · simp only [stepStackOps, stepStackOp, List.map_cons, List.map_nil, MlKemV5BufSim.stepMlKemPure, MlKemV5BufSim.extractVals, evalCorePureOp_const, Option.map_some, hPv]
        simp only [symEnvGet, List.getD_cons_zero, hAdd]
      · have hZ : Val.decodeLE .w16 ((zetasBytes.drop rdOff).take 2) = .int .w16 (zetaTableAt k) := by subst hRd; rw [decodeLE_w16_eq_word16, zetasBytes, zetas_read_u16 ⟨k, hk⟩]
        simp only [stepStackOps, stepStackOp, hLv, show Nat.ble (rdOff + 2) 256 = true by simp [Nat.ble_eq]; omega, ↓reduceIte, hZ]
    have hCond : (symEnvGet (p5B16Tail (zetaTableAt k) ++ .val (.int .w16 (zetaTableAt k)) :: .ptr 9 zOff' :: .val (.int .w64 delta) :: sargs.reverse) 2).eval ctx.bases = .bool false := by
      change Val.bool ((((zetaTableAt k).zeroExtend 64).truncate 32 - 32768#32) == 0#32) = .bool false; rw [bv32_sub_eq_zero_false (zetas_read_u16_ne_0x8000 k hk)]
    refine ctx.step_condBr hLen hBlk hTerm hPre hCond fun st' hLen' hM' => ?_
    have hEq := stack_eq_of_empty_cache hLen hLen' hM'; subst st'; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hNEq]; exact hN
  refine hStep (b := 16) (delta := BitVec.ofNat 64 (2 ^ 64 - 6)) (zOff' := 128 + 8 * c) (rdOff := 128 + 8 * c) (k := 64 + 4 * c) rfl rfl rfl rfl rfl
    (by rw [addPtrU64_neg 9 (134 + 8 * c) 6 (by omega) (by omega) (by omega)]; congr 1; omega) rfl (by omega) (by omega) rfl ?_
  refine hStep (b := 17) (delta := BitVec.ofNat 64 (2 ^ 64 - 2)) (zOff' := 132 + 8 * c) (rdOff := 132 + 8 * c) (k := 64 + 4 * c + 2) rfl rfl rfl rfl rfl
    (by rw [addPtrU64_neg 9 (134 + 8 * c) 2 (by omega) (by omega) (by omega)]; congr 1; omega) rfl (by omega) (by omega) rfl ?_
  refine hStep (b := 18) (delta := BitVec.ofNat 64 (2 ^ 64 - 4)) (zOff' := 130 + 8 * c) (rdOff := 130 + 8 * c) (k := 64 + 4 * c + 1) rfl rfl rfl rfl rfl
    (by rw [addPtrU64_neg 9 (134 + 8 * c) 4 (by omega) (by omega) (by omega)]; congr 1; omega) rfl (by omega) (by omega) rfl ?_
  exact hStep (b := 19) (delta := BitVec.ofNat 64 8) (zOff' := 142 + 8 * c) (rdOff := 134 + 8 * c) (k := 64 + 4 * c + 3) rfl rfl rfl rfl rfl
    (by rw [addPtrU64_small 9 (134 + 8 * c) 8 (by omega)]; congr 1; omega) rfl (by omega) (by omega) rfl hCont

private def b20ZVec (za zb : BitVec 64) : BitVec 128 :=
  simdIns16 (simdIns16 (simdIns16 ((za.truncate 32).zeroExtend 128) 1 (zb.truncate 16)) 2 (((0#32 - za.truncate 32).zeroExtend 64).truncate 16)) 3 (((0#32 - zb.truncate 32).zeroExtend 64).truncate 16)
private theorem b20ZVec_eq (za zb : BitVec 16) : b20ZVec (za.zeroExtend 64) (zb.zeroExtend 64) =
    simdIns16 (simdIns16 (simdIns16 ((za.zeroExtend 32).zeroExtend 128) 1 zb) 2 (-za)) 3 (-zb) := by
  have h1 : ∀ z : BitVec 16, ((z.zeroExtend 64).truncate 32).zeroExtend 128 = (z.zeroExtend 32).zeroExtend 128 := fun z => by bv_solve
  have h2 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := fun z => by bv_solve
  have h3 : ∀ z : BitVec 16, ((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -z := fun z => by bv_solve
  simp only [b20ZVec, h1, h2, h3]
private def b20RawPair (lhs0 lhs1 rhs0 rhs1 v20 v21 : BitVec 128) : BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 62209#16; let v18 := dup8x16 3329#16; let v6 := simdTrn2_8h lhs0 lhs1; let v2 := simdTrn1_8h lhs0 lhs1
  let v7 := simdTrn2_8h rhs0 rhs1; let v4 := simdTrn1_8h rhs0 rhs1
  let v3b := simdSmlal4s false (simdSmull4s false v4 v6) v7 v2; let v6b := simdSmlal4s true (simdSmull4s true v4 v6) v7 v2
  let v16c := simdSub8h (simdSshr8h (simdSqdmulh8h v6 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h v6 v7) v17) v18) 1)
  let v16d := simdSmlal4s false (simdSmull4s false v16c v20) v4 v2; let v5b := simdSmlal4s true (simdSmull4s false (simdExt16b v16c v16c 8) v21) v4 v2
  let oddRed := simdSub8h (simdTrn2_8h v3b v6b) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h v3b v6b) v17) v18) 1)
  let evRed := simdSub8h (simdTrn2_8h v16d v5b) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h v16d v5b) v17) v18) 1)
  unshufflePair evRed oddRed
private theorem b20RawPair_eq (lhs0 lhs1 rhs0 rhs1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    b20RawPair lhs0 lhs1 rhs0 rhs1 (b20ZVec (z0.zeroExtend 64) (z2.zeroExtend 64)) (b20ZVec (z1.zeroExtend 64) (z3.zeroExtend 64)) =
      nttMulChunkVecs lhs0 lhs1 rhs0 rhs1 z0 z1 z2 z3 := by rw [b20ZVec_eq, b20ZVec_eq]; rfl
private def b20TArgs : List VarId := [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 40, 93]
private def b20EArgs : List VarId := [122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95]
private def b20EvalMid (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (senv12 : List SymVal) (pOff : Nat) :
    Option (SymVal × SymVal × SymVal × SymVal × SymVal × SymVal × List SymVal × List SymVal) :=
  match stepStackOps none zetas f ((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 12).take 34) senv12 [] with
  | some (e46, []) => (evalMidTail zetas f ((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 47).take 39) 39 30 b20TArgs b20EArgs (.ptr 3 pOff :: e46) pOff).map
      fun (p, o0, o1, cb, ts, es) => (symEnvGet e46 75, symEnvGet e46 51, p, o0, o1, cb, ts, es)
  | _ => none
private theorem b20EvalMid_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr j1 cOff z0 z1 z2 z3 : BitVec 64)
    (tOff rOff tCur rCur zNext pOff : Nat) (acc : Fin 32 → BitVec 128) (lhs0 lhs1 rhs0 rhs1 : BitVec 128) :
    let base := p5Sargs15 sretPtr j1 tOff rOff acc
    let sargs20 := base ++ [.val (.int .w64 cOff), .ptr 9 zNext, .val (.int .w64 z0), .val (.int .w64 z2), .val (.int .w64 z1), .val (.int .w64 z3)]
    let senv12 := [.val (.v128 rhs1), .ptr 3 (rCur + 16), .val (.int .w64 16#64), .val (.v128 rhs0),
      .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 3329#32).truncate 16))), .val (.v128 lhs1), .ptr 3 (tCur + 16),
      .val (.int .w64 16#64), .val (.v128 lhs0), .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))), .ptr 3 rCur, .ptr 3 tCur] ++ sargs20.reverse
    let out := b20RawPair lhs0 lhs1 rhs0 rhs1 (b20ZVec z0 z2) (b20ZVec z1 z3)
    b20EvalMid zetas f senv12 pOff = some (.ptr 3 5488, .val (.int .w64 cOff), .ptr 3 pOff, .val (.v128 out.1), .val (.v128 out.2),
      .val (.bool (((cOff + 32#64) - 512#64) == 0#64)), base ++ [.val (.int .w64 (cOff + 32#64)), .ptr 9 zNext], base) := rfl
private theorem bv64_loop16_cond (c : Nat) (hc : c < 16) : (!(((BitVec.ofNat 64 (32 * c) + 32#64) - 512#64) == 0#64)) = decide (c + 1 < 16) := by
  rw [show BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) by apply BitVec.eq_of_toNat_eq; simp; omega]
  by_cases hlt : c + 1 < 16
  · simp only [hlt, decide_true]; have hne : BitVec.ofNat 64 (32 * (c + 1)) - 512#64 ≠ 0#64 := fun heq => by
      have ht := congrArg BitVec.toNat (by bv_solve : BitVec.ofNat 64 (32 * (c + 1)) = 512#64); simp at ht; omega
    simp [hne]
  · have hc15 : c = 15 := (by omega); subst hc15; decide

private theorem b20_blk_eq : mlkemV5Encaps2_l1.blocks[20]? = some mlkemV5Encaps2_l1.blocks[20]! := rfl
private theorem b20_term_eq : mlkemV5Encaps2_l1.blocks[20]!.term = .condBr 0 16 b20TArgs 21 b20EArgs := rfl
private theorem b20_ops_take12_eq :
    mlkemV5Encaps2_l1.blocks[20]!.ops.take 12 =
      [.pure (.bin .add .w64) [30, 5], .pure (.bin .add .w64) [27, 6]] ++
      ([.isaRaw 5153 [26]] ++
       ([.load .w128 2, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [4, 0], .load .w128 0] ++
        ([.isaRaw 5153 [32]] ++
         [.load .w128 6, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [8, 0], .load .w128 0]))) := rfl
private theorem b20_ops_take47_eq :
    mlkemV5Encaps2_l1.blocks[20]!.ops.take 47 =
      mlkemV5Encaps2_l1.blocks[20]!.ops.take 12 ++
      (((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 12).take 34) ++ [.pure (.bin .add .w64) [75, 51]]) := rfl
private theorem b20_ops_full_split :
    mlkemV5Encaps2_l1.blocks[20]!.ops =
      mlkemV5Encaps2_l1.blocks[20]!.ops.take 47 ++
      (((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 47).take 39) ++
       [.store .w128 39 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [40, 0], .store .w128 0 2, .pure .boolNot [32]]) := rfl

private theorem stepStackOps_of_b20EvalMid
    {zetas : List (BitVec 8)} {f : Nat → BitVec 128}
    {senv0 senv12 tSargs eSargs : List SymVal} {n pOff : Nat} {o0 o1 : BitVec 128} {b : Bool}
    (hPre12 : stepStackOps none zetas f (mlkemV5Encaps2_l1.blocks[20]!.ops.take 12) senv0 [] = some (senv12, []))
    (hMid : b20EvalMid zetas f senv12 pOff =
      some (.ptr 3 5488, .val (.int .w64 (BitVec.ofNat 64 n)), .ptr 3 pOff,
            .val (.v128 o0), .val (.v128 o1), .val (.bool b), tSargs, eSargs))
    (hn : n < 2 ^ 63) (hPOff : pOff = 5488 + n) (hB : pOff + 32 ≤ 6000) (hA : pOff % 16 = 0) :
    ∃ eFin, stepStackOps none zetas f mlkemV5Encaps2_l1.blocks[20]!.ops senv0 [] = some (eFin, [(pOff + 16, o1), (pOff, o0)]) ∧
      symEnvGet eFin 0 = .val (.bool (!b)) ∧ b20TArgs.map (symEnvGet eFin) = tSargs ∧ b20EArgs.map (symEnvGet eFin) = eSargs := by
  subst hPOff
  simp only [b20EvalMid] at hMid
  cases hM1 : stepStackOps none zetas f ((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 12).take 34) senv12 [] with
  | none => rw [hM1] at hMid; cases hMid
  | some p46 =>
      rcases p46 with ⟨e46, c46⟩; rw [hM1] at hMid
      cases c46 with
      | cons _ _ => cases hMid
      | nil =>
          dsimp only at hMid
          cases hEM : evalMidTail zetas f ((mlkemV5Encaps2_l1.blocks[20]!.ops.drop 47).take 39) 39 30 b20TArgs b20EArgs (.ptr 3 (5488 + n) :: e46) (5488 + n) with
          | none => rw [hEM] at hMid; cases hMid
          | some res =>
              rcases res with ⟨p, o0', o1', cb, ts, es'⟩
              rw [hEM] at hMid; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMid
              rcases hMid with ⟨h75, h51, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hPre47 : stepStackOps none zetas f (mlkemV5Encaps2_l1.blocks[20]!.ops.take 47) senv0 [] = some (.ptr 3 (5488 + n) :: e46, []) := by
                rw [b20_ops_take47_eq]
                exact stepStackOps_append hPre12 (stepStackOps_append hM1 (stepStackOps_addPtr h75 h51 hn))
              exact stepStackOps_of_evalMidTail b20_ops_full_split hPre47 hEM hB hA

private theorem step_p5_b20_pre12
    {zetas : List (BitVec 8)} {f : Nat → BitVec 128}
    {sretPtr j1 z0 z1 z2 z3 : BitVec 64} {tOff rOff zNext c : Nat} {acc : Fin 32 → BitVec 128}
    {lhs0 lhs1 rhs0 rhs1 : BitVec 128}
    (hc : c < 16) (hTMod : tOff % 16 = 0) (hTBnd : tOff + 512 ≤ 5488) (hRMod : rOff % 16 = 0) (hRBnd : rOff + 512 ≤ 5488)
    (hLhs0 : f ((tOff + 32 * c) / 16) = lhs0) (hLhs1 : f ((tOff + 32 * c + 16) / 16) = lhs1)
    (hRhs0 : f ((rOff + 32 * c) / 16) = rhs0) (hRhs1 : f ((rOff + 32 * c + 16) / 16) = rhs1) :
    let base := p5Sargs15 sretPtr j1 tOff rOff acc
    let cOff : BitVec 64 := BitVec.ofNat 64 (32 * c)
    let sargs20 := base ++ [.val (.int .w64 cOff), .ptr 9 zNext, .val (.int .w64 z0), .val (.int .w64 z2), .val (.int .w64 z1), .val (.int .w64 z3)]
    let senv12 := [.val (.v128 rhs1), .ptr 3 (rOff + 32 * c + 16), .val (.int .w64 16#64), .val (.v128 rhs0),
      .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 3329#32).truncate 16))), .val (.v128 lhs1), .ptr 3 (tOff + 32 * c + 16),
      .val (.int .w64 16#64), .val (.v128 lhs0), .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))),
      .ptr 3 (rOff + 32 * c), .ptr 3 (tOff + 32 * c)] ++ sargs20.reverse
    stepStackOps none zetas f (mlkemV5Encaps2_l1.blocks[20]!.ops.take 12) sargs20.reverse [] = some (senv12, []) := by
  intro base cOff sargs20 senv12
  rw [b20_ops_take12_eq]
  have h2 : stepStackOps none zetas f [.pure (.bin .add .w64) [30, 5], .pure (.bin .add .w64) [27, 6]] sargs20.reverse [] =
      some (.ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse, []) :=
    stepStackOps_append (ops1 := [.pure (.bin .add .w64) [30, 5]]) (ops2 := [.pure (.bin .add .w64) [27, 6]])
      (stepStackOps_addPtr (idx := 3) (off := tOff) (n := 32 * c) rfl rfl (by omega))
      (stepStackOps_addPtr (idx := 3) (off := rOff) (n := 32 * c) rfl rfl (by omega))
  have h3 : stepStackOps none zetas f [.isaRaw 5153 [26]] (.ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse) [] =
      some (.val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))) :: .ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse, []) :=
    step_isaRaw5153 (idx := 26) (x := BitVec.zeroExtend 64 62209#32) rfl
  have h4 := step_loadPair128 (zetas := zetas) (f := f) (pIdx := 2) (off := tOff + 32 * c)
    (e := .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))) :: .ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse)
    rfl (by omega) (by omega)
  rw [hLhs0, hLhs1] at h4
  have h5 : stepStackOps none zetas f [.isaRaw 5153 [32]]
      (.val (.v128 lhs1) :: .ptr 3 (tOff + 32 * c + 16) :: .val (.int .w64 16#64) :: .val (.v128 lhs0) ::
       .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))) :: .ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse) [] =
      some (.val (.v128 (dup8x16 ((BitVec.zeroExtend 64 3329#32).truncate 16))) ::
       .val (.v128 lhs1) :: .ptr 3 (tOff + 32 * c + 16) :: .val (.int .w64 16#64) :: .val (.v128 lhs0) ::
       .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))) :: .ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse, []) :=
    step_isaRaw5153 (idx := 32) (x := BitVec.zeroExtend 64 3329#32) rfl
  have h6 := step_loadPair128 (zetas := zetas) (f := f) (pIdx := 6) (off := rOff + 32 * c)
    (e := .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 3329#32).truncate 16))) ::
       .val (.v128 lhs1) :: .ptr 3 (tOff + 32 * c + 16) :: .val (.int .w64 16#64) :: .val (.v128 lhs0) ::
       .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))) :: .ptr 3 (rOff + 32 * c) :: .ptr 3 (tOff + 32 * c) :: sargs20.reverse)
    rfl (by omega) (by omega)
  rw [hRhs0, hRhs1] at h6
  exact stepStackOps_append h2 (stepStackOps_append h3 (stepStackOps_append h4 (stepStackOps_append h5 h6)))

private theorem step_p5_b20_iter {sretPtr j1 : BitVec 64} {tOff rOff c : Nat} {acc : Fin 32 → BitVec 128}
    {tPoly rPoly : Poly16} {st : List (BitVec 8)}
    (hc : c < 16) (hTMod : tOff % 16 = 0) (hTBnd : tOff + 512 ≤ 5488) (hRMod : rOff % 16 = 0) (hRBnd : rOff + 512 ≤ 5488)
    (hT : ∀ k : Fin 32, word128OfBytesLE st (tOff + 16 * k.val) = PolyVec128 tPoly k)
    (hR : ∀ k : Fin 32, word128OfBytesLE st (rOff + 16 * k.val) = PolyVec128 rPoly k) :
    let base := p5Sargs15 sretPtr j1 tOff rOff acc
    let cOff : BitVec 64 := BitVec.ofNat 64 (32 * c)
    let z0 := zetaTableAt (64 + 4 * c); let z1 := zetaTableAt (64 + 4 * c + 1)
    let z2 := zetaTableAt (64 + 4 * c + 2); let z3 := zetaTableAt (64 + 4 * c + 3)
    let sargs20 := base ++ [.val (.int .w64 cOff), .ptr 9 (142 + 8 * c), .val (.int .w64 (z0.zeroExtend 64)),
      .val (.int .w64 (z2.zeroExtend 64)), .val (.int .w64 (z1.zeroExtend 64)), .val (.int .w64 (z3.zeroExtend 64))]
    let f := fun k => word128OfBytesLE st (16 * k)
    ∃ eFin,
      stepStackOps none zetasBytes f mlkemV5Encaps2_l1.blocks[20]!.ops sargs20.reverse [] =
        some (eFin, [(5488 + 32 * c + 16, PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c + 1, by omega⟩),
                     (5488 + 32 * c, PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c, by omega⟩)]) ∧
      symEnvGet eFin 0 = .val (.bool (!(((cOff + 32#64) - 512#64) == 0#64))) ∧
      b20TArgs.map (symEnvGet eFin) = base ++ [.val (.int .w64 (cOff + 32#64)), .ptr 9 (142 + 8 * c)] ∧
      b20EArgs.map (symEnvGet eFin) = base := by
  intro base cOff z0 z1 z2 z3 sargs20 f
  let lhs0 := PolyVec128 tPoly ⟨2 * c, by omega⟩; let lhs1 := PolyVec128 tPoly ⟨2 * c + 1, by omega⟩
  let rhs0 := PolyVec128 rPoly ⟨2 * c, by omega⟩; let rhs1 := PolyVec128 rPoly ⟨2 * c + 1, by omega⟩
  have hLhs0 : f ((tOff + 32 * c) / 16) = lhs0 := by dsimp only [f]; rw [show 16 * ((tOff + 32 * c) / 16) = tOff + 16 * (2 * c) by omega]; exact hT ⟨2 * c, by omega⟩
  have hLhs1 : f ((tOff + 32 * c + 16) / 16) = lhs1 := by dsimp only [f]; rw [show 16 * ((tOff + 32 * c + 16) / 16) = tOff + 16 * (2 * c + 1) by omega]; exact hT ⟨2 * c + 1, by omega⟩
  have hRhs0 : f ((rOff + 32 * c) / 16) = rhs0 := by dsimp only [f]; rw [show 16 * ((rOff + 32 * c) / 16) = rOff + 16 * (2 * c) by omega]; exact hR ⟨2 * c, by omega⟩
  have hRhs1 : f ((rOff + 32 * c + 16) / 16) = rhs1 := by dsimp only [f]; rw [show 16 * ((rOff + 32 * c + 16) / 16) = rOff + 16 * (2 * c + 1) by omega]; exact hR ⟨2 * c + 1, by omega⟩
  have hPre12 := step_p5_b20_pre12 (zetas := zetasBytes) (f := f) (sretPtr := sretPtr) (j1 := j1)
    (z0 := z0.zeroExtend 64) (z1 := z1.zeroExtend 64) (z2 := z2.zeroExtend 64) (z3 := z3.zeroExtend 64)
    (zNext := 142 + 8 * c) (acc := acc) hc hTMod hTBnd hRMod hRBnd hLhs0 hLhs1 hRhs0 hRhs1
  have hMid := b20EvalMid_eq zetasBytes f sretPtr j1 cOff (z0.zeroExtend 64) (z1.zeroExtend 64) (z2.zeroExtend 64)
    (z3.zeroExtend 64) tOff rOff (tOff + 32 * c) (rOff + 32 * c) (142 + 8 * c) (5488 + 32 * c) acc lhs0 lhs1 rhs0 rhs1
  rcases stepStackOps_of_b20EvalMid hPre12 hMid (by omega) rfl (by omega) (by omega) with ⟨eFin, hFull, hC0, hT', hE'⟩
  have hOutEq : b20RawPair lhs0 lhs1 rhs0 rhs1 (b20ZVec (z0.zeroExtend 64) (z2.zeroExtend 64)) (b20ZVec (z1.zeroExtend 64) (z3.zeroExtend 64)) =
      (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c, by omega⟩, PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c + 1, by omega⟩) := by
    rw [b20RawPair_eq, nttMulChunkVecs_eq_polyVec128 tPoly rPoly c hc]
  have hOut1 : (b20RawPair lhs0 lhs1 rhs0 rhs1 (b20ZVec (z0.zeroExtend 64) (z2.zeroExtend 64)) (b20ZVec (z1.zeroExtend 64) (z3.zeroExtend 64))).1 =
      PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c, by omega⟩ := congrArg Prod.fst hOutEq
  have hOut2 : (b20RawPair lhs0 lhs1 rhs0 rhs1 (b20ZVec (z0.zeroExtend 64) (z2.zeroExtend 64)) (b20ZVec (z1.zeroExtend 64) (z3.zeroExtend 64))).2 =
      PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * c + 1, by omega⟩ := congrArg Prod.snd hOutEq
  rw [hOut1, hOut2] at hFull
  exact ⟨eFin, hFull, hC0, hT', hE'⟩

private theorem step_p5_inner_loop (ctx : E2Ctx) {sretPtr j1 : BitVec 64} {tOff rOff : Nat} {acc : Fin 32 → BitVec 128} {tPoly rPoly : Poly16}
    (hTMod : tOff % 16 = 0) (hTBnd : tOff + 512 ≤ 5488) (hRMod : rOff % 16 = 0) (hRBnd : rOff + 512 ≤ 5488) :
    ∀ (rem c : Nat) (st : List (BitVec 8)), rem + c = 16 → (hc : c < 16) → st.length = 6000 →
      (∀ k : Fin 32, word128OfBytesLE st (tOff + 16 * k.val) = PolyVec128 tPoly k) →
      (∀ k : Fin 32, word128OfBytesLE st (rOff + 16 * k.val) = PolyVec128 rPoly k) →
      (∀ m (hm : m < c), word128OfBytesLE st (5488 + 32 * m) = PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * m, by omega⟩ ∧
        word128OfBytesLE st (5488 + 32 * m + 16) = PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨2 * m + 1, by omega⟩) →
      (∀ st21 : List (BitVec 8), st21.length = 6000 → (∀ k < 343, word128OfBytesLE st21 (16 * k) = word128OfBytesLE st (16 * k)) →
        (∀ k : Fin 32, word128OfBytesLE st21 (5488 + 16 * k.val) = PolyVec128 (neonPolyNttMul16 tPoly rPoly) k) →
        ctx.reaches 21 (p5Sargs15 sretPtr j1 tOff rOff acc) st21) →
      ctx.reaches 16 (p5Sargs15 sretPtr j1 tOff rOff acc ++ [.val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 9 (134 + 8 * c)]) st
  | 0, _, _, hSum, hc, _, _, _, _, _ => by omega
  | rem + 1, c, st, hSum, hc, hLen, hT, hR, hDone, hCont => by
      refine step_p5_b16_to_b20 ctx hLen hc ?_
      rcases step_p5_b20_iter (sretPtr := sretPtr) (j1 := j1) (acc := acc) hc hTMod hTBnd hRMod hRBnd hT hR with
        ⟨eFin, hFull20, hC0, hTEq, hEEq⟩
      refine ctx.step_condBr hLen b20_blk_eq b20_term_eq hFull20 (cond := decide (c + 1 < 16))
        (by rw [hC0]; simp [SymVal.eval, bv64_loop16_cond c hc]) fun st' hLen' hMs' => ?_
      have hPres := pair_store_pres_lt (k0 := 343) hMs' (by omega)
      have hDone' := pair_store_done (k0 := 343) hMs' (by omega) hc rfl hDone
      by_cases hNext : c + 1 < 16
      · simp only [hNext, decide_true, ↓reduceIte]
        rw [hTEq, show BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) by apply BitVec.eq_of_toNat_eq; simp; omega,
          show 142 + 8 * c = 134 + 8 * (c + 1) by omega]
        exact step_p5_inner_loop ctx hTMod hTBnd hRMod hRBnd rem (c + 1) st' (by omega) hNext hLen'
          (fun k => by rw [show tOff + 16 * k.val = 16 * (tOff / 16 + k.val) by omega, hPres _ (by omega), show 16 * (tOff / 16 + k.val) = tOff + 16 * k.val by omega]; exact hT k)
          (fun k => by rw [show rOff + 16 * k.val = 16 * (rOff / 16 + k.val) by omega, hPres _ (by omega), show 16 * (rOff / 16 + k.val) = rOff + 16 * k.val by omega]; exact hR k)
          hDone' fun st21 hLen21 hP21 hProd21 => hCont st21 hLen21 (fun k hk => (hP21 k hk).trans (hPres k hk)) hProd21
      · simp only [hNext, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hEEq]
        exact hCont st' hLen' hPres (poly16_from_pairs fun m hm => hDone' m (by omega))

private def p5B21TermArgs : List VarId := [155, 154, 153, 110, 151, 4, 150, 0, 149, 103, 19, 147, 146, 145, 144, 143, 142, 141, 140, 139, 138, 16, 10, 6, 2, 133, 132, 131, 130, 129, 128, 118]
private def p5B22TermArgsT : List VarId := [94, 93, 92, 91, 90, 7, 86, 85, 83, 82, 37, 33, 29, 25, 21, 17, 13, 9, 73, 72, 71, 70, 61, 57, 53, 49, 45, 41]
private def p5B21Cache (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  let s := fun i j => simdAdd8h (f i) (f j)
  [(3104, s 354 1), (3088, s 353 2), (32, s 353 2), (16, s 354 1), (3072, s 352 3), (3056, s 351 4), (64, s 351 4), (48, s 352 3),
   (3040, s 350 5), (3024, s 349 6), (96, s 349 6), (80, s 350 5), (3008, s 348 7), (128, s 347 8), (112, s 348 7), (2992, s 347 8),
   (2976, s 346 9), (2960, s 345 10), (160, s 345 10), (144, s 346 9), (2944, s 344 11), (2928, s 343 12), (192, s 343 12), (176, s 344 11)]
private theorem p5B21Cache_keys (f : Nat → BitVec 128) : (p5B21Cache f).map Prod.fst = [3104, 3088, 32, 16, 3072, 3056, 64, 48, 3040, 3024, 96, 80, 3008, 128, 112, 2992, 2976, 2960, 160, 144, 2944, 2928, 192, 176] := rfl
private def p5Sargs22 (sretPtr j1 : BitVec 64) (tOff rOff : Nat) (acc : Fin 32 → BitVec 128) (f : Nat → BitVec 128) : List SymVal :=
  let a := fun k => .val (.v128 (acc k)); let sa := fun i k => .val (.v128 (simdAdd8h (f i) (acc k)))
  [.val (.int .w64 j1), .ptr 9 134, .val (.int .w64 sretPtr), .ptr 3 (tOff + 512), .ptr 3 5488, .val (.v128 (f 360)), a ⟨31, by omega⟩,
   .val (.v128 (f 361)), .val (.v128 0#128), .ptr 3 (rOff + 512), .val (.v128 (simdAdd8h (f 355) (f 0))),
   .val (.int .w64 (BitVec.zeroExtend 64 3329#32)), .val (.int .w64 (BitVec.zeroExtend 64 62209#32)),
   a ⟨23, by omega⟩, a ⟨24, by omega⟩, a ⟨25, by omega⟩, a ⟨26, by omega⟩, a ⟨27, by omega⟩, a ⟨28, by omega⟩, a ⟨29, by omega⟩, a ⟨30, by omega⟩,
   sa 356 ⟨13, by omega⟩, sa 357 ⟨14, by omega⟩, sa 358 ⟨15, by omega⟩, sa 359 ⟨16, by omega⟩,
   a ⟨17, by omega⟩, a ⟨18, by omega⟩, a ⟨19, by omega⟩, a ⟨20, by omega⟩, a ⟨21, by omega⟩, a ⟨22, by omega⟩, .val (.bool ((j1 - 3#64) == 0#64))]
private def p5B22Cache (acc : Fin 32 → BitVec 128) (f1 f2 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  let s2 := fun i k => simdAdd8h (f2 i) (acc k); let s1 := fun i k => simdAdd8h (f1 i) (acc k)
  [(3424, s2 374 ⟨31, by omega⟩), (3408, s2 373 ⟨30, by omega⟩), (3392, s2 372 ⟨29, by omega⟩), (3376, s2 371 ⟨28, by omega⟩),
   (3360, s2 370 ⟨27, by omega⟩), (3344, s2 369 ⟨26, by omega⟩), (3328, s2 368 ⟨25, by omega⟩), (3312, s2 367 ⟨24, by omega⟩),
   (3296, s2 366 ⟨23, by omega⟩), (3280, s2 365 ⟨22, by omega⟩), (3264, s2 364 ⟨21, by omega⟩), (3248, s2 363 ⟨20, by omega⟩),
   (3232, s2 362 ⟨19, by omega⟩), (3216, s1 361 ⟨18, by omega⟩), (3200, s1 360 ⟨17, by omega⟩), (3184, s1 359 ⟨16, by omega⟩),
   (3168, s1 358 ⟨15, by omega⟩), (3152, s1 357 ⟨14, by omega⟩), (3136, s1 356 ⟨13, by omega⟩), (3120, simdAdd8h (f1 355) (f1 0)), (0, simdAdd8h (f1 355) (f1 0))]
private theorem p5B22Cache_keys (acc : Fin 32 → BitVec 128) (f1 f2 : Nat → BitVec 128) :
    (p5B22Cache acc f1 f2).map Prod.fst = [3424, 3408, 3392, 3376, 3360, 3344, 3328, 3312, 3296, 3280, 3264, 3248, 3232, 3216, 3200, 3184, 3168, 3152, 3136, 3120, 0] := rfl
private def p5NextAcc (acc : Fin 32 → BitVec 128) (f1 f2 : Nat → BitVec 128) (k : Fin 32) : BitVec 128 :=
  if k.val < 19 then simdAdd8h (f1 (343 + k.val)) (acc k) else simdAdd8h (f2 (343 + k.val)) (acc k)
private theorem p5Step_b21_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr j1 : BitVec 64) (tOff rOff : Nat) (acc : Fin 32 → BitVec 128) :
    stepBlk none zetas f mlkemV5Encaps2_l1.blocks[21]!.ops p5B21TermArgs (p5Sargs15 sretPtr j1 tOff rOff acc).reverse = some (p5Sargs22 sretPtr j1 tOff rOff acc f, p5B21Cache f) := rfl
private def stepBlkCondNone (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (ops : List Op) (cVar : VarId) (tArgs eArgs : List VarId) (senv : List SymVal) :
    Option (SymVal × List SymVal × List SymVal × List (Nat × BitVec 128)) :=
  (stepStackOps none zetas f ops senv []).map fun (e', c16') => (symEnvGet e' cVar, tArgs.map (symEnvGet e'), eArgs.map (symEnvGet e'), c16')
private theorem p5Step_b22_eq (zetas : List (BitVec 8)) (f1 f2 : Nat → BitVec 128) (sretPtr j1 : BitVec 64) (tOff rOff : Nat) (acc : Fin 32 → BitVec 128) :
    stepBlkCondNone zetas f2 mlkemV5Encaps2_l1.blocks[22]!.ops 0 p5B22TermArgsT [92] (p5Sargs22 sretPtr j1 tOff rOff acc f1).reverse =
      some (.val (.bool (!((j1 - 3#64) == 0#64))), p5Sargs15 sretPtr j1 (tOff + 512) (rOff + 512) (p5NextAcc acc f1 f2), [.val (.int .w64 sretPtr)], p5B22Cache acc f1 f2) := rfl

private theorem step_p5_outer_iter (ctx : E2Ctx) {st : List (BitVec 8)} {j : BitVec 64} {tOff rOff : Nat} {acc : Fin 32 → BitVec 128} {tPoly rPoly : Poly16}
    (hLen : st.length = 6000) (hTMod : tOff % 16 = 0) (hTBnd : tOff + 512 ≤ 5488) (hRMod : rOff % 16 = 0) (hRBnd : rOff + 512 ≤ 5488)
    (hT : ∀ k : Fin 32, word128OfBytesLE st (tOff + 16 * k.val) = PolyVec128 tPoly k)
    (hR : ∀ k : Fin 32, word128OfBytesLE st (rOff + 16 * k.val) = PolyVec128 rPoly k)
    (hSpill : ∀ k : Fin 13, word128OfBytesLE st (16 * k.val) = acc ⟨12 - k.val, by omega⟩)
    (hCont : ∀ st' : List (BitVec 8), let acc' := fun k => simdAdd8h (PolyVec128 (neonPolyNttMul16 tPoly rPoly) k) (acc k)
      st'.length = 6000 → (∀ k < 343, (13 ≤ k ∧ k < 183) ∨ (247 ≤ k ∧ k < 343) → word128OfBytesLE st' (16 * k) = word128OfBytesLE st (16 * k)) →
      (∀ k : Fin 13, word128OfBytesLE st' (16 * k.val) = acc' ⟨12 - k.val, by omega⟩) → (∀ k : Fin 32, word128OfBytesLE st' (2928 + 16 * k.val) = acc' k) →
      if !(((j + 1#64) - 3#64) == 0#64) then ctx.reaches 15 (p5Sargs15 ctx.sretPtr (j + 1#64) (tOff + 512) (rOff + 512) acc') st'
      else ctx.reaches 23 [.val (.int .w64 ctx.sretPtr)] st') : ctx.reaches 15 (p5Sargs15 ctx.sretPtr j tOff rOff acc) st := by
  rcases stepBlk_elim (p5Step_b15_eq zetasBytes (fun k => word128OfBytesLE st (16 * k)) ctx.sretPtr j tOff rOff acc) with ⟨_, h15, hA15⟩
  refine ctx.step_br (msg := none) hLen (b := 15) (blk := mlkemV5Encaps2_l1.blocks[15]!) (nextArgs := p5B15TermArgs) rfl rfl (fun _ h => nomatch h) h15 fun st16 hLen16 hMs16 => ?_; rw [hA15]
  have hPres16 : ∀ k < 343, word128OfBytesLE st16 (16 * k) = word128OfBytesLE st (16 * k) := fun k hk =>
    stack_chunk_of_matches_none hMs16 (lookupNat_none_of_not_mem _ _ (by rw [p5B15Cache_keys]; simp; omega)) (by omega)
  refine step_p5_inner_loop ctx hTMod hTBnd hRMod hRBnd 16 0 st16 rfl (by omega) hLen16
    (fun k => by rw [show tOff + 16 * k.val = 16 * (tOff / 16 + k.val) by omega, hPres16 _ (by omega), show 16 * (tOff / 16 + k.val) = tOff + 16 * k.val by omega]; exact hT k)
    (fun k => by rw [show rOff + 16 * k.val = 16 * (rOff / 16 + k.val) by omega, hPres16 _ (by omega), show 16 * (rOff / 16 + k.val) = rOff + 16 * k.val by omega]; exact hR k)
    (fun _ hm => by omega) fun st21 hLen21 hPres21 hProd21 => ?_
  let f21 := fun k => word128OfBytesLE st21 (16 * k)
  rcases stepBlk_elim (p5Step_b21_eq zetasBytes f21 ctx.sretPtr (j + 1#64) tOff rOff acc) with ⟨_, h21, hA21⟩
  refine ctx.step_br (msg := none) hLen21 (b := 21) (blk := mlkemV5Encaps2_l1.blocks[21]!) (nextArgs := p5B21TermArgs) rfl rfl (fun _ h => nomatch h) h21 fun st22 hLen22 hMs22 => ?_; rw [hA21]
  let f22 := fun k => word128OfBytesLE st22 (16 * k)
  have h22Eq := p5Step_b22_eq zetasBytes f21 f22 ctx.sretPtr (j + 1#64) tOff rOff acc; simp only [stepBlkCondNone] at h22Eq
  cases h22 : stepStackOps none zetasBytes f22 mlkemV5Encaps2_l1.blocks[22]!.ops (p5Sargs22 ctx.sretPtr (j + 1#64) tOff rOff acc f21).reverse [] with
  | none => rw [h22] at h22Eq; cases h22Eq
  | some p22 =>
      rcases p22 with ⟨e22, c22⟩; rw [h22] at h22Eq; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h22Eq; rcases h22Eq with ⟨hC22, hT22, hE22, rfl⟩
      refine ctx.step_condBr hLen22 (b := 22) (blk := mlkemV5Encaps2_l1.blocks[22]!) (cond := !(((j + 1#64) - 3#64) == 0#64)) rfl rfl h22 (by rw [hC22]; rfl) fun st' hLen' hMs' => ?_
      have hF21Prod : ∀ k : Fin 32, f21 (343 + k.val) = PolyVec128 (neonPolyNttMul16 tPoly rPoly) k := fun k => by dsimp only [f21]; rw [show 16 * (343 + k.val) = 5488 + 16 * k.val by omega]; exact hProd21 k
      have hF22Prod : ∀ k : Fin 32, f22 (343 + k.val) = PolyVec128 (neonPolyNttMul16 tPoly rPoly) k := fun k => (stack_chunk_of_matches_none hMs22 (k := 343 + k.val) (lookupNat_none_of_not_mem _ _ (by rw [p5B21Cache_keys]; simp; omega)) (by omega)).trans (hF21Prod k)
      have hF21Spill : ∀ k : Fin 13, f21 k.val = acc ⟨12 - k.val, by omega⟩ := fun k => ((hPres21 k.val (by omega)).trans (hPres16 k.val (by omega))).trans (hSpill k)
      have hAccEq : p5NextAcc acc f21 f22 = fun k => simdAdd8h (PolyVec128 (neonPolyNttMul16 tPoly rPoly) k) (acc k) := by funext k; simp only [p5NextAcc]; split <;> [rw [hF21Prod k]; rw [hF22Prod k]]
      have hPres' : ∀ k < 343, (13 ≤ k ∧ k < 183) ∨ (247 ≤ k ∧ k < 343) → word128OfBytesLE st' (16 * k) = word128OfBytesLE st (16 * k) := fun k hk hR =>
        (stack_chunk_of_matches_none hMs' (k := k) (lookupNat_none_of_not_mem _ _ (by rw [p5B22Cache_keys]; simp; omega)) (by omega)).trans
          ((stack_chunk_of_matches_none hMs22 (k := k) (lookupNat_none_of_not_mem _ _ (by rw [p5B21Cache_keys]; simp; omega)) (by omega)).trans ((hPres21 k hk).trans (hPres16 k hk)))
      have hSpill' : ∀ k : Fin 13, word128OfBytesLE st' (16 * k.val) = simdAdd8h (PolyVec128 (neonPolyNttMul16 tPoly rPoly) ⟨12 - k.val, by omega⟩) (acc ⟨12 - k.val, by omega⟩) := fun k => by
        have hA := hF21Prod ⟨12 - k.val, by omega⟩; have hB := hF21Spill k
        by_cases hk0 : k.val = 0
        · rcases k with ⟨kv, hkv⟩; dsimp only at hk0 hA hB ⊢; subst hk0; rw [stack_chunk_of_matches_some hMs' rfl]; exact congrArg₂ simdAdd8h hA hB
        · rw [stack_chunk_of_matches_none hMs' (lookupNat_none_of_not_mem _ _ (by rw [p5B22Cache_keys]; simp; omega)) (by omega)]
          fin_cases k; · exact absurd rfl hk0
          all_goals rw [stack_chunk_of_matches_some hMs22 rfl]; exact congrArg₂ simdAdd8h hA hB
      have hDot' : ∀ k : Fin 32, word128OfBytesLE st' (2928 + 16 * k.val) = simdAdd8h (PolyVec128 (neonPolyNttMul16 tPoly rPoly) k) (acc k) := fun k => by
        rw [show 2928 + 16 * k.val = 16 * (183 + k.val) by omega]; have hA := hF21Prod k; have hB := hF22Prod k
        by_cases hk12 : k.val < 12
        · have hS := hF21Spill ⟨12 - k.val, by omega⟩; rw [stack_chunk_of_matches_none hMs' (lookupNat_none_of_not_mem _ _ (by rw [p5B22Cache_keys]; simp; omega)) (by omega)]
          fin_cases k <;> first | (exfalso; dsimp only at hk12; omega) | (rw [stack_chunk_of_matches_some hMs22 rfl]; exact congrArg₂ simdAdd8h hA hS)
        · by_cases hkEq12 : k.val = 12
          · rcases k with ⟨kv, hkv⟩; dsimp only at hkEq12 hA ⊢; subst hkEq12; rw [stack_chunk_of_matches_some hMs' rfl]; exact congrArg₂ simdAdd8h hA (hF21Spill ⟨0, by omega⟩)
          · by_cases hk19 : k.val < 19
            · fin_cases k <;> first | (exfalso; dsimp only at hk12 hkEq12 hk19; omega) | (rw [stack_chunk_of_matches_some hMs' rfl]; exact congrArg₂ simdAdd8h hA rfl)
            · fin_cases k <;> first | (exfalso; dsimp only at hk19; omega) | (rw [stack_chunk_of_matches_some hMs' rfl]; exact congrArg₂ simdAdd8h hB rfl)
      have hRes := hCont st' hLen' hPres' hSpill' hDot'
      cases hCond : (!(((j + 1#64) - 3#64) == 0#64))
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRes ⊢; rw [hE22]; exact hRes
      · simp only [hCond, ↓reduceIte] at hRes ⊢; change ctx.reaches 15 (p5B22TermArgsT.map (symEnvGet e22)) st'; rw [hT22, hAccEq]; exact hRes

private theorem step_p5_b15_to_b23 (ctx : E2Ctx) {st15 es : List (BitVec 8)} {tHat0 tHat1 tHat2 : Poly16} {msgPoly : Poly16}
    (hLen15 : st15.length = 6000) (hEs : (st15.drop 0xd0).take 2080 = es) (hZeros : (st15.drop 0x8f0).take 128 = List.replicate 128 0#8)
    (hMsg : (st15.drop 0x970).take 512 = poly16ToBytes msgPoly) (hT0 : (st15.drop 0xf70).take 512 = poly16ToBytes tHat0)
    (hT1 : (st15.drop 0x1170).take 512 = poly16ToBytes tHat1) (hT2 : (st15.drop 0x1370).take 512 = poly16ToBytes tHat2)
    (hSpill15 : ∀ k : Fin 13, word128OfBytesLE st15 (16 * k.val) = 0#128)
    (hCont : ∀ st23 : List (BitVec 8),
      let tHatArr : Array Poly16 := #[tHat0, tHat1, tHat2]
      let rHatArr : Array Poly16 := #[bytesToPoly16 ((es.drop 0).take 512), bytesToPoly16 ((es.drop 512).take 512), bytesToPoly16 ((es.drop 1024).take 512)]
      let dot : Poly16 := (List.range 3).foldl (fun acc j =>
        let prod := neonPolyNttMul16 (tHatArr.getD j #[]) (rHatArr.getD j #[])
        Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)
      st23.length = 6000 → (st23.drop 0xd0).take 2080 = es → (st23.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (st23.drop 0x970).take 512 = poly16ToBytes msgPoly → (∀ k : Fin 32, word128OfBytesLE st23 (2928 + 16 * k.val) = PolyVec128 dot k) →
      ctx.reaches 23 [.val (.int .w64 ctx.sretPtr)] st23) : ctx.reaches 15 (p4Sargs15 ctx.sretPtr) st15 := by
  have hChunkPoly : ∀ {base : Nat} {p : Poly16}, base + 512 ≤ 6000 → (st15.drop base).take 512 = poly16ToBytes p →
      ∀ k : Fin 32, word128OfBytesLE st15 (base + 16 * k.val) = PolyVec128 p k := fun {base p} hB hSl k => by
    have h1 : (st15.drop (base + 16 * k.val)).take 16 = ((poly16ToBytes p).drop (16 * k.val)).take 16 := by rw [← hSl, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    rw [poly16ToBytes_chunk16 p k.val k.isLt] at h1; exact word128_eq_of_take16_encodeLE h1
  have hChunkR : ∀ {j : Nat} (hj : j < 3) (k : Fin 32), word128OfBytesLE st15 (208 + 512 * j + 16 * k.val) = PolyVec128 (bytesToPoly16 ((es.drop (512 * j)).take 512)) k := fun {j} hj k => by
    rw [← word128_eq_polyVec128]
    have h1 : (st15.drop (208 + 512 * j + 16 * k.val)).take 16 = (((es.drop (512 * j)).take 512).drop (16 * k.val)).take 16 := by
      rw [← hEs, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]; congr 2; omega
    have hD := congrArg (Val.decodeLE .w128) h1; rw [decodeLE_w128_eq_word128, decodeLE_w128_eq_word128] at hD; exact Val.v128.inj hD
  let r0 := bytesToPoly16 ((es.drop 0).take 512); let r1 := bytesToPoly16 ((es.drop 512).take 512); let r2 := bytesToPoly16 ((es.drop 1024).take 512)
  change ctx.reaches 15 (p5Sargs15 ctx.sretPtr 0#64 3952 208 (fun _ => 0#128)) st15
  refine step_p5_outer_iter ctx (tPoly := tHat0) (rPoly := r0) hLen15 (by omega) (by omega) (by omega) (by omega) (hChunkPoly (by omega) hT0) (hChunkR (j := 0) (by omega)) hSpill15 fun st1 hLen1 hP1 hSp1 _ => ?_; rw [ite_eq_left (by decide)]
  refine step_p5_outer_iter ctx (tPoly := tHat1) (rPoly := r1) hLen1 (by omega) (by omega) (by omega) (by omega)
    (fun k => by rw [show 3952 + 512 + 16 * k.val = 16 * (279 + k.val) by omega, hP1 _ (by omega) (by omega), show 16 * (279 + k.val) = 0x1170 + 16 * k.val by omega]; exact hChunkPoly (by omega) hT1 k)
    (fun k => by rw [show 208 + 512 + 16 * k.val = 16 * (45 + k.val) by omega, hP1 _ (by omega) (by omega), show 16 * (45 + k.val) = 208 + 512 * 1 + 16 * k.val by omega]; exact hChunkR (j := 1) (by omega) k)
    hSp1 fun st2 hLen2 hP2 hSp2 _ => ?_; rw [ite_eq_left (by decide)]
  refine step_p5_outer_iter ctx (tPoly := tHat2) (rPoly := r2) hLen2 (by omega) (by omega) (by omega) (by omega)
    (fun k => by rw [show 3952 + 512 + 512 + 16 * k.val = 16 * (311 + k.val) by omega, hP2 _ (by omega) (by omega), hP1 _ (by omega) (by omega), show 16 * (311 + k.val) = 0x1370 + 16 * k.val by omega]; exact hChunkPoly (by omega) hT2 k)
    (fun k => by rw [show 208 + 512 + 512 + 16 * k.val = 16 * (77 + k.val) by omega, hP2 _ (by omega) (by omega), hP1 _ (by omega) (by omega), show 16 * (77 + k.val) = 208 + 512 * 2 + 16 * k.val by omega]; exact hChunkR (j := 2) (by omega) k)
    hSp2 fun st23 hLen23 hP3 _ hDot23 => ?_; rw [ite_eq_right (by decide)]
  have hPresSlice : ∀ {base k0 n : Nat}, base = 16 * k0 → 13 ≤ k0 → k0 + n ≤ 183 → (st23.drop base).take (16 * n) = (st15.drop base).take (16 * n) := fun hB hL hU =>
    stack_slice_preserved hLen15 hLen23 hB (by omega) fun k hk => (hP3 _ (by omega) (by omega)).trans ((hP2 _ (by omega) (by omega)).trans (hP1 _ (by omega) (by omega)))
  refine hCont st23 hLen23 (by rw [← hEs]; exact hPresSlice (k0 := 13) (n := 130) rfl (by omega) (by omega))
    (by rw [← hZeros]; exact hPresSlice (k0 := 143) (n := 8) rfl (by omega) (by omega)) (by rw [← hMsg]; exact hPresSlice (k0 := 151) (n := 32) rfl (by omega) (by omega)) fun k => ?_
  have hD := hDot23 k; have hFold := dotFold3_eq_polyVec128 #[tHat0, tHat1, tHat2] #[r0, r1, r2] k; dsimp only at hD hFold
  have hGetD : ∀ {α : Type} (a b c d : α), #[a, b, c].getD 0 d = a ∧ #[a, b, c].getD 1 d = b ∧ #[a, b, c].getD 2 d = c := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨ht0, ht1, ht2⟩ := hGetD tHat0 tHat1 tHat2 #[]; obtain ⟨hr0, hr1, hr2⟩ := hGetD r0 r1 r2 #[]; rw [ht0, ht1, ht2, hr0, hr1, hr2] at hFold; exact hD.trans hFold

/-! ## 3. Phase `P6..P7`: `b23..b26` → `b27` (In-Place NEON InvNTT Layers 1 & 2) -/

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by simp only [simdAdd8h, pack8x16]; bv_solve
private theorem b26_insLane_eq (a b : BitVec 128) : bvInsertBits 64 64 (a ||| a) b = simdZip1_2d a b := by
  simp only [bvInsertBits, simdZip1_2d, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]; bv_solve
private def p6Sargs24 (sretPtr cOff : BitVec 64) (zOff : Nat) : List SymVal :=
  [.val (.int .w64 cOff), .ptr 9 zOff, .val (.int .w64 sretPtr), .val (.v128 323002139300386343124531078118684750591#128), .val (.v128 cst3b90Vec),
   .val (.v128 5316993114016037027336470557871834112#128), .ptr 3 2928, .val (.int .w64 (BitVec.zeroExtend 64 62209#32)),
   .val (.int .w64 (BitVec.zeroExtend 64 20159#32)), .val (.int .w64 (BitVec.zeroExtend 64 3329#32))]
private theorem p6Step_b23_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) :
    stepBlk none zetas f mlkemV5Encaps2_l1.blocks[23]!.ops [15, 14, 21, 7, 9, 8, 6, 2, 4, 0] [.val (.int .w64 sretPtr)] = some (p6Sargs24 sretPtr 0#64 248, []) := rfl
private def b24RawPair (vLo vHi zRaw : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdTrn1_4s vLo vHi; let b := simdTrn2_4s vLo vHi; let s := simdAdd8h b a
  let a' := simdMla8h s (simdSshr8h (simdAdd8h (simdSqdmulh8h s (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11) 323002139300386343124531078118684750591#128
  (simdTrn1_4s a' (hwMontMulVec8h (simdSub8h b a) (simdTbl16b zRaw cst3b90Vec)), simdTrn2_4s a' (hwMontMulVec8h (simdSub8h b a) (simdTbl16b zRaw cst3b90Vec)))
private theorem b24EvalMid_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr cOff raw64 : BitVec 64) (zOff zNext pOff : Nat) (vLo vHi : BitVec 128) :
    let senv9 := [.val (.v128 vHi), .ptr 3 (pOff + 16), .val (.int .w64 16#64), .val (.v128 vLo), .val (.v128 (raw64.zeroExtend 128)),
      .val (.int .w64 raw64), .ptr 9 zNext, .val (.int .w64 (-8#64)), .ptr 3 pOff] ++ (p6Sargs24 sretPtr cOff zOff).reverse
    let out := b24RawPair vLo vHi (raw64.zeroExtend 128)
    evalMidTail zetas f ((mlkemV5Encaps2_l1.blocks[24]!.ops.drop 9).take 30) 38 21 [29, 39, 49, 48, 47, 46, 45, 44, 43, 42] [49] senv9 pOff =
      some (.ptr 3 pOff, .val (.v128 out.1), .val (.v128 out.2), .val (.bool (((cOff + 32#64) - 512#64) == 0#64)), p6Sargs24 sretPtr (cOff + 32#64) zNext, [.val (.int .w64 sretPtr)]) := rfl
private def p7Sargs26 (sretPtr cOff : BitVec 64) (zOff : Nat) : List SymVal :=
  [.val (.int .w64 cOff), .ptr 9 zOff, .val (.int .w64 sretPtr), .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 3329#32).truncate 16))),
   .val (.v128 cst3ba0Vec), .val (.v128 (dup8x16 ((BitVec.zeroExtend 64 62209#32).truncate 16))), .ptr 3 2928]
private theorem p7Step_b25_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr : BitVec 64) :
    stepBlk none zetas f mlkemV5Encaps2_l1.blocks[25]!.ops [2, 1, 19, 10, 5, 11, 0] [.val (.int .w64 sretPtr)] = some (p7Sargs26 sretPtr 0#64 124, []) := rfl
private def b26RawPair (vLo vHi zRaw : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi; let b := simdZip2_2d vLo vHi; let a' := simdAdd8h b a
  let b' := hwMontMulVec8h (simdSub8h b a) (simdTbl16b zRaw cst3ba0Vec)
  (bvInsertBits 64 64 (a' ||| a') b', simdZip2_2d a' b')
private theorem b26EvalMid_eq (zetas : List (BitVec 8)) (f : Nat → BitVec 128) (sretPtr cOff : BitVec 64) (raw32 : BitVec 32) (zOff zNext pOff : Nat) (vLo vHi : BitVec 128) :
    let senv9 := [.val (.v128 vHi), .ptr 3 (pOff + 16), .val (.int .w64 16#64), .val (.v128 vLo), .val (.v128 (raw32.zeroExtend 128)),
      .val (.int .w32 raw32), .ptr 9 zNext, .val (.int .w64 (-4#64)), .ptr 3 pOff] ++ (p7Sargs26 sretPtr cOff zOff).reverse
    let out := b26RawPair vLo vHi (raw32.zeroExtend 128)
    evalMidTail zetas f ((mlkemV5Encaps2_l1.blocks[26]!.ops.drop 9).take 24) 32 16 [25, 33, 40, 39, 38, 37, 36] [40] senv9 pOff =
      some (.ptr 3 pOff, .val (.v128 out.1), .val (.v128 out.2), .val (.bool (((cOff + 32#64) - 512#64) == 0#64)), p7Sargs26 sretPtr (cOff + 32#64) zNext, [.val (.int .w64 sretPtr)]) := rfl

private theorem step_invNtt_loop (ctx : E2Ctx) {b nextB : BlockId} {tArgs eArgs : List VarId} {src tgt : Poly16}
    {sargsFn : BitVec 64 → BitVec 64 → Nat → List SymVal} {zBase zStep : Nat}
    (hBlk : mlkemV5Encaps2_l1.blocks[b]? = some mlkemV5Encaps2_l1.blocks[b]!) (hTerm : mlkemV5Encaps2_l1.blocks[b]!.term = .condBr 0 b tArgs nextB eArgs)
    (hIter : ∀ (c : Nat) (hc : c < 16) (st : List (BitVec 8)), let f := fun k => word128OfBytesLE st (16 * k)
      f ((2928 + 32 * c) / 16) = PolyVec128 src ⟨2 * c, by omega⟩ → f ((2928 + 32 * c + 16) / 16) = PolyVec128 src ⟨2 * c + 1, by omega⟩ →
      ∃ eFin v0 v1, stepStackOps none zetasBytes f mlkemV5Encaps2_l1.blocks[b]!.ops (sargsFn ctx.sretPtr (BitVec.ofNat 64 (32 * c)) (zBase - zStep * c)).reverse [] =
          some (eFin, [(2928 + 32 * c + 16, v1), (2928 + 32 * c, v0)]) ∧
        symEnvGet eFin 0 = .val (.bool (!(((BitVec.ofNat 64 (32 * c) + 32#64) - 512#64) == 0#64))) ∧
        tArgs.map (symEnvGet eFin) = sargsFn ctx.sretPtr (BitVec.ofNat 64 (32 * c) + 32#64) (zBase - zStep * c - zStep) ∧
        eArgs.map (symEnvGet eFin) = [.val (.int .w64 ctx.sretPtr)] ∧ (v0, v1) = (PolyVec128 tgt ⟨2 * c, by omega⟩, PolyVec128 tgt ⟨2 * c + 1, by omega⟩)) :
    ∀ (rem c : Nat) (st : List (BitVec 8)), rem + c = 16 → (hc : c < 16) → st.length = 6000 →
      (∀ m (hm : m < c), word128OfBytesLE st (2928 + 32 * m) = PolyVec128 tgt ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st (2928 + 32 * m + 16) = PolyVec128 tgt ⟨2 * m + 1, by omega⟩) →
      (∀ m, c ≤ m → (hm16 : m < 16) → word128OfBytesLE st (2928 + 32 * m) = PolyVec128 src ⟨2 * m, by omega⟩ ∧ word128OfBytesLE st (2928 + 32 * m + 16) = PolyVec128 src ⟨2 * m + 1, by omega⟩) →
      (∀ st' : List (BitVec 8), st'.length = 6000 → (∀ k < 183, word128OfBytesLE st' (16 * k) = word128OfBytesLE st (16 * k)) →
        (∀ k : Fin 32, word128OfBytesLE st' (2928 + 16 * k.val) = PolyVec128 tgt k) → ctx.reaches nextB [.val (.int .w64 ctx.sretPtr)] st') →
      ctx.reaches b (sargsFn ctx.sretPtr (BitVec.ofNat 64 (32 * c)) (zBase - zStep * c)) st
  | 0, _, _, hSum, hc, _, _, _, _ => by omega
  | rem + 1, c, st, hSum, hc, hLen, hDone, hRem, hCont => by
      have hvLo : word128OfBytesLE st (16 * ((2928 + 32 * c) / 16)) = PolyVec128 src ⟨2 * c, by omega⟩ := by rw [show 16 * ((2928 + 32 * c) / 16) = 2928 + 32 * c by omega]; exact (hRem c (by omega) hc).1
      have hvHi : word128OfBytesLE st (16 * ((2928 + 32 * c + 16) / 16)) = PolyVec128 src ⟨2 * c + 1, by omega⟩ := by rw [show 16 * ((2928 + 32 * c + 16) / 16) = 2928 + 32 * c + 16 by omega]; exact (hRem c (by omega) hc).2
      rcases hIter c hc st hvLo hvHi with ⟨eFin, v0, v1, hFull, hC0, hTEq, hEEq, hOutEq⟩
      refine ctx.step_condBr hLen hBlk hTerm hFull (cond := decide (c + 1 < 16)) (by rw [hC0]; simp [SymVal.eval, bv64_loop16_cond c hc]) fun st' hLen' hMs' => ?_
      have hPres := pair_store_pres_lt (k0 := 183) hMs' (by omega); have hDone' := pair_store_done (k0 := 183) hMs' (by omega) hc hOutEq hDone
      by_cases hNext : c + 1 < 16
      · simp only [hNext, decide_true, ↓reduceIte]
        rw [hTEq, show BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) by apply BitVec.eq_of_toNat_eq; simp; omega,
            show zBase - zStep * c - zStep = zBase - zStep * (c + 1) by rw [Nat.sub_sub, ← Nat.mul_succ]]
        exact step_invNtt_loop ctx hBlk hTerm hIter rem (c + 1) st' (by omega) hNext hLen' hDone' (pair_store_rem (k0 := 183) hMs' (by omega) hRem)
          fun st2 hLen2 hP2 hTgt => hCont st2 hLen2 (fun k hk => (hP2 k hk).trans (hPres k hk)) hTgt
      · simp only [hNext, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hEEq]; exact hCont st' hLen' hPres (poly16_from_pairs fun m hm => hDone' m (by omega))

private theorem step_p6_p7_b23_to_b27 (ctx : E2Ctx) {st23 es : List (BitVec 8)} {msgPoly dot : Poly16}
    (hLen23 : st23.length = 6000) (hDotSize : dot.size = 256) (hEs : (st23.drop 0xd0).take 2080 = es)
    (hZeros : (st23.drop 0x8f0).take 128 = List.replicate 128 0#8) (hMsg : (st23.drop 0x970).take 512 = poly16ToBytes msgPoly)
    (hDot : ∀ k : Fin 32, word128OfBytesLE st23 (2928 + 16 * k.val) = PolyVec128 dot k)
    (hCont : ∀ st27 : List (BitVec 8), let s1 := (neonInvNttStage16 2 127 true dot).1; let s2 := (neonInvNttStage16 4 63 false s1).1
      st27.length = 6000 → (st27.drop 0xd0).take 2080 = es → (st27.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (st27.drop 0x970).take 512 = poly16ToBytes msgPoly → (st27.drop 0xb70).take 512 = poly16ToBytes s2 →
      ctx.reaches 27 [.val (.int .w64 ctx.sretPtr)] st27) : ctx.reaches 23 [.val (.int .w64 ctx.sretPtr)] st23 := by
  rcases stepBlk_elim (p6Step_b23_eq zetasBytes (fun k => word128OfBytesLE st23 (16 * k)) ctx.sretPtr) with ⟨_, h23, hA23⟩
  refine ctx.step_br (msg := none) hLen23 (b := 23) (blk := mlkemV5Encaps2_l1.blocks[23]!) (nextArgs := [15, 14, 21, 7, 9, 8, 6, 2, 4, 0]) rfl rfl (fun _ h => nomatch h) h23 fun st24 hLen24 hMs24 => ?_
  have hEq24 := stack_eq_of_empty_cache hLen23 hLen24 hMs24; subst st24; rw [hA23]
  refine step_invNtt_loop ctx (b := 24) (nextB := 25) (src := dot) (tgt := (neonInvNttStage16 2 127 true dot).1) (sargsFn := p6Sargs24) (zBase := 248) (zStep := 8) rfl rfl
    (fun c hc st hvLo hvHi => by
      let f := fun k => word128OfBytesLE st (16 * k); let cOff : BitVec 64 := BitVec.ofNat 64 (32 * c)
      let raw64 := word64OfBytesLE (readSlice zetasBytes (248 - 8 * c) 8) 0
      let vLo := PolyVec128 dot ⟨2 * c, by omega⟩; let vHi := PolyVec128 dot ⟨2 * c + 1, by omega⟩
      have hPre9 : stepStackOps none zetasBytes f (mlkemV5Encaps2_l1.blocks[24]!.ops.take 9) (p6Sargs24 ctx.sretPtr cOff (248 - 8 * c)).reverse [] =
          some ([.val (.v128 vHi), .ptr 3 (2928 + 32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo), .val (.v128 (raw64.zeroExtend 128)),
            .val (.int .w64 raw64), .ptr 9 (248 - 8 * c - 8), .val (.int .w64 (-8#64)), .ptr 3 (2928 + 32 * c)] ++ (p6Sargs24 ctx.sretPtr cOff (248 - 8 * c)).reverse, []) := by
        rw [show mlkemV5Encaps2_l1.blocks[24]!.ops.take 9 = [.pure (.bin .add .w64) [3, 9], .pure (.const .w64 (-8#64)) [], .pure (.bin .add .w64) [10, 0], .load .w64 11, .isaRaw 259 [0]] ++
            [.load .w128 4, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0] from rfl]
        have hLp := step_loadPair128 (zetas := zetasBytes) (f := f) (pIdx := 4) (off := 2928 + 32 * c)
          (e := .val (.v128 (raw64.zeroExtend 128)) :: .val (.int .w64 raw64) :: .ptr 9 (248 - 8 * c - 8) :: .val (.int .w64 (-8#64)) :: .ptr 3 (2928 + 32 * c) :: (p6Sargs24 ctx.sretPtr cOff (248 - 8 * c)).reverse) rfl (by omega) (by omega)
        rw [show f ((2928 + 32 * c) / 16) = vLo from hvLo, show f ((2928 + 32 * c + 16) / 16) = vHi from hvHi] at hLp
        refine stepStackOps_append (by simp only [stepStackOps, stepStackOp, List.map_cons, List.map_nil, symEnvGet, p6Sargs24, cOff, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
          MlKemV5BufSim.stepMlKemPure, MlKemV5BufSim.extractVals, MlKemV5BufSim.evalMlKemRaw, evalCorePureOp_const, Option.map_some, addPtrU64_small 3 2928 (32 * c) (by omega),
          show (-8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl, addPtrU64_neg 9 (248 - 8 * c) 8 (by omega) (by omega) (by omega), show Nat.ble (248 - 8 * c + 8) 256 = true by rw [Nat.ble_eq]; omega, decodeLE_w64_eq_word64, ↓reduceIte]; rfl) hLp
      rcases stepStackOps_of_evalMidTail (fullOps := mlkemV5Encaps2_l1.blocks[24]!.ops) rfl hPre9
        (b24EvalMid_eq zetasBytes f ctx.sretPtr cOff raw64 (248 - 8 * c) (248 - 8 * c - 8) (2928 + 32 * c) vLo vHi) (by omega) (by omega) with ⟨eFin, hFull, hC0, hTEq, hEEq⟩
      refine ⟨eFin, _, _, hFull, hC0, hTEq, hEEq, ?_⟩
      have hc1 : (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide
      have hc2 : (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 := by decide
      dsimp only [b24RawPair]
      rw [hc1, hc2, show simdMla8h (simdAdd8h (simdTrn2_4s vLo vHi) (simdTrn1_4s vLo vHi))
          (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h (simdTrn2_4s vLo vHi) (simdTrn1_4s vLo vHi)) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 0xf2ff#16) =
          hwBarrett8h (simdAdd8h (simdTrn2_4s vLo vHi) (simdTrn1_4s vLo vHi)) from rfl, hwBarrett8h_eq, hwMontMulVec8h_eq, simdAdd8h_comm (simdTrn2_4s vLo vHi),
          show simdTbl16b (raw64.zeroExtend 128) cst3b90Vec = _ from layer1_tbl_zeta_eq ⟨c, hc⟩]; exact invNttLayer2VecPair_eq_polyVec128 hDotSize hc)
    16 0 st23 rfl (by omega) hLen23 (fun _ hm => by omega)
    (fun m _ hm16 => ⟨by rw [show 2928 + 32 * m = 2928 + 16 * (2 * m) by omega]; exact hDot ⟨2 * m, by omega⟩, by rw [show 2928 + 32 * m + 16 = 2928 + 16 * (2 * m + 1) by omega]; exact hDot ⟨2 * m + 1, by omega⟩⟩) fun st25 hLen25 hP25 hS1 => ?_
  rcases stepBlk_elim (p7Step_b25_eq zetasBytes (fun k => word128OfBytesLE st25 (16 * k)) ctx.sretPtr) with ⟨_, h25, hA25⟩
  refine ctx.step_br (msg := none) hLen25 (b := 25) (blk := mlkemV5Encaps2_l1.blocks[25]!) (nextArgs := [2, 1, 19, 10, 5, 11, 0]) rfl rfl (fun _ h => nomatch h) h25 fun st26 hLen26 hMs26 => ?_
  have hEq26 := stack_eq_of_empty_cache hLen25 hLen26 hMs26; subst st26; rw [hA25]
  have hS1Size : (neonInvNttStage16 2 127 true dot).1.size = 256 := neonInvNttStage16_size hDotSize (by omega) ⟨64, by omega⟩
  refine step_invNtt_loop ctx (b := 26) (nextB := 27) (src := (neonInvNttStage16 2 127 true dot).1) (tgt := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) (sargsFn := p7Sargs26) (zBase := 124) (zStep := 4) rfl rfl
    (fun c hc st hvLo hvHi => by
      let f := fun k => word128OfBytesLE st (16 * k); let cOff : BitVec 64 := BitVec.ofNat 64 (32 * c)
      let raw32 := word32OfBytesLE (readSlice zetasBytes (124 - 4 * c) 4) 0
      let vLo := PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * c, by omega⟩; let vHi := PolyVec128 (neonInvNttStage16 2 127 true dot).1 ⟨2 * c + 1, by omega⟩
      have hPre9 : stepStackOps none zetasBytes f (mlkemV5Encaps2_l1.blocks[26]!.ops.take 9) (p7Sargs26 ctx.sretPtr cOff (124 - 4 * c)).reverse [] =
          some ([.val (.v128 vHi), .ptr 3 (2928 + 32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo), .val (.v128 (raw32.zeroExtend 128)),
            .val (.int .w32 raw32), .ptr 9 (124 - 4 * c - 4), .val (.int .w64 (-4#64)), .ptr 3 (2928 + 32 * c)] ++ (p7Sargs26 ctx.sretPtr cOff (124 - 4 * c)).reverse, []) := by
        rw [show mlkemV5Encaps2_l1.blocks[26]!.ops.take 9 = [.pure (.bin .add .w64) [0, 6], .pure (.const .w64 (-4#64)) [], .pure (.bin .add .w64) [7, 0], .load .w32 8, .isaRaw 258 [0]] ++
            [.load .w128 4, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0] from rfl]
        have hLp := step_loadPair128 (zetas := zetasBytes) (f := f) (pIdx := 4) (off := 2928 + 32 * c)
          (e := .val (.v128 (raw32.zeroExtend 128)) :: .val (.int .w32 raw32) :: .ptr 9 (124 - 4 * c - 4) :: .val (.int .w64 (-4#64)) :: .ptr 3 (2928 + 32 * c) :: (p7Sargs26 ctx.sretPtr cOff (124 - 4 * c)).reverse) rfl (by omega) (by omega)
        rw [show f ((2928 + 32 * c) / 16) = vLo from hvLo, show f ((2928 + 32 * c + 16) / 16) = vHi from hvHi] at hLp
        refine stepStackOps_append (by simp only [stepStackOps, stepStackOp, List.map_cons, List.map_nil, symEnvGet, p7Sargs26, cOff, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
          MlKemV5BufSim.stepMlKemPure, MlKemV5BufSim.extractVals, MlKemV5BufSim.evalMlKemRaw, evalCorePureOp_const, Option.map_some, addPtrU64_small 3 2928 (32 * c) (by omega),
          show (-4#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 4) from rfl, addPtrU64_neg 9 (124 - 4 * c) 4 (by omega) (by omega) (by omega), show Nat.ble (124 - 4 * c + 4) 256 = true by rw [Nat.ble_eq]; omega, decodeLE_w32_eq_word32, ↓reduceIte]; rfl) hLp
      rcases stepStackOps_of_evalMidTail (fullOps := mlkemV5Encaps2_l1.blocks[26]!.ops) rfl hPre9
        (b26EvalMid_eq zetasBytes f ctx.sretPtr cOff raw32 (124 - 4 * c) (124 - 4 * c - 4) (2928 + 32 * c) vLo vHi) (by omega) (by omega) with ⟨eFin, hFull, hC0, hTEq, hEEq⟩
      refine ⟨eFin, _, _, hFull, hC0, hTEq, hEEq, ?_⟩; dsimp only [b26RawPair]
      rw [b26_insLane_eq, hwMontMulVec8h_eq, simdAdd8h_comm (simdZip2_2d vLo vHi), show simdTbl16b (raw32.zeroExtend 128) cst3ba0Vec = _ from layer2_tbl_zeta_eq ⟨c, hc⟩,
          zip1_2d_eq_pack, zip2_2d_eq_pack, zip1_2d_eq_pack, zip2_2d_eq_pack]; exact invNttLayer4VecPair_eq_polyVec128 hS1Size hc)
    16 0 st25 rfl (by omega) hLen25 (fun _ hm => by omega)
    (fun m _ hm16 => ⟨by rw [show 2928 + 32 * m = 2928 + 16 * (2 * m) by omega]; exact hS1 ⟨2 * m, by omega⟩, by rw [show 2928 + 32 * m + 16 = 2928 + 16 * (2 * m + 1) by omega]; exact hS1 ⟨2 * m + 1, by omega⟩⟩) fun st27 hLen27 hP27 hS2 => ?_
  have hPres : ∀ {base k0 n : Nat}, base = 16 * k0 → k0 + n ≤ 183 → (st27.drop base).take (16 * n) = (st23.drop base).take (16 * n) := fun hB hR =>
    stack_slice_preserved hLen23 hLen27 hB (by omega) fun k hk => (hP27 _ (by omega)).trans (hP25 _ (by omega))
  exact hCont st27 hLen27 (by rw [← hEs]; exact hPres (k0 := 13) (n := 130) rfl (by omega))
    (by rw [← hZeros]; exact hPres (k0 := 143) (n := 8) rfl (by omega)) (by rw [← hMsg]; exact hPres (k0 := 151) (n := 32) rfl (by omega))
    (slice_eq_poly16ToBytes_of_chunks (by omega) fun k hk => hS2 ⟨k, hk⟩)

/-! ## 4. Main Exported Theorem -/

theorem encaps2_v5_b10_postMemcpy_to_b27
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) (Stop : StepOutcome → BufMem → Prop)
    (sretPtr esPtr ekPtr ro0 ro2 ro4 ro6 ro8 zetasPtr : BitVec 64) (dqEs dqEk : AtomSep.Dfrac)
    (sretBytes esBytes ekBytes stack es : List (BitVec 8)) (tHat0 tHat1 tHat2 : Poly16) (env10 : List Val)
    (hSym2 : symAddr 2 = ro2) (hSym3 : symAddr 3 = zetasPtr + 134#64) (hSym4 : symAddr 4 = ro4)
    (hSym5 : symAddr 5 = zetasPtr + 248#64) (hSym6 : symAddr 6 = ro6) (hSym7 : symAddr 7 = zetasPtr + 124#64)
    (hSretLen : sretBytes.length = 128) (hEsBytesLen : esBytes.length = 2080) (hEkBytesLen : ekBytes.length = 1152)
    (hStackLen : stack.length = 6000) (hEsLen : es.length = 2080)
    (hStackEs : (stack.drop 0xd0).take 2080 = es) (hStackZeros : (stack.drop 0x8f0).take 128 = List.replicate 128 0#8)
    (hStackTHat0 : (stack.drop 0xf70).take 512 = poly16ToBytes tHat0) (hStackTHat1 : (stack.drop 0x1170).take 512 = poly16ToBytes tHat1)
    (hStackTHat2 : (stack.drop 0x1370).take 512 = poly16ToBytes tHat2) (hEnvLen : env10.length = 13)
    (hEnv1 : env10.getD 1 (.int .w64 0#64) = .int .w64 (ab 0 + 5488#64)) (hEnv11 : env10.getD 11 (.int .w64 0#64) = .int .w64 (ab 0 + 3952#64))
    (hEnv12 : env10.getD 12 (.int .w64 0#64) = .int .w64 sretPtr)
    (hStop : ∀ stack' : List (BitVec 8),
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      let tHatArr : Array Poly16 := #[tHat0, tHat1, tHat2]
      let rHatArr : Array Poly16 := #[bytesToPoly16 ((es.drop 0).take 512), bytesToPoly16 ((es.drop 512).take 512), bytesToPoly16 ((es.drop 1024).take 512)]
      let dot : Poly16 := (List.range 3).foldl (fun acc j => let prod := neonPolyNttMul16 (tHatArr.getD j #[]) (rHatArr.getD j #[]); Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)
      let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1; let s2 : Poly16 := (neonInvNttStage16 4 63 false s1).1
      stack'.length = 6000 → (stack'.drop 0xd0).take 2080 = es → (stack'.drop 0x8f0).take 128 = List.replicate 128 0#8 →
      (stack'.drop 0x970).take 512 = poly16ToBytes msgPoly → (stack'.drop 0xb70).take 512 = poly16ToBytes s2 →
      Stop (.jump 27 [.int .w64 sretPtr] [])
        [.init sretPtr .full sretBytes, .init esPtr dqEs esBytes, .init ekPtr dqEk ekBytes, .init (ab 0) .full stack',
         .init ro0 .discarded (leBytes128 cst3b70Vec), .init ro2 .discarded (leBytes128 cst3b80Vec), .init ro4 .discarded (leBytes128 cst3b90Vec),
         .init ro6 .discarded (leBytes128 cst3ba0Vec), .init ro8 .discarded (leBytes128 cst3bb0Vec), .init zetasPtr .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]) :
    BufFuncMReaches
      [.init sretPtr .full sretBytes, .init esPtr dqEs esBytes, .init ekPtr dqEk ekBytes, .init (ab 0) .full stack,
       .init ro0 .discarded (leBytes128 cst3b70Vec), .init ro2 .discarded (leBytes128 cst3b80Vec), .init ro4 .discarded (leBytes128 cst3b90Vec),
       .init ro6 .discarded (leBytes128 cst3ba0Vec), .init ro8 .discarded (leBytes128 cst3bb0Vec), .init zetasPtr .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
      (evalPromotedOps symAddr ab tls ((mlkemV5Encaps2_l1.blocks[10]!.ops.drop 12).map .orig) env10 [] (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[10]!.term env' regs'))
      (fun out m₁ => match out with | .jump nb nvs nrs => BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m₁ arm64BufRawSem | _ => False)
      arm64BufRawSem := by
  let ctx : E2Ctx := ⟨symAddr, ab, tls, Stop, sretPtr, esPtr, ekPtr, ro0, ro2, ro4, ro6, ro8, zetasPtr, dqEs, dqEk, sretBytes, esBytes, ekBytes, hSym2, hSym3, hSym4, hSym5, hSym6, hSym7, hSretLen, hEsBytesLen, hEkBytesLen⟩
  refine step_p4_b10_to_b15 ctx hStackLen hEsLen hStackEs hStackZeros hStackTHat0 hStackTHat1 hStackTHat2 hEnvLen hEnv1 hEnv11 hEnv12 fun st15 hLen15 hEs15 hZeros15 hMsg15 hT015 hT115 hT215 hSpill15 => ?_
  refine step_p5_b15_to_b23 ctx hLen15 hEs15 hZeros15 hMsg15 hT015 hT115 hT215 hSpill15 fun st23 hLen23 hEs23 hZeros23 hMsg23 hDot23 => ?_
  have hDotSize : ((List.range 3).foldl (fun acc j => let prod := neonPolyNttMul16 (#[tHat0, tHat1, tHat2].getD j #[]) (#[bytesToPoly16 ((es.drop 0).take 512), bytesToPoly16 ((es.drop 512).take 512), bytesToPoly16 ((es.drop 1024).take 512)].getD j #[]); Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)).size = 256 := by simp [List.range, List.range.loop]
  refine step_p6_p7_b23_to_b27 ctx hLen23 hDotSize hEs23 hZeros23 hMsg23 hDot23 fun st27 hLen27 hEs27 hZeros27 hMsg27 hS2 => ?_
  exact BufReaches.done _ _ _ _ (hStop st27 hLen27 hEs27 hZeros27 hMsg27 hS2)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5DotInv12
