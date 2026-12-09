/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline literal entries (lane L1e): `bytesLit`, `pbytesLit` -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineLitOps

open _root_.MainSecurity (BitCodec Fits wordsFor packBits packBitsAux writeWords bitsToNat RAMInstr RAMCfg RAMBinOp)
open _root_.ReductionDsl (Sig Ops Ty Env Expr AtomicPureOp atomicSig atomicPureOps bits)
open Interface (numRegs regHp regFp Repr BlobAt)
open Spec (FramePre)
open Prims (exec execs SafeAll safeAll_append execs_append constR storeOff storeSlot alloc storeOff_safe alloc_safe unpackWords_congr)
open Compose (FinPost)
open Templates.Scalar (r2 r4 r5 storeFin pre_fits)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum wideSum_append wideSum_cons)
open CodeSizeCompile (SmallP FinW wideSum_of_smallP wideBits_const)
open InlineOps (InlineOp InlineTbl)
open InlineWordOps (encode_bytes_length encode_pbytes_length)
open MacroWord.Ser (sEnc writeWords_cons)
open AutoCompileMiscInline (blk_r)
open Touched.Basic (isSimpleAll isSimpleAll_append InstrsTouchedBelow instrsTouchedBelow_append
  constR_instrsTouchedBelow storeOff_instrsTouchedBelow storeSlot_instrsTouchedBelow
  alloc_instrsTouchedBelow genTouched_un_simple InlineOp.OKT InlineTbl.OKT)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

variable {S : Sig}

@[expose] def storeWords : List Nat → Nat → List Instr
  | [], _ => []
  | x :: xs, i => constR r2 x ++ storeOff r5 r2 r4 i ++ storeWords xs (i + 1)

private theorem storeWords_meta : ∀ (ws : List Nat) (i : Nat),
    (storeWords ws i).length = 4 * ws.length ∧ isSimpleAll (storeWords ws i) = true
  | [], _ => ⟨rfl, rfl⟩
  | _ :: xs, i => let ⟨hl, hs⟩ := storeWords_meta xs (i + 1)
    ⟨by simp [storeWords, hl]; omega, by simp only [storeWords, isSimpleAll_append, hs]; rfl⟩

private theorem storeWords_all {w B0 : Nat} : ∀ (ws : List Nat) (i : Nat) (c : Cfg),
    (∀ x ∈ ws, Fits w x) → Fits w (rg c r5 + i + ws.length) → rg c r5 + i + ws.length ≤ B0 →
    SafeAll w (storeWords ws i) c ∧ InstrsTouchedBelow B0 (storeWords ws i) c ∧
    rfp (execs (storeWords ws i) c) = rfp c ∧ rhp (execs (storeWords ws i) c) = rhp c ∧
    rg (execs (storeWords ws i) c) r5 = rg c r5 ∧ mm (execs (storeWords ws i) c) = writeWords (mm c) (rg c r5 + i) ws
  | [], _, _, _, _, _ => ⟨trivial, trivial, rfl, rfl, rfl, by funext a; simp [storeWords, writeWords]⟩
  | x :: xs, i, c, hv, hf, hB => by
    set c1 := execs (constR r2 x) c with hc1; set c2 := execs (storeOff r5 r2 r4 i) c1 with hc2
    have ⟨e5', e5, efp, ehp, em⟩ : rg c1 r5 = rg c r5 ∧ rg c2 r5 = rg c r5 ∧ rfp c2 = rfp c ∧ rhp c2 = rhp c ∧
        mm c2 = Function.update (mm c) (rg c r5 + i) x := by
      simp +decide [c2, c1, constR, storeOff, exec, _root_.MainSecurity.RAMData.set, RAMBinOp.eval, r2, r4, r5, regFp, regHp]
    simp only [List.length_cons] at hf hB
    have ih := storeWords_all (B0 := B0) xs (i + 1) c2 (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (by rw [e5]; unfold Fits at hf ⊢; omega) (by rw [e5]; omega)
    have ex : execs (storeWords (x :: xs) i) c = execs (storeWords xs (i + 1)) c2 := by simp only [storeWords, execs_append, hc1, hc2]
    refine ⟨by simp only [storeWords, safeAll_append, execs_append, ← hc1, ← hc2]
               exact ⟨⟨by simp [constR, SafeAll, Prims.Safe, hv x (List.mem_cons_self ..)],
                 storeOff_safe w c1 r5 r2 r4 i (by unfold Fits at hf ⊢; omega) (by rw [e5']; unfold Fits at hf ⊢; omega) (by decide)⟩, ih.1⟩,
      by simp only [storeWords, instrsTouchedBelow_append, execs_append, ← hc1, ← hc2]
         exact ⟨⟨constR_instrsTouchedBelow B0 r2 x c, storeOff_instrsTouchedBelow r5 r2 r4 i (by decide) (by rw [e5']; omega)⟩, ih.2.1⟩,
      by rw [ex, ih.2.2.1, efp], by rw [ex, ih.2.2.2.1, ehp], by rw [ex, ih.2.2.2.2.1, e5],
      by rw [ex, ih.2.2.2.2.2, em, e5, writeWords_cons, Nat.add_assoc]⟩

@[expose] def litFin (ws : List Nat) (dst : Nat) : List Instr :=
  alloc r5 r4 ws.length ++ storeWords ws 0 ++ storeSlot r5 r4 dst

@[simp] private theorem litFin_length (ws : List Nat) (dst : Nat) : (litFin ws dst).length = 4 * ws.length + 6 := by
  simp [litFin, (storeWords_meta ws 0).1]; omega

private theorem litFin_all {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (ws : List Nat) (hb dst : Nat) (v : t.denote) (c : Cfg) (hv : ∀ x ∈ ws, Fits w x)
    (hf : Fits w (rhp c + ws.length)) (hfd : Fits w dst) (hfa : Fits w (rfp c + dst)) (hd0 : rfp c + dst < rhp c)
    (hrepr : Repr w enc hb (rhp c + ws.length) (Function.update (writeWords (mm c) (rhp c) ws) (rfp c + dst) (rhp c)) t v (rhp c)) :
    SafeAll w (litFin ws dst) c ∧ InstrsTouchedBelow (rhp c + (4 * ws.length + 6)) (litFin ws dst) c ∧
    FinPost w enc t hb dst (litFin ws dst).length v c (execs (litFin ws dst) c) := by
  set B0 := rhp c + (4 * ws.length + 6); set c1 := execs (alloc r5 r4 ws.length) c with hc1
  have ⟨e5, ehp, efp, m1⟩ : rg c1 r5 = rhp c ∧ rhp c1 = rhp c + ws.length ∧ rfp c1 = rfp c ∧ mm c1 = mm c := by
    simp +decide [c1, alloc, exec, _root_.MainSecurity.RAMData.set, RAMBinOp.eval, r4, r5, regFp, regHp]
  have sw := storeWords_all (B0 := B0) ws 0 c1 hv (by rw [e5]; simpa using hf) (by rw [e5]; omega)
  have ex : execs (alloc r5 r4 ws.length ++ storeWords ws 0) c = execs (storeWords ws 0) c1 := execs_append ..
  have hsf := storeFin (enc := enc) (t := t) (alloc r5 r4 ws.length ++ storeWords ws 0) r5 (by decide) hb dst v c
    (by rw [safeAll_append]; exact ⟨alloc_safe w c r5 r4 ws.length (by unfold Fits at hf ⊢; omega) hf (by decide), hc1 ▸ sw.1⟩)
    hfd hfa (by rw [ex, sw.2.2.1, efp]) (by rw [ex, sw.2.2.2.1, ehp]; omega)
    (by rw [ex, sw.2.2.2.1, ehp]; simp only [List.length_append, alloc, List.length_cons, List.length_nil, (storeWords_meta ws 0).1]; omega)
    (fun a ha => by rw [ex, sw.2.2.2.2.2, m1, e5]; simp only [writeWords]; split <;> omega)
    (by rw [ex, sw.2.2.2.1, sw.2.2.2.2.2, sw.2.2.2.2.1, ehp, m1, e5, Nat.add_zero]; exact hrepr)
  refine ⟨hsf.1, ?_, hsf.2⟩; simp only [litFin, instrsTouchedBelow_append, execs_append, ← hc1]
  exact ⟨⟨alloc_instrsTouchedBelow B0 r5 r4 ws.length c, sw.2.1⟩,
    storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [sw.2.2.1, efp]; omega)⟩

@[expose] def litWords (w : Nat) (bs : List Bool) : List Nat := bs.length :: packBits w bs
theorem litWords_length {w : Nat} (hw : 0 < w) (bs : List Bool) : (litWords w bs).length = 1 + wordsFor w bs.length := by
  simp [litWords, DslWordCodecProofs.packBits_length hw]; omega

private theorem litWords_blobAt {w : Nat} (hw : 0 < w) (bs : List Bool) (mem : Nat → Nat) (hb q a : Nat)
    (hbq : hb ≤ q) (ha : a < q) : BlobAt w (Function.update (writeWords mem q (litWords w bs)) a q) hb (q + (litWords w bs).length) q bs := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; simp [writeWords, litWords], hbq, by rw [litWords_length hw]; omega, ?_⟩
  rw [unpackWords_congr (w := w) (mem := writeWords mem (q + 1) (packBits w bs)) (q + 1) bs.length fun j hj => by
    rw [← DslWordCodecProofs.packBits_length hw] at hj; rw [Function.update_of_ne (by omega)]
    simp only [writeWords, litWords, List.length_cons, show q + 1 + j - q = j + 1 by omega, show q + 1 + j - (q + 1) = j by omega]
    split_ifs <;> first | omega | simp]
  exact QueryG.unpackWords_writeWords_packBits hw mem (q + 1) bs

structure LitSpec (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {O : Ops S} (o : O.Op) (bs : List Bool) : Prop where
  fits : Fits w bs.length
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (p : Nat), 0 < p →
    BlobAt w mem hb hp p bs → Repr w enc hb hp mem (O.cod o) (O.eval o v) p

@[expose] def litCode (ws : List Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst _ => litFin ws dst)
@[expose] def litOp {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) : InlineOp O o :=
  ⟨litCode (litWords w bs), fun la => la + (4 * (litWords w bs).length + 6), fun ra => max 2 (ra + 1), fun _ => 4 * (litWords w bs).length + 6⟩

private theorem litOp_both {O : Ops S} (w B : Nat) (hw : 0 < w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {bs : List Bool} (sp : LitSpec w enc o bs) : (litOp w bs o).OK w enc B ∧ InlineOp.OKT w enc B (litOp w bs o) := by
  have hkey : ∀ {Γ} (a : Expr O Γ (O.dom o)) {offs} {hb dst room} (ρ : Env Γ) (c : Cfg),
      FramePre w enc ρ offs hb dst room (litFin (litWords w bs) dst).length c → 2 ≤ room →
      SafeAll w (litFin (litWords w bs) dst) c ∧ InstrsTouchedBelow (rhp c + (4 * (litWords w bs).length + 6)) (litFin (litWords w bs) dst) c ∧
      FinPost w enc (O.cod o) hb dst (litFin (litWords w bs) dst).length ((Expr.op o a).eval ρ) c (execs (litFin (litWords w bs) dst) c) :=
    fun {_} a {_} {hb dst _} ρ c hP hrm => by
      obtain ⟨hk, hj, hb0, hwf, hbh⟩ := pre_fits hP; have h0 := hk 0 (by omega); simp only [Nat.add_zero] at h0
      exact litFin_all (litWords w bs) hb dst _ c
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ sp.fits) (DslWordCodecProofs.packBits_lt w bs x))
        (hj _ (by simp; omega)) h0.1 h0.2 (by omega)
        (sp.repr hb _ _ _ _ (by omega) (litWords_blobAt hw bs (mm c) hb _ _ hbh (by omega)))
  have hOK : (litOp w bs o).OK w enc B := fun _ _ a ga la ra Xa ⟨hlA, tA, hbA, okA⟩ => by
    refine ⟨fun _ _ _ => by simp [litOp, litCode, codeUn, hlA], fun ρ => tA ρ + (4 * (litWords w bs).length + 6),
      fun ρ => by have := hbA ρ; simp only [litOp, Expr.cost, Nat.mul_add]; omega, fun p offs dst room oP hr hblk => ?_⟩
    simp only [litOp] at hr; simp only [litOp, litCode, codeUn] at hblk
    simpa [litOp] using Compose.ExprOK.unary (.op o a) a offs dst room oP la tA (litFin (litWords w bs) dst) (by omega)
      (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (blk_r la hblk (hlA offs (dst + 1) oP)) (fun _ h => h.1)
      (fun ρ hb c hP _ _ => (hkey a ρ c hP (by omega)).1) (fun ρ hb c hP _ _ => (hkey a ρ c hP (by omega)).2.2)
  exact ⟨hOK, InlineOp.OKT.of_OK hOK fun _ _ a _ _ _ _ hA =>
    genTouched_un_simple (.op o a) a (fun _ dst => litFin (litWords w bs) dst) (4 * (litWords w bs).length + 6)
      (fun _ => 4 * (litWords w bs).length + 6) hA le_rfl (fun _ => litFin_length _)
      (fun _ _ => by simp only [litFin, isSimpleAll_append, (storeWords_meta _ 0).2]; rfl)
      (fun _ => by simp only [Expr.cost, litOp, Nat.mul_add]; omega) (fun _ h => h.1)
      fun _ _ _ ρ _ c hrm hP _ _ => (hkey a ρ c (by simpa [litFin_length] using hP) hrm).2.1⟩

theorem litOp_OK {O : Ops S} (w B : Nat) (hw : 0 < w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {bs : List Bool} (sp : LitSpec w enc o bs) : (litOp w bs o).OK w enc B := (litOp_both w B hw sp).1
theorem litOp_OKT {O : Ops S} (w B : Nat) (hw : 0 < w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {bs : List Bool} (sp : LitSpec w enc o bs) : InlineOp.OKT w enc B (litOp w bs o) := (litOp_both w B hw sp).2

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

theorem sEnc_bytes_length (m : ℕ+) (v : List (BitVec 8)) : (sE (.bytes m) v).length = 9 * v.length + 1 := encode_bytes_length v
theorem sEnc_pbytes_length (m : ℕ+) (v : List UInt8) : (sE (.pbytes m) v).length = 9 * v.length + 1 := encode_pbytes_length v

@[expose] def atomicLitTbl (w K : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesLit m v => if v.length ≤ K ∧ 9 * v.length + 1 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE (.bytes m) v) (.bytesLit m v)) else none
  | .pbytesLit m v => if v.length ≤ K ∧ 9 * v.length + 1 < 2 ^ w then some (litOp (O := atomicPureOps ℓ Pt) w (sE (.pbytes m) v) (.pbytesLit m v)) else none
  | _ => none

theorem atomicLitTbl_cases (w K : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicLitTbl ℓ Pt w K o = some io) :
    ∃ (m : ℕ+) (n : Nat) (bs : List Bool), n ≤ K ∧ 9 * n + 1 < 2 ^ w ∧ bs.length = 9 * n + 1 ∧
      (atomicPureOps ℓ Pt).cost o = m + n ∧ io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w sE o bs := by
  cases o with
  | bytesLit m v =>
    dsimp only [atomicLitTbl] at h; split at h <;> cases h; rename_i hc; have hl := sEnc_bytes_length ℓ Pt m v
    exact ⟨m, v.length, _, hc.1, hc.2, hl, rfl, rfl, ⟨hl ▸ hc.2, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hl ▸ hc.2, hbl⟩⟩⟩
  | pbytesLit m v =>
    dsimp only [atomicLitTbl] at h; split at h <;> cases h; rename_i hc; have hl := sEnc_pbytes_length ℓ Pt m v
    exact ⟨m, v.length, _, hc.1, hc.2, hl, rfl, rfl, ⟨hl ▸ hc.2, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hl ▸ hc.2, hbl⟩⟩⟩
  | _ => cases h

theorem atomicLitTbl_OK (w K B : Nat) (hw : 0 < w) : (atomicLitTbl ℓ Pt w K).OK w sE B :=
  fun o io h => let ⟨_, _, _, _, _, _, _, hio, sp⟩ := atomicLitTbl_cases ℓ Pt w K o io h; hio ▸ litOp_OK w B hw sp
theorem atomicLitTbl_OKT (w K B : Nat) (hw : 0 < w) : InlineTbl.OKT w sE B (atomicLitTbl ℓ Pt w K) :=
  fun o io h => let ⟨_, _, _, _, _, _, _, hio, sp⟩ := atomicLitTbl_cases ℓ Pt w K o io h; hio ▸ litOp_OKT w B hw sp

omit [BitCodec Pt] in
private theorem pow_bound {w n : Nat} (hw : 64 ≤ w) (hn : n < 2 ^ 32) : 9 * n + 1 < 2 ^ w := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw; omega

theorem atomicLitTbl_covers_bytesLit (w K : Nat) (hw : 64 ≤ w) (m : ℕ+) (v : List (BitVec 8))
    (hv : v.length < 2 ^ 32) (hK : v.length ≤ K) : (atomicLitTbl ℓ Pt w K).Covers (.bytesLit m v) := by
  show (if _ then some _ else none) ≠ none; rw [ite_eq_left ⟨hK, pow_bound hw hv⟩]; exact Option.some_ne_none _
theorem atomicLitTbl_covers_pbytesLit (w K : Nat) (hw : 64 ≤ w) (m : ℕ+) (v : List UInt8)
    (hv : v.length < 2 ^ 32) (hK : v.length ≤ K) : (atomicLitTbl ℓ Pt w K).Covers (.pbytesLit m v) := by
  show (if _ then some _ else none) ≠ none; rw [ite_eq_left ⟨hK, pow_bound hw hv⟩]; exact Option.some_ne_none _

theorem wordsFor_le64 {w L : Nat} (hw : 64 ≤ w) : wordsFor w L ≤ L / 64 + 1 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  have := Nat.div_le_div_right (c := w) (show L + w - 1 ≤ L + w by omega)
  have := Nat.add_div_right L (show 0 < w by omega); have := Nat.div_le_div_left (a := L) hw (by norm_num); omega

@[expose] def litL (K : Nat) : Nat := 4 * ((9 * K + 1) / 64) + 14
@[expose] def litW (ws : List Nat) : Nat := (ws.map fun x => 2 * bits x + 2).sum
@[simp] theorem litW_cons (x : Nat) (xs : List Nat) : litW (x :: xs) = 2 * bits x + 2 + litW xs := by simp [litW]

private theorem wideSum_storeWords {N : Nat} (hN : 15 ≤ N) :
    ∀ (ws : List Nat) (i : Nat), i + ws.length ≤ N + 1 → wideSum N (storeWords ws i) ≤ litW ws
  | [], _, _ => by simp [storeWords, wideSum]
  | x :: xs, i, h => by
    simp only [List.length_cons] at h
    have := wideSum_storeWords hN xs (i + 1) (by omega); have := wideBits_const hN r2 x
    have hs : SmallP N (storeOff r5 r2 r4 i) := by sp_tac
    simp only [storeWords, constR, wideSum_append, wideSum_cons, wideSum_of_smallP hN hs, litW_cons]
    simp only [wideSum, List.map_nil, List.sum_nil] at *; omega

theorem finW_lit {N : Nat} (hN : 15 ≤ N) (ws : List Nat) :
    FinW N (fun _ dst _ => litFin ws dst) (4 * ws.length + 6) 2 (litW ws) := fun _ dst _ hd ho => by
  have ha : SmallP N (alloc r5 r4 ws.length) := by sp_tac
  have hs : SmallP N (storeSlot r5 r4 dst) := by sp_tac
  refine ⟨by simp, ?_⟩
  simp only [litFin, wideSum_append, wideSum_of_smallP hN ha, wideSum_of_smallP hN hs]
  have := wideSum_storeWords hN ws 0 (by omega); omega

theorem bits_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) (hk : 1 ≤ k) : bits n ≤ k := by
  unfold bits; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' h; omega

private theorem litW_packBitsAux {W : Nat} (hW : 0 < W) :
    ∀ (fuel : Nat) (bs : List Bool), litW (packBitsAux W fuel bs) ≤ 4 * bs.length
  | 0, _ | _ + 1, [] => by simp [packBitsAux, litW]
  | fuel + 1, b :: bs => by
    change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
    have := litW_packBitsAux hW fuel ((b :: bs).drop W); have h1 : 1 ≤ ((b :: bs).take W).length := by simp; omega
    have := bits_le_of_lt_pow (MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow ((b :: bs).take W)) h1
    have : ((b :: bs).take W).length + ((b :: bs).drop W).length = (b :: bs).length := by simp only [List.length_take, List.length_drop]; omega
    rw [litW_cons]; omega

theorem litW_litWords_le {w : Nat} (hw : 0 < w) (bs : List Bool) : litW (litWords w bs) ≤ 6 * bs.length + 4 := by
  have := litW_packBitsAux hw (wordsFor w bs.length) bs
  have := bits_le_of_lt_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega : bs.length ≤ bs.length + 1))) (by omega)
  change 2 * bits bs.length + 2 + litW (packBitsAux w (wordsFor w bs.length) bs) ≤ _; omega

end Computational.Proofs.WordRAM.Compile.InlineLitOps
