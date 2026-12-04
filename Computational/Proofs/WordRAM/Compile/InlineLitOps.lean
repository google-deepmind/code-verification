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

/-!
# Inline literal entries (lane L1e): `bytesLit`, `pbytesLit`

Untrusted. Inline (macro-free) table entries for `bytesLit m v` and `pbytesLit m v`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineLitOps

open _root_.MainSecurity (BitCodec Fits wordsFor packBits packBitsAux writeWords bitsToNat RAMInstr
  RAMCfg RAMMacros)
open _root_.ReductionDsl (Sig Ops Ty Env Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll safeAll_append execs_append
  constR storeOff storeSlot alloc constR_regs constR_mem storeOff_regs storeOff_mem storeOff_safe
  alloc_regs alloc_mem alloc_safe unpackWords_congr)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r4 r5 storeFin pre_fits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc writeWords_cons)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r)

variable {S : Sig}

/-! ## 1. Storing constant words & literal finisher -/

@[expose] def storeWords : List Nat → Nat → List (RAMInstr numRegs)
  | [], _ => []
  | x :: xs, i => constR r2 x ++ storeOff r5 r2 r4 i ++ storeWords xs (i + 1)

@[simp] theorem storeWords_length (ws : List Nat) (i : Nat) :
    (storeWords ws i).length = 4 * ws.length := by
  induction ws generalizing i with
  | nil => rfl
  | cons x xs ih => simp [storeWords, ih]; omega

theorem storeWords_facts {w : Nat} : ∀ (ws : List Nat) (i : Nat) (c : RAMCfg numRegs),
    (∀ x ∈ ws, Fits w x) → Fits w (c.data.regs r5 + i + ws.length) →
    SafeAll w (storeWords ws i) c ∧
    (execs (storeWords ws i) c).data.regs regFp = c.data.regs regFp ∧
    (execs (storeWords ws i) c).data.regs regHp = c.data.regs regHp ∧
    (execs (storeWords ws i) c).data.regs r5 = c.data.regs r5 ∧
    (execs (storeWords ws i) c).data.mem = writeWords c.data.mem (c.data.regs r5 + i) ws
  | [], i, c, _, _ => ⟨trivial, rfl, rfl, rfl, by funext a; simp [storeWords, writeWords]⟩
  | x :: xs, i, c, hv, hf => by
    set c1 := execs (constR r2 x) c with hc1
    set c2 := execs (storeOff r5 r2 r4 i) c1 with hc2
    have rg1 := hc1 ▸ constR_regs (c := c) r2 x
    have m1 := hc1 ▸ constR_mem (c := c) r2 x
    have rg2 := hc2 ▸ storeOff_regs (c := c1) r5 r2 r4 i (by decide)
    have m2 := hc2 ▸ storeOff_mem (c := c1) r5 r2 r4 i (by decide) (by decide)
    have e5' : c1.data.regs r5 = c.data.regs r5 := by rw [rg1, Function.update_of_ne (by decide)]
    have e5 : c2.data.regs r5 = c.data.regs r5 := by rw [rg2, Function.update_of_ne (by decide), e5']
    have efp : c2.data.regs regFp = c.data.regs regFp := by rw [rg2, Function.update_of_ne (by decide), rg1, Function.update_of_ne (by decide)]
    have ehp : c2.data.regs regHp = c.data.regs regHp := by rw [rg2, Function.update_of_ne (by decide), rg1, Function.update_of_ne (by decide)]
    have em : c2.data.mem = Function.update c.data.mem (c.data.regs r5 + i) x := by rw [m2, m1, e5', rg1, Function.update_self]
    simp only [List.length_cons] at hf
    have ih := storeWords_facts xs (i + 1) c2 (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (by rw [e5]; unfold Fits at hf ⊢; omega)
    have ex : execs (storeWords (x :: xs) i) c = execs (storeWords xs (i + 1)) c2 := by simp only [storeWords, execs_append, hc1, hc2]
    refine ⟨?_, by rw [ex, ih.2.1, efp], by rw [ex, ih.2.2.1, ehp], by rw [ex, ih.2.2.2.1, e5], by rw [ex, ih.2.2.2.2, em, e5, writeWords_cons, Nat.add_assoc]⟩
    show SafeAll w (constR r2 x ++ storeOff r5 r2 r4 i ++ storeWords xs (i + 1)) c
    rw [safeAll_append, safeAll_append]
    exact ⟨⟨by simp [constR, SafeAll, Computational.Proofs.WordRAM.Compile.Prims.Safe, hv x (List.mem_cons_self ..)],
      hc1 ▸ storeOff_safe w c1 r5 r2 r4 i (by unfold Fits at hf ⊢; omega) (by rw [e5']; unfold Fits at hf ⊢; omega) (by decide)⟩,
      by rw [execs_append, ← hc1, ← hc2]; exact ih.1⟩

@[expose] def litFin (ws : List Nat) (dst : Nat) : List (RAMInstr numRegs) :=
  alloc r5 r4 ws.length ++ storeWords ws 0 ++ storeSlot r5 r4 dst

@[simp] theorem litFin_length (ws : List Nat) (dst : Nat) :
    (litFin ws dst).length = 4 * ws.length + 6 := by simp [litFin]; omega

theorem litFin_spec {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (ws : List Nat) (hb dst : Nat) (v : t.denote) (c : RAMCfg numRegs)
    (hv : ∀ x ∈ ws, Fits w x) (hf : Fits w (c.data.regs regHp + ws.length))
    (hfd : Fits w dst) (hfa : Fits w (c.data.regs regFp + dst))
    (hrepr : Repr w enc hb (c.data.regs regHp + ws.length)
      (Function.update (writeWords c.data.mem (c.data.regs regHp) ws) (c.data.regs regFp + dst)
        (c.data.regs regHp)) t v (c.data.regs regHp)) :
    SafeAll w (litFin ws dst) c ∧ FinPost w enc t hb dst (litFin ws dst).length v c
      (execs (litFin ws dst) c) := by
  set c1 := execs (alloc r5 r4 ws.length) c with hc1
  have rg1 := hc1 ▸ alloc_regs (c := c) r5 r4 ws.length (by decide)
  have m1 := hc1 ▸ alloc_mem (c := c) r5 r4 ws.length
  have e5 : c1.data.regs r5 = c.data.regs regHp := by rw [rg1, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  have ehp : c1.data.regs regHp = c.data.regs regHp + ws.length := by rw [rg1, Function.update_self]
  have efp : c1.data.regs regFp = c.data.regs regFp := by rw [rg1, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have sw := storeWords_facts ws 0 c1 hv (by rw [e5]; simpa using hf)
  have ex : execs (alloc r5 r4 ws.length ++ storeWords ws 0) c = execs (storeWords ws 0) c1 := execs_append ..
  unfold litFin
  refine storeFin (enc := enc) (t := t) (alloc r5 r4 ws.length ++ storeWords ws 0) r5 (by decide)
    hb dst v c
    (by rw [safeAll_append]; exact ⟨alloc_safe w c r5 r4 ws.length (by unfold Fits at hf ⊢; omega) hf (by decide), hc1 ▸ sw.1⟩)
    hfd hfa (by rw [ex, sw.2.1, efp]) (by rw [ex, sw.2.2.1, ehp]; omega) (by rw [ex, sw.2.2.1, ehp]; simp; omega)
    (fun a ha => by rw [ex, sw.2.2.2.2, m1, e5]; simp only [writeWords]; split <;> omega)
    (by rw [ex, sw.2.2.1, sw.2.2.2.2, sw.2.2.2.1, ehp, m1, e5, Nat.add_zero]; exact hrepr)

/-! ## 2. The literal blob & generic template -/

@[expose] def litWords (w : Nat) (bs : List Bool) : List Nat := bs.length :: packBits w bs

theorem litWords_length {w : Nat} (hw : 0 < w) (bs : List Bool) :
    (litWords w bs).length = 1 + wordsFor w bs.length := by
  simp [litWords, Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw]; omega

theorem litWords_blobAt {w : Nat} (hw : 0 < w) (bs : List Bool) (mem : Nat → Nat)
    (hb q a : Nat) (hbq : hb ≤ q) (ha : a < q) :
    BlobAt w (Function.update (writeWords mem q (litWords w bs)) a q) hb
      (q + (litWords w bs).length) q bs := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; simp [writeWords, litWords], hbq,
    by rw [litWords_length hw]; omega, ?_⟩
  rw [unpackWords_congr (w := w) (mem := writeWords mem (q + 1) (packBits w bs)) (q + 1) bs.length fun j hj => by
    rw [← Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw] at hj
    rw [Function.update_of_ne (by omega)]
    simp only [writeWords, litWords, List.length_cons, show q + 1 + j - q = j + 1 by omega, show q + 1 + j - (q + 1) = j by omega]
    split_ifs <;> first | omega | simp]
  exact Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits hw mem (q + 1) bs

theorem litWords_fits {w : Nat} (bs : List Bool) (hL : Fits w bs.length) :
    ∀ x ∈ litWords w bs, Fits w x := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ hL) (Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_lt w bs x)

structure LitSpec (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {O : Ops S} (o : O.Op)
    (bs : List Bool) : Prop where
  fits : Fits w bs.length
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (p : Nat), 0 < p →
    BlobAt w mem hb hp p bs → Repr w enc hb hp mem (O.cod o) (O.eval o v) p

@[expose] def litCode (ws : List Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => litFin ws dst)

theorem gen_lit {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} (hw : 0 < w) (o : O.Op)
    {bs : List Bool} (sp : LitSpec w enc o bs) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (litCode (litWords w bs) ga la) (la + (4 * (litWords w bs).length + 6))
      (max 2 (ra + 1)) (fun ρ => Xa ρ + (4 * (litWords w bs).length + 6)) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp [litCode, codeUn, hlA],
    fun ρ => tA ρ + (4 * (litWords w bs).length + 6),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [litCode, codeUn] at hblk
  have key : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room (litFin (litWords w bs) dst).length c →
      SafeAll w (litFin (litWords w bs) dst) c ∧
      FinPost w enc (O.cod o) hb dst (litFin (litWords w bs) dst).length ((Expr.op o a).eval ρ) c
        (execs (litFin (litWords w bs) dst) c) := fun ρ hb c hP => by
    obtain ⟨hk, hj, hb0, hwf, hbh⟩ := pre_fits hP
    have h0 := hk 0 (by omega); simp only [Nat.add_zero] at h0
    exact litFin_spec (litWords w bs) hb dst _ c (litWords_fits bs sp.fits) (hj _ (by simp; omega)) h0.1 h0.2
      (sp.repr hb _ _ _ _ (by omega) (litWords_blobAt hw bs c.data.mem hb _ _ hbh (by omega)))
  simpa using Computational.Proofs.WordRAM.Compile.Compose.ExprOK.unary (Expr.op o a) a offs dst room
    oP la tA (litFin (litWords w bs) dst) (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left)
    (blk_r la hblk (hlA offs (dst + 1) oP)) (fun _ h => h.1) (fun ρ hb c hP _ _ => (key ρ hb c hP).1)
    (fun ρ hb c hP _ _ => (key ρ hb c hP).2)

@[expose] def litOp {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) : InlineOp O o :=
  ⟨litCode (litWords w bs), fun la => la + (4 * (litWords w bs).length + 6), fun ra => max 2 (ra + 1),
   fun _ => 4 * (litWords w bs).length + 6⟩

theorem litOp_OK {O : Ops S} (w B : Nat) (hw : 0 < w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {bs : List Bool} (sp : LitSpec w enc o bs) : (litOp w bs o).OK w enc B :=
  fun _ _ a ga la ra Xa hA => gen_lit hw o sp a ga la ra Xa hA

/-! ## 3. Byte-string literal specs & table -/

open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length encode_pbytes_length)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem sEnc_bytes_length (m : ℕ+) (v : List (BitVec 8)) :
    (@sEnc (atomicSig ℓ Pt) _ (.bytes m) v).length = 9 * v.length + 1 := encode_bytes_length v

theorem sEnc_pbytes_length (m : ℕ+) (v : List UInt8) :
    (@sEnc (atomicSig ℓ Pt) _ (.pbytes m) v).length = 9 * v.length + 1 := encode_pbytes_length v

theorem litSpec_bytesLit (w : Nat) (m : ℕ+) (v : List (BitVec 8)) (hf : 9 * v.length + 1 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bytesLit m v)
      (@sEnc (atomicSig ℓ Pt) _ (.bytes m) v) := by
  have hfits : Fits w (@sEnc (atomicSig ℓ Pt) _ (.bytes m) v).length := by rw [sEnc_bytes_length]; exact hf
  exact ⟨hfits, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hfits, hbl⟩⟩

theorem litSpec_pbytesLit (w : Nat) (m : ℕ+) (v : List UInt8) (hf : 9 * v.length + 1 < 2 ^ w) :
    LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.pbytesLit m v)
      (@sEnc (atomicSig ℓ Pt) _ (.pbytes m) v) := by
  have hfits : Fits w (@sEnc (atomicSig ℓ Pt) _ (.pbytes m) v).length := by rw [sEnc_pbytes_length]; exact hf
  exact ⟨hfits, fun _ _ _ _ _ hp0 hbl => ⟨hp0, hfits, hbl⟩⟩

@[expose] def atomicLitTbl (w K : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesLit m v => if v.length ≤ K ∧ 9 * v.length + 1 < 2 ^ w then
      some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ (.bytes m) v) (.bytesLit m v)) else none
  | .pbytesLit m v => if v.length ≤ K ∧ 9 * v.length + 1 < 2 ^ w then
      some (litOp (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _ (.pbytes m) v) (.pbytesLit m v)) else none
  | _ => none

theorem atomicLitTbl_cases (w K : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicLitTbl ℓ Pt w K o = some io) :
    ∃ (m : ℕ+) (n : Nat) (bs : List Bool), n ≤ K ∧ 9 * n + 1 < 2 ^ w ∧ bs.length = 9 * n + 1 ∧
      (atomicPureOps ℓ Pt).cost o = m + n ∧ io = litOp (O := atomicPureOps ℓ Pt) w bs o ∧
      LitSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) o bs := by
  cases o <;> simp only [atomicLitTbl, reduceCtorEq] at h
  all_goals
    split at h
    · rename_i hc; cases h
      first
        | exact ⟨_, _, _, hc.1, hc.2, sEnc_bytes_length ℓ Pt _ _, rfl, rfl, litSpec_bytesLit ℓ Pt w _ _ hc.2⟩
        | exact ⟨_, _, _, hc.1, hc.2, sEnc_pbytes_length ℓ Pt _ _, rfl, rfl, litSpec_pbytesLit ℓ Pt w _ _ hc.2⟩
    · cases h

theorem atomicLitTbl_OK (w K B : Nat) (hw : 0 < w) :
    (atomicLitTbl ℓ Pt w K).OK w (@sEnc (atomicSig ℓ Pt) _) B := fun o io h => by
  obtain ⟨_, _, _, -, -, -, -, rfl, sp⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  exact litOp_OK w B hw sp

omit [BitCodec Pt] in
private theorem pow_bound {w n : Nat} (hw : 64 ≤ w) (hn : n < 2 ^ 32) : 9 * n + 1 < 2 ^ w := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw; omega

theorem atomicLitTbl_covers_bytesLit (w K : Nat) (hw : 64 ≤ w) (m : ℕ+) (v : List (BitVec 8))
    (hv : v.length < 2 ^ 32) (hK : v.length ≤ K) : (atomicLitTbl ℓ Pt w K).Covers (.bytesLit m v) := by
  simp [InlineTbl.Covers, atomicLitTbl, pow_bound hw hv, hK]

theorem atomicLitTbl_covers_pbytesLit (w K : Nat) (hw : 64 ≤ w) (m : ℕ+) (v : List UInt8)
    (hv : v.length < 2 ^ 32) (hK : v.length ≤ K) : (atomicLitTbl ℓ Pt w K).Covers (.pbytesLit m v) := by
  simp [InlineTbl.Covers, atomicLitTbl, pow_bound hw hv, hK]

theorem wordsFor_le64 {w L : Nat} (hw : 64 ≤ w) : wordsFor w L ≤ L / 64 + 1 := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  have h1 : (L + w - 1) / w ≤ (L + w) / w := Nat.div_le_div_right (by omega)
  have h2 : (L + w) / w = L / w + 1 := Nat.add_div_right L (by omega)
  have h3 : L / w ≤ L / 64 := Nat.div_le_div_left hw (by norm_num)
  omega

omit [BitCodec Pt] in
theorem litOp_x_eq {w : Nat} (hw : 0 < w) {o : AtomicPureOp} (bs : List Bool)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) :
    (litOp (O := atomicPureOps ℓ Pt) w bs o).x v = 10 + 4 * wordsFor w bs.length := by
  show 4 * (litWords w bs).length + 6 = _; rw [litWords_length hw]; omega

theorem atomicLitTbl_len_eq (w K : Nat) (hw : 0 < w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io) :
    ∃ n, (∀ la, io.len la = la + 10 + 4 * wordsFor w (9 * n + 1)) ∧
      (∀ v, io.x v = 10 + 4 * wordsFor w (9 * n + 1)) ∧ ∃ m : ℕ+, (atomicPureOps ℓ Pt).cost o = m + n := by
  obtain ⟨m, n, bs, -, -, hl, hc, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  exact ⟨n, fun la => by show la + (4 * (litWords w bs).length + 6) = _; rw [litWords_length hw, hl]; omega,
    fun v => by rw [litOp_x_eq ℓ Pt hw, hl], m, hc⟩

theorem atomicLitTbl_entry (w K : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io) :
    (∀ v, io.x v ≤ 13 + (atomicPureOps ℓ Pt).cost o) ∧ (∀ ra, io.req ra = max 2 (ra + 1)) ∧
      (∀ la, io.len la ≤ la + 13 + (atomicPureOps ℓ Pt).cost o) ∧ 1 ≤ (atomicPureOps ℓ Pt).cost o := by
  obtain ⟨n, hlen, hx, m, hc⟩ := atomicLitTbl_len_eq ℓ Pt w K (by omega) o io h
  obtain ⟨_, _, _, -, -, -, -, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  have := wordsFor_le64 (L := 9 * n + 1) hw; have := m.pos
  exact ⟨fun v => by rw [hx, hc]; omega, fun _ => rfl, fun la => by rw [hlen, hc]; omega, by omega⟩

@[expose] def litL (K : Nat) : Nat := 4 * ((9 * K + 1) / 64) + 14

theorem atomicLitTbl_len_le_const (w K : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io) (la : Nat) :
    io.len la ≤ la + litL K := by
  obtain ⟨_, n, bs, hnK, -, hl, -, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  show la + (4 * (litWords w bs).length + 6) ≤ _; rw [litWords_length (by omega), hl]
  have := wordsFor_le64 (L := 9 * n + 1) hw
  have : (9 * n + 1) / 64 ≤ (9 * K + 1) / 64 := Nat.div_le_div_right (by omega)
  unfold litL; omega

theorem atomicLitTbl_x_le (w K : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io)
    (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨hx, -, -, hc⟩ := atomicLitTbl_entry ℓ Pt w K hw o io h; have := hx v; omega

theorem atomicLitTbl_req_le (w K : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io) (ra : Nat) :
    io.req ra ≤ ra + 7 := by rw [(atomicLitTbl_entry ℓ Pt w K hw o io h).2.1 ra]; omega

/-! ## 4. Code width & combined L1e table -/

open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF GenW FinW genW_un
  wideSum_of_smallP wideBits_const)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append wideSum_cons)

@[expose] def litW (ws : List Nat) : Nat := (ws.map fun x => 2 * bits x + 2).sum
@[simp] theorem litW_nil : litW [] = 0 := rfl
@[simp] theorem litW_cons (x : Nat) (xs : List Nat) : litW (x :: xs) = 2 * bits x + 2 + litW xs := by simp [litW]

theorem wideSum_storeWords {N : Nat} (hN : 15 ≤ N) :
    ∀ (ws : List Nat) (i : Nat), i + ws.length ≤ N + 1 → wideSum N (storeWords ws i) ≤ litW ws
  | [], _, _ => by simp [storeWords, wideSum]
  | x :: xs, i, h => by
    simp only [List.length_cons] at h
    have ih := wideSum_storeWords hN xs (i + 1) (by omega)
    have hs : SmallP N (storeOff r5 r2 r4 i) := by sp_tac
    have hc := wideBits_const hN r2 x
    simp only [storeWords, constR, wideSum_append, wideSum_cons, wideSum_of_smallP hN hs, litW_cons]
    simp only [wideSum, List.map_nil, List.sum_nil] at ih ⊢; omega

theorem finW_lit {N : Nat} (hN : 15 ≤ N) (ws : List Nat) :
    FinW N (fun _ dst _ => litFin ws dst) (4 * ws.length + 6) 2 (litW ws) := fun _ dst _ hd ho => by
  have ha : SmallP N (alloc r5 r4 ws.length) := by sp_tac
  have hs : SmallP N (storeSlot r5 r4 dst) := by sp_tac
  refine ⟨by simp, ?_⟩
  simp only [litFin, wideSum_append, wideSum_of_smallP hN ha, wideSum_of_smallP hN hs]
  have := wideSum_storeWords hN ws 0 (by omega); omega

theorem bits_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) (hk : 1 ≤ k) : bits n ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' h; omega

theorem litW_packBitsAux {W : Nat} (hW : 0 < W) :
    ∀ (fuel : Nat) (bs : List Bool), litW (packBitsAux W fuel bs) ≤ 4 * bs.length
  | 0, _ => by simp [packBitsAux]
  | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
    change litW (bitsToNat ((b :: bs).take W) :: packBitsAux W fuel ((b :: bs).drop W)) ≤ _
    have ih := litW_packBitsAux hW fuel ((b :: bs).drop W)
    have ht1 : 1 ≤ ((b :: bs).take W).length := by simp; omega
    have hb := bits_le_of_lt_pow (Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow ((b :: bs).take W)) ht1
    have : ((b :: bs).take W).length + ((b :: bs).drop W).length = (b :: bs).length := by simp only [List.length_take, List.length_drop]; omega
    rw [litW_cons]; omega

theorem litW_litWords_le {w : Nat} (hw : 0 < w) (bs : List Bool) :
    litW (litWords w bs) ≤ 6 * bs.length + 4 := by
  have h1 := litW_packBitsAux hw (wordsFor w bs.length) bs
  have h2 := bits_le_of_lt_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega : bs.length ≤ bs.length + 1))) (by omega)
  change 2 * bits bs.length + 2 + litW (packBitsAux w (wordsFor w bs.length) bs) ≤ _; omega

theorem atomicLitTbl_genW (w K : Nat) (hw : 0 < w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicLitTbl ℓ Pt w K o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) (La + 62 * (atomicPureOps ℓ Pt).cost o) := by
  obtain ⟨m, n, bs, -, -, hl, hc, rfl, -⟩ := atomicLitTbl_cases ℓ Pt w K o io h
  have hW := litW_litWords_le hw bs; have := m.pos; rw [hc]
  exact genW_un hA (finW_lit hN (litWords w bs)) (by rw [hl] at hW; nlinarith)

open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicL1bTbl_OK
  atomicL1bTbl_x_le atomicL1bTbl_req_le atomicL1bTbl_len_le)

@[expose] def atomicL1eTbl (w K : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicL1bTbl ℓ Pt w).orElse (atomicLitTbl ℓ Pt w K)

end Computational.Proofs.WordRAM.Compile.InlineLitOps
