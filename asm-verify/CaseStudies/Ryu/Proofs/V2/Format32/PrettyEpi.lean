/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
public import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas

/-!
# `ryu::pretty::format32` Output Stage: Epilogues & Exponents (`CaseStudies.Ryu.Proofs.Format32.PrettyEpi`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - `f32_epi`: shared `ldp x20,x19 / ldr x21 / ldp x29,x30 / ret` epilogue across all 6 copies
    (`+0x8f0`, `+0x934`, `+0x99c`, `+0x9fc`, `+0xa88`, `+0xb4c`).
  - `f32_exp1` (`+0x988`), `f32_exp2` (`+0xb30`), `f32_expPos` (`+0xb24`), `f32_expNeg` (`+0x970`):
    shared 1- and 2-digit exponent formatters for Branches 4 and 5.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Shared Epilogue (`+0x8f0`, `+0x934`, `+0x99c`, `+0x9fc`, `+0xa88`, `+0xb4c`) -/

theorem take_sign (sign : Bool) (bs : List (BitVec 8))
    (hsg : sign = true → bs[0]? = some 45#8) :
    bs.take sign.toNat = signBytes sign := by
  cases sign
  · rfl
  · cases bs with
    | nil => simp at hsg
    | cons a t =>
      have ha : a = 45#8 := by simpa using hsg rfl
      subst ha
      rfl

private theorem reassemble64 (a : BitVec 64) :
    (BitVec.extractLsb' 56 8 a ++ BitVec.extractLsb' 48 8 a ++
     BitVec.extractLsb' 40 8 a ++ BitVec.extractLsb' 32 8 a) ++
    (BitVec.extractLsb' 24 8 a ++ BitVec.extractLsb' 16 8 a ++
     BitVec.extractLsb' 8 8 a ++ BitVec.extractLsb' 0 8 a) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
            (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases h8 with h | h | h | h | h | h | h | h <;>
    (repeat' split) <;>
    (try omega) <;>
    (rw [decide_eq_true (by omega)]; simp only [Bool.true_and]; congr 1; omega)

private theorem word64_readSlice_pair_lo (a b : BitVec 64) :
    Arm64.word64OfBytesLE (readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 0 = a := by
  simp only [readSlice, Arm64.leBytes64, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE,
    List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact reassemble64 a

private theorem word64_readSlice_pair_hi (a b : BitVec 64) :
    Arm64.word64OfBytesLE (readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 8 = b := by
  simp only [readSlice, Arm64.leBytes64, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE,
    List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact reassemble64 b

private theorem sp_ge_48_of_va_bound {sp : BitVec 64}
    (hva : (sp - 48#64).toNat + 8 ≤ USER_VA_LIMIT) : 48 ≤ sp.toNat := by
  have hlim : USER_VA_LIMIT < 2 ^ 64 - 48 := by decide
  by_cases hlt : sp.toNat < 48
  · have hsub : (sp - 48#64).toNat = 2 ^ 64 + sp.toNat - 48 := by
      rw [BitVec.toNat_sub]; simp; omega
    omega
  · omega

private theorem spAligned_sub48 {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp - 48#64).toNat % 16 = 0 := by
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  rw [BitVec.toNat_sub, h48]; omega

/-- Shared `ldp x20,x19 / ldr x21 / ldp x29,x30 / ret` epilogue for all 6 copies inside
    `format32Atom`. -/
theorem f32_epi (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (off : BitVec 64)
    (hoff : off = 0x8f0#64 ∨ off = 0x934#64 ∨ off = 0x99c#64 ∨
            off = 0x9fc#64 ∨ off = 0xa88#64 ∨ off = 0xb4c#64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hx0 : rb.x0 = BitVec.ofNat 64 (sign.toNat + body.length))
    (hbuf : F32Buf buf bs sign)
    (hlay : signBytes sign ++ body = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len) :
    Reaches onExit (pl.atomAddr format32AtomId + off)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  obtain ⟨hlen, _hbuf_va, hsg⟩ := hbuf
  obtain ⟨h22, h23, h24, h25, h26, h27, h28,
    hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hll : (ryuLayout32 sign d k).length = sign.toNat + body.length := by
    rw [← hlay, List.length_append, signBytes_length]
  have h24 : bs.length = 24 := hlen
  have h16 : ryuMaxF32Len = 16 := rfl
  have hbound : sign.toNat + body.length ≤ bs.length := by omega
  have hts : bs.take sign.toNat = signBytes sign := take_sign sign bs hsg
  have hwl : (writeSlice bs sign.toNat body).length = ryuBufferBytes := by
    rw [writeSlice_length hbound, hlen]
  have htk : (writeSlice bs sign.toNat body).take (sign.toNat + body.length) =
      ryuLayout32 sign d k := by
    rw [take_write _ _ _ hbound, hts, hlay]
  have hsp_sub_al : (rb0.sp - 48#64).toNat % 16 = 0 := spAligned_sub48 hsp0
  dsimp only [Format32Ctx, f32Frame, f32ExitPost]
  apply Reaches.mono_pre
    (show _ ⊢
      ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x29) ∗
      (CodeAtomLoaded format32Atom pl ∗
       regsOwn rb ∗
       StackBelow (rb0.sp - 48#64) 0 ∗
       ptsTo (rb0.sp - 40#64) .full (Arm64.leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x21) ∗
       ptsToUninit (rb0.sp - 24#64) 8 ∗
       ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20) ∗
       ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x19) ∗
       ptsTo buf .full (writeSlice bs sign.toNat body)) from by sep_cancel)
  refine Reaches_ptsTo_va_bound (by simp [Arm64.leBytes64]) fun hva => ?_
  have hsp_bound : 48 ≤ rb0.sp.toNat := sp_ge_48_of_va_bound (by simpa [Arm64.leBytes64] using hva)
  have hstep : ∀ (off' : BitVec 64),
      (off' = 0x8f0#64 ∨ off' = 0x934#64 ∨ off' = 0x99c#64 ∨
       off' = 0x9fc#64 ∨ off' = 0xa88#64 ∨ off' = 0xb4c#64) →
      Reaches onExit (pl.atomAddr format32AtomId + off')
        (ptsTo (rb0.sp - 48#64) .full (Arm64.leBytes64 rb0.x29) ∗
          (CodeAtomLoaded format32Atom pl ∗
            regsOwn rb ∗
            StackBelow (rb0.sp - 48#64) 0 ∗
            ptsTo (rb0.sp - 40#64) .full (Arm64.leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x21) ∗
            ptsToUninit (rb0.sp - 24#64) 8 ∗
            ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x19) ∗
            ptsTo buf .full (writeSlice bs sign.toNat body)))
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb0.sp 48 ∗
            (∃ₛ buf1 : List (BitVec 8),
              ⌜buf1.length = ryuBufferBytes ∧
               rb'.x0.toNat = (ryuLayout32 sign d k).length ∧
               rb'.x0.toNat ≤ ryuMaxF32Len ∧
               buf1.take rb'.x0.toNat = ryuLayout32 sign d k⌝ ∗
              ptsTo buf .full buf1)) := by
    intro off' hoff'
    norm_regs
    rw [hsp, hx0]
    rcases hoff' with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      sym_steps!
      rw [word64_readSlice_pair_lo, word64_readSlice_pair_hi]
      stack_frame join (rb0.sp - 48#64)
      sym_stack_free
      sym_pack_post [writeSlice bs sign.toNat body]
      all_goals try exact hwl
      all_goals try omega
      all_goals try (rw [Nat.mod_eq_of_lt (by omega)]; exact htk)
    )
  exact hstep off hoff

/-! ## 2. Shared Exponent Formatting (`+0x970`, `+0x988`, `+0xb24`, `+0xb30`) -/

private theorem lsr63_small {e : Nat} (he : e < 100) :
    BitVec.ofNat 64 e >>> 63 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h0]
  simp only [Nat.shiftRight_eq_div_pow]; omega

private theorem lsr63_neg {e : Nat} (h1 : 1 ≤ e) (h2 : e < 100) :
    (0#64 - BitVec.ofNat 64 e) >>> 63 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have h1' : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, h0, h1', BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem bfxil_raw_2_q {x9v : BitVec 64} {q : Nat} (hq : q ≤ 1)
    (hx9 : x9v >>> 63 = BitVec.ofNat 64 q) :
    (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then x9v >>> 63
     else if (BitfieldOp.BFM == BitfieldOp.SBFM) = true then x9v.sshiftRight 63
     else BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) |||
          x9v >>> 63 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)) =
      BitVec.ofNat 64 (2 + q) := by
  have h1 : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := by decide
  have h2 : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := by decide
  rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte, hx9]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide

theorem orr48_raw {e : Nat} (he : e < 10) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e)) |||
            206158430256#64))) =
      BitVec.ofNat 8 (48 + e) := by
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨
      e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem leBytes16_trunc_zext_word16 (b0 b1 : BitVec 8) :
    Arm64.leBytes16 (BitVec.truncate 16
      (BitVec.zeroExtend 64 (Arm64.word16OfBytesLE [b0, b1] 0))) = [b0, b1] := by
  have hw : Arm64.word16OfBytesLE [b0, b1] 0 = b1 ++ b0 := by simp [Arm64.word16OfBytesLE]
  rw [hw]
  have htz : BitVec.truncate 16 (BitVec.zeroExtend 64 (b1 ++ b0)) = b1 ++ b0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt : (b1 ++ b0).toNat < 2 ^ 16 := BitVec.isLt _
    omega
  rw [htz, leBytes16_append_bytes]

/-- 1-digit exponent tail (`+0x988`): `e < 10`, `q ∈ {0, 1}` (`x9 >>> 63 = q`), writes `'0' + e`,
    computes `x0 = sign + body.length + 1`, and returns via `f32_epi 0x99c`. -/
theorem f32_exp1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e q : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (he : e < 10) (_hq : q ≤ 1) (hqb : q ≤ sign.toNat + body.length)
    (hlay : signBytes sign ++ (body ++ asc e) = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + body.length - q))
    (hx9 : rb.x9 >>> 63 = BitVec.ofNat 64 q)
    (hx10 : rb.x10 = buf + BitVec.ofNat 64 (sign.toNat + body.length))
    (hx11 : rb.x11 = BitVec.ofNat 64 e) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x988#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hll : (ryuLayout32 sign d k).length = sign.toNat + body.length + 1 := by
    rw [← hlay, List.length_append, List.length_append, signBytes_length, asc_lt10 he]; simp; omega
  have hbd : sign.toNat + body.length + 1 ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl : (writeSlice bs sign.toNat body).length = 24 := by
    rw [writeSlice_length (by omega), hlen]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx8, hx10, hx11]
  sym_steps! to 0x99c
  have hwr : writeSlice (writeSlice bs sign.toNat body) (sign.toNat + body.length)
      [BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e)) |||
              206158430256#64)))] =
      writeSlice bs sign.toNat (body ++ asc e) := by
    rw [orr48_raw he, ← asc_lt10 he, write_append' _ _ _ _ (by rw [asc_lt10 he]; simp; omega)]
  sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre ?_
    (f32_epi onExit pl mm rb0 rb1 buf bs (body ++ asc e) sign d k 0x99c#64
      (Or.inr (Or.inr (Or.inl rfl))) hsp0 (by assumption) ?_ ?_ hbuf hlay hmax)
  · rw [hwr]; sep_perm
  · exact ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
  · rw [‹rb1.x0 = _›, hx9, asc_lt10 he]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- 2-digit exponent tail (`+0xb30`): `10 ≤ e < 100`, `q ∈ {0, 1}` (`x9 >>> 63 = q`), loads
    `DIGIT_TABLE[e]`, stores 2 bytes, computes `x0 = sign + body.length + 2`, and returns via
    `f32_epi 0xb4c`. -/
theorem f32_exp2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e q : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (he1 : 10 ≤ e) (he2 : e < 100) (hq : q ≤ 1) (hqb : q ≤ sign.toNat + body.length)
    (hlay : signBytes sign ++ (body ++ asc e) = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + body.length - q))
    (hx9 : rb.x9 >>> 63 = BitVec.ofNat 64 q)
    (hx10 : rb.x10 = buf + BitVec.ofNat 64 (sign.toNat + body.length))
    (hx11 : rb.x11 = BitVec.ofNat 64 e) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xb30#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hll : (ryuLayout32 sign d k).length = sign.toNat + body.length + 2 := by
    rw [← hlay, List.length_append, List.length_append, signBytes_length, asc_2 he1 he2]; simp; omega
  have hbd : sign.toNat + body.length + 2 ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl : (writeSlice bs sign.toNat body).length = 24 := by
    rw [writeSlice_length (by omega), hlen]
  have hdt_off : (BitVec.ofNat 64 e <<< 1).toNat = 2 * e := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; simp; omega
  have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx8, hx10, hx11]
  sym_steps! to 0xb4c
  have hwr : writeSlice (writeSlice bs sign.toNat body) (sign.toNat + body.length)
      (Arm64.leBytes16 (BitVec.truncate 16
        (BitVec.zeroExtend 64
          (Arm64.word16OfBytesLE
            (readSlice digitTableBytes (BitVec.ofNat 64 e <<< 1).toNat 2) 0)))) =
      writeSlice bs sign.toNat (body ++ asc e) := by
    rw [hdt_off, digitTable_readSlice e he2, leBytes16_trunc_zext_word16,
      asc_2 he1 he2, write_append' _ _ _ _ (by simp; omega)]
  sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre ?_
    (f32_epi onExit pl mm rb0 rb1 buf bs (body ++ asc e) sign d k 0xb4c#64
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hsp0 (by assumption) ?_ ?_ hbuf hlay hmax)
  · dsimp only [Format32Ctx]; rw [hwr]; sep_perm
  · exact ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
      by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
  · rw [‹rb1.x0 = _›, asc_2 he1 he2, bfxil_raw_2_q hq hx9]
    simp only [List.length_append, List.length_cons, List.length_nil]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Non-negative exponent dispatch (`+0xb24`, `0 ≤ e < 100`): branches to `f32_exp1` or `f32_exp2`. -/
theorem f32_expPos (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (he : e < 100)
    (hlay : signBytes sign ++ (body ++ asc e) = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + body.length))
    (hx9 : rb.x9 = BitVec.ofNat 64 e)
    (hx10 : rb.x10 = buf + BitVec.ofNat 64 (sign.toNat + body.length)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0xb24#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  norm_regs
  rw [hsp, hx8, hx9, hx10]
  sym_steps! to 0xb2c
  sym_branch hbr
  · have hle : e < 10 := by
      simp at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    exact f32_exp1 onExit pl mm rb0 rb1 buf bs body sign d k e 0 hsp0 (by assumption)
      ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
      hbuf hle (by omega) (by omega) hlay hmax (by simpa using ‹rb1.x8 = _›)
      (by rw [‹rb1.x9 = _›]; exact lsr63_small he) (by assumption) (by assumption)
  · have hgt : 10 ≤ e := by
      simp at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    exact f32_exp2 onExit pl mm rb0 rb1 buf bs body sign d k e 0 hsp0 (by assumption)
      ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
       by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
      hbuf hgt he (by omega) (by omega) hlay hmax (by simpa using ‹rb1.x8 = _›)
      (by rw [‹rb1.x9 = _›]; exact lsr63_small he) (by assumption) (by assumption)

/-- Negative exponent dispatch (`+0x970`, `-e` with `1 ≤ e < 100`): writes `'-'`, then branches to
    `f32_exp1` or `f32_exp2`. -/
theorem f32_expNeg (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (he1 : 1 ≤ e) (he2 : e < 100)
    (hlay : signBytes sign ++ (body ++ (ascii!"-" ++ asc e)) = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + body.length))
    (hx9 : rb.x9 = 0#64 - BitVec.ofNat 64 e)
    (hx10 : rb.x10 = buf + BitVec.ofNat 64 (sign.toNat + body.length))
    (hx19 : rb.x19 = 1#64 - BitVec.ofNat 64 e) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x970#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hll : (ryuLayout32 sign d k).length = sign.toNat + body.length + 1 + decimalLength e := by
    rw [← hlay, List.length_append, List.length_append, List.length_append,
      signBytes_length, asc_length]; simp; omega
  have hdl_pos := dl_pos e
  have hbd : sign.toNat + body.length + 1 ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl : (writeSlice bs sign.toNat body).length = 24 := by
    rw [writeSlice_length (by omega), hlen]
  have hlay' : signBytes sign ++ ((body ++ ascii!"-") ++ asc e) = ryuLayout32 sign d k := by
    rw [← hlay, List.append_assoc]
  have hbl : (body ++ ascii!"-").length = body.length + 1 := by simp
  have hsub_e : 1#64 - (1#64 - BitVec.ofNat 64 e) = BitVec.ofNat 64 e := by bv_omega
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx8, hx9, hx10, hx19]
  sym_steps! to 0x984
  have hwr : writeSlice (writeSlice bs sign.toNat body) (sign.toNat + body.length)
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))] =
      writeSlice bs sign.toNat (body ++ ascii!"-") := by
    rw [show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 45#64))] =
      ascii!"-" from rfl, write_append' _ _ _ _ (by simp; omega)]
  sym_branch hbr
  · have hgt : 10 ≤ e := by
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hsub_e] at hbr
      simp at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_exp2 onExit pl mm rb0 rb1 buf bs (body ++ ascii!"-") sign d k e 1 hsp0 (by assumption)
        ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
        hbuf hgt he2 (by omega) (by rw [hbl]; omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; simp)
        (by rw [‹rb1.x9 = _›]; exact lsr63_neg he1 he2)
        (by rw [‹rb1.x10 = _›, hbl]; simp [Nat.add_assoc])
        (by rw [‹rb1.x11 = _›, show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hsub_e]))
  · have hle : e < 10 := by
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hsub_e] at hbr
      simp at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (f32_exp1 onExit pl mm rb0 rb1 buf bs (body ++ ascii!"-") sign d k e 1 hsp0 (by assumption)
        ⟨by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi],
         by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi], by simp_all [F32Hi]⟩
        hbuf hle (by omega) (by rw [hbl]; omega) hlay' hmax
        (by rw [‹rb1.x8 = _›, hbl]; simp)
        (by rw [‹rb1.x9 = _›]; exact lsr63_neg he1 he2)
        (by rw [‹rb1.x10 = _›, hbl]; simp [Nat.add_assoc])
        (by rw [‹rb1.x11 = _›, show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hsub_e]))

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
