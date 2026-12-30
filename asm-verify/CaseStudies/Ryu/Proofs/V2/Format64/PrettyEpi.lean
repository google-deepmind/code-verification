/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
public import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas

/-!
# `ryu::pretty::format64`: Shared Epilogue & Exponent Formatting (`CaseStudies.Ryu.Proofs.Format64.PrettyEpi`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `f64J3Off`, `Format64PrettyJ3Ok`: join contract after the decimal-length cascade (`+0x708`).
  - `f64_epi`: shared `ldp ×4; ret` epilogue at all six copies (`+0x75c`, `+0x7b4`, `+0x828`,
    `+0x8f8`, `+0x964`, `+0x994`).
  - `c4_d1` (`+0x8cc`) and `c4_d2` (`+0x91c`): 1-, 2-, and 3-digit exponent dispatch and tails.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format64Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format64Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-- `ryu::pretty::format64 + 0x708`: join after the decimal-length cascade (`x9 = decimalLength d`). -/
abbrev f64J3Off : BitVec 64 := 0x708#64

/-- From `format64 + 0x708` with `x9 = decimalLength d`, `format64` returns `ryuLayout64 sign d k`. -/
@[expose] def Format64PrettyJ3Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId)) : Prop :=
  ∀ (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int),
    rb0.sp.toNat % 16 = 0 →
    rb.sp = rb0.sp - 64#64 →
    F64Hi rb0 rb →
    rb.x8 = BitVec.ofNat 64 d →
    rb.x9 = BitVec.ofNat 64 (decimalLength d) →
    rb.x21 = (BitVec.ofInt 32 k).setWidth 64 →
    rb.x20 = BitVec.ofNat 64 sign.toNat →
    rb.x0 = buf →
    F64Buf buf bs sign →
    d < 10 ^ 17 → -324 ≤ k → k ≤ 308 →
    Reaches onExit (pl.atomAddr format64AtomId + f64J3Off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗ ptsTo buf .full bs)
      (f64ExitPost rb0 buf (ryuLayout64 sign d k))

/-! ## 1. Shared Epilogue (`ldp ×4; ret`) -/

theorem take_sign (sign : Bool) (bs : List (BitVec 8))
    (hsg : sign = true → bs[0]? = some 45#8) :
    bs.take sign.toNat = signBytes sign := by
  cases sign
  · rfl
  · match bs, hsg with
    | a :: _, hsg =>
      have : a = 45#8 := by simpa using hsg rfl
      subst this
      rfl

private theorem sp_ge_64_of_va_bound {sp : BitVec 64}
    (hva : (sp - 64#64).toNat + 8 ≤ USER_VA_LIMIT) : 64 ≤ sp.toNat := by
  by_cases hlt : 64 ≤ sp.toNat
  · exact hlt
  · exfalso
    have hsub : (sp - 64#64).toNat = 2 ^ 64 + sp.toNat - 64 := by
      rw [BitVec.toNat_sub]
      have : (64#64 : BitVec 64).toNat = 64 := by decide
      have hsp64 : sp.toNat < 2 ^ 64 := sp.isLt
      omega
    have huva : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega

private theorem word64_readSlice_pair_lo (a b : BitVec 64) :
    Arm64.word64OfBytesLE (readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 0 = a := by
  have h1 : readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by
    simp [readSlice, List.take_of_length_le]
  rw [h1]; simp

private theorem word64_readSlice_pair_hi (a b : BitVec 64) :
    Arm64.word64OfBytesLE (readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 8 = b := by
  have h1 : readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16 =
      Arm64.leBytes64 a ++ Arm64.leBytes64 b := by
    simp [readSlice, List.take_of_length_le]
  rw [h1]; simp

/-- Shared `ldp x20,x19 / ldp x22,x21 / ldp x24,x23 / ldp x29,x30 / ret` epilogue at each of its
    six copies (`+0x75c`, `+0x7b4`, `+0x828`, `+0x8f8`, `+0x964`, `+0x994`). -/
theorem f64_epi (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs body : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (off : BitVec 64)
    (hoff : off = 0x75c#64 ∨ off = 0x7b4#64 ∨ off = 0x828#64 ∨
            off = 0x8f8#64 ∨ off = 0x964#64 ∨ off = 0x994#64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx0 : rb.x0 = BitVec.ofNat 64 (sign.toNat + body.length))
    (hbuf : F64Buf buf bs sign)
    (hlay : signBytes sign ++ body = ryuLayout64 sign d k)
    (hbound : sign.toNat + body.length ≤ ryuBufferBytes) :
    Reaches onExit (pl.atomAddr format64AtomId + off)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat body))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, _, hsg⟩ := hbuf
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  have hrb : ryuBufferBytes = 24 := rfl
  have hts := take_sign sign bs hsg
  have hwl : (writeSlice bs sign.toNat body).length = ryuBufferBytes := by
    rw [writeSlice_length (by rw [hlen]; exact hbound), hlen]
  have hll : (ryuLayout64 sign d k).length = sign.toNat + body.length := by
    rw [← hlay, List.length_append, signBytes_length]
  have hx0n : (BitVec.ofNat 64 (sign.toNat + body.length)).toNat = sign.toNat + body.length := by
    simp [BitVec.toNat_ofNat]; omega
  have htk : (writeSlice bs sign.toNat body).take (sign.toNat + body.length) =
      ryuLayout64 sign d k := by
    rw [take_write _ _ _ (by rw [hlen]; exact hbound), hts, hlay]
  dsimp only [Format64Ctx, f64Frame]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches_ptsTo_va_bound (ptr := rb0.sp - 64#64) (dq := .full)
      (bs := Arm64.leBytes64 rb0.x29)
      (by intro h; have := congrArg List.length h; simp at this) fun hva => ?_)
  have hsp64 : 64 ≤ rb0.sp.toNat := sp_ge_64_of_va_bound (by simpa using hva)
  have hrbsp_mod : (rb0.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by show (64#64).toNat ≤ rb0.sp.toNat; simp; omega)]
    simp; omega
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> (
    norm_regs
    rw [hsp]
    sym_steps
    rw [word64_readSlice_pair_lo, word64_readSlice_pair_hi,
        word64_readSlice_pair_lo, word64_readSlice_pair_hi,
        word64_readSlice_pair_lo, word64_readSlice_pair_hi]
    stack_frame join (rb0.sp - 64#64)
    sym_stack_free
    unfold f64ExitPost
    sym_pack_post [writeSlice bs sign.toNat body]
    · rw [hx0, hx0n, hll]
    · rw [hx0, hx0n]; exact hbound
    · rw [hx0, hx0n]; exact htk
  )

/-! ## 2. Exponent Tails (`+0x8dc`, `+0x980`, `+0x924`) & Dispatch (`+0x8cc`, `+0x91c`) -/

private theorem c4_or2 {x21v : BitVec 64} {q : Nat} (hq : q ≤ 1)
    (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) :
    2#64 ||| x21v >>> 63 &&& 1#64 = BitVec.ofNat 64 (2 + q) := by
  rw [hx21q]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rfl

private theorem c4_orr48_raw {e : Nat} (he : e < 10) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e)) |||
            206158430256#64))) =
      BitVec.ofNat 8 (48 + e) := by
  have h : ∀ i : Fin 10,
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i.val)) |||
              206158430256#64))) =
        BitVec.ofNat 8 (48 + i.val) := by
    decide
  exact h ⟨e, he⟩

private theorem c4_div100_raw {e : Nat} (he : e < 1000) :
    (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e)))) *
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 34079#64) &&& 18446744069414649855#64 |||
            1374355456#64))) >>> 37 =
      BitVec.ofNat 64 (e / 100) := by
  have h1 : BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e)))) =
      BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_or,
      BitVec.toNat_ofNat]
    simp; omega
  have h2 : BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 34079#64) &&& 18446744069414649855#64 |||
          1374355456#64)) = 1374389535#64 := by decide
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  have hm : e * 1374389535 < 2 ^ 64 := by
    have : e * 1374389535 ≤ 999 * 1374389535 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_le_of_lt this (by decide)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : e / 100 < 2 ^ 64),
    Nat.mod_eq_of_lt (show 1374389535 < 2 ^ 64 by decide), Nat.mod_eq_of_lt hm,
    Nat.shiftRight_eq_div_pow]
  exact magic100 he

private theorem c4_rem100 {e : Nat} (he : e < 1000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 e) -
        BitVec.truncate 32 (BitVec.ofNat 64 (e / 100)) * BitVec.truncate 32 100#64) =
      BitVec.ofNat 64 (e % 100) := by
  have ha : BitVec.truncate 32 (BitVec.ofNat 64 e) = BitVec.ofNat 32 e := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hb : BitVec.truncate 32 (BitVec.ofNat 64 (e / 100)) * BitVec.truncate 32 100#64 =
      BitVec.ofNat 32 (e / 100 * 100) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  rw [ha, hb]
  apply BitVec.eq_of_toNat_eq
  have hle : BitVec.ofNat 32 (e / 100 * 100) ≤ BitVec.ofNat 32 e := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_sub_of_le hle]
  simp only [BitVec.toNat_ofNat]; omega

private theorem c4_hund_w11 {e : Nat} (he : e < 1000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (e / 100)) + BitVec.truncate 32 48#64) =
      BitVec.ofNat 64 (48 + e / 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

private theorem digitTable_dup (pl : LinkPlacement) :
    RODataAtomLoaded digitTableAtom pl ⊢
      RODataAtomLoaded digitTableAtom pl ∗
      ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes :=
  Entails.trans (Entails.of_eq (pers_dup _))
    (sepConj_mono Entails.rfl (ro_digit_table_loaded pl))

private theorem word16_roundtrip_pair (b0 b1 : BitVec 8) :
    Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (Arm64.word16OfBytesLE [b0, b1] 0))) =
      [b0, b1] := by
  have h1 : Arm64.word16OfBytesLE [b0, b1] 0 = b1 ++ b0 := by
    simp [Arm64.word16OfBytesLE]
  have h2 : BitVec.truncate 16 (BitVec.zeroExtend 64 (b1 ++ b0)) = b1 ++ b0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hlt : (b1 ++ b0).toNat < 2 ^ 16 := (b1 ++ b0).isLt
    omega
  rw [h1, h2, leBytes16_append_bytes]

/-- `format64 + 0x8dc`: two-digit exponent `10 ≤ e < 100` from `DIGIT_TABLE`, then epilogue. -/
theorem c4_t2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e p q : Nat) (x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + p))
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 (sign.toNat + pre.length))
    (hx10 : rb.x10 = BitVec.ofNat 64 e)
    (hx21 : rb.x21 = x21v)
    (hq : q ≤ 1) (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (hpq : pre.length = p + q)
    (hbuf : F64Buf buf bs sign) (he1 : 10 ≤ e) (he2 : e < 100)
    (hpl : sign.toNat + pre.length + 2 ≤ 24)
    (hlay : signBytes sign ++ (pre ++ digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x8dc#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
    rw [writeSlice_length (by omega), hlen, hrb]
  have hdtLen : digitTableBytes.length = 200 := digitTableBytes_length
  have hsh : (BitVec.ofNat 64 e <<< 1).toNat = 2 * e := by
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  dsimp only [Format64Ctx]
  sep_apply (digitTable_dup pl)
  norm_regs
  rw [hx8, hx9, hx10, hx21, hsp]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x8f8
  have hread : readSlice digitTableBytes (BitVec.ofNat 64 e <<< 1).toNat 2 =
      [BitVec.ofNat 8 (48 + e / 10), BitVec.ofNat 8 (48 + e % 10)] := by
    rw [hsh]; exact digitTable_readSlice e he2
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
  have hx0' : rbEpi.x0 =
      BitVec.ofNat 64 (sign.toNat + (pre ++ digitsToAscii (natToDigits10 e)).length) := by
    rw [hx0E, digits_lt100 he1 he2]
    change (2#64 ||| x21v >>> 63 &&& 1#64) + BitVec.ofNat 64 (sign.toNat + p) = _
    rw [c4_or2 hq hx21q]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre ?_
    (f64_epi onExit pl mm wm rb0 rbEpi buf bs (pre ++ digitsToAscii (natToDigits10 e))
      sign d k 0x8f8#64 (by simp) hsp0 hspE
      ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
       by rw [hv8E, hv8], by rw [hv9E, hv9], by rw [hv10E, hv10], by rw [hv11E, hv11],
       by rw [hv12E, hv12], by rw [hv13E, hv13], by rw [hv14E, hv14], by rw [hv15E, hv15]⟩
      hx0' ⟨hlen, hbnd, hsg⟩ hlay (by rw [digits_lt100 he1 he2]; simp; omega))
  dsimp only [Format64Ctx]
  rw [hread, word16_roundtrip_pair, write_append _ _ _ _ (by simp; omega), ← digits_lt100 he1 he2]
  sep_perm

/-- `format64 + 0x980`: one-digit exponent `e < 10` (`orr #0x30`), then epilogue. -/
theorem c4_t1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e p q : Nat) (x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + p))
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 (sign.toNat + pre.length))
    (hx10 : rb.x10 = BitVec.ofNat 64 e)
    (hx21 : rb.x21 = x21v)
    (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (hpq : pre.length = p + q)
    (hbuf : F64Buf buf bs sign) (he : e < 10)
    (hpl : sign.toNat + pre.length + 1 ≤ 24)
    (hlay : signBytes sign ++ (pre ++ digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x980#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
    rw [writeSlice_length (by omega), hlen, hrb]
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx9, hx10, hx21, hsp]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x994
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
  have hx0' : rbEpi.x0 =
      BitVec.ofNat 64 (sign.toNat + (pre ++ digitsToAscii (natToDigits10 e)).length) := by
    rw [hx0E, hx21q, digits_lt10 he]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre ?_
    (f64_epi onExit pl mm wm rb0 rbEpi buf bs (pre ++ digitsToAscii (natToDigits10 e))
      sign d k 0x994#64 (by simp) hsp0 hspE
      ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
       by rw [hv8E, hv8], by rw [hv9E, hv9], by rw [hv10E, hv10], by rw [hv11E, hv11],
       by rw [hv12E, hv12], by rw [hv13E, hv13], by rw [hv14E, hv14], by rw [hv15E, hv15]⟩
      hx0' ⟨hlen, hbnd, hsg⟩ hlay (by rw [digits_lt10 he]; simp; omega))
  dsimp only [Format64Ctx]
  rw [c4_orr48_raw he, write_append _ _ _ _ (by simp; omega), ← digits_lt10 he]
  sep_perm

/-- `format64 + 0x924`: three-digit exponent `100 ≤ e < 1000` (`umull`/`lsr #37` hundreds digit
    + `DIGIT_TABLE` pair), then epilogue. -/
theorem c4_t3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e p q : Nat) (x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + p))
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 (sign.toNat + pre.length))
    (hx10 : rb.x10 = BitVec.ofNat 64 e)
    (hx21 : rb.x21 = x21v)
    (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (hpq : pre.length = p + q)
    (hbuf : F64Buf buf bs sign) (he1 : 100 ≤ e) (he2 : e < 1000)
    (hpl : sign.toNat + pre.length + 3 ≤ 24)
    (hlay : signBytes sign ++ (pre ++ digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x924#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨hlen, hbnd, hsg⟩ := hbuf
  have hrb : ryuBufferBytes = 24 := rfl
  have hsg1 : sign.toNat ≤ 1 := by cases sign <;> simp
  have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
    rw [writeSlice_length (by omega), hlen, hrb]
  have hdtLen : digitTableBytes.length = 200 := digitTableBytes_length
  have hrem100 : e % 100 < 100 := Nat.mod_lt _ (by omega)
  dsimp only [Format64Ctx]
  sep_apply (digitTable_dup pl)
  norm_regs
  rw [hx8, hx9, hx10, hx21, hsp]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x944
  rw [c4_div100_raw he2, c4_rem100 he2, c4_hund_w11 he2]
  have hsh : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (e % 100))) <<< 1).toNat =
      2 * (e % 100) := by
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x948
  have hh8 : BitVec.truncate 8 (BitVec.ofNat 64 (48 + e / 100)) = BitVec.ofNat 8 (48 + e / 100) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]
  rw [hh8, write_append _ _ _ _ (by simp; omega)]
  have hwl2 : (writeSlice bs sign.toNat (pre ++ [BitVec.ofNat 8 (48 + e / 100)])).length = 24 := by
    rw [writeSlice_length (by simp; omega), hlen, hrb]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x964
  have hread : readSlice digitTableBytes
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (e % 100))) <<< 1).toNat 2 =
      [BitVec.ofNat 8 (48 + e % 100 / 10), BitVec.ofNat 8 (48 + e % 100 % 10)] := by
    rw [hsh]; exact digitTable_readSlice (e % 100) hrem100
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  set_option atomsep.symexec.lintX30 false in
  sym_generalize_regs rbEpi keeping [sp, x0, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hspE, hx0E, h25E, h26E, h27E, h28E, hv8E, hv9E, hv10E, hv11E, hv12E, hv13E, hv14E, hv15E]
  have hx0' : rbEpi.x0 =
      BitVec.ofNat 64 (sign.toNat + (pre ++ digitsToAscii (natToDigits10 e)).length) := by
    rw [hx0E, hx21q, digits_lt1000 he1 he2]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre ?_
    (f64_epi onExit pl mm wm rb0 rbEpi buf bs (pre ++ digitsToAscii (natToDigits10 e))
      sign d k 0x964#64 (by simp) hsp0 hspE
      ⟨by rw [h25E, h25], by rw [h26E, h26], by rw [h27E, h27], by rw [h28E, h28],
       by rw [hv8E, hv8], by rw [hv9E, hv9], by rw [hv10E, hv10], by rw [hv11E, hv11],
       by rw [hv12E, hv12], by rw [hv13E, hv13], by rw [hv14E, hv14], by rw [hv15E, hv15]⟩
      hx0' ⟨hlen, hbnd, hsg⟩ hlay (by rw [digits_lt1000 he1 he2]; simp; omega))
  dsimp only [Format64Ctx]
  rw [hread, word16_roundtrip_pair,
    show sign.toNat + pre.length + 1 = sign.toNat + (pre ++ [BitVec.ofNat 8 (48 + e / 100)]).length
      by simp; omega,
    write_append _ _ _ _ (by simp; omega),
    show pre ++ [BitVec.ofNat 8 (48 + e / 100)] ++
        [BitVec.ofNat 8 (48 + e % 100 / 10), BitVec.ofNat 8 (48 + e % 100 % 10)] =
        pre ++ digitsToAscii (natToDigits10 e) by
      rw [digits_lt1000 he1 he2]; simp]
  sep_perm

/-- `format64 + 0x8cc`: exponent-length dispatch after a one-digit mantissa. -/
theorem c4_d1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e p q : Nat) (x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + p))
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 (sign.toNat + pre.length))
    (hx10 : rb.x10 = BitVec.ofNat 64 e)
    (hx21 : rb.x21 = x21v)
    (hq : q ≤ 1) (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (hpq : pre.length = p + q)
    (hbuf : F64Buf buf bs sign) (he : e < 1000)
    (hpl : sign.toNat + pre.length + (if e < 10 then 1 else if e < 100 then 2 else 3) ≤ 24)
    (hlay : signBytes sign ++ (pre ++ digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x8cc#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx9, hx10, hx21, hsp]
  sym_steps
  sym_branch hbr99
  · have he1 : 100 ≤ e := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr99; omega
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
      (c4_t3 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx8_1 hx9_1 hx10_1 hx21_1 hx21q hpq hbuf he1 he
        (by simp [show ¬ e < 10 by omega, show ¬ e < 100 by omega] at hpl; omega) hlay)
  · have he2 : e < 100 := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hbr99; omega
    sym_steps
    sym_branch hbr9
    · have he10 : e < 10 := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr9; omega
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
        (c4_t1 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          hx8_1 hx9_1 hx10_1 hx21_1 hx21q hpq hbuf he10
          (by simp [he10] at hpl; omega) hlay)
    · have he10 : 10 ≤ e := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hbr9; omega
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
        (c4_t2 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          hx8_1 hx9_1 hx10_1 hx21_1 hq hx21q hpq hbuf he10 he2
          (by simp [show ¬ e < 10 by omega, he2] at hpl; omega) hlay)

/-- `format64 + 0x91c`: exponent-length dispatch after a long mantissa. -/
theorem c4_d2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (e p q : Nat) (x21v : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 64#64)
    (hhi : F64Hi rb0 rb)
    (hx8 : rb.x8 = BitVec.ofNat 64 (sign.toNat + p))
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 (sign.toNat + pre.length))
    (hx10 : rb.x10 = BitVec.ofNat 64 e)
    (hx21 : rb.x21 = x21v)
    (hq : q ≤ 1) (hx21q : x21v >>> 63 = BitVec.ofNat 64 q) (hpq : pre.length = p + q)
    (hbuf : F64Buf buf bs sign) (he : e < 1000)
    (hpl : sign.toNat + pre.length + (if e < 10 then 1 else if e < 100 then 2 else 3) ≤ 24)
    (hlay : signBytes sign ++ (pre ++ digitsToAscii (natToDigits10 e)) = ryuLayout64 sign d k) :
    Reaches onExit (pl.atomAddr format64AtomId + 0x91c#64)
      (Format64Ctx onExit pl mm wm ∗ regsOwn rb ∗ f64Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f64ExitPost rb0 buf (ryuLayout64 sign d k)) := by
  obtain ⟨h25, h26, h27, h28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hhi
  dsimp only [Format64Ctx]
  norm_regs
  rw [hx8, hx9, hx10, hx21, hsp]
  sym_steps
  sym_branch hbr99
  · have he2 : e < 100 := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr99; omega
    sym_steps
    sym_branch hbr9
    · have he10 : 10 ≤ e := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr9; omega
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
        (c4_t2 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          hx8_1 hx9_1 hx10_1 hx21_1 hq hx21q hpq hbuf he10 he2
          (by simp [show ¬ e < 10 by omega, he2] at hpl; omega) hlay)
    · have he10 : e < 10 := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hbr9; omega
      set_option atomsep.symexec.lintX30 false in
      sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
            hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
      refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
        (c4_t1 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
          ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
           by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
           by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
          hx8_1 hx9_1 hx10_1 hx21_1 hx21q hpq hbuf he10
          (by simp [he10] at hpl; omega) hlay)
  · have he1 : 100 ≤ e := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hbr99; omega
    set_option atomsep.symexec.lintX30 false in
    sym_generalize_regs rb1 keeping [sp, x8, x9, x10, x21, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      as [hsp1, hx8_1, hx9_1, hx10_1, hx21_1, h25_1, h26_1, h27_1, h28_1,
          hv8_1, hv9_1, hv10_1, hv11_1, hv12_1, hv13_1, hv14_1, hv15_1]
    refine Reaches.mono_pre (by dsimp only [Format64Ctx]; sep_perm)
      (c4_t3 onExit pl mm wm rb0 rb1 buf bs pre sign d k e p q x21v hsp0 hsp1
        ⟨by rw [h25_1, h25], by rw [h26_1, h26], by rw [h27_1, h27], by rw [h28_1, h28],
         by rw [hv8_1, hv8], by rw [hv9_1, hv9], by rw [hv10_1, hv10], by rw [hv11_1, hv11],
         by rw [hv12_1, hv12], by rw [hv13_1, hv13], by rw [hv14_1, hv14], by rw [hv15_1, hv15]⟩
        hx8_1 hx9_1 hx10_1 hx21_1 hx21q hpq hbuf he1 he
        (by simp [show ¬ e < 10 by omega, show ¬ e < 100 by omega] at hpl; omega) hlay)

end CaseStudies.Ryu.Proofs.V2.Format64Pretty

end
