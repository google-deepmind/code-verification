/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2

/-!
# Bounded `<u32 as Display>::fmt` (`Cli.LinkExtSpqrFmt3b`)

Verifies `bfmt_display_u32_ok` (`10 ≤ rem`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt3b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails MachineRegs
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow emp_sepConj
  ptsTo ptsToU32 ptsToUninit ptsTo_append ptsTo_nil ptsToUninit_add regsOwn
  sepConj_assoc sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (
  formatterBytes lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom
)
open VerifiedLibraries.RustStd.Pure (
  decDigitsLut decDigitsLut_length decDigitsLut_odd decDigitsLut_pair
  digitAscii div_100_magic twoDigitsAscii
)
open LibsignalBinary.Generated.Runtime (
  rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk5 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_uninit_full)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (div_10000_u32_magic)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  BoundedFmtVtable bfmtPadIntegralSpec bfmtPadIntegralSpec_frameX16 bfmtPadIntegralSpec_frameX30
  bfmt_pad_integral_sym_ok
)

attribute [local simp] bfmtPadIntegralSpec_frameX16 bfmtPadIntegralSpec_frameX30

/-- Bounded `<u32 as Display>::fmt` (`10 ≤ rem`, consumes `10` bytes from `rem`). -/
@[expose] def bfmtDisplayU32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 4 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10)

/-! ## 1. `DEC_DIGITS_LUT` & Bit-Arithmetic Helpers -/

set_option maxRecDepth 4000 in
private theorem lut_bytes_eq : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.bytes = decDigitsLut := by decide
private theorem drop_take1_getD : ∀ (l : List (BitVec 8)) (i : Nat), i < l.length → (l.drop i).take 1 = [l.getD i 0#8]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => drop_take1_getD xs i (by simp at hi; omega)
set_option maxRecDepth 4000 in
private theorem lut_extract_pair {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k))
        .discarded (twoDigitsAscii k) := by
  have hex := roDataAtomLoaded_extract_slice (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k) (len := 2) (by change 2 * k + 2 ≤ 200; omega) rfl (by decide)
  rwa [lut_bytes_eq, decDigitsLut_pair hk] at hex
set_option maxRecDepth 4000 in
private theorem lut_extract_odd {pl : LinkPlacement} {k : Nat} (hk : k < 100) :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ⊢
      ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + BitVec.ofNat 64 (2 * k + 1))
        .discarded [digitAscii (k % 10)] := by
  have hex := roDataAtomLoaded_extract_slice (atom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom)
    (pl := pl) (off := 2 * k + 1) (len := 1) (by change (2 * k + 1) + 1 ≤ 200; omega) rfl (by decide)
  have hlen : 2 * k + 1 < decDigitsLut.length := by rw [decDigitsLut_length]; omega
  rwa [lut_bytes_eq, drop_take1_getD _ _ hlen, decDigitsLut_odd hk] at hex

private theorem truncate8_zeroExtend64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem truncate32_zeroExtend64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem truncate32_ofNat64 (n : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 from by decide, Nat.mod_mul_right_mod]
private theorem zeroExtend64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
private theorem shl1_ofNat64 {k : Nat} (hk : k < 100) : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem uxtw1_ofNat64 {k : Nat} (hk : k < 100) :
    ((BitVec.ofNat 64 k).truncate 32).zeroExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k) := by
  rw [truncate32_ofNat64, zeroExtend64_ofNat32 (by omega), shl1_ofNat64 hk]
private theorem and_ffff_ofNat64 {k : Nat} (hk : k < 100) : BitVec.ofNat 64 k &&& 0xffff#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change k &&& (2 ^ 16 - 1) = k; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
private theorem ubfiz_digit_eq {q : Nat} (hq : q < 10) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q)) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) = BitVec.ofNat 64 (2 * q) := by
  revert hq; suffices ∀ j : Fin 10, BitVec.zeroExtend 64 (BitVec.truncate 32
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 1)) = BitVec.ofNat 64 (2 * j.val) by intro hq; exact this ⟨q, hq⟩
  decide
private theorem ubfx_2_14_w32 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) = (w >>> 2) &&& 0x3fff#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change ((w.toNat >>> 2) &&& 16383) % 4294967296 = (w.toNat >>> 2) &&& 16383
  exact Nat.mod_eq_of_lt (by rw [show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
private theorem lsr17_w32 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 17) = w >>> 17 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; have := w.isLt; omega)
private theorem umull_lsr45_div10000 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n * 0xd1b71759#64) >>> 45 = BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (0xd1b71759#64 : BitVec 64).toNat = 0xd1b71759 from rfl,
    Nat.mod_eq_of_lt (by omega : n * 0xd1b71759 < 2 ^ 64), Nat.shiftRight_eq_div_pow, div_10000_u32_magic hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem div100_chain_w32 {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * 5243#32) >>> 17 = BitVec.ofNat 32 (r / 100) := by
  have h1 : ((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) = BitVec.ofNat 32 (r / 4) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 32)]
    change (r >>> 2) &&& 16383 = (r / 4) % 4294967296
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 from rfl, show (16383 : Nat) = 2 ^ 14 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r / 4 < 2 ^ 32), show (5243#32 : BitVec 32).toNat = 5243 from rfl,
    Nat.mod_eq_of_lt (by omega : (r / 4) * 5243 < 2 ^ 32), Nat.shiftRight_eq_div_pow,
    show 2 ^ 17 = 131072 from rfl, div_100_magic hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem mod_msub_w32 (d n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / d) * BitVec.ofNat 32 d = BitVec.ofNat 32 (n % d) := by
  conv => lhs; arg 1; rw [show n = (n / d) * d + n % d by rw [Nat.mul_comm]; exact (Nat.div_add_mod n d).symm]
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_sub_cancel]
private theorem bv64_slot_6 (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) :
    (base + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = base + BitVec.ofNat 64 (pos - 4) := by
  conv => lhs; arg 1; arg 2; arg 1; rw [show pos = (pos - 4) + 4 by omega]
  rw [BitVec.ofNat_add]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show (4#64 : BitVec 64) + (-10#64 + 6#64) = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_slot_8 (base : BitVec 64) {pos : Nat} (hlo : 4 ≤ pos) :
    (base + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = (base + BitVec.ofNat 64 (pos - 4)) + 2#64 := by
  conv => lhs; arg 1; arg 2; arg 1; rw [show pos = (pos - 4) + 4 by omega]
  rw [BitVec.ofNat_add]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem bv64_sub10_sub4 {pos : Nat} (hlo : 4 ≤ pos) :
    (BitVec.ofNat 64 pos - 10#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 10#64 := by
  conv => lhs; arg 1; arg 1; rw [show pos = (pos - 4) + 4 by omega]
  rw [BitVec.ofNat_add]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

/-! ## 2. `<u32 as Display>::fmt` Loop & Branch Combinators -/

private structure U32DispSaved (rb rb_mid : MachineRegs) (fmtPtr : BitVec 64) : Prop where
  sp_eq : rb_mid.sp = rb.sp - 32#64
  x1_eq : rb_mid.x1 = fmtPtr
  x19_eq : rb_mid.x19 = rb.x19
  x20_eq : rb_mid.x20 = rb.x20
  x21_eq : rb_mid.x21 = rb.x21
  x22_eq : rb_mid.x22 = rb.x22
  x23_eq : rb_mid.x23 = rb.x23
  x24_eq : rb_mid.x24 = rb.x24
  x25_eq : rb_mid.x25 = rb.x25
  x26_eq : rb_mid.x26 = rb.x26
  x27_eq : rb_mid.x27 = rb.x27
  x28_eq : rb_mid.x28 = rb.x28
  simd_eq : rb_mid.simd = rb.simd

private theorem u32DispSaved_step {rb r1 r2 : MachineRegs} {fmtPtr : BitVec 64}
    (h : U32DispSaved rb r1 fmtPtr) (hsp : r2.sp = rb.sp - 32#64 := by rfl)
    (hx1 : r2.x1 = r1.x1 := by rfl) (h19 : r2.x19 = r1.x19 := by rfl)
    (h20 : r2.x20 = r1.x20 := by rfl) (h21 : r2.x21 = r1.x21 := by rfl)
    (h22 : r2.x22 = r1.x22 := by rfl) (h23 : r2.x23 = r1.x23 := by rfl)
    (h24 : r2.x24 = r1.x24 := by rfl) (h25 : r2.x25 = r1.x25 := by rfl)
    (h26 : r2.x26 = r1.x26 := by rfl) (h27 : r2.x27 = r1.x27 := by rfl)
    (h28 : r2.x28 = r1.x28 := by rfl) (hsimd : r2.simd = r1.simd := by rfl) :
    U32DispSaved rb r2 fmtPtr :=
  ⟨hsp, hx1.trans h.x1_eq, h19.trans h.x19_eq, h20.trans h.x20_eq, h21.trans h.x21_eq,
    h22.trans h.x22_eq, h23.trans h.x23_eq, h24.trans h.x24_eq, h25.trans h.x25_eq,
    h26.trans h.x26_eq, h27.trans h.x27_eq, h28.trans h.x28_eq, hsimd.trans h.simd_eq⟩

private structure U32DispEnv {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (bufPtr valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) (rb : MachineRegs) : Prop where
  hrem10 : 10 ≤ rem
  hsp : rb.sp.toNat % 16 = 0
  hsp_bound : 32 ≤ rb.sp.toNat
  hbuf_eq : (rb.sp - 32#64) + 6#64 = bufPtr
  hbuf_bnd : bufPtr.toNat + 10 ≤ 2 ^ 64
  hcap_pad : Nat.max 160 vt.stackNeed ≤ (32 + Nat.max 160 vt.stackNeed) - 32
  hfmt_align : fmtPtr.toNat % 8 = 0
  hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64
  hf21 : flags &&& 0x200000#32 = 0#32
  hf23 : flags &&& 0x800000#32 = 0#32
  hplPh : PanicHookPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl
  hctxPh : ctx ⊢ PanicHookLoadedCtx pl

private abbrev U32DispFrame {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (rb : MachineRegs) (bufPtr valPtr : BitVec 64)
    (vdq : Dfrac) (v : BitVec 32) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (prec : BitVec 16) (pos : Nat) (suffixBs : List (BitVec 8)) (rem : Nat) : SepProp :=
  StackBelow (rb.sp - 32#64) ((32 + Nat.max 160 vt.stackNeed) - 32) ∗ ptsToUninit (rb.sp - 32#64) 6 ∗
  ptsToUninit bufPtr pos ∗ ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs ∗
  ptsTo ((rb.sp - 32#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsToU32 valPtr vdq v ∗
  ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗ vt.recv dataPtr rem

private abbrev U32DispPost {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (rb : MachineRegs) (valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32)
    (prec : BitVec 16) (rem : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb.sp (32 + Nat.max 160 vt.stackNeed) ∗
    (bfmtDisplayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec rem).post rb rb'

section U32Helpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {vt : BoundedFmtVtable onExit ctx} {bufPtr valPtr : BitVec 64} {vdq : Dfrac} {v : BitVec 32}
  {fmtPtr dataPtr : BitVec 64} {fdq : Dfrac} {flags : BitVec 32} {prec : BitVec 16}
  {rem : Nat} {rb : MachineRegs}

private theorem u32_disp_at_fc (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (pos : Nat) (digits : List (BitVec 8)) (rb_mid : MachineRegs)
    (hpos_le : pos ≤ 9) (hpos_len : pos + digits.length = 10)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos digits rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hsp := E.hsp; have _hspb := E.hsp_bound; have _hcap := E.hcap_pad
  have _hfa := E.hfmt_align; have _hfb := E.hfmt_bnd; have _hf21 := E.hf21; have _hf23 := E.hf23
  have _hcode := E.hcode; have hrem10 := E.hrem10; have hbuf_eq := E.hbuf_eq
  have hven_call := E.hplPh.no_veneers rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id 0x11c
  have hdig_bnd : (bufPtr + BitVec.ofNat 64 pos).toNat + digits.length ≤ 2 ^ 64 := by
    have hbb := E.hbuf_bnd
    have hp : (bufPtr + BitVec.ofNat 64 pos).toNat = bufPtr.toNat + pos := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr.toNat + pos < 2 ^ 64)]
    omega
  have hsub10 : BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) - BitVec.ofNat 64 pos =
      BitVec.ofNat 64 digits.length := by
    have hsum : BitVec.ofNat 64 pos + BitVec.ofNat 64 digits.length = 10#64 := by rw [← BitVec.ofNat_add, hpos_len]
    change 10#64 - BitVec.ofNat 64 pos = _; rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]
  have hpad := bfmt_pad_integral_sym_ok vt fmtPtr dataPtr fdq flags prec
    (bufPtr + BitVec.ofNat 64 pos) .full digits rem (by omega) E.hplPh E.hctxPh
  dsimp only [U32DispFrame]; sym_steps 8
  rw [hsaved.sp_eq, hbuf_eq, hsaved.x1_eq, hx10, hsub10]
  sym_call hpad
  sym_bind_regs rb_pad
  refine reaches_uninit_full (bufPtr + BitVec.ofNat 64 pos) digits
    (R := ctx ∗ regsOwn rb_pad ∗
      StackBelow (rb.sp - 32#64) ((32 + Nat.max 160 vt.stackNeed) - 32) ∗
      ptsToUninit (rb.sp - 32#64) 6 ∗ ptsToUninit bufPtr pos ∗
      ptsTo ((rb.sp - 32#64) + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsToU32 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length))
    (by dsimp only [ptsToU32]; sep_perm) ?_
  have hu16 : (ptsToUninit (rb.sp - 32#64) 6 ∗ ptsToUninit bufPtr pos ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 pos) digits.length) = ptsToUninit (rb.sp - 32#64) 16 := by
    have h0 := (ptsToUninit_add (addr := bufPtr) (m := pos) (n := digits.length) (by omega)).symm
    rw [hpos_len] at h0; rw [h0, ← hbuf_eq]
    exact (ptsToUninit_add (addr := rb.sp - 32#64) (m := 6) (n := 10) (by decide)).symm
  refine Reaches.mono_pre (by rw [← hu16]; sep_perm : _ ⊢
      ctx ∗ regsOwn rb_pad ∗ StackBelow (rb.sp - 32#64) ((32 + Nat.max 160 vt.stackNeed) - 32) ∗
      ptsToUninit (rb.sp - 32#64) 16 ∗ _) ?_
  dsimp only [rb_pad]
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  rw [hsaved.simd_eq] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  sym_steps 2; sym_stack_free
  rw [hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq, hsaved.x23_eq,
    hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq]
  have hmono := vt.recv_mono dataPtr (by omega : rem - 10 ≤ rem - digits.length)
  unfold U32DispPost; dsimp only [bfmtDisplayU32Spec, bfmtPadIntegralSpec]
  sym_bind_regs rb_end
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp (32 + Nat.max 160 vt.stackNeed) ∗
      (ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10)))
    (by refine Entails.trans (by dsimp only [ptsToU32]; sep_perm : _ ⊢
          ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp (32 + Nat.max 160 vt.stackNeed) ∗
          ptsToU32 valPtr vdq v ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length)) ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hmono)))))) ?_
  norm_regs; sym_ret

private theorem u32_disp_at_e4 (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hq : q < 10) (hpos_lo : 1 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hx8 : rb_mid.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0xe4#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos suffixBs rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hcode := E.hcode
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans E.hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 1) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 1)) 1) := by
    rw [← ptsToUninit_add (by omega), Nat.sub_add_cancel hpos_lo]
  have hsub1 : BitVec.ofNat 64 pos - 1#64 = BitVec.ofNat 64 (pos - 1) := by
    conv => lhs; arg 1; rw [show pos = (pos - 1) + 1 by omega]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  dsimp only [U32DispFrame]; rw [hsplit]
  apply Reaches.with_ctx_ptsTo_discarded (Entails.trans hlut (lut_extract_odd (k := q) (by omega)))
  sym_steps 4; rw [hx8, hx10, hx11, hsaved.sp_eq, E.hbuf_eq, hsub1, ubfiz_digit_eq hq]
  sym_steps 2; rw [truncate8_zeroExtend64]
  have hmerge1 :
      (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full [digitAscii (q % 10)] ∗
        ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 1)) .full ([digitAscii (q % 10)] ++ suffixBs) := by
    have hstep : (bufPtr + BitVec.ofNat 64 (pos - 1)) + 1#64 = bufPtr + BitVec.ofNat 64 pos := by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, Nat.sub_add_cancel hpos_lo]
    rw [← hstep]; exact (ptsTo_append (by simp; omega)).symm
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (u32_disp_at_fc E (pos - 1) ([digitAscii (q % 10)] ++ suffixBs) _ (by omega) (by simp; omega)
      rfl (u32DispSaved_step hsaved))
  dsimp only [U32DispFrame]; rw [← hmerge1]; sep_cancel

private theorem u32_disp_at_dc (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hq : q < 10) (hpos_len : pos + suffixBs.length = 10)
    (hcases : (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
      (v ≠ 0#32 ∧ q = 0 ∧ pos ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q ∧ 1 ≤ pos))
    (hx8 : rb_mid.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0xdc#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos suffixBs rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hcode := E.hcode
  sym_branch hcbz9
  · rw [hx9] at hcbz9; have hv0 : v = 0#32 := beq_iff_eq.mp hcbz9
    rcases hcases with ⟨_, hq0, hpos10, hsuf⟩ | ⟨hvne, _, _⟩ | ⟨hvne, _, _⟩
    · subst hq0 hpos10 hsuf
      exact u32_disp_at_e4 E 0 10 [] _ hq (by decide) hpos_len hx8 hx10 hx11 hsaved
    · exact absurd hv0 hvne
    · exact absurd hv0 hvne
  · rw [hx9] at hcbz9; have hvne : v ≠ 0#32 := by intro h0; subst h0; simp at hcbz9
    sym_branch hcbz11
    · rw [hx11] at hcbz11
      have hq0 : q = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz11)
        rw [truncate32_ofNat64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, _, hpos_le⟩ | ⟨_, hq1, _⟩
      · exact absurd hv0 hvne
      · exact u32_disp_at_fc E pos suffixBs _ hpos_le hpos_len hx10 hsaved
      · omega
    · rw [hx11] at hcbz11; have hq_ne : q ≠ 0 := by intro hq0; subst hq0; simp at hcbz11
      rcases hcases with ⟨hv0, _, _, _⟩ | ⟨_, hq0, _⟩ | ⟨_, _, hpos_lo⟩
      · exact absurd hv0 hvne
      · exact absurd hq0 hq_ne
      · exact u32_disp_at_e4 E q pos suffixBs _ hq hpos_lo hpos_len hx8 hx10 hx11 hsaved

private theorem u32_disp_at_ac (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hvne : v ≠ 0#32) (hq_lo : 10 ≤ q) (hq_pos : (q < 100 ∧ 2 ≤ pos) ∨ (q < 1000 ∧ 3 ≤ pos))
    (hpos_len : pos + suffixBs.length = 10)
    (hx8 : rb_mid.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0xac#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos suffixBs rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hcode := E.hcode; have _ := hq_lo
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans E.hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hsplit : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 2) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 2)) 2) := by
    rw [← ptsToUninit_add (by omega), Nat.sub_add_cancel (by omega)]
  have hsub2 : BitVec.ofNat 64 pos - 2#64 = BitVec.ofNat 64 (pos - 2) := by
    conv => lhs; arg 1; rw [show pos = (pos - 2) + 2 by omega]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hr_lt : q % 100 < 100 := Nat.mod_lt q (by decide)
  have hlut_pair : ctx ⊢ ptsTo
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + (BitVec.ofNat 64 (q % 100) <<< 1))
      .discarded (twoDigitsAscii (q % 100)) := by
    rw [shl1_ofNat64 hr_lt]; exact Entails.trans hlut (lut_extract_pair hr_lt)
  dsimp only [U32DispFrame]; rw [hsplit]
  apply Reaches.with_ctx_ptsTo_discarded hlut_pair
  sym_steps 9; rw [hx8, hx10, hx11, hsaved.sp_eq, E.hbuf_eq, hsub2]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    truncate32_ofNat64, ubfx_2_14_w32, show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add,
    show BitVec.truncate 32 5243#64 = 5243#32 from rfl, show BitVec.truncate 32 100#64 = 100#32 from rfl,
    lsr17_w32, div100_chain_w32 (by omega : q < 10000), mod_msub_w32 100,
    zeroExtend64_ofNat32 (by omega : q / 100 < 2 ^ 32),
    zeroExtend64_ofNat32 (by omega : q % 100 < 2 ^ 32), and_ffff_ofNat64 hr_lt]
  sym_steps 3
  let twoBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii (q % 100)) 0 2) 0)))
  have htwo_len : twoBs.length = 2 := rfl
  have hmerge2 :
      (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full twoBs ∗
        ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 2)) .full (twoBs ++ suffixBs) := by
    have hstep : (bufPtr + BitVec.ofNat 64 (pos - 2)) + 2#64 = bufPtr + BitVec.ofNat 64 pos := by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
    rw [← hstep]; exact (ptsTo_append (by rw [htwo_len]; omega)).symm
  have hq1_eq :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (q / 100))))) =
        BitVec.ofNat 64 (q / 100) := by
    simp only [show BitVec.truncate 32 0#64 = 0#32 from rfl, show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
      BitVec.zero_or, truncate32_ofNat64, zeroExtend64_ofNat32 (by omega : q / 100 < 2 ^ 32)]
  have hcases_next :
      (v = 0#32 ∧ q / 100 = 0 ∧ pos - 2 = 10 ∧ twoBs ++ suffixBs = []) ∨
        (v ≠ 0#32 ∧ q / 100 = 0 ∧ pos - 2 ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q / 100 ∧ 1 ≤ pos - 2) := by
    by_cases hq0 : q / 100 = 0
    · right; left; exact ⟨hvne, hq0, by omega⟩
    · right; right; exact ⟨hvne, by omega, by omega⟩
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (u32_disp_at_dc E (q / 100) (pos - 2) (twoBs ++ suffixBs) _ (by omega)
      (by rw [List.length_append, htwo_len]; omega) hcases_next rfl hx9 rfl hq1_eq
      (u32DispSaved_step hsaved))
  dsimp only [U32DispFrame]; rw [← hmerge2]; sep_cancel

private theorem u32_disp_step_48 (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (n pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hn_lo : 1000 ≤ n) (hn_hi : n < 2 ^ 32) (hpos_lo : 4 ≤ pos) (hpos_len : pos + suffixBs.length = 10)
    (hx8 : rb_mid.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx9 : rb_mid.x9.truncate 32 = v) (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos - 10#64)
    (hx11 : rb_mid.x11.truncate 32 = BitVec.ofNat 32 n)
    (hx12 : rb_mid.x12.truncate 32 = 0xd1b71759#32) (hx13 : rb_mid.x13.truncate 32 = 10000#32)
    (hx14 : rb_mid.x14.truncate 32 = 5243#32) (hx15 : rb_mid.x15.truncate 32 = 100#32)
    (hx16 : rb_mid.x16 = bufPtr) (hx17 : rb_mid.x17.truncate 32 = 9999999#32)
    (hsaved : U32DispSaved rb rb_mid fmtPtr)
    (hk : ∀ (fourBs : List (BitVec 8)) (rb_next : MachineRegs),
      fourBs.length = 4 → rb_next.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id →
      rb_next.x9.truncate 32 = v → rb_next.x10 = BitVec.ofNat 64 (pos - 4) - 10#64 →
      rb_next.x11 = BitVec.ofNat 64 (n / 10000) →
      rb_next.x12.truncate 32 = 0xd1b71759#32 → rb_next.x13.truncate 32 = 10000#32 →
      rb_next.x14.truncate 32 = 5243#32 → rb_next.x15.truncate 32 = 100#32 →
      rb_next.x16 = bufPtr → rb_next.x17.truncate 32 = 9999999#32 →
      rb_next.pstate = AtomSep.subPState (BitVec.ofNat 32 n) 9999999#32 →
      U32DispSaved rb rb_next fmtPtr →
      Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0x88#64)
        (ctx ∗ regsOwn rb_next ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec (pos - 4) (fourBs ++ suffixBs) rem)
        (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem)) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0x48#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos suffixBs rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hcode := E.hcode; have _ := hn_lo; have _ := hpos_len
  have hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl :=
    Entails.trans E.hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk5; sep_cancel)
  have hsplit4 : ptsToUninit bufPtr pos =
      (ptsToUninit bufPtr (pos - 4) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 4)) 2 ∗
        ptsToUninit ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 2#64) 2) := by
    rw [show ptsToUninit bufPtr pos = (ptsToUninit bufPtr (pos - 4) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (pos - 4)) 4) by
      rw [← ptsToUninit_add (by omega), Nat.sub_add_cancel hpos_lo]]
    rw [ptsToUninit_add (m := 2) (n := 2) (by decide)]
  have hr : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have hhi_lt : (n % 10000) / 100 < 100 := by omega
  have hlo_lt : (n % 10000) % 100 < 100 := Nat.mod_lt (n % 10000) (by decide)
  have hlut_hi : ctx ⊢ ptsTo
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id +
        (((BitVec.ofNat 64 ((n % 10000) / 100)).truncate 32).zeroExtend 64 <<< 1))
      .discarded (twoDigitsAscii ((n % 10000) / 100)) := by
    rw [uxtw1_ofNat64 hhi_lt]; exact Entails.trans hlut (lut_extract_pair hhi_lt)
  have hlut_lo : ctx ⊢ ptsTo
      (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id + (BitVec.ofNat 64 ((n % 10000) % 100) <<< 1))
      .discarded (twoDigitsAscii ((n % 10000) % 100)) := by
    rw [shl1_ofNat64 hlo_lt]; exact Entails.trans hlut (lut_extract_pair hlo_lt)
  dsimp only [U32DispFrame]; rw [hsplit4]
  sym_steps 11; rw [hx8, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17]
  have hx11_mul : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * BitVec.zeroExtend 64 0xd1b71759#32) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
    rw [zeroExtend64_ofNat32 hn_hi, show BitVec.zeroExtend 64 0xd1b71759#32 = 0xd1b71759#64 from rfl,
      umull_lsr45_div10000 hn_hi]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
    show BitVec.truncate 32 0#64 = 0#32 from rfl, show BitVec.zeroExtend 64 0#32 = 0#64 from rfl,
    BitVec.zero_or, truncate32_zeroExtend64, hx11_mul, truncate32_ofNat64, mod_msub_w32 10000,
    ubfx_2_14_w32, BitVec.zero_add, lsr17_w32, div100_chain_w32 hr, mod_msub_w32 100,
    zeroExtend64_ofNat32 (by omega : (n % 10000) / 100 < 2 ^ 32),
    zeroExtend64_ofNat32 (by omega : (n % 10000) % 100 < 2 ^ 32)]
  apply Reaches.with_ctx_ptsTo_discarded hlut_hi
  apply Reaches.with_ctx_ptsTo_discarded hlut_lo
  sym_step; rw [← bv64_slot_6 bufPtr hpos_lo]; sym_step; rw [bv64_slot_6 bufPtr hpos_lo]
  sym_step; rw [and_ffff_ofNat64 hlo_lt]
  sym_step; rw [← bv64_slot_8 bufPtr hpos_lo]; sym_step; rw [bv64_slot_8 bufPtr hpos_lo]
  let hiBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii ((n % 10000) / 100)) 0 2) 0)))
  let loBs := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
    (word16OfBytesLE (AtomSep.Pure.readSlice (twoDigitsAscii ((n % 10000) % 100)) 0 2) 0)))
  have hhi_len : hiBs.length = 2 := rfl; have hlo_len : loBs.length = 2 := rfl
  have hmerge4 : (ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full hiBs ∗
      ptsTo ((bufPtr + BitVec.ofNat 64 (pos - 4)) + 2#64) .full loBs ∗
      ptsTo (bufPtr + BitVec.ofNat 64 pos) .full suffixBs) =
      ptsTo (bufPtr + BitVec.ofNat 64 (pos - 4)) .full ((hiBs ++ loBs) ++ suffixBs) := by
    have hm1 := (ptsTo_append (addr := bufPtr + BitVec.ofNat 64 (pos - 4)) (dq := .full)
      (bs1 := hiBs) (bs2 := loBs) (by rw [hhi_len, hlo_len]; decide)).symm
    rw [hhi_len] at hm1
    have hstep4 : (bufPtr + BitVec.ofNat 64 (pos - 4)) + 4#64 = bufPtr + BitVec.ofNat 64 pos := by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, Nat.sub_add_cancel hpos_lo]
    rw [← sepConj_assoc, hm1, ← hstep4]
    exact (ptsTo_append (by rw [List.length_append, hhi_len, hlo_len]; omega)).symm
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    (hk (hiBs ++ loBs) _ (by rw [List.length_append, hhi_len, hlo_len]) rfl hx9 (bv64_sub10_sub4 hpos_lo)
      rfl hx12 hx13 hx14 hx15 rfl hx17 rfl (u32DispSaved_step hsaved (hsp := hsaved.sp_eq)))
  dsimp only [U32DispFrame]; rw [← hmerge4]; sep_cancel

private theorem u32_disp_at_8c (E : U32DispEnv pl vt bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec rem rb)
    (q pos : Nat) (suffixBs : List (BitVec 8)) (rb_mid : MachineRegs)
    (hvne : v ≠ 0#32) (hq_pos : (q < 100 ∧ 2 ≤ pos) ∨ (q < 1000 ∧ 3 ≤ pos)) (hpos9 : pos ≤ 9)
    (hpos_len : pos + suffixBs.length = 10)
    (hx8 : rb_mid.x8 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id)
    (hx9 : rb_mid.x9.truncate 32 = v)
    (hx10 : rb_mid.x10 = BitVec.ofNat 64 pos - 10#64) (hx11 : rb_mid.x11 = BitVec.ofNat 64 q)
    (hsaved : U32DispSaved rb rb_mid fmtPtr) :
    Reaches onExit (pl.atomAddr rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id + 0x8c#64)
      (ctx ∗ regsOwn rb_mid ∗ U32DispFrame vt rb bufPtr valPtr vdq v fmtPtr dataPtr fdq flags prec pos suffixBs rem)
      (U32DispPost vt rb valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  have _hcode := E.hcode
  sym_steps 2; rw [hx10, BitVec.sub_add_cancel]
  sym_branch hhi9
  · rw [hx11] at hhi9
    have hq_gt9 : 9 < q := by
      simp only [decide_eq_true_eq, BitVec.lt_def, truncate32_ofNat64, BitVec.toNat_ofNat] at hhi9; omega
    exact u32_disp_at_ac E q pos suffixBs _ hvne (by omega) hq_pos hpos_len
      hx8 hx9 rfl hx11 (u32DispSaved_step hsaved (hsp := hsaved.sp_eq))
  · rw [hx11] at hhi9
    have hq_le9 : q ≤ 9 := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, truncate32_ofNat64, BitVec.toNat_ofNat] at hhi9; omega
    sym_step
    have hdc : (v = 0#32 ∧ q = 0 ∧ pos = 10 ∧ suffixBs = []) ∨
        (v ≠ 0#32 ∧ q = 0 ∧ pos ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ q ∧ 1 ≤ pos) := by
      by_cases hq0 : q = 0
      · exact Or.inr (Or.inl ⟨hvne, hq0, hpos9⟩)
      · exact Or.inr (Or.inr ⟨hvne, by omega, by omega⟩)
    exact u32_disp_at_dc E q pos suffixBs _ (by omega) hpos_len
      hdc hx8 hx9 rfl hx11 (u32DispSaved_step hsaved (hsp := hsaved.sp_eq))

end U32Helpers

/-- Symbol-level `AbiCallOk` for `<u32 as core::fmt::Display>::fmt` on `BoundedFmtVtable`. -/
theorem bfmt_display_u32_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (rem : Nat) (hrem10 : 10 ≤ rem)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt")
      ctx (bfmtDisplayU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec rem) := by
  rw [hplEx.sym_u32_display]
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  let cap := 32 + Nat.max 160 vt.stackNeed
  have _hcap32 : 32 ≤ cap := by dsimp [cap]; omega
  have hcap_pad : Nat.max 160 vt.stackNeed ≤ cap - 32 := by dsimp [cap]; omega
  dsimp only [bfmtDisplayU32Spec, ptsToU32]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧ valPtr.toNat + 4 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo valPtr vdq (leBytes32 v) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr rem)) (by sep_perm) (Reaches.pure_left ?_)
  rintro ⟨hx0, hx1, _hval_bnd, hfmt_al, hfmt_bnd, hf21, hf23⟩
  subst hx0; sym_stack_alloc 32
  let bufPtr := (rb.sp - 32#64) + 6#64
  have hbuf_eq : (rb.sp - 32#64) + 6#64 = bufPtr := rfl
  have hsp_sub_lt : (rb.sp - 32#64).toNat + 32 ≤ 2 ^ 64 := by
    have := rb.sp.isLt; have hle : (32#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; exact hsp_bound
    rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 32) + 32 ≤ 2 ^ 64; omega
  have hbuf_bnd : bufPtr.toNat + 10 ≤ 2 ^ 64 := by
    rw [← hbuf_eq, BitVec.toNat_add]; change ((rb.sp - 32#64).toNat + 6) % 2 ^ 64 + 10 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : (rb.sp - 32#64).toNat + 6 < 2 ^ 64)]; omega
  have huninit16 : ptsToUninit (rb.sp - 32#64) 16 =
      (ptsToUninit (rb.sp - 32#64) 6 ∗ ptsToUninit bufPtr 10) := by
    rw [← hbuf_eq]; exact ptsToUninit_add (m := 6) (n := 10) (by decide)
  have E : U32DispEnv pl vt bufPtr rb.x0 vdq v fmtPtr dataPtr fdq flags prec rem rb :=
    ⟨hrem10, hsp, hsp_bound, hbuf_eq, hbuf_bnd, hcap_pad, hfmt_al, hfmt_bnd, hf21, hf23, hplPh, hcode, hctxPh⟩
  have hv_lt : v.toNat < 2 ^ 32 := v.isLt
  have hv_zext : BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)])
  have hw11_eq : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) = BitVec.zeroExtend 64 v := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zeroExtend64]
  sym_steps 7; rw [show LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId =
    LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom.id from rfl,
    hplEx.alias_lanon_203, huninit16]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (Q2 := U32DispFrame vt rb bufPtr rb.x0 vdq v fmtPtr dataPtr fdq flags prec 10 [] rem) ?_)) ?_
  · dsimp only [U32DispFrame, ptsToU32]
    rw [show BitVec.ofNat 64 10 = 10#64 from rfl, ptsTo_nil, emp_sepConj]; sep_perm
  sym_branch hlo1000
  · have hv1000 : v.toNat < 1000 := by
      have hc : (BitVec.truncate 32 1000#64).toNat = 1000 := by decide
      simp only [decide_eq_true_eq, BitVec.lt_def] at hlo1000; omega
    sym_steps 2; rw [hw11_eq]; sym_step
    sym_branch hbls
    · have hv9 : v.toNat < 10 := by
        have hc9 : (BitVec.truncate 32 9#64).toNat = 9 := by decide
        simp only [decide_eq_true_eq, BitVec.le_def] at hbls; omega
      have hcases : (v = 0#32 ∧ v.toNat = 0 ∧ 10 = 10 ∧ ([] : List (BitVec 8)) = []) ∨
          (v ≠ 0#32 ∧ v.toNat = 0 ∧ 10 ≤ 9) ∨ (v ≠ 0#32 ∧ 1 ≤ v.toNat ∧ 1 ≤ 10) := by
        by_cases hv0 : v = 0#32
        · exact Or.inl ⟨hv0, by subst hv0; rfl, rfl, rfl⟩
        · rcases Nat.eq_zero_or_pos v.toNat with hz | hp
          · exact False.elim (hv0 (BitVec.eq_of_toNat_eq hz))
          · exact Or.inr (Or.inr ⟨hv0, hp, by decide⟩)
      exact u32_disp_at_dc E v.toNat 10 [] _ hv9 (by decide) hcases rfl
        (by dsimp only; exact truncate32_zeroExtend64 v) rfl hv_zext
        ⟨rfl, hx1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hv10 : 10 ≤ v.toNat := by
        have hc9 : (BitVec.truncate 32 9#64).toNat = 9 := by decide
        simp only [decide_eq_false_iff_not, BitVec.le_def] at hbls; omega
      have hvne : v ≠ 0#32 := by intro h0; subst h0; simp at hv10
      exact u32_disp_at_ac E v.toNat 10 [] _ hvne hv10 (Or.inr ⟨hv1000, by decide⟩) (by decide) rfl
        (by dsimp only; exact truncate32_zeroExtend64 v) rfl hv_zext
        ⟨rfl, hx1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hv1000 : 1000 ≤ v.toNat := by
      have hc : (BitVec.truncate 32 1000#64).toNat = 1000 := by decide
      simp only [decide_eq_false_iff_not, BitVec.lt_def] at hlo1000; omega
    have hvne : v ≠ 0#32 := by intro h0; subst h0; simp at hv1000
    sym_steps 10; rw [hw11_eq, ← hbuf_eq]
    refine u32_disp_step_48 E v.toNat 10 [] _ hv1000 hv_lt (by decide) (by decide) rfl
      (by dsimp only; exact truncate32_zeroExtend64 v) (by dsimp only; decide)
      (by dsimp only; rw [truncate32_zeroExtend64, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
      hbuf_eq (by dsimp only; decide)
      ⟨rfl, hx1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fun fourBs1 rb1 hlen1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 hx14_1 hx15_1 hx16_1 hx17_1 hpst1 hsaved1 => ?_
    simp only [List.append_nil]
    have hp1 : rb1 = { rb1 with pstate := AtomSep.subPState (BitVec.ofNat 32 v.toNat) 9999999#32 } := by
      cases rb1; dsimp only at hpst1; subst hpst1; rfl
    rw [hp1]; sym_branch hhi1
    · have hv_gt : 9999999 < v.toNat := by
        have hc7 : (9999999#32 : BitVec 32).toNat = 9999999 := by decide
        simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt] at hhi1; omega
      refine u32_disp_step_48 E (v.toNat / 10000) 6 fourBs1 _ (by omega) (by omega) (by decide) (by omega)
        hx8_1 hx9_1 hx10_1 (by dsimp only; rw [hx11_1, truncate32_ofNat64])
        hx12_1 hx13_1 hx14_1 hx15_1 hx16_1 hx17_1 (u32DispSaved_step hsaved1 hsaved1.sp_eq)
        fun fourBs2 rb2 hlen2 hx8_2 hx9_2 hx10_2 hx11_2 _ _ _ _ _ _ hpst2 hsaved2 => ?_
      have hp2 : rb2 = { rb2 with pstate := AtomSep.subPState (BitVec.ofNat 32 (v.toNat / 10000)) 9999999#32 } := by
        cases rb2; dsimp only at hpst2; subst hpst2; rfl
      rw [hp2]; sym_branch hhi2
      · exfalso
        have hc7 : (9999999#32 : BitVec 32).toNat = 9999999 := by decide
        simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : v.toNat / 10000 < 2 ^ 32)] at hhi2; omega
      · exact u32_disp_at_8c E ((v.toNat / 10000) / 10000) 2 (fourBs2 ++ fourBs1) _
          hvne (Or.inl ⟨by omega, by decide⟩) (by decide) (by simp [hlen1, hlen2])
          hx8_2 hx9_2 hx10_2 hx11_2 (u32DispSaved_step hsaved2 hsaved2.sp_eq)
    · have hv_le : v.toNat ≤ 9999999 := by
        have hc7 : (9999999#32 : BitVec 32).toNat = 9999999 := by decide
        simp only [decide_eq_false_iff_not, BitVec.lt_def,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt] at hhi1; omega
      exact u32_disp_at_8c E (v.toNat / 10000) 6 fourBs1 _
        hvne (Or.inr ⟨by omega, by decide⟩) (by decide) (by omega)
        hx8_1 hx9_1 hx10_1 hx11_1 (u32DispSaved_step hsaved1 hsaved1.sp_eq)

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt3b
