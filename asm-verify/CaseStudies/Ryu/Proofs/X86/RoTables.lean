/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Core
public import CaseStudies.Ryu.Proofs.Math.D2DModel
public import CaseStudies.Ryu.Proofs.Shared.ListMove
public import CaseStudies.Ryu.Generated.RyuX86Atoms
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import ProofLib.X86.Object.ObjUnit

/-!
# x86-64 Read-Only Tables & V5 Contracts (`CaseStudies.Ryu.Proofs.X86.RoTables`)

Placement-generic `.rodata` realization lemmas (`"inf"`, `"-inf"`, `"NaN"`, `DIGIT_TABLE`,
`DOUBLE_POW5_SPLIT`, `DOUBLE_POW5_INV_SPLIT`) and shared System V AMD64 `V4CallSpec` / `FnSpec`
contracts for `CaseStudies/Ryu/Proofs/X86/`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AsmCore AtomSep
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (AtomId ObjDataAtom LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

private def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

@[simp] private theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

public section

/-! ## 1. Calling Conventions (`sysv6Cc`, `sysvFloat1Cc`, `sysvFloat1Ret2Cc`) -/

@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

@[expose] def sysvFloat1Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax] [.int .w64, .v128] [.int .w64]

@[expose] def sysvFloat1Ret2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax, .gpr .rdx] [.int .w64, .v128] [.int .w64, .int .w64]

theorem lookup_sysv6Cc : x86CallConvTable.lookup ccSysv6 = some sysv6Cc := lookup_ccSysv6
theorem lookup_cert_sysv6Cc : x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl
theorem lookup_cert_sysvFloat1Cc : x86CertCallConvTable.lookup ccSysvFloat1 = some sysvFloat1Cc := rfl
theorem lookup_cert_sysvFloat1Ret2Cc : x86CertCallConvTable.lookup ccSysvFloat1Ret2 = some sysvFloat1Ret2Cc := rfl

/-! ## 2. Read-Only String Atoms (`"inf"`, `"-inf"`, `"NaN"`) -/

@[expose] def RyuRoStrsCtx (pl : LinkPlacement) : X86.SepProp :=
  RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom pl ∗
  RODataAtomLoaded cst4Atom pl ∗
  RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom pl

instance instSepPersistentRyuRoStrsCtx (pl : LinkPlacement) :
    X86.SepPersistent (RyuRoStrsCtx pl) := by
  unfold RyuRoStrsCtx; infer_instance

theorem infAtom_bytes_eq : lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom.bytes = ascii!"inf" := by decide +kernel
theorem negInfAtom_bytes_eq : cst4Atom.bytes = ascii!"-inf" := by decide +kernel
theorem nanAtom_bytes_eq : lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom.bytes = ascii!"NaN" := by decide +kernel

theorem ro_inf_loaded (pl : LinkPlacement) :
    RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom pl ⊢
      X86.ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId) .discarded ascii!"inf" := by
  rw [← infAtom_bytes_eq]; exact roDataAtomLoaded_noRelocs rfl rfl

theorem ro_neg_inf_loaded (pl : LinkPlacement) :
    RODataAtomLoaded cst4Atom pl ⊢ X86.ptsTo (pl.atomAddr cst4AtomId) .discarded ascii!"-inf" := by
  rw [← negInfAtom_bytes_eq]; exact roDataAtomLoaded_noRelocs rfl rfl

theorem ro_nan_loaded (pl : LinkPlacement) :
    RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom pl ⊢
      X86.ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId) .discarded ascii!"NaN" := by
  rw [← nanAtom_bytes_eq]; exact roDataAtomLoaded_noRelocs rfl rfl

/-! ## 3. `DIGIT_TABLE` (`200` bytes = `100` two-digit ASCII pairs) -/

abbrev digitTableAtom : ObjDataAtom := rNvNtCshBn3uuIH8zE_3ryu11digit_table11DIGIT_TABLEAtom
abbrev digitTableAtomId : AtomId := rNvNtCshBn3uuIH8zE_3ryu11digit_table11DIGIT_TABLEAtomId
abbrev digitTableBytes : List (BitVec 8) := digitTableAtom.bytes

theorem digitTableBytes_length : digitTableBytes.length = 200 := by decide +kernel

theorem ro_digit_table_loaded (pl : LinkPlacement) :
    RODataAtomLoaded digitTableAtom pl ⊢ X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes :=
  roDataAtomLoaded_noRelocs rfl digitTableBytes_length

private def checkDigitTableAux (idx : Nat) : List (BitVec 8) → Bool
  | [] => Nat.beq idx 100
  | b0 :: b1 :: rest =>
    Nat.beq b0.toNat (48 + idx / 10) && Nat.beq b1.toNat (48 + idx % 10) &&
    withNat (idx + 1) fun next => checkDigitTableAux next rest
  | _ => false

private theorem checkDigitTableAux_ok : checkDigitTableAux 0 digitTableBytes = true := by decide +kernel

private theorem checkDigitTableAux_sound (k : Nat) :
    ∀ (bs : List (BitVec 8)) (idx : Nat),
      checkDigitTableAux idx bs = true → idx + k < 100 →
      bs.getD (2 * k) 0#8 = BitVec.ofNat 8 (48 + (idx + k) / 10) ∧
      bs.getD (2 * k + 1) 0#8 = BitVec.ofNat 8 (48 + (idx + k) % 10) := by
  induction k with
  | zero =>
    intro bs idx h hk
    match bs with
    | [] => simp [checkDigitTableAux] at h; omega
    | [_] => simp [checkDigitTableAux] at h
    | b0 :: b1 :: _ =>
      simp only [checkDigitTableAux, withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨BitVec.eq_of_toNat_eq (by simp [h.1.1]; omega), BitVec.eq_of_toNat_eq (by simp [h.1.2]; omega)⟩
  | succ k' ih =>
    intro bs idx h hk
    match bs with
    | [] => simp [checkDigitTableAux] at h; omega
    | [_] => simp [checkDigitTableAux] at h
    | _ :: _ :: tail =>
      simp only [checkDigitTableAux, withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      have hstep := ih tail (idx + 1) h.2 (by omega)
      rw [show idx + 1 + k' = idx + (k' + 1) by omega] at hstep
      rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega]
      simpa only [List.getD_cons_succ] using hstep

theorem digitTable_getD_hi (i : Nat) (hi : i < 100) :
    digitTableBytes.getD (2 * i) 0#8 = BitVec.ofNat 8 (48 + i / 10) := by
  simpa using (checkDigitTableAux_sound i digitTableBytes 0 checkDigitTableAux_ok (by omega)).1

theorem digitTable_getD_lo (i : Nat) (hi : i < 100) :
    digitTableBytes.getD (2 * i + 1) 0#8 = BitVec.ofNat 8 (48 + i % 10) := by
  simpa using (checkDigitTableAux_sound i digitTableBytes 0 checkDigitTableAux_ok (by omega)).2

theorem digitTable_word16 (i : Nat) (hi : i < 100) :
    AsmCore.word16OfBytesLE digitTableBytes (2 * i) =
      BitVec.ofNat 8 (48 + i % 10) ++ BitVec.ofNat 8 (48 + i / 10) := by
  unfold AsmCore.word16OfBytesLE; rw [digitTable_getD_lo i hi, digitTable_getD_hi i hi]

theorem digitTable_readSlice (i : Nat) (hi : i < 100) :
    AtomSep.Pure.readSlice digitTableBytes (2 * i) 2 =
      [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)] := by
  have hlen : 2 * i + 2 ≤ digitTableBytes.length := by rw [digitTableBytes_length]; omega
  have h1 := digitTable_getD_hi i hi; have h2 := digitTable_getD_lo i hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 2 * i < digitTableBytes.length),
    List.getElem?_eq_getElem (by omega : 2 * i + 1 < digitTableBytes.length),
    Option.getD_some] at h1 h2
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro j _ hj2; simp only [List.getElem_take, List.getElem_drop]
    match j with
    | 0 => simpa using h1
    | 1 => simpa using h2
    | _ + 2 => simp only [List.length_cons, List.length_nil] at hj2; omega

/-! ## 4. 128-Bit Multiplier Tables (`DOUBLE_POW5_SPLIT`, `DOUBLE_POW5_INV_SPLIT`) -/

abbrev pow5SplitAtom : ObjDataAtom := rNvNtCshBn3uuIH8zE_3ryu14d2s_full_table17DOUBLE_POW5_SPLITAtom
abbrev pow5SplitAtomId : AtomId := rNvNtCshBn3uuIH8zE_3ryu14d2s_full_table17DOUBLE_POW5_SPLITAtomId
abbrev pow5SplitBytes : List (BitVec 8) := pow5SplitAtom.bytes

abbrev invPow5SplitAtom : ObjDataAtom := rNvNtCshBn3uuIH8zE_3ryu14d2s_full_table21DOUBLE_POW5_INV_SPLITAtom
abbrev invPow5SplitAtomId : AtomId := rNvNtCshBn3uuIH8zE_3ryu14d2s_full_table21DOUBLE_POW5_INV_SPLITAtomId
abbrev invPow5SplitBytes : List (BitVec 8) := invPow5SplitAtom.bytes

theorem pow5SplitBytes_length : pow5SplitBytes.length = 5216 := by decide +kernel
theorem invPow5SplitBytes_length : invPow5SplitBytes.length = 5472 := by decide +kernel

theorem ro_pow5_split_loaded (pl : LinkPlacement) :
    RODataAtomLoaded pow5SplitAtom pl ⊢ X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes :=
  roDataAtomLoaded_noRelocs rfl pow5SplitBytes_length

theorem ro_inv_pow5_split_loaded (pl : LinkPlacement) :
    RODataAtomLoaded invPow5SplitAtom pl ⊢ X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes :=
  roDataAtomLoaded_noRelocs rfl invPow5SplitBytes_length

private def pack8BV (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  (b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)

private theorem word64OfBytesLE_drop (bs : List (BitVec 8)) (off n : Nat) :
    AsmCore.word64OfBytesLE bs (n + off) = AsmCore.word64OfBytesLE (bs.drop n) off := by
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have h1 : n + (off + 4) = n + off + 4 := by omega
  have h2 : n + (off + 4 + 1) = n + off + 4 + 1 := by omega
  have h3 : n + (off + 4 + 2) = n + off + 4 + 2 := by omega
  have h4 : n + (off + 4 + 3) = n + off + 4 + 3 := by omega
  have h5 : n + (off + 1) = n + off + 1 := by omega
  have h6 : n + (off + 2) = n + off + 2 := by omega
  have h7 : n + (off + 3) = n + off + 3 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

private def checkTable16 (expected : Nat → Nat × Nat) (nTotal : Nat) (idx : Nat) :
    List (BitVec 8) → Bool
  | [] => Nat.beq idx nTotal
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest =>
    let pair := expected idx
    Nat.beq (pack8BV b0 b1 b2 b3 b4 b5 b6 b7).toNat pair.1 &&
    Nat.beq (pack8BV c0 c1 c2 c3 c4 c5 c6 c7).toNat pair.2 &&
    withNat (idx + 1) fun next => checkTable16 expected nTotal next rest
  | _ => false

private theorem checkTable16_sound (expected : Nat → Nat × Nat) (nTotal : Nat) (k : Nat) :
    ∀ (bs : List (BitVec 8)) (idx : Nat),
      checkTable16 expected nTotal idx bs = true → idx + k < nTotal →
      AsmCore.word64OfBytesLE bs (16 * k) = BitVec.ofNat 64 (expected (idx + k)).1 ∧
      AsmCore.word64OfBytesLE bs (16 * k + 8) = BitVec.ofNat 64 (expected (idx + k)).2 := by
  induction k with
  | zero =>
    intro bs idx h hk
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: _ =>
      simp only [checkTable16, withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact ⟨BitVec.eq_of_toNat_eq (by
          change (pack8BV b0 b1 b2 b3 b4 b5 b6 b7).toNat = _; rw [h.1.1, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (h.1.1 ▸ (pack8BV b0 b1 b2 b3 b4 b5 b6 b7).isLt)).symm),
        BitVec.eq_of_toNat_eq (by
          change (pack8BV c0 c1 c2 c3 c4 c5 c6 c7).toNat = _; rw [h.1.2, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (h.1.2 ▸ (pack8BV c0 c1 c2 c3 c4 c5 c6 c7).isLt)).symm)⟩
    | [] => simp [checkTable16] at h; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      simp [checkTable16] at h
  | succ k' ih =>
    intro bs idx h hk
    match bs with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tail =>
      simp only [checkTable16, withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      have hstep := ih tail (idx + 1) h.2 (by omega)
      rw [show idx + 1 + k' = idx + (k' + 1) by omega] at hstep
      rw [show 16 * (k' + 1) = 16 + 16 * k' by omega,
          show 16 + 16 * k' + 8 = 16 + (16 * k' + 8) by omega,
          word64OfBytesLE_drop, word64OfBytesLE_drop]
      simpa only [List.drop_succ_cons, List.drop_zero] using hstep
    | [] => simp [checkTable16] at h; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      simp [checkTable16] at h

set_option maxRecDepth 2000000 in
private theorem pow5Split_check_ok : checkTable16 pow5Split 326 0 pow5SplitBytes = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem invPow5Split_check_ok : checkTable16 pow5InvSplit 342 0 invPow5SplitBytes = true := by decide +kernel

theorem pow5Split_word64_lo (i : Nat) (hi : i < 326) :
    AsmCore.word64OfBytesLE pow5SplitBytes (16 * i) = BitVec.ofNat 64 (pow5Split i).1 := by
  simpa using (checkTable16_sound pow5Split 326 i pow5SplitBytes 0 pow5Split_check_ok (by omega)).1

theorem pow5Split_word64_hi (i : Nat) (hi : i < 326) :
    AsmCore.word64OfBytesLE pow5SplitBytes (16 * i + 8) = BitVec.ofNat 64 (pow5Split i).2 := by
  simpa using (checkTable16_sound pow5Split 326 i pow5SplitBytes 0 pow5Split_check_ok (by omega)).2

theorem invPow5Split_word64_lo (q : Nat) (hq : q < 342) :
    AsmCore.word64OfBytesLE invPow5SplitBytes (16 * q) = BitVec.ofNat 64 (pow5InvSplit q).1 := by
  simpa using (checkTable16_sound pow5InvSplit 342 q invPow5SplitBytes 0 invPow5Split_check_ok (by omega)).1

theorem invPow5Split_word64_hi (q : Nat) (hq : q < 342) :
    AsmCore.word64OfBytesLE invPow5SplitBytes (16 * q + 8) = BitVec.ofNat 64 (pow5InvSplit q).2 := by
  simpa using (checkTable16_sound pow5InvSplit 342 q invPow5SplitBytes 0 invPow5Split_check_ok (by omega)).2

theorem pow5Split_readSlice_lo (i : Nat) (hi : i < 326) :
    AtomSep.Pure.readSlice pow5SplitBytes (16 * i) 8 = AsmCore.leBytes64 (BitVec.ofNat 64 (pow5Split i).1) := by
  unfold AtomSep.Pure.readSlice; rw [← pow5Split_word64_lo i hi]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [pow5SplitBytes_length]; omega)).symm

theorem pow5Split_readSlice_hi (i : Nat) (hi : i < 326) :
    AtomSep.Pure.readSlice pow5SplitBytes (16 * i + 8) 8 = AsmCore.leBytes64 (BitVec.ofNat 64 (pow5Split i).2) := by
  unfold AtomSep.Pure.readSlice; rw [← pow5Split_word64_hi i hi]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [pow5SplitBytes_length]; omega)).symm

theorem invPow5Split_readSlice_lo (q : Nat) (hq : q < 342) :
    AtomSep.Pure.readSlice invPow5SplitBytes (16 * q) 8 = AsmCore.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).1) := by
  unfold AtomSep.Pure.readSlice; rw [← invPow5Split_word64_lo q hq]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [invPow5SplitBytes_length]; omega)).symm

theorem invPow5Split_readSlice_hi (q : Nat) (hq : q < 342) :
    AtomSep.Pure.readSlice invPow5SplitBytes (16 * q + 8) 8 = AsmCore.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).2) := by
  unfold AtomSep.Pure.readSlice; rw [← invPow5Split_word64_hi q hq]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [invPow5SplitBytes_length]; omega)).symm

/-! ## 5. Compositional V5 Contracts (`V4CallSpec` & `FnSpec`) -/

/-- V4 contract for `memmove(dst, src, count)` within one owned buffer `ptsTo buf .full bs`. -/
@[expose] def memmoveSpec (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 cnt, _, _, _] =>
      ⌜dst = buf + BitVec.ofNat 64 dstOff ∧ src = buf + BitVec.ofNat 64 srcOff ∧
       dstOff + cnt.toNat ≤ bs.length ∧ srcOff + cnt.toNat ≤ bs.length ∧
       buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ X86.ptsTo buf .full bs
    | _ => ⌜False⌝
  post := fun args rets => match args with
    | [.int .w64 dst, _, .int .w64 cnt, _, _, _] =>
      ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo buf .full (listMove bs dstOff srcOff cnt.toNat)
    | _ => ⌜False⌝

@[expose] def memmoveFnSpec (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysv6Cc, stackNeed := 0, tls := tls, spec := memmoveSpec buf bs dstOff srcOff }

/-- V4 contract for `write_mantissa_long(output, result)` writing `decimalLength d` ASCII digits
    backwards into `[buf + off, buf + off + decimalLength d)`. -/
@[expose] def writeMantissaLongSpec (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 outVal, .int .w64 resPtr, _, _, _, _] =>
      ⌜outVal = BitVec.ofNat 64 d ∧ resPtr = buf + BitVec.ofNat 64 (off + decimalLength d) ∧
       d < 10 ^ 17 ∧ off + decimalLength d ≤ bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      X86.ptsTo buf .full bs
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets.length = 1⌝ ∗ X86.ptsTo buf .full (AtomSep.Pure.writeSlice bs off (digitsToAscii (natToDigits10 d)))

@[expose] def writeMantissaLongFnSpec (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysv6Cc, stackNeed := 0, tls := tls, spec := writeMantissaLongSpec buf bs d off }

/-- V4 contract for `format32(result, x)` (`sysvFloat1Cc`: `rdi = buf, xmm0 = x → rax = len`). -/
@[expose] def format32Spec (x : BitVec 32) (buf0 : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysvFloat1
  pre := fun args => match args with
    | [.int .w64 p, .v128 v] =>
      ⌜v.truncate 32 = x ∧ fpFormat32.isNaNRaw x.toNat = false ∧
       fpFormat32.isInfRaw x.toNat = false ∧ buf0.length = ryuBufferBytes ∧
       p.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗ X86.ptsTo p .full buf0
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 p, _], [.int .w64 rlen] =>
      ∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = (render32 x).length ∧
         rlen.toNat ≤ ryuMaxF32Len ∧ buf1.take rlen.toNat = render32 x⌝ ∗
        X86.ptsTo p .full buf1
    | _, _ => ⌜False⌝

/-- V4 contract for `format64(result, x)` (`sysvFloat1Cc`: `rdi = buf, xmm0 = x → rax = len`). -/
@[expose] def format64Spec (x : BitVec 64) (buf0 : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysvFloat1
  pre := fun args => match args with
    | [.int .w64 p, .v128 v] =>
      ⌜v.truncate 64 = x ∧ fpFormat64.isNaNRaw x.toNat = false ∧
       fpFormat64.isInfRaw x.toNat = false ∧ buf0.length = ryuBufferBytes ∧
       p.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗ X86.ptsTo p .full buf0
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 p, _], [.int .w64 rlen] =>
      ∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = (render64 x).length ∧
         rlen.toNat ≤ ryuMaxF64Len ∧ buf1.take rlen.toNat = render64 x⌝ ∗
        X86.ptsTo p .full buf1
    | _, _ => ⌜False⌝

/-- V4 magic-wand contract for `ryu_format_f32(buf, x) → (ptr, len)` (`sysvFloat1Ret2Cc`). -/
@[expose] def ryuFormatF32Spec (x : BitVec 32) (buf0 : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysvFloat1Ret2
  pre := fun args => match args with
    | [.int .w64 p, .v128 v] =>
      ⌜v.truncate 32 = x ∧ buf0.length = ryuBufferBytes ∧
       p.toNat + ryuBufferBytes ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ X86.ptsTo p .full buf0
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 p, _], [.int .w64 ptr, .int .w64 len] =>
      ∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧ len.toNat = (render32 x).length ∧
         len.toNat ≤ ryuMaxF32Len ∧ ptr.toNat + len.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsTo ptr dq (render32 x) ∗ (X86.ptsTo ptr dq (render32 x) -∗ X86.ptsTo p .full buf1)
    | _, _ => ⌜False⌝

/-- V4 magic-wand contract for `ryu_format_f64(buf, x) → (ptr, len)` (`sysvFloat1Ret2Cc`). -/
@[expose] def ryuFormatF64Spec (x : BitVec 64) (buf0 : List (BitVec 8)) : V4CallSpec X86.SepProp where
  cc := ccSysvFloat1Ret2
  pre := fun args => match args with
    | [.int .w64 p, .v128 v] =>
      ⌜v.truncate 64 = x ∧ buf0.length = ryuBufferBytes ∧
       p.toNat + ryuBufferBytes ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ X86.ptsTo p .full buf0
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 p, _], [.int .w64 ptr, .int .w64 len] =>
      ∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧ len.toNat = (render64 x).length ∧
         len.toNat ≤ ryuMaxF64Len ∧ ptr.toNat + len.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsTo ptr dq (render64 x) ∗ (X86.ptsTo ptr dq (render64 x) -∗ X86.ptsTo p .full buf1)
    | _, _ => ⌜False⌝

@[expose] def format32FnSpec (x : BitVec 32) (buf0 : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysvFloat1Cc, stackNeed := 80, tls := tls, spec := format32Spec x buf0 }

@[expose] def format64FnSpec (x : BitVec 64) (buf0 : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysvFloat1Cc, stackNeed := 80, tls := tls, spec := format64Spec x buf0 }

@[expose] def ryuFormatF32FnSpec (x : BitVec 32) (buf0 : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysvFloat1Ret2Cc, stackNeed := 96, tls := tls, spec := ryuFormatF32Spec x buf0 }

@[expose] def ryuFormatF64FnSpec (x : BitVec 64) (buf0 : List (BitVec 8))
    (tls : Option (BitVec 64) := none) : FnSpec :=
  { cc := sysvFloat1Ret2Cc, stackNeed := 96, tls := tls, spec := ryuFormatF64Spec x buf0 }

end

end CaseStudies.Ryu.X86
