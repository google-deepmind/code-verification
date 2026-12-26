/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.MemchrLeaves
meta import Lean
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves

/-!
# X86-64 `core::fmt::num::imp::u64::_fmt_inner` Verification

Self-contained X86-native pure decimal formatting model (`u64DecBytes`) and tight-stack
ProofLib V5 proof of `u64::_fmt_inner(v, bufPtr, 20)` (`stackNeed = 256`) using the
200-byte `DEC_DIGITS_LUT` `.rodata` atom.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering ProofLib.X86.Program
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Pure X86-Native Decimal Formatting Model
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Unsigned decimal ASCII digits of a positive natural number (empty for `0`). -/
@[expose] def u64DecDigitsPos (n : Nat) : List (BitVec 8) :=
  if n = 0 then []
  else u64DecDigitsPos (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)]
termination_by n

/-- Unsigned decimal ASCII byte sequence for any natural number (`0` renders as `"0"`). -/
@[expose] def u64DecDigitsNat (n : Nat) : List (BitVec 8) :=
  if n = 0 then [0x30#8] else u64DecDigitsPos n

/-- Unsigned decimal ASCII bytes of a 64-bit unsigned integer `v`. -/
@[expose] def u64DecBytes (v : BitVec 64) : List (BitVec 8) :=
  u64DecDigitsNat v.toNat

/-- Read-only 200-byte `"000102...99"` `DEC_DIGITS_LUT` atom in `RustStdX86`. -/
abbrev decDigitsLutAtom : ObjDataAtom :=
  lanon_d4451b03c4bd50e8970a792d1e55417f_203Atom

theorem u64DecDigitsPos_zero : u64DecDigitsPos 0 = [] := by
  unfold u64DecDigitsPos; rfl

theorem u64DecDigitsPos_ne_zero {n : Nat} (hn : n ≠ 0) :
    u64DecDigitsPos n = u64DecDigitsPos (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)] := by
  conv => lhs; unfold u64DecDigitsPos
  simp [hn]

theorem u64DecDigitsPos_len_le {n k : Nat} (h : n < 10 ^ k) :
    (u64DecDigitsPos n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [u64DecDigitsPos_zero]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [u64DecDigitsPos_zero]
    · rw [u64DecDigitsPos_ne_zero hn, List.length_append, List.length_singleton]
      have hdiv : n / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at h; omega
      have := ih hdiv; omega

theorem u64DecDigitsPos_len_pos {n : Nat} (hn : n ≠ 0) :
    1 ≤ (u64DecDigitsPos n).length := by
  rw [u64DecDigitsPos_ne_zero hn, List.length_append, List.length_singleton]; omega

theorem u64DecBytes_len_pos (v : BitVec 64) : 1 ≤ (u64DecBytes v).length := by
  unfold u64DecBytes u64DecDigitsNat
  split
  · simp
  · exact u64DecDigitsPos_len_pos (by assumption)

theorem u64DecBytes_len_le (v : BitVec 64) : (u64DecBytes v).length ≤ 20 := by
  unfold u64DecBytes u64DecDigitsNat
  split
  · decide
  · exact u64DecDigitsPos_len_le (Nat.lt_trans v.isLt (by decide : 2 ^ 64 < 10 ^ 20))

theorem u64DecDigitsPos_div100 {n : Nat} (h : 10 ≤ n) :
    let r := n % 100
    u64DecDigitsPos n =
      u64DecDigitsPos (n / 100) ++
        [BitVec.ofNat 8 (48 + r / 10), BitVec.ofNat 8 (48 + r % 10)] := by
  have hn : n ≠ 0 := by omega
  have hn10 : n / 10 ≠ 0 := by omega
  rw [u64DecDigitsPos_ne_zero hn, u64DecDigitsPos_ne_zero hn10, List.append_assoc]
  have h1 : n / 10 / 10 = n / 100 := by omega
  have h2 : n / 10 % 10 = n % 100 / 10 := by omega
  have h3 : n % 10 = n % 100 % 10 := by omega
  rw [h1, h2, h3]; rfl

theorem u64DecDigitsPos_div10000 {n : Nat} (h : 1000 ≤ n) :
    let rem := n % 10000
    let hi := rem / 100
    let lo := rem % 100
    u64DecDigitsPos n =
      u64DecDigitsPos (n / 10000) ++
        [BitVec.ofNat 8 (48 + hi / 10), BitVec.ofNat 8 (48 + hi % 10),
         BitVec.ofNat 8 (48 + lo / 10), BitVec.ofNat 8 (48 + lo % 10)] := by
  have h10 : 10 ≤ n := by omega
  have h10' : 10 ≤ n / 100 := by omega
  rw [u64DecDigitsPos_div100 h10, u64DecDigitsPos_div100 h10', List.append_assoc]
  have h1 : n / 100 / 100 = n / 10000 := by omega
  have h2 : n / 100 % 100 = n % 10000 / 100 := by omega
  have h3 : n % 100 = n % 10000 % 100 := by omega
  rw [h1, h2, h3]; rfl

theorem u64DecDigitsPos_lt10 {n : Nat} (hpos : 0 < n) (hlt : n < 10) :
    u64DecDigitsPos n = [BitVec.ofNat 8 (48 + n)] := by
  rw [u64DecDigitsPos_ne_zero (by omega), Nat.div_eq_of_lt hlt, u64DecDigitsPos_zero,
    Nat.mod_eq_of_lt hlt]; rfl

/-- Existential tight-stack `FnSpec` for `core::fmt::num::imp::u64::_fmt_inner(v, bufPtr, 20)`.
    Writes `u64DecBytes v` right-aligned into `[bufPtr + startIdx .. bufPtr + 20)` and returns
    `startIdx = 20 - (u64DecBytes v).length`. -/
@[expose] def u64FmtInnerExistFnSpec (v bufPtr : BitVec 64)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = v ∧ a1 = bufPtr ∧ a2 = 20#64⌝ ∗
          ∃ₛ initBs : List (BitVec 8), ⌜initBs.length = 20⌝ ∗ X86.ptsTo bufPtr .full initBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        let startIdx := 20 - (u64DecBytes v).length
        ⌜rets = [.int .w64 (BitVec.ofNat 64 startIdx)]⌝ ∗
        ∃ₛ bufBs : List (BitVec 8),
          ⌜bufBs.length = 20 ∧ bufBs.drop startIdx = u64DecBytes v⌝ ∗
          X86.ptsTo bufPtr .full bufBs }

end

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Private Magic-Multiplier, LUT, & Buffer Helpers
-- ═════════════════════════════════════════════════════════════════════════════

private theorem lookup_ccSysv6_ufi :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem ufi_l2_cc :
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.cc = ccSysv6 := rfl

private theorem ufi_l2_allocas :
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.fn.allocas = [] := rfl

private theorem ufi_l2_entry :
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.fn.entry = 0 := rfl

private theorem ufi_cert_ok :
    checkX86AtomCert rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert .erased = true := by
  decide +kernel

private theorem sep_ite_true_ufi {b : Bool} {P Q1 Q2 : X86.SepProp}
    (hb : b = true) (h : P ⊢ Q1) : P ⊢ (if b = true then Q1 else Q2) := by
  rw [hb]; exact h

private theorem sep_ite_false_ufi {b : Bool} {P Q1 Q2 : X86.SepProp}
    (hb : b = false) (h : P ⊢ Q2) : P ⊢ (if b = true then Q1 else Q2) := by
  rw [hb]; exact h

private theorem decDigitsLut_len : decDigitsLutAtom.bytes.length = 200 := by
  decide +kernel

private theorem decDigitsLut_check :
    (List.range 100).all (fun k =>
      decDigitsLutAtom.bytes[2 * k]! == BitVec.ofNat 8 (48 + k / 10) &&
      decDigitsLutAtom.bytes[2 * k + 1]! == BitVec.ofNat 8 (48 + k % 10)) = true := by
  decide +kernel

private theorem decDigitsLut_pair {k : Nat} (hk : k < 100) :
    decDigitsLutAtom.bytes[2 * k]'(by rw [decDigitsLut_len]; omega) = BitVec.ofNat 8 (48 + k / 10) ∧
    decDigitsLutAtom.bytes[2 * k + 1]'(by rw [decDigitsLut_len]; omega) = BitVec.ofNat 8 (48 + k % 10) := by
  have hall := List.all_eq_true.mp decDigitsLut_check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have h1 : 2 * k < decDigitsLutAtom.bytes.length := by rw [decDigitsLut_len]; omega
  have h2 : 2 * k + 1 < decDigitsLutAtom.bytes.length := by rw [decDigitsLut_len]; omega
  rw [getElem!_pos decDigitsLutAtom.bytes (2 * k) h1,
    getElem!_pos decDigitsLutAtom.bytes (2 * k + 1) h2] at hall
  exact hall

private theorem ptsTo_split_prefix_ufi {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k ≤ bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr q bs =
      (X86.ptsTo addr q (bs.take k) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) q (bs.drop k)) := by
  have hApp := X86.ptsTo_append (addr := addr) (q := q) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at hApp
  exact hApp

private theorem ptsTo_focus_byte_ufi {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k < bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr q bs =
      (X86.ptsTo addr q (bs.take k) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) q [bs[k]'hk] ∗
       X86.ptsTo (addr + BitVec.ofNat 64 (k + 1)) q (bs.drop (k + 1))) := by
  rw [ptsTo_split_prefix_ufi (k := k) (by omega) hLt64]
  have hDrop : bs.drop k = [bs[k]'hk] ++ bs.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]; rfl
  rw [hDrop]
  have hApp := X86.ptsTo_append (addr := addr + BitVec.ofNat 64 k) (q := q)
    (bs1 := [bs[k]'hk]) (bs2 := bs.drop (k + 1))
    (by simp [List.length_drop]; omega)
  rw [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add] at hApp
  rw [hApp]

private theorem ptsTo_recombine_byte_ufi {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} {b : BitVec 8} (hk : k < bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    (X86.ptsTo addr q (bs.take k) ∗
     X86.ptsTo (addr + BitVec.ofNat 64 k) q [b] ∗
     X86.ptsTo (addr + BitVec.ofNat 64 (k + 1)) q (bs.drop (k + 1))) =
    X86.ptsTo addr q (bs.set k b) := by
  have hLen : (bs.set k b).length = bs.length := List.length_set
  have h1 := ptsTo_focus_byte_ufi (addr := addr) (q := q) (bs := bs.set k b) (k := k)
    (by rw [hLen]; exact hk) (by rw [hLen]; exact hLt64)
  have hTk : (bs.set k b).take k = bs.take k := by
    apply List.ext_getElem (by simp [List.length_take])
    intro i hi1 hi2
    have hi : i < k := by simp [List.length_take] at hi2; omega
    simp [List.getElem_take, List.getElem_set_ne (by omega : k ≠ i)]
  have hEl : (bs.set k b)[k]'(by rw [hLen]; exact hk) = b := by simp [List.getElem_set_self]
  have hDr : (bs.set k b).drop (k + 1) = bs.drop (k + 1) := by
    apply List.ext_getElem (by simp [List.length_drop])
    intro i hi1 hi2
    simp [List.getElem_drop, List.getElem_set_ne (by omega : k ≠ k + 1 + i)]
  rw [hTk, hEl, hDr] at h1
  exact h1.symm

private theorem ptsTo_focus_two_ufi {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k + 2 ≤ bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr q bs =
      (X86.ptsTo addr q (bs.take k) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) q [bs[k]'(by omega), bs[k + 1]'(by omega)] ∗
       X86.ptsTo (addr + BitVec.ofNat 64 (k + 2)) q (bs.drop (k + 2))) := by
  rw [ptsTo_split_prefix_ufi (k := k) (by omega) hLt64]
  have hDrop : bs.drop k = [bs[k]'(by omega), bs[k + 1]'(by omega)] ++ bs.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega : k < bs.length),
      List.drop_eq_getElem_cons (by omega : k + 1 < bs.length)]; rfl
  rw [hDrop]
  have hApp := X86.ptsTo_append (addr := addr + BitVec.ofNat 64 k) (q := q)
    (bs1 := [bs[k]'(by omega), bs[k + 1]'(by omega)]) (bs2 := bs.drop (k + 2))
    (by simp [List.length_drop]; omega)
  rw [show ([bs[k]'(by omega), bs[k + 1]'(by omega)] : List (BitVec 8)).length = 2 from rfl,
    BitVec.add_assoc, ← BitVec.ofNat_add] at hApp
  rw [hApp]

private theorem ptsTo_recombine_two_ufi {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} {b0 b1 : BitVec 8} (hk : k + 2 ≤ bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    (X86.ptsTo addr q (bs.take k) ∗
     X86.ptsTo (addr + BitVec.ofNat 64 k) q [b0, b1] ∗
     X86.ptsTo (addr + BitVec.ofNat 64 (k + 2)) q (bs.drop (k + 2))) =
    X86.ptsTo addr q ((bs.set k b0).set (k + 1) b1) := by
  let bs' := (bs.set k b0).set (k + 1) b1
  have hLen : bs'.length = bs.length := by simp [bs']
  have h1 := ptsTo_focus_two_ufi (addr := addr) (q := q) (bs := bs') (k := k)
    (by rw [hLen]; exact hk) (by rw [hLen]; exact hLt64)
  have hTk : bs'.take k = bs.take k := by
    apply List.ext_getElem (by simp [bs', List.length_take])
    intro i hi1 hi2
    have hi : i < k := by simp [List.length_take] at hi2; omega
    simp [bs', List.getElem_take, List.getElem_set_ne (by omega : k + 1 ≠ i),
      List.getElem_set_ne (by omega : k ≠ i)]
  have hE0 : bs'[k]'(by rw [hLen]; omega) = b0 := by
    simp [bs', List.getElem_set_ne (by omega : k + 1 ≠ k), List.getElem_set_self]
  have hE1 : bs'[k + 1]'(by rw [hLen]; omega) = b1 := by
    simp [bs', List.getElem_set_self]
  have hDr : bs'.drop (k + 2) = bs.drop (k + 2) := by
    apply List.ext_getElem (by simp [bs', List.length_drop])
    intro i hi1 hi2
    simp [bs', List.getElem_drop, List.getElem_set_ne (by omega : k + 1 ≠ k + 2 + i),
      List.getElem_set_ne (by omega : k ≠ k + 2 + i)]
  rw [hTk, hE0, hE1, hDr] at h1
  exact h1.symm

private theorem list_drop_set_eq {bs : List (BitVec 8)} {k : Nat} {b : BitVec 8}
    (hk : k < bs.length) :
    (bs.set k b).drop k = b :: bs.drop (k + 1) := by
  apply List.ext_getElem
  · simp [List.length_drop, List.length_set]; omega
  · intro i hi1 hi2
    cases i with
    | zero => simp [List.getElem_drop, List.getElem_set_self]
    | succ j =>
      simp only [List.getElem_drop, List.getElem_cons_succ,
        List.getElem_set_ne (by omega : k ≠ k + (j + 1))]
      congr 1; omega

private theorem list_drop_set_two_eq {bs : List (BitVec 8)} {k : Nat} {b0 b1 : BitVec 8}
    (hk : k + 2 ≤ bs.length) :
    ((bs.set k b0).set (k + 1) b1).drop k = b0 :: b1 :: bs.drop (k + 2) := by
  apply List.ext_getElem
  · simp [List.length_drop, List.length_set]; omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp [List.getElem_drop, List.getElem_set_ne (by omega : k + 1 ≠ k), List.getElem_set_self]
    | succ j =>
      cases j with
      | zero => simp [List.getElem_drop, List.getElem_set_self]
      | succ m =>
        simp only [List.getElem_drop, List.getElem_cons_succ,
          List.getElem_set_ne (by omega : k + 1 ≠ k + (m + 1 + 1)),
          List.getElem_set_ne (by omega : k ≠ k + (m + 1 + 1))]
        congr 1; omega

-- Magic-multiplier exact division identities
private theorem mulhi_div10000_nat (n : Nat) (hn : n < 2 ^ 64) :
    (n * 0x346dc5d63886594b) / 2 ^ 64 / 2 ^ 11 = n / 10000 := by
  have h1 : (n * 0x346dc5d63886594b) / 2 ^ 64 / 2 ^ 11 = (n * 0x346dc5d63886594b) / 2 ^ 75 := by
    rw [Nat.div_div_eq_div_mul]
  rw [h1]
  have hq : n = 10000 * (n / 10000) + n % 10000 := (Nat.div_add_mod n 10000).symm
  have hr : n % 10000 < 10000 := Nat.mod_lt _ (by decide)
  have hdivLt : n / 10000 ≤ 2 ^ 64 / 10000 := Nat.div_le_div_right (Nat.le_of_lt hn)
  have hConst : 10000 * 0x346dc5d63886594b = 2 ^ 75 + 432 := by decide
  have hRemMax : 9999 * 0x346dc5d63886594b + (2 ^ 64 / 10000) * 432 < 2 ^ 75 := by decide
  have hMulEq : n * 0x346dc5d63886594b =
      2 ^ 75 * (n / 10000) + ((n / 10000) * 432 + (n % 10000) * 0x346dc5d63886594b) := by
    have hq' : n * 0x346dc5d63886594b =
        (n / 10000) * (10000 * 0x346dc5d63886594b) + (n % 10000) * 0x346dc5d63886594b := by
      conv => lhs; rw [hq]
      rw [Nat.add_mul, Nat.mul_comm 10000 (n / 10000), Nat.mul_assoc]
    rw [hq', hConst, Nat.mul_add, Nat.mul_comm (n / 10000) (2 ^ 75), Nat.add_assoc]
  rw [hMulEq, Nat.mul_add_div (by decide : 0 < 2 ^ 75)]
  have hSmall : (n / 10000) * 432 + (n % 10000) * 0x346dc5d63886594b < 2 ^ 75 := by
    have ha : (n / 10000) * 432 ≤ (2 ^ 64 / 10000) * 432 := Nat.mul_le_mul_right _ hdivLt
    have hb : (n % 10000) * 0x346dc5d63886594b ≤ 9999 * 0x346dc5d63886594b :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.div_eq_of_lt hSmall, Nat.add_zero]

private theorem mul32_div100_nat (r : Nat) (hr : r < 10000) :
    (r * 0x147b) / 2 ^ 19 = r / 100 := by
  omega

private theorem shr2_mul_div100_nat (r : Nat) (hr : r < 1000) :
    ((r / 4) * 0x147b) / 2 ^ 17 = r / 100 := by
  omega

private theorem mulhU_div10000_bv (v : BitVec 64) :
    evalBinOp .mulhU .w64 v 0x346dc5d63886594b#64 >>>
        ((BitVec.ofFin ⟨11, by decide⟩ : BitVec 64).toNat % W.w64.bits) =
      BitVec.ofNat 64 (v.toNat / 10000) := by
  change (BitVec.ofNat 64 ((v.toNat * (0x346dc5d63886594b#64).toNat) / 2 ^ 64)) >>> 11 = _
  apply BitVec.eq_of_toNat_eq
  have hHiLt : (v.toNat * 0x346dc5d63886594b) / 2 ^ 64 < 2 ^ 64 := by
    have : v.toNat * 0x346dc5d63886594b < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_lt v.isLt (by decide)
    exact Nat.div_lt_of_lt_mul this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 0x346dc5d63886594b < 2 ^ 64),
    Nat.mod_eq_of_lt hHiLt,
    mulhi_div10000_nat v.toNat v.isLt,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]

private theorem mod10000_bv32 (v : BitVec 64) :
    BitVec.truncate W.w32.bits v -
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 (v.toNat / 10000)) *
          BitVec.ofFin ⟨10000, by decide⟩ =
      BitVec.ofNat 32 (v.toNat % 10000) := by
  change v.truncate 32 - (BitVec.ofNat 64 (v.toNat / 10000)).truncate 32 * 0x2710#32 = _
  apply BitVec.eq_of_toNat_eq
  have hEq : v.toNat = (v.toNat / 10000) * 10000 + v.toNat % 10000 := by omega
  have hMod : (v.toNat % 10000) < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hMod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt),
    Nat.mod_eq_of_lt (by decide : 0x2710 < 2 ^ 32)]
  have hStep : (v.toNat / 10000) * 10000 % 2 ^ 32 =
      ((v.toNat / 10000 % 2 ^ 32) * 10000) % 2 ^ 32 := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 10000 < 2 ^ 32)]
  rw [← hStep]
  have hAdd : ((v.toNat / 10000) * 10000 % 2 ^ 32 + v.toNat % 10000) % 2 ^ 32 = v.toNat % 2 ^ 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hEq]
  omega

private theorem leBytes16_of_pair (b0 b1 : BitVec 8) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE [b0, b1] 0) = [b0, b1] := by
  simp only [AsmCore.leBytes16, AsmCore.word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    grind
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    grind

-- Fast `Meta.reduce`-backed block entry tactic for `u64::_fmt_inner`
private theorem ufi_l2_block_eq (blkId : BlockId) (b0 bOut : V4Block)
    (hGet : rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerL1Fn.blocks[blkId]? = some b0)
    (hRaise : L2.raiseBlock .erased {} b0 = bOut) :
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.fn.blocks[blkId]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased
    rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerL1Fn
    {} blkId (Or.inl rfl) hGet hRaise

private theorem gotSlot_to_ptsTo_ufi {pl : LinkPlacement} {ctx : X86.SepProp}
    {sym : String} {addr : BitVec 64}
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) (hEq : pl.symAddr sym = addr) :
    ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded (AsmCore.leBytes64 addr) := by
  have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
    rw [← hEq]; rfl
  rw [← hBytes]; exact hGot

meta section
open Lean Meta Elab Tactic

private def runUfiEnter : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "ufi_enter: goal is not an entailment"
  let rhs ← whnfR rhs0
  if !rhs.isAppOfArity ``wpBlockTerm 12 then
    throwError "ufi_enter: RHS is not `wpBlockTerm`"
  let ba := rhs.getAppArgs
  let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
  let some blkIdx ← evalNatLit? blkId | throwError "ufi_enter: non-literal block id"
  let l1Fn := mkConst ``rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerL1Fn
  let l1Lookup ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) l1Fn, mkNatLit blkIdx])
  if !l1Lookup.isAppOfArity ``Option.some 2 then
    throwError "ufi_enter: L1 block lookup failed"
  let someL1 := l1Lookup.getAppArgs
  let b0 := someL1[1]!
  let emptyHints ← elabTerm (← `(({} : ProofLib.V4.L2.L2Hints))) (some (mkConst ``L2.L2Hints))
  let blkW ← whnfDefault (mkApp3 (mkConst ``L2.raiseBlock) (mkConst ``LeakModel.erased) emptyHints b0)
  let paramsRed ← Meta.reduce (mkApp (mkConst ``V4Block.params) blkW)
  let opsRed ← Meta.reduce (mkApp (mkConst ``V4Block.ops) blkW)
  let termRed ← Meta.reduce (mkApp (mkConst ``V4Block.term) blkW)
  let bOut := mkApp3 (mkConst ``V4Block.mk) paramsRed opsRed termRed
  let hGet ← mkEqRefl l1Lookup
  let hRaise ← mkEqRefl bOut
  let hBlk := mkApp5 (mkConst ``ufi_l2_block_eq) (mkNatLit blkIdx) b0 bOut hGet hRaise
  let (argElems, _) ← unpackListPrefix args
  let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
  let hRev ← mkEqRefl revArgs
  let jumpFn := mkAppN (mkConst ``wpBlockTerm)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
  let valListTy := mkApp (mkConst ``List [0]) (mkConst ``Val)
  let kLam ← withLocalDeclD `env' valListTy fun env' =>
    mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
      #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termRed, env'])
  let nextWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsRed, revArgs, kLam]
  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic pre nextWp)
  goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
    #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
      blkId, args, revArgs, bOut, pre, hBlk, hRev, mv])
  replaceMainGoal [mv.mvarId!]
  restoreConcreteEntailsGoal

end

local syntax "ufi_enter" : tactic
local elab_rules : tactic | `(tactic| ufi_enter) => runUfiEnter

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `u64::_fmt_inner` Tight-Stack Proof (`stackNeed = 256`)
-- ═════════════════════════════════════════════════════════════════════════════

public section

private theorem wpOps_head_w64_eq {A : V4Arch X86.SepProp} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {a b : BitVec 64} {rest : List Val} {k : List Val → X86.SepProp}
    {P : X86.SepProp} (hEq : a = b)
    (h : P ⊢ wpOps A lm envCtx cfg ab onExit ops (.int .w64 b :: rest) k) :
    P ⊢ wpOps A lm envCtx cfg ab onExit ops (.int .w64 a :: rest) k := by
  rw [hEq]; exact h

private theorem bv64_ofFin_eq_ofNat {n : Nat} {p : n < 2 ^ 64} :
    BitVec.ofFin ⟨n, p⟩ = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p])

private theorem bv64_add_sub_cancel_ufi (a b : BitVec 64) : a + (b - a) = b := by bv_omega

private theorem bv64_ofNat_sub_const_ufi {k m : Nat} (c : BitVec 64) (hm : m ≤ k)
    (hc : BitVec.ofNat 64 m + c = 0#64) :
    BitVec.ofNat 64 k + c = BitVec.ofNat 64 (k - m) := by
  have hk : BitVec.ofNat 64 k = BitVec.ofNat 64 (k - m) + BitVec.ofNat 64 m := by
    rw [← BitVec.ofNat_add, show k - m + m = k by omega]
  rw [hk, BitVec.add_assoc, hc, BitVec.add_zero]

private theorem bv64_ofNat_sub_imm_ufi {k m : Nat} (hm : m ≤ k) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 m = BitVec.ofNat 64 (k - m) := by
  have hk : BitVec.ofNat 64 k = BitVec.ofNat 64 (k - m) + BitVec.ofNat 64 m := by
    rw [← BitVec.ofNat_add, show k - m + m = k by omega]
  rw [hk]; bv_omega

private theorem bv64_buf_off_ufi (bufPtr : BitVec 64) {k m : Nat} (c : BitVec 64) (hm : m ≤ k)
    (hc : BitVec.ofNat 64 m + c = 1#64) :
    (bufPtr - 1#64 + (BitVec.ofNat 64 k - 20#64)) + 20#64 + c =
      bufPtr + BitVec.ofNat 64 (k - m) := by
  have h1 : (bufPtr - 1#64 + (BitVec.ofNat 64 k - 20#64)) + 20#64 =
      bufPtr + BitVec.ofNat 64 k - 1#64 := by bv_omega
  have hk : BitVec.ofNat 64 k = BitVec.ofNat 64 (k - m) + BitVec.ofNat 64 m := by
    rw [← BitVec.ofNat_add, show k - m + m = k by omega]
  rw [h1, hk]
  have h2 : bufPtr + (BitVec.ofNat 64 (k - m) + BitVec.ofNat 64 m) - 1#64 + c =
      bufPtr + BitVec.ofNat 64 (k - m) + ((BitVec.ofNat 64 m + c) - 1#64) := by bv_omega
  rw [h2, hc, show (1#64 : BitVec 64) - 1#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv64_buf_off_last_ufi (bufPtr : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (bufPtr - 1#64 + (BitVec.ofNat 64 k - 20#64)) + 20#64 =
      bufPtr + BitVec.ofNat 64 (k - 1) := by
  rw [show k = (k - 1) + 1 by omega, BitVec.ofNat_add]; bv_omega

private theorem bv64_next_r10_ufi {k : Nat} (hk : 4 ≤ k) :
    BitVec.ofNat 64 k - 20#64 + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (k - 4) - 20#64 := by
  rw [show k = (k - 4) + 4 by omega, BitVec.ofNat_add]; bv_omega

private theorem bv64_next_r11_ufi (bufPtr : BitVec 64) {k : Nat} (hk : 4 ≤ k) :
    bufPtr - 1#64 + (BitVec.ofNat 64 k - 20#64) + 0xfffffffffffffffc#64 =
      bufPtr - 1#64 + (BitVec.ofNat 64 (k - 4) - 20#64) := by
  rw [show k = (k - 4) + 4 by omega, BitVec.ofNat_add]; bv_omega

private theorem bv64_ptr_sub1_ufi (p : BitVec 64) :
    p - 1#64 + 0#64 = p + 0xffffffffffffffff#64 := by bv_omega

set_option maxHeartbeats 800000 in
/-- Placement-generic tight-stack ProofLib V5 proof of
    `core::fmt::num::imp::u64::_fmt_inner(v, bufPtr, 20)` (`stackNeed = 256`).
    Writes `u64DecBytes v` right-aligned into `[bufPtr + startIdx .. bufPtr + 20)`. -/
theorem u64FmtInner_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (v bufPtr : BitVec 64) (qLut : Dfrac)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hLut : ctx ⊢ X86.ptsTo (pl.atomAddr decDigitsLutAtom.id) qLut decDigitsLutAtom.bytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking18panic_bounds_check" false)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId) ctx
      (u64FmtInnerExistFnSpec v bufPtr 256 tls) := by
  let cert := rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert
  let lutAddr := pl.atomAddr decDigitsLutAtom.id
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId
        else if s = 1 then lutAddr
        else if s = 2 then pl.atomAddr lanon_d4451b03c4bd50e8970a792d1e55417f_93AtomId
        else if s = 3 then pl.symAddr "_RNvNtCs9L9tuJX2du2_4core9panicking18panic_bounds_check"
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 256 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6_ufi
      (fun envCtx hSym _ hCal => ?_)
    exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_ufi ufi_cert_ok
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨rfl, by rw [hSym]; simp [env, LinkPlacement.targetBase]⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact gotSlot_to_ptsTo_ufi hPanicGot (by rw [hSym]; simp [env])
        calleeStacks := fun c hc => by
          simp only [cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            simp [env, cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert]
        dataRefAddrs := fun d hd => by
          simp only [cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by rw [hSym]; simp [env, lutAddr, decDigitsLutAtom,
              X86DataRefSite.effAddend, LinkPlacement.targetBase]; try rfl⟩
        dataRefGotSlots := fun d hd hGot => by
          simp only [cert, rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hGot
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine fnSpec_of_wpProgCall_ctx (sym := 0) hLinked lookup_ccSysv6_ufi fun args => ?_
  dsimp only [u64FmtInnerExistFnSpec]; split
  · dsimp only [env]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hLut) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun initBs => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun hInitLen => ?_
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) ufi_l2_cc fun ab _ => ?_
    have hFnEq : cert.toMidFn.fn =
        rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.fn := rfl
    rw [hFnEq, ufi_l2_allocas]
    dsimp only [midAllocaRes, midAllocaResAux, wpFnTerm]
    change (_ ∗ X86.emp) ⊢ _
    rw [X86.sepConj_emp, ufi_l2_entry]
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)) ?_
    let arch := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let fn := rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerCert.toMidFn.fn
    let startIdx := 20 - (u64DecBytes v).length
    let postFn : List Val → X86.SepProp := fun rets =>
      |==> (X86.emp ∗
        (⌜rets = [.int .w64 (BitVec.ofNat 64 startIdx)]⌝ ∗
         ∃ₛ bufBs : List (BitVec 8),
           ⌜bufBs.length = 20 ∧ bufBs.drop startIdx = u64DecBytes v⌝ ∗
           X86.ptsTo bufPtr .full bufBs))
    have hDecLenLe : (u64DecBytes v).length ≤ 20 := u64DecBytes_len_le v
    -- Block 14: return `cur = startIdx`
    have hBlk14 : ∀ (bufBs : List (BitVec 8)),
        bufBs.length = 20 → bufBs.drop startIdx = u64DecBytes v →
        (X86.ptsTo bufPtr .full bufBs ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 14 [.int .w64 (BitVec.ofNat 64 startIdx)] := by
      intro bufBs hLen hDrop
      ufi_enter; prog_steps
      dsimp only [postFn]
      rw [X86.emp_sepConj]
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.pure_sepConj_intro_left rfl ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufBs)
      refine X86.pure_sepConj_intro_left ⟨hLen, hDrop⟩ ?_
      exact X86.sepConj_elim_left _ _
    -- Block 13: write final single digit `rem < 10` at `bufPtr + cur - 1` (when `v == 0 || rem ≠ 0`)
    have hBlk13 : ∀ (cur rem : Nat) (bufBs : List (BitVec 8)),
        1 ≤ cur → cur ≤ 20 → rem < 10 →
        bufBs.length = 20 →
        BitVec.ofNat 8 (48 + rem) :: bufBs.drop cur = u64DecBytes v →
        (X86.ptsTo bufPtr .full bufBs ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 13
            [.int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 rem), .int .w64 bufPtr] := by
      intro cur rem bufBs hCurPos hCurLe hRemLt hLen hDigEq
      have hStartEq : cur - 1 = startIdx := by
        have hL := congrArg List.length hDigEq
        simp [List.length_drop, hLen] at hL
        dsimp only [startIdx]; omega
      ufi_enter
      repeat prog_pure
      have hAndRem : ((BitVec.ofNat 64 rem).truncate 32 &&& 0xf#32).zeroExtend 64 =
          BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 0xf < 2 ^ 32)]
        have : rem &&& 15 = rem := by
          have : rem < 16 := by omega
          rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 ∨ rem = 8 ∨ rem = 9 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [this, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      have hLutOff : arch.symAddr env.toV4 1 +
          BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.ofNat 64 rem) &&& BitVec.ofFin ⟨15, by decide⟩) <<<
            ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits) + BitVec.ofFin ⟨1, by decide⟩ =
          lutAddr + BitVec.ofNat 64 (2 * rem + 1) := by
        change lutAddr + ((BitVec.ofNat 64 rem).truncate 32 &&& 0xf#32).zeroExtend 64 <<< 1 + 1#64 = _
        rw [hAndRem, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
      have hLutIdx : 2 * rem + 1 < decDigitsLutAtom.bytes.length := by rw [decDigitsLut_len]; omega
      have hLutVal : decDigitsLutAtom.bytes[2 * rem + 1]'hLutIdx = BitVec.ofNat 8 (48 + rem) := by
        have hP := (decDigitsLut_pair (k := rem) (by omega)).2
        rw [Nat.mod_eq_of_lt hRemLt] at hP; exact hP
      refine X86.Entails.trans (by
        rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
          (k := 2 * rem + 1) hLutIdx (by rw [decDigitsLut_len]; decide)]
        rw [ptsTo_focus_byte_ufi (addr := bufPtr) (q := .full) (bs := bufBs)
          (k := cur - 1) (by omega) (by rw [hLen]; decide)]
        rw [hLutVal]; sep_perm) ?_
      rw [hLutOff]
      prog_steps 1
      repeat prog_pure
      refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 1))
        (by
          rw [bv64_ofFin_eq_ofNat, BitVec.add_assoc,
            bv64_ofNat_sub_const_ufi (m := 1) 0xffffffffffffffff#64 (by omega) (by decide)]) ?_
      prog_steps 1; repeat prog_pure; prog_steps 1
      have hSub1 : BitVec.ofNat 64 cur - BitVec.ofFin ⟨1, by decide⟩ = BitVec.ofNat 64 startIdx := by
        rw [bv64_ofFin_eq_ofNat, ← hStartEq]
        exact bv64_ofNat_sub_imm_ufi (m := 1) (by omega)
      rw [hSub1]
      refine X86.Entails.trans ?_ (hBlk14 (bufBs.set (cur - 1) (BitVec.ofNat 8 (48 + rem)))
        (by rw [List.length_set, hLen])
        (by
          rw [← hStartEq, list_drop_set_eq (by omega), show cur - 1 + 1 = cur by omega]
          exact hDigEq))
      rw [← ptsTo_recombine_byte_ufi (addr := bufPtr) (q := .full) (bs := bufBs) (k := cur - 1)
        (b := BitVec.ofNat 8 (48 + rem)) (by omega) (by rw [hLen]; decide)]
      rw [show cur - 1 + 1 = cur by omega]
      rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
        (k := 2 * rem + 1) hLutIdx (by rw [decDigitsLut_len]; decide), hLutVal]
      dsimp only [Val.encodeLE, Val.asInt]
      sep_perm
    -- Block 11: dispatch final 1-digit step (blk 11 -> blk 12 -> blk 13 or blk 14)
    have hBlk11 : ∀ (cur rem : Nat) (bufBs : List (BitVec 8)),
        cur ≤ 20 → rem < 10 → (v = 0#64 ∨ rem ≠ 0 → 1 ≤ cur) →
        bufBs.length = 20 →
        (v = 0#64 → rem = 0 ∧ bufBs.drop cur = []) →
        (v ≠ 0#64 → u64DecDigitsPos rem ++ bufBs.drop cur = u64DecBytes v) →
        (X86.ptsTo bufPtr .full bufBs ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 11
            [.int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 rem),
             .int .w64 bufPtr, .int .w64 v] := by
      intro cur rem bufBs hCurLe hRemLt hCurPos hLen hZero hNonZero
      ufi_enter; prog_steps
      by_cases hv0 : v = 0#64
      · subst hv0
        rcases hZero rfl with ⟨rfl, hDropNil⟩
        refine sep_ite_true_ufi (by decide) ?_
        refine hBlk13 cur 0 bufBs (hCurPos (Or.inl rfl)) hCurLe (by omega) hLen ?_
        rw [hDropNil]; rfl
      · have hCondF : (v &&& v == 0#64) = false := by
          rw [BitVec.and_self]; exact beq_false_of_ne hv0
        refine sep_ite_false_ufi hCondF ?_
        ufi_enter; prog_steps
        by_cases hr0 : rem = 0
        · subst hr0
          refine sep_ite_true_ufi (by decide) ?_
          have hDropEq : bufBs.drop cur = u64DecBytes v := by
            have := hNonZero hv0; simpa [u64DecDigitsPos_zero] using this
          have hCurEq : cur = startIdx := by
            have hL := congrArg List.length hDropEq
            simp [List.length_drop, hLen] at hL; dsimp only [startIdx]; omega
          rw [hCurEq]; exact hBlk14 bufBs hLen (by rw [← hCurEq]; exact hDropEq)
        · have hRemNe : BitVec.ofNat 64 rem ≠ 0#64 := by
            intro hEq; have := congrArg BitVec.toNat hEq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at this
            exact hr0 this
          have hCondF2 : (BitVec.ofNat 64 rem &&& BitVec.ofNat 64 rem == 0#64) = false := by
            rw [BitVec.and_self]; exact beq_false_of_ne hRemNe
          refine sep_ite_false_ufi hCondF2 ?_
          refine hBlk13 cur rem bufBs (hCurPos (Or.inr hr0)) hCurLe hRemLt hLen ?_
          have hDig := hNonZero hv0
          rw [u64DecDigitsPos_lt10 (by omega) hRemLt] at hDig
          simpa using hDig
    -- Block 10: write 2 digits `rem % 100` (when `10 ≤ rem < 1000`), then jump to Block 11
    have hBlk10 : ∀ (cur rem : Nat) (bufBs : List (BitVec 8)),
        2 ≤ cur → cur ≤ 20 → 10 ≤ rem → rem < 1000 → (100 ≤ rem → 3 ≤ cur) →
        v ≠ 0#64 → bufBs.length = 20 →
        u64DecDigitsPos rem ++ bufBs.drop cur = u64DecBytes v →
        (X86.ptsTo bufPtr .full bufBs ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 10
            [.int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 rem),
             .int .w64 bufPtr, .int .w64 v] := by
      intro cur rem bufBs hCur2 hCurLe hRem10 hRemLt hCur3 hVne hLen hInvEq
      ufi_enter
      repeat prog_pure
      have hQ : BitVec.zeroExtend W.w32.bits
          (BitVec.truncate W.w16.bits
            (BitVec.truncate W.w32.bits (BitVec.ofNat 64 rem) >>>
              ((BitVec.ofFin ⟨2, by decide⟩ : BitVec 32).toNat % W.w32.bits))) =
          BitVec.ofNat 32 (rem / 4) := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 rem) >>> 2))).toNat = _
        have h1 : rem < 2 ^ 64 := by omega
        have h2 : rem < 2 ^ 32 := by omega
        have h3 : rem / 4 < 2 ^ 16 := by omega
        have h4 : rem / 4 < 2 ^ 32 := by omega
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
      have hDiv100 : (BitVec.ofNat 32 (rem / 4) * BitVec.ofFin ⟨5243, by decide⟩) >>>
          ((BitVec.ofFin ⟨17, by decide⟩ : BitVec 32).toNat % W.w32.bits) =
          BitVec.ofNat 32 (rem / 100) := by
        apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 32 (rem / 4) * 0x147b#32) >>> 17).toNat = _
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul,
          BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt (by omega : rem / 4 < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 0x147b < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : (rem / 4) * 0x147b < 2 ^ 32),
          shr2_mul_div100_nat rem hRemLt,
          Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 32)]
      have hRem100 : BitVec.truncate W.w16.bits
          (BitVec.truncate W.w32.bits (BitVec.ofNat 64 rem) -
            BitVec.ofNat 32 (rem / 100) * BitVec.ofFin ⟨100, by decide⟩) =
          BitVec.ofNat 16 (rem % 100) := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 rem) -
          BitVec.ofNat 32 (rem / 100) * 0x64#32)).toNat = _
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 32),
          Nat.mod_eq_of_lt (by decide : 0x64 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : (rem / 100) * 100 < 2 ^ 32)]
        have hSub : (2 ^ 32 - (rem / 100) * 100 + rem) % 2 ^ 32 = rem % 100 := by omega
        rw [hSub, Nat.mod_eq_of_lt (by omega : rem % 100 < 2 ^ 16)]
      have hLutPair := decDigitsLut_pair (k := rem % 100) (Nat.mod_lt _ (by decide))
      have hLutK : 2 * (rem % 100) + 2 ≤ decDigitsLutAtom.bytes.length := by
        rw [decDigitsLut_len]; omega
      have hLutOff : arch.symAddr env.toV4 1 +
          BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 (rem % 100)) <<<
            ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits) =
          lutAddr + BitVec.ofNat 64 (2 * (rem % 100)) := by
        change lutAddr + (BitVec.ofNat 16 (rem % 100)).zeroExtend 64 <<< 1 = _
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      let b0 := BitVec.ofNat 8 (48 + rem % 100 / 10)
      let b1 := BitVec.ofNat 8 (48 + rem % 100 % 10)
      refine X86.Entails.trans (by
        rw [ptsTo_focus_two_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
          (k := 2 * (rem % 100)) hLutK (by rw [decDigitsLut_len]; decide)]
        rw [ptsTo_focus_two_ufi (addr := bufPtr) (q := .full) (bs := bufBs)
          (k := cur - 2) (by omega) (by rw [hLen]; decide)]
        rw [hLutPair.1, hLutPair.2]; sep_perm) ?_
      rw [hQ, hDiv100, hRem100, hLutOff]
      prog_steps 1
      repeat prog_pure
      refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 2))
        (by
          rw [bv64_ofFin_eq_ofNat, BitVec.add_assoc,
            bv64_ofNat_sub_const_ufi (m := 2) 0xfffffffffffffffe#64 (by omega) (by decide)]) ?_
      prog_steps 1; repeat prog_pure; prog_steps 1
      rw [show Val.encodeLE .w16 (Val.decodeLE .w16 [b0, b1]) = [b0, b1] from leBytes16_of_pair b0 b1]
      have hCurSub2 : BitVec.ofNat 64 cur + BitVec.ofFin ⟨18446744073709551614, by decide⟩ = BitVec.ofNat 64 (cur - 2) := by
        rw [bv64_ofFin_eq_ofNat]
        exact bv64_ofNat_sub_const_ufi (m := 2) 0xfffffffffffffffe#64 (by omega) (by decide)
      have hDiv64 : BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 (rem / 100)) = BitVec.ofNat 64 (rem / 100) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rem / 100 < 2 ^ 64)]
      rw [hCurSub2, hDiv64]
      let bufBs' := (bufBs.set (cur - 2) b0).set (cur - 2 + 1) b1
      refine X86.Entails.trans ?_ (hBlk11 (cur - 2) (rem / 100) bufBs'
        (by omega) (by omega)
        (fun h => by
          rcases h with h0 | hne
          · exact absurd h0 hVne
          · have : 100 ≤ rem := by omega
            have := hCur3 this; omega)
        (by simp [bufBs', hLen])
        (fun h0 => absurd h0 hVne)
        (fun _ => by
          rw [show bufBs'.drop (cur - 2) = b0 :: b1 :: bufBs.drop cur by
            have := list_drop_set_two_eq (bs := bufBs) (k := cur - 2) (b0 := b0) (b1 := b1) (by omega)
            rwa [show cur - 2 + 2 = cur by omega] at this]
          have hSplit := u64DecDigitsPos_div100 hRem10
          rw [← hInvEq, hSplit, List.append_assoc]; rfl))
      rw [← ptsTo_recombine_two_ufi (addr := bufPtr) (q := .full) (bs := bufBs)
        (k := cur - 2) (b0 := b0) (b1 := b1) (by omega) (by rw [hLen]; decide)]
      rw [show cur - 2 + 2 = cur by omega]
      rw [ptsTo_focus_two_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
        (k := 2 * (rem % 100)) hLutK (by rw [decDigitsLut_len]; decide), hLutPair.1, hLutPair.2]
      sep_perm
    -- Block 2..6: 4-digit extraction loop (by strong induction on `vCur < 2^64`)
    have hBlk2 : ∀ (vCur cur : Nat) (bufBs : List (BitVec 8)),
        1000 ≤ vCur → vCur < 2 ^ 64 →
        4 ≤ cur → cur ≤ 20 → vCur < 10 ^ cur →
        v ≠ 0#64 → bufBs.length = 20 →
        u64DecDigitsPos vCur ++ bufBs.drop cur = u64DecBytes v →
        (X86.ptsTo bufPtr .full bufBs ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) ⊢
          wpBlockTerm arch .erased env.toV4 env.callCfg fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 2
            [.int .w64 20#64, .int .w64 0x346dc5d63886594b#64,
             .int .w64 bufPtr, .int .w64 v,
             .int .w64 (BitVec.ofNat 64 vCur),
             .int .w64 (BitVec.ofNat 64 cur - 20#64),
             .int .w64 (bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64)),
             .int .w64 lutAddr] := by
      intro vCur
      induction vCur using Nat.strongRecOn with
      | ind vCur ih =>
        intro cur bufBs hV1000 hVLt64 hCur4 hCurLe hPow hVne hLen hInvEq
        -- Enter Blk 2 -> checks `cur - 4 < 20`, computes `mulhU(vCur, magic)`
        have hAddCur : 20#64 + (BitVec.ofNat 64 cur - 20#64) = BitVec.ofNat 64 cur :=
          bv64_add_sub_cancel_ufi 20#64 (BitVec.ofNat 64 cur)
        have hSub4 : BitVec.ofNat 64 cur + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (cur - 4) :=
          bv64_ofNat_sub_const_ufi (m := 4) 0xfffffffffffffffc#64 (by omega) (by decide)
        have hSub3 : BitVec.ofNat 64 cur + 0xfffffffffffffffd#64 = BitVec.ofNat 64 (cur - 3) :=
          bv64_ofNat_sub_const_ufi (m := 3) 0xfffffffffffffffd#64 (by omega) (by decide)
        have hSub2 : BitVec.ofNat 64 cur + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (cur - 2) :=
          bv64_ofNat_sub_const_ufi (m := 2) 0xfffffffffffffffe#64 (by omega) (by decide)
        have hSub1 : BitVec.ofNat 64 cur - 1#64 = BitVec.ofNat 64 (cur - 1) :=
          bv64_ofNat_sub_imm_ufi (m := 1) (by omega)
        have hUlt4 : (BitVec.ofNat 64 (cur - 4)).ult 20#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 4 < 2 ^ 64)]; omega
        have hUlt3 : (BitVec.ofNat 64 (cur - 3)).ult 20#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 3 < 2 ^ 64)]; omega
        have hUlt2 : (BitVec.ofNat 64 (cur - 2)).ult 20#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 2 < 2 ^ 64)]; omega
        have hUlt1 : (BitVec.ofNat 64 (cur - 1)).ult 20#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 1 < 2 ^ 64)]; omega
        ufi_enter; prog_steps
        refine sep_ite_false_ufi (by
          rw [bv64_ofFin_eq_ofNat, hAddCur, hSub4]
          simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 4 < 2 ^ 64)]; omega) ?_
        -- Blk 3: compute `q = vCur / 10000`, `rem = vCur % 10000`, `hi = rem / 100`, store `LUT[2*hi]` at `cur - 4`
        let q := vCur / 10000
        let rem := vCur % 10000
        let hi := rem / 100
        let lo := rem % 100
        have hRemLt : rem < 10000 := Nat.mod_lt _ (by decide)
        have hHiLt : hi < 100 := by omega
        have hLoLt : lo < 100 := Nat.mod_lt _ (by decide)
        have hHiPair := decDigitsLut_pair hHiLt
        have hLoPair := decDigitsLut_pair hLoLt
        let d0 := BitVec.ofNat 8 (48 + hi / 10)
        let d1 := BitVec.ofNat 8 (48 + hi % 10)
        let d2 := BitVec.ofNat 8 (48 + lo / 10)
        let d3 := BitVec.ofNat 8 (48 + lo % 10)
        have hMulQ := mulhU_div10000_bv (BitVec.ofNat 64 vCur)
        rw [show (BitVec.ofNat 64 vCur).toNat = vCur by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVLt64]] at hMulQ
        have hModRem := mod10000_bv32 (BitVec.ofNat 64 vCur)
        rw [show (BitVec.ofNat 64 vCur).toNat = vCur by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVLt64]] at hModRem
        have hHiBv : ((BitVec.ofNat 32 rem * BitVec.ofFin ⟨5243, by decide⟩) >>>
              ((BitVec.ofFin ⟨19, by decide⟩ : BitVec 32).toNat % W.w32.bits)) =
            BitVec.ofNat 32 hi := by
          change (BitVec.ofNat 32 rem * 0x147b#32) >>> 19 = _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul,
            BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32),
            Nat.mod_eq_of_lt (by decide : 0x147b < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : rem * 0x147b < 2 ^ 32),
            mul32_div100_nat rem hRemLt,
            Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32)]
        have hHi16 : BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w16.bits (BitVec.ofNat 32 hi)) =
            BitVec.ofNat 64 hi := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32), Nat.mod_eq_of_lt (by omega : hi < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64)]
        have hAddrD0 : (bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64)) + 20#64 + 0xfffffffffffffffd#64 =
            bufPtr + BitVec.ofNat 64 (cur - 4) :=
          bv64_buf_off_ufi bufPtr (m := 4) 0xfffffffffffffffd#64 (by omega) (by decide)
        have hAddrD1 : (bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64)) + 20#64 + 0xfffffffffffffffe#64 =
            bufPtr + BitVec.ofNat 64 (cur - 3) :=
          bv64_buf_off_ufi bufPtr (m := 3) 0xfffffffffffffffe#64 (by omega) (by decide)
        have hAddrD2 : (bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64)) + 20#64 + 0xffffffffffffffff#64 =
            bufPtr + BitVec.ofNat 64 (cur - 2) :=
          bv64_buf_off_ufi bufPtr (m := 2) 0xffffffffffffffff#64 (by omega) (by decide)
        have hAddrD3 : (bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64)) + 20#64 =
            bufPtr + BitVec.ofNat 64 (cur - 1) :=
          bv64_buf_off_last_ufi bufPtr (by omega)
        have hLutHi0 : lutAddr + (BitVec.ofNat 64 hi <<< ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits)) =
            lutAddr + BitVec.ofNat 64 (2 * hi) :=
          congrArg (lutAddr + ·) (BitVec.eq_of_toNat_eq (by
            change (BitVec.ofNat 64 hi <<< 1).toNat = _
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega))
        have hLutHi1 : lutAddr + (BitVec.ofNat 64 hi <<< ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits)) +
            BitVec.ofFin ⟨1, by decide⟩ = lutAddr + BitVec.ofNat 64 (2 * hi + 1) := by
          rw [hLutHi0, bv64_ofFin_eq_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hLutLo0 : lutAddr + (BitVec.ofNat 64 lo <<< ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits)) =
            lutAddr + BitVec.ofNat 64 (2 * lo) :=
          congrArg (lutAddr + ·) (BitVec.eq_of_toNat_eq (by
            change (BitVec.ofNat 64 lo <<< 1).toNat = _
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega))
        have hLutLo1 : lutAddr + (BitVec.ofNat 64 lo <<< ((BitVec.ofFin ⟨1, by decide⟩ : BitVec 64).toNat % W.w64.bits)) +
            BitVec.ofFin ⟨1, by decide⟩ = lutAddr + BitVec.ofNat 64 (2 * lo + 1) := by
          rw [hLutLo0, bv64_ofFin_eq_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]
        -- Step Blk 3
        ufi_enter; repeat prog_pure
        refine X86.Entails.trans (by
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * hi) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide)]
          rw [ptsTo_focus_byte_ufi (addr := bufPtr) (q := .full) (bs := bufBs)
            (k := cur - 4) (by omega) (by rw [hLen]; decide)]
          rw [hHiPair.1]
          sep_perm : _ ⊢
            (X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * hi)) qLut [d0] ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 4)) .full [bufBs[cur - 4]'(by omega)] ∗
             X86.ptsTo bufPtr .full (bufBs.take (cur - 4)) ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 4 + 1)) .full (bufBs.drop (cur - 4 + 1)) ∗
             X86.ptsTo lutAddr qLut (decDigitsLutAtom.bytes.take (2 * hi)) ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * hi + 1)) qLut (decDigitsLutAtom.bytes.drop (2 * hi + 1)))) ?_
        rw [hMulQ, hModRem, hHiBv, hHi16, hLutHi0]
        prog_steps 1
        repeat prog_pure
        refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 4))
          (by rw [bv64_ofFin_eq_ofNat, hAddrD0]) ?_
        prog_steps
        refine sep_ite_false_ufi (by
          rw [bv64_ofFin_eq_ofNat, hAddCur, hSub3]
          simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 3 < 2 ^ 64)]; omega) ?_
        let bs1 := bufBs.set (cur - 4) d0
        have hLen1 : bs1.length = 20 := by simp [bs1, hLen]
        refine X86.Entails.trans (by
          rw [← ptsTo_recombine_byte_ufi (addr := bufPtr) (q := .full) (bs := bufBs)
            (k := cur - 4) (b := d0) (by omega) (by rw [hLen]; decide)]
          rw [show cur - 4 + 1 = cur - 3 by omega]
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * hi) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide), hHiPair.1]
          dsimp only [Val.encodeLE, Val.asInt]
          sep_perm : _ ⊢ (X86.ptsTo bufPtr .full bs1 ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes)) ?_
        -- Step Blk 4: store `LUT[2*hi + 1]` at `cur - 3`
        ufi_enter; repeat prog_pure
        refine X86.Entails.trans (by
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * hi + 1) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide)]
          rw [ptsTo_focus_byte_ufi (addr := bufPtr) (q := .full) (bs := bs1)
            (k := cur - 3) (by omega) (by rw [hLen1]; decide)]
          rw [hHiPair.2]
          sep_perm : _ ⊢
            (X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * hi + 1)) qLut [d1] ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 3)) .full [bs1[cur - 3]'(by omega)] ∗
             X86.ptsTo bufPtr .full (bs1.take (cur - 3)) ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 3 + 1)) .full (bs1.drop (cur - 3 + 1)) ∗
             X86.ptsTo lutAddr qLut (decDigitsLutAtom.bytes.take (2 * hi + 1)) ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * hi + 1 + 1)) qLut (decDigitsLutAtom.bytes.drop (2 * hi + 1 + 1)))) ?_
        rw [hLutHi1]
        prog_steps 1
        repeat prog_pure
        refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 3))
          (by rw [bv64_ofFin_eq_ofNat, hAddrD1]) ?_
        prog_steps
        refine sep_ite_false_ufi (by
          rw [bv64_ofFin_eq_ofNat, hAddCur, hSub2]
          simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 2 < 2 ^ 64)]; omega) ?_
        let bs2 := bs1.set (cur - 3) d1
        have hLen2 : bs2.length = 20 := by simp [bs2, hLen1]
        refine X86.Entails.trans (by
          rw [← ptsTo_recombine_byte_ufi (addr := bufPtr) (q := .full) (bs := bs1)
            (k := cur - 3) (b := d1) (by omega) (by rw [hLen1]; decide)]
          rw [show cur - 3 + 1 = cur - 2 by omega]
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * hi + 1) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide), hHiPair.2]
          dsimp only [Val.encodeLE, Val.asInt]
          sep_perm : _ ⊢ (X86.ptsTo bufPtr .full bs2 ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes)) ?_
        -- Step Blk 5: compute `lo = rem - hi * 100`, store `LUT[2*lo]` at `cur - 2`
        have hLoBv : BitVec.zeroExtend W.w64.bits
            (BitVec.truncate W.w16.bits
              (BitVec.ofNat 32 rem - BitVec.ofNat 32 hi * BitVec.ofFin ⟨100, by decide⟩)) =
            BitVec.ofNat 64 lo := by
          change ((BitVec.ofNat 32 rem - BitVec.ofNat 32 hi * 0x64#32).truncate 16).zeroExtend 64 = _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_mul,
            BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32),
            Nat.mod_eq_of_lt (by decide : 0x64 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : hi * 100 < 2 ^ 32)]
          have hSub : (2 ^ 32 - hi * 100 + rem) % 2 ^ 32 = lo := by omega
          rw [hSub, Nat.mod_eq_of_lt (by omega : lo < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)]
        ufi_enter; repeat prog_pure
        refine X86.Entails.trans (by
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * lo) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide)]
          rw [ptsTo_focus_byte_ufi (addr := bufPtr) (q := .full) (bs := bs2)
            (k := cur - 2) (by omega) (by rw [hLen2]; decide)]
          rw [hLoPair.1]
          sep_perm : _ ⊢
            (X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo)) qLut [d2] ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 2)) .full [bs2[cur - 2]'(by omega)] ∗
             X86.ptsTo bufPtr .full (bs2.take (cur - 2)) ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 2 + 1)) .full (bs2.drop (cur - 2 + 1)) ∗
             X86.ptsTo lutAddr qLut (decDigitsLutAtom.bytes.take (2 * lo)) ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo + 1)) qLut (decDigitsLutAtom.bytes.drop (2 * lo + 1)))) ?_
        rw [hLoBv, hLutLo0]
        prog_steps 1
        repeat prog_pure
        refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 2))
          (by rw [bv64_ofFin_eq_ofNat, hAddrD2]) ?_
        prog_steps
        refine sep_ite_false_ufi (by
          rw [bv64_ofFin_eq_ofNat, hAddCur, hSub1]
          simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur - 1 < 2 ^ 64)]; omega) ?_
        let bs3 := bs2.set (cur - 2) d2
        have hLen3 : bs3.length = 20 := by simp [bs3, hLen2]
        refine X86.Entails.trans (by
          rw [← ptsTo_recombine_byte_ufi (addr := bufPtr) (q := .full) (bs := bs2)
            (k := cur - 2) (b := d2) (by omega) (by rw [hLen2]; decide)]
          rw [show cur - 2 + 1 = cur - 1 by omega]
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * lo) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide), hLoPair.1]
          dsimp only [Val.encodeLE, Val.asInt]
          sep_perm : _ ⊢ (X86.ptsTo bufPtr .full bs3 ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes)) ?_
        -- Step Blk 6: store `LUT[2*lo + 1]` at `cur - 1`, check `vCur > 0x98967f` (`9999999`)
        ufi_enter; repeat prog_pure
        refine X86.Entails.trans (by
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * lo + 1) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide)]
          rw [ptsTo_focus_byte_ufi (addr := bufPtr) (q := .full) (bs := bs3)
            (k := cur - 1) (by omega) (by rw [hLen3]; decide)]
          rw [hLoPair.2]
          sep_perm : _ ⊢
            (X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo + 1)) qLut [d3] ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 1)) .full [bs3[cur - 1]'(by omega)] ∗
             X86.ptsTo bufPtr .full (bs3.take (cur - 1)) ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 1 + 1)) .full (bs3.drop (cur - 1 + 1)) ∗
             X86.ptsTo lutAddr qLut (decDigitsLutAtom.bytes.take (2 * lo + 1)) ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo + 1 + 1)) qLut (decDigitsLutAtom.bytes.drop (2 * lo + 1 + 1)))) ?_
        rw [hLutLo1]
        prog_steps 1
        repeat prog_pure
        refine wpOps_head_w64_eq (b := bufPtr + BitVec.ofNat 64 (cur - 1))
          (by rw [hAddrD3]) ?_
        prog_steps
        let bs4 := bs3.set (cur - 1) d3
        have hLen4 : bs4.length = 20 := by simp [bs4, hLen3]
        have hDrop4 : bs4.drop (cur - 4) = d0 :: d1 :: d2 :: d3 :: bufBs.drop cur := by
          apply List.ext_getElem
          · simp [bs4, bs3, bs2, bs1, List.length_drop, hLen]; omega
          · intro i hi1 hi2
            match i with
            | 0 => simp [bs4, bs3, bs2, bs1, List.getElem_drop,
                List.getElem_set_ne (by omega : cur - 1 ≠ cur - 4),
                List.getElem_set_ne (by omega : cur - 2 ≠ cur - 4),
                List.getElem_set_ne (by omega : cur - 3 ≠ cur - 4), List.getElem_set_self]
            | 1 =>
              simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero,
                show cur - 4 + 1 = cur - 3 by omega, bs4, bs3, bs2, bs1,
                List.getElem_set_ne (by omega : cur - 1 ≠ cur - 3),
                List.getElem_set_ne (by omega : cur - 2 ≠ cur - 3), List.getElem_set_self]
            | 2 =>
              simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero,
                show cur - 4 + 2 = cur - 2 by omega, bs4, bs3, bs2, bs1,
                List.getElem_set_ne (by omega : cur - 1 ≠ cur - 2), List.getElem_set_self]
            | 3 =>
              simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero,
                show cur - 4 + 3 = cur - 1 by omega, bs4, bs3, bs2, bs1, List.getElem_set_self]
            | j + 4 =>
              simp only [List.getElem_drop, List.getElem_cons_succ, bs4, bs3, bs2, bs1,
                List.getElem_set_ne (by omega : cur - 1 ≠ cur - 4 + (j + 4)),
                List.getElem_set_ne (by omega : cur - 2 ≠ cur - 4 + (j + 4)),
                List.getElem_set_ne (by omega : cur - 3 ≠ cur - 4 + (j + 4)),
                List.getElem_set_ne (by omega : cur - 4 ≠ cur - 4 + (j + 4))]
              congr 1; omega
        have hInv4 : u64DecDigitsPos q ++ bs4.drop (cur - 4) = u64DecBytes v := by
          rw [hDrop4]
          have hSp := u64DecDigitsPos_div10000 hV1000
          rw [← hInvEq, hSp, List.append_assoc]; rfl
        have hNextR10 : BitVec.ofNat 64 cur - 20#64 + 0xfffffffffffffffc#64 =
            BitVec.ofNat 64 (cur - 4) - 20#64 := bv64_next_r10_ufi (by omega)
        have hNextR11 : bufPtr - 1#64 + (BitVec.ofNat 64 cur - 20#64) + 0xfffffffffffffffc#64 =
            bufPtr - 1#64 + (BitVec.ofNat 64 (cur - 4) - 20#64) := bv64_next_r11_ufi bufPtr (by omega)
        have hRecombine4 :
            (X86.ptsTo bufPtr .full (bs3.take (cur - 1)) ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 1)) .full [d3] ∗
             X86.ptsTo (bufPtr + BitVec.ofNat 64 (cur - 1 + 1)) .full (bs3.drop (cur - 1 + 1)) ∗
             X86.ptsTo lutAddr qLut (decDigitsLutAtom.bytes.take (2 * lo + 1)) ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo + 1)) qLut [d3] ∗
             X86.ptsTo (lutAddr + BitVec.ofNat 64 (2 * lo + 1 + 1)) qLut
               (decDigitsLutAtom.bytes.drop (2 * lo + 1 + 1))) ⊢
            (X86.ptsTo bufPtr .full bs4 ∗ X86.ptsTo lutAddr qLut decDigitsLutAtom.bytes) := by
          rw [← ptsTo_recombine_byte_ufi (addr := bufPtr) (q := .full) (bs := bs3)
            (k := cur - 1) (b := d3) (by omega) (by rw [hLen3]; decide)]
          rw [ptsTo_focus_byte_ufi (addr := lutAddr) (q := qLut) (bs := decDigitsLutAtom.bytes)
            (k := 2 * lo + 1) (by rw [decDigitsLut_len]; omega) (by rw [decDigitsLut_len]; decide), hLoPair.2]
          sep_perm
        by_cases hLoop : 9999999 < vCur
        · refine sep_ite_true_ufi (by
            rw [bv64_ofFin_eq_ofNat]
            simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVLt64]; omega) ?_
          have hCur8 : 8 ≤ cur :=
            if hle : cur ≤ 7 then
              absurd (Nat.pow_le_pow_right (by decide : 0 < 10) hle) (by omega)
            else by omega
          have hPow' : q < 10 ^ (cur - 4) := by
            have h1 : 10 ^ cur = 10 ^ (cur - 4) * 10000 := by
              rw [show 10000 = 10 ^ 4 by decide, ← Nat.pow_add, show cur - 4 + 4 = cur by omega]
            rw [h1] at hPow; omega
          have hRec := ih q (by omega) (cur - 4) bs4 (by omega) (by omega) (by omega) (by omega) hPow' hVne hLen4 hInv4
          rw [← hNextR11, ← hNextR10] at hRec
          refine X86.Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; sep_perm) (X86.Entails.trans hRecombine4 ?_)
          rw [bv64_ofFin_eq_ofNat]
          exact hRec
        · refine sep_ite_false_ufi (by
            rw [bv64_ofFin_eq_ofNat]
            simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVLt64]; omega) ?_
          refine X86.Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; sep_perm) (X86.Entails.trans hRecombine4 ?_)
          rw [bv64_ofFin_eq_ofNat, hNextR10]
          -- Blk 7: `cur' = 20 + (cur - 4 - 20) = cur - 4`, check `q ≥ 10`
          ufi_enter; prog_steps
          rw [bv64_add_sub_cancel_ufi 20#64 (BitVec.ofNat 64 (cur - 4))]
          have hQLt1000 : q < 1000 := by omega
          have hPowQ : q < 10 ^ (cur - 4) := by
            have h1 : 10 ^ cur = 10 ^ (cur - 4) * 10000 := by
              rw [show 10000 = 10 ^ 4 by decide, ← Nat.pow_add, show cur - 4 + 4 = cur by omega]
            rw [h1] at hPow; omega
          by_cases hQ10 : 10 ≤ q
          · refine sep_ite_true_ufi (by
              rw [bv64_ofFin_eq_ofNat]
              simp [BitVec.ule, BitVec.toNat_ofNat]; omega) ?_
            have hCurGe2 : 2 ≤ cur - 4 :=
              if hle : cur - 4 ≤ 1 then
                absurd (Nat.pow_le_pow_right (by decide : 0 < 10) hle) (by omega)
              else by omega
            have hCurGe3 : 100 ≤ q → 3 ≤ cur - 4 := fun h100 =>
              if hle : cur - 4 ≤ 2 then
                absurd (Nat.pow_le_pow_right (by decide : 0 < 10) hle) (by omega)
              else by omega
            exact hBlk10 (cur - 4) q bs4 hCurGe2 (by omega) hQ10 hQLt1000 hCurGe3 hVne hLen4 hInv4
          · refine sep_ite_false_ufi (by
              rw [bv64_ofFin_eq_ofNat]
              simp [BitVec.ule, BitVec.toNat_ofNat]; omega) ?_
            -- Blk 8 -> Blk 11
            ufi_enter; repeat prog_pure; prog_term
            exact hBlk11 (cur - 4) q bs4 (by omega) (by omega)
              (fun h => by
                rcases h with h0 | hne
                · exact absurd h0 hVne
                · exact if hle : cur - 4 = 0 then by rw [hle] at hPowQ; omega else by omega)
              hLen4 (fun h0 => absurd h0 hVne) (fun _ => hInv4)
    -- Entry Block 0: compare `v < 1000`
    ufi_enter; prog_steps
    by_cases hV1000 : v.toNat < 1000
    · have hUltT : v.ult 0x3e8#64 = true := by simp [BitVec.ult]; omega
      refine sep_ite_true_ufi hUltT ?_
      -- Block 9: compare `v < 10`
      ufi_enter; prog_steps
      have hVOfNat : BitVec.ofNat 64 v.toNat = v := by apply BitVec.eq_of_toNat_eq; simp
      by_cases hV10 : v.toNat < 10
      · have hUlt10 : v.ult 0xa#64 = true := by simp [BitVec.ult]; omega
        refine sep_ite_true_ufi hUlt10 ?_
        have h11 := hBlk11 20 v.toNat initBs (by omega) hV10 (fun _ => by omega) hInitLen
          (fun h0 => ⟨by subst h0; rfl, by simp [hInitLen]⟩)
          (fun hne => by
            have hPos : v.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
            simp [u64DecBytes, u64DecDigitsNat, hPos, hInitLen])
        rw [hVOfNat] at h11
        exact h11
      · have hUlt10F : v.ult 0xa#64 = false := by simp [BitVec.ult]; omega
        refine sep_ite_false_ufi hUlt10F ?_
        have hVne : v ≠ 0#64 := fun h0 => by subst h0; simp at hV10
        have h10 := hBlk10 20 v.toNat initBs (by omega) (by omega) (by omega) hV1000 (fun _ => by omega)
          hVne hInitLen (by
            have hPos : v.toNat ≠ 0 := by omega
            simp [u64DecBytes, u64DecDigitsNat, hPos, hInitLen])
        rw [hVOfNat] at h10
        exact h10
    · have hUltF : v.ult 0x3e8#64 = false := by simp [BitVec.ult]; omega
      refine sep_ite_false_ufi hUltF ?_
      -- Block 1 -> Block 2
      ufi_enter; repeat prog_pure; prog_steps 1
      have hVne : v ≠ 0#64 := fun h0 => by subst h0; simp at hV1000
      have hVOfNat : BitVec.ofNat 64 v.toNat = v := by apply BitVec.eq_of_toNat_eq; simp
      have h2 := hBlk2 v.toNat 20 initBs (by omega) v.isLt (by omega) (by omega)
        (Nat.lt_trans v.isLt (by decide : 2 ^ 64 < 10 ^ 20)) hVne hInitLen (by
          have hPos : v.toNat ≠ 0 := by omega
          simp [u64DecBytes, u64DecDigitsNat, hPos, hInitLen])
      rw [hVOfNat, show (BitVec.ofNat 64 20 - 20#64) = BitVec.ofFin ⟨0, by decide⟩ by rfl,
        show bufPtr - 1#64 + BitVec.ofFin ⟨0, by decide⟩ = bufPtr + BitVec.ofFin ⟨18446744073709551615, by decide⟩ from
          bv64_ptr_sub1_ufi bufPtr] at h2
      exact h2
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end VerifiedLibraries.RustStdX86
