/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Shared.Interfaces
public import CaseStudies.Ryu.Proofs.Shared.RoTables
public import CaseStudies.Ryu.Generated.RyuAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import CaseStudies.Ryu.Generated.WriteMantissaDecomp
import CaseStudies.Ryu.Proofs.Shared.WriteMantissaDigits

/-!
# Machine Proof of `ryu::pretty::mantissa::write_mantissa_long` (`CaseStudies.Ryu.Proofs.V2.WriteMantissa`)

- **Role:** `Role::Proof` (untrusted).
- **Architecture:** Proves the 64-bit, 32-bit, 4-digit loop, and tail cases directly over
  `writeMantissaLong_l2` in ProofLib V5 Tier-1 `BufReaches` (`Mem2RegPlan.empty`, two-cell
  `BufMem` `[digitTableBytes, buf]`), lifting via `abiCallOk_of_funcIR_buf_noTpidr_conseq` +
  `AbiCallOk.absorb_pers_ctx`.
- **Exports:** `writeMantissaLongAtom`, `writeMantissaCtx`, `instSepPersistentWriteMantissaCtx`,
  `write_mantissa_long_atom_ok`, `write_mantissa_long_sym_ok`, `ryuWriteMantissaIface`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open CaseStudies.Ryu.Wml CaseStudies.Ryu.Generated.WriteMantissaDecomp

/-- `CodeAtom` for `ryu::pretty::mantissa::write_mantissa_long` (89 instructions, 0 stack). -/
abbrev writeMantissaLongAtom : CodeAtom :=
  rNvNtNtCsjwhwT8Uq2Ur_3ryu6pretty8mantissa19write_mantissa_longAtom

/-- Persistent spatial context required to execute `write_mantissa_long`: its code atom and
    the 200-byte `DIGIT_TABLE` `.rodata` atom. -/
@[expose] def writeMantissaCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded writeMantissaLongAtom pl ∗ RODataAtomLoaded digitTableAtom pl

instance instSepPersistentWriteMantissaCtx (pl : LinkPlacement) :
    SepPersistent (writeMantissaCtx pl) := by
  unfold writeMantissaCtx
  infer_instance

/-! ## 1. Pure BitVec, Digit-Table, & Slice Helpers -/

private theorem bv64_add_sub_wrap (base : BitVec 64) (a k c : Nat) (hc : (k + c) % 2 ^ 64 = 0) :
    base + BitVec.ofNat 64 (a + k) + BitVec.ofNat 64 c = base + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem trunc32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n :=
  setWidth32_ofNat64 n

private theorem bv64_shl1 (i : Nat) :
    BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega

private theorem bv64_and_ffff {i : Nat} (hi : i < 100) :
    BitVec.ofNat 64 i &&& 0xffff#64 = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  rw [show 65535 % 2 ^ 64 = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 16)]

private theorem leBytes16_digitTable {i : Nat} (hi : i < 100) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE digitTableBytes (2 * i)) = pr i := by
  have hslice := digitTable_readSlice i hi
  have htake : (digitTableBytes.drop (2 * i)).take 2 = pr i := hslice
  have hw : AsmCore.word16OfBytesLE digitTableBytes (2 * i) = Arm64.word16OfBytesLE (pr i) 0 := by
    rw [← htake]
    simp only [AsmCore.word16OfBytesLE, Arm64.word16OfBytesLE, List.getD, List.getElem?_take,
      List.getElem?_drop, Nat.add_zero]
    rfl
  rw [hw]
  exact leBytes16_word16OfBytesLE_pair _ _

private theorem buf_read_dt (tbl : BitVec 64) (i : Nat) (hi : i < 100) :
    (BufCell.init tbl .discarded digitTableBytes).read (tbl + BitVec.ofNat 64 (2 * i)) .w16 =
      some (.int .w16 (AsmCore.word16OfBytesLE digitTableBytes (2 * i))) :=
  BufCell.read_init_w16 tbl .discarded digitTableBytes (2 * i)
    (by rw [digitTableBytes_length]; omega) (by rw [digitTableBytes_length]; omega)

private theorem buf_write_pr (buf : BitVec 64) (curBs : List (BitVec 8)) (o i : Nat)
    (hi : i < 100) (hBound : curBs.length ≤ 2 ^ 64) (hRange : o + 2 ≤ curBs.length) :
    (BufCell.init buf .full curBs).write (buf + BitVec.ofNat 64 o) .w16
      (.int .w16 (AsmCore.word16OfBytesLE digitTableBytes (2 * i))) =
      some [.init buf .full (writeSlice curBs o (pr i))] := by
  rw [BufCell.write_init_at buf curBs o .w16 _ hBound (by simp [MemW.bytes]; omega)]
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
  rw [leBytes16_digitTable hi]
  rfl

private theorem leBytes32_bvInsertBits16 (w0 w1 : BitVec 16) :
    AsmCore.leBytes32 (bvInsertBits 16 16 (BitVec.zeroExtend 32 w0) (BitVec.zeroExtend 32 w1)) =
      AsmCore.leBytes16 w0 ++ AsmCore.leBytes16 w1 := by
  simp only [AsmCore.leBytes32, AsmCore.leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold bvInsertBits; bv_solve)

private theorem buf_write_pr2 (buf : BitVec 64) (curBs : List (BitVec 8)) (o i0 i1 : Nat)
    (hi0 : i0 < 100) (hi1 : i1 < 100) (hBound : curBs.length ≤ 2 ^ 64) (hRange : o + 4 ≤ curBs.length) :
    (BufCell.init buf .full curBs).write (buf + BitVec.ofNat 64 o) .w32
      (.int .w32 (bvInsertBits 16 16
        (BitVec.zeroExtend 32 (AsmCore.word16OfBytesLE digitTableBytes (2 * i0)))
        (BitVec.zeroExtend 32 (AsmCore.word16OfBytesLE digitTableBytes (2 * i1))))) =
      some [.init buf .full (writeSlice curBs o (pr i0 ++ pr i1))] := by
  rw [BufCell.write_init_at buf curBs o .w32 _ hBound (by simp [MemW.bytes]; omega)]
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
  rw [leBytes32_bvInsertBits16, leBytes16_digitTable hi0, leBytes16_digitTable hi1]
  rfl

private theorem orr32_0x30_trunc8 {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 32 d ||| 0x30#32).truncate 8 = BitVec.ofNat 8 (48 + d) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem div100_ubfx32 {n : Nat} (hn : n < 10000) :
    (((BitVec.ofNat 32 n >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17 = BitVec.ofNat 32 (n / 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), show 0x3fff % 2 ^ 32 = 2 ^ 14 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 0x147b % 2 ^ 32 = 5243 by decide,
      Nat.mod_eq_of_lt (by omega : n / 2 ^ 2 < 2 ^ 14),
      Nat.mod_eq_of_lt (by omega : n / 2 ^ 2 * 5243 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n / 100 < 2 ^ 32)]
  simpa [show (2 ^ 2 : Nat) = 4 by decide] using (div25 (x := n / 4) (by omega)).trans (by omega)

private theorem mod100_msub32 {n : Nat} (hn : n < 10000) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 100) * 0x64#32 = BitVec.ofNat 32 (n % 100) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n / 100 < 2 ^ 32),
      show 0x64 % 2 ^ 32 = 100 by decide,
      Nat.mod_eq_of_lt (by omega : n / 100 * 100 < 2 ^ 32)]; omega

private theorem div1e4_umull64 {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 32 n).zeroExtend 64 * 3518437209#64) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  simpa only [show (3518437209#64).truncate 32 = 0xd1b71759#32 from rfl,
    show (0xd1b71759#32).zeroExtend 64 = 3518437209#64 from rfl] using div1e4_umull32_bv hn

private theorem div100_umull64 {n : Nat} (hn : n < 10000) :
    ((BitVec.ofNat 32 n).zeroExtend 64 * 1374389535#64) >>> 37 =
      BitVec.ofNat 64 (n / 100) := by
  simpa only [show (1374389535#64).truncate 32 = 0x51eb851f#32 from rfl,
    show (0x51eb851f#32).zeroExtend 64 = 1374389535#64 from rfl] using div100_umull_bv hn

private theorem evalBinOp_mulhU_w64 (x y : BitVec 64) :
    evalBinOp BinOp.mulhU W.w64 x y =
      ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hlt : 2 ^ 64 < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h64 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have hmul : x.toNat * y.toNat < 2 ^ 128 := h64 ▸ Nat.mul_lt_mul_of_lt_of_lt hx hy
  simp only [evalBinOp, W.bits, BitVec.truncate_eq_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_trans hx hlt),
    Nat.mod_eq_of_lt (Nat.lt_trans hy hlt), Nat.mod_eq_of_lt hmul]

private theorem div1e8_mulhU {d : Nat} (hd : d < 10 ^ 17) :
    evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 d) 12379400392853802749#64 >>> 26 =
      BitVec.ofNat 64 (d / 100000000) := by
  rw [evalBinOp_mulhU_w64]
  have hconst : (12379400392853802749#64 : BitVec 64).zeroExtend 128 = 12379400392853802749#128 :=
    BitVec.eq_of_toNat_eq rfl
  rw [hconst]
  exact div1e8_umulh_bv hd

private theorem mod1e4_madd32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n + BitVec.ofNat 32 (n / 10000) * 4294957296#32 =
      BitVec.ofNat 32 (n % 10000) := by
  have h := mod1e4_madd_bv hn
  rwa [trunc32_ofNat64, trunc32_ofNat64,
    show (4294957296#64).truncate 32 = 4294957296#32 from rfl] at h

private theorem mod1e8_madd32 {d : Nat} (hd : d < 10 ^ 17) :
    BitVec.ofNat 32 d + BitVec.ofNat 32 (d / 100000000) * 4194967296#32 =
      BitVec.ofNat 32 (d % 100000000) := by
  have h := mod1e8_madd_bv hd
  rwa [trunc32_ofNat64, trunc32_ofNat64] at h

private theorem writeSlice_finish {bs p : List (BitVec 8)} {d q off : Nat}
    (hd : asc d = asc q ++ p) (hlen : off + decimalLength q + p.length ≤ bs.length) :
    writeSlice (writeSlice bs (off + decimalLength q) p) off (asc q) = writeSlice bs off (asc d) := by
  rw [dl_eq q, writeSlice_append bs (asc q) p off (by rwa [← dl_eq]), ← hd]

private theorem writeSlice_eq_set {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    (hlt : off < bs.length) :
    bs.set off b = writeSlice bs off [b] := by
  simp only [writeSlice, List.length_singleton]
  induction bs generalizing off with
  | nil => simp at hlt
  | cons x xs ih =>
    cases off with
    | zero => rfl
    | succ k => simp [ih (by simp at hlt; omega)]

/-! ## 2. ProofLib V5 Tier-1 `BufReaches` Machine Proof (`write_mantissa_long_atom_ok`) -/

/-- Placement-generic AAPCS64 proof of `ryu::pretty::mantissa::write_mantissa_long`. -/
theorem write_mantissa_long_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat) :
    AbiCallOk onExit (pl.atomAddr writeMantissaLongAtom.id)
      (writeMantissaCtx pl) (writeMantissaLongSpec buf bs d off) := by
  unfold writeMantissaCtx
  refine AbiCallOk.absorb_pers_ctx (outerCtx := CodeAtomLoaded writeMantissaLongAtom pl)
    (calleeCtx := RODataAtomLoaded digitTableAtom pl) ?_
  let tbl := pl.atomAddr digitTableAtomId
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => tbl, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hVen : CodeAtomLoaded writeMantissaLongAtom pl ⊢
      AtomVeneersLoaded writeMantissaLongAtom pl :=
    Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_elim_right _ _)
        (atomVeneersLoaded_of_relocs (atom := writeMantissaLongAtom) (pl := pl) fun r hr hk => by
          cases hr with
          | head => rcases hk with hk | hk <;> cases hk
          | tail _ hr' =>
            cases hr' with
            | head => rcases hk with hk | hk <;> cases hk
            | tail _ hr'' => cases hr''))
  have hSyms : ∀ desc ∈ writeMantissaLong_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
    intro desc hdesc
    simp only [writeMantissaLong_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
    rcases hdesc with rfl
    simp [envCtx, tbl, LinkPlacement.resolveTarget]
  have hLower := writeMantissaLong_lowerSound onExit pl
    (CodeAtomLoaded writeMantissaLongAtom pl) envCtx (Entails.refl _) hVen hSyms
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec writeMantissaLong_l2.cc 2 0
      (fun xs => match xs with
        | [a0, a1] =>
            (AbiSpec.withPersCtx (RODataAtomLoaded digitTableAtom pl)
              (writeMantissaLongSpec buf bs d off)).pre { x0 := a0, x1 := a1 }
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [a0, a1], [] =>
            (AbiSpec.withPersCtx (RODataAtomLoaded digitTableAtom pl)
              (writeMantissaLongSpec buf bs d off)).post { x0 := a0, x1 := a1 } {}
        | _, _ => ⌜False⌝)
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty writeMantissaLong_l2) rfl (Nat.le_refl _) hLower v4Spec
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun args ab => ?_
  refine matchGprList_elim2 (Q := fun vs => BufWitness (promoteFn writeMantissaLong_l2 Mem2RegPlan.empty)
    envCtx.symAddr ab 0#64 writeMantissaLong_l2.entry vs (initRegs Mem2RegPlan.empty) (v4Spec.post vs))
    fun a0 a1 => ?_
  dsimp only [AbiSpec.withPersCtx, writeMantissaLongSpec]
  refine Entails.trans (Entails.of_eq (by sep_perm :
      (RODataAtomLoaded digitTableAtom pl ∗
        (⌜a0 = BitVec.ofNat 64 d ∧ a1 = buf + BitVec.ofNat 64 (off + decimalLength d) ∧
          d < 10 ^ 17 ∧ off + decimalLength d ≤ bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
         ptsTo buf .full bs)) =
      (⌜a0 = BitVec.ofNat 64 d ∧ a1 = buf + BitVec.ofNat 64 (off + decimalLength d) ∧
        d < 10 ^ 17 ∧ off + decimalLength d ≤ bs.length ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
       (RODataAtomLoaded digitTableAtom pl ∗ ptsTo buf .full bs)))) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hd, hlen, hbuf⟩ => ?_
  subst hx0 hx1
  let pfn := promoteFn writeMantissaLong_l2 Mem2RegPlan.empty
  let finalBs := writeSlice bs off (asc d)
  let mkMem (curBs : List (BitVec 8)) : BufMem :=
    [.init tbl .discarded digitTableBytes, .init buf .full curBs]
  let Exit : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [] nrs) ∧ m' = mkMem finalBs
  -- Block 7: `d' < 100`
  have hBlk7 : ∀ (curBs : List (BitVec 8)) (d' : Nat) (rs : RegEnv),
      d' < 100 → off + decimalLength d' ≤ curBs.length → curBs.length = bs.length →
      writeSlice curBs off (asc d') = finalBs →
      BufReaches pfn envCtx.symAddr ab 0#64 Exit 7
        [.int .w64 (BitVec.ofNat 64 d'),
         .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d')),
         .int .w64 tbl] rs (mkMem curBs) := by
    intro curBs d' rs hd' hlen' hclen hfin
    buf_enter; buf_pure; buf_branch
    · rename_i hbr -- d' ≤ 9 (Block 9: 1-byte store)
      have h10 : d' < 10 := by
        rw [trunc32_ofNat64, BitVec.ule_eq_decide] at hbr
        have h := of_decide_eq_true hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' < 2 ^ 32)] at h
        omega
      have hdl := dl_lt10 h10
      buf_enter; buf_pure
      rw [hdl, bv64_add_sub_wrap buf off 1 18446744073709551615 rfl]
      buf_store 1
      · exact BufCell.write_init_w8 buf curBs off _ (by omega) (by omega)
      buf_ret
      rw [trunc32_ofNat64, orr32_0x30_trunc8 h10, writeSlice_eq_set (by omega), ← asc_lt10 h10, hfin]
      exact ⟨⟨rs, rfl⟩, rfl⟩
    · rename_i hbr -- 10 ≤ d' < 100 (Block 8: 2-byte load + 2-byte store)
      have h10 : 10 ≤ d' := by
        rw [trunc32_ofNat64, BitVec.ule_eq_decide] at hbr
        have h := of_decide_eq_false (Bool.eq_false_iff.mpr hbr)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' < 2 ^ 32)] at h
        omega
      have hdl := dl_2 h10 hd'
      buf_enter; buf_pure
      rw [trunc32_ofNat64, zext64_ofNat32 (by omega), bv64_shl1]
      buf_load 0
      · exact buf_read_dt tbl d' hd'
      buf_pure
      rw [hdl, bv64_add_sub_wrap buf off 2 18446744073709551614 rfl]
      buf_store 1
      · exact buf_write_pr buf curBs off d' hd' (by omega) (by omega)
      buf_ret
      rw [← asc_2 h10 hd', hfin]
      exact ⟨⟨rs, rfl⟩, rfl⟩
  -- Block 5: `d' < 10000`
  have hBlk5 : ∀ (curBs : List (BitVec 8)) (d' : Nat) (rs : RegEnv),
      d' < 10000 → off + decimalLength d' ≤ curBs.length → curBs.length = bs.length →
      writeSlice curBs off (asc d') = finalBs →
      BufReaches pfn envCtx.symAddr ab 0#64 Exit 5
        [.int .w64 (BitVec.ofNat 64 d'),
         .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d')),
         .int .w64 tbl] rs (mkMem curBs) := by
    intro curBs d' rs hd' hlen' hclen hfin
    buf_enter; buf_pure; buf_branch
    · rename_i hbr -- d' ≤ 99 → Block 7
      have h100 : d' < 100 := by
        rw [trunc32_ofNat64, BitVec.ule_eq_decide] at hbr
        have h := of_decide_eq_true hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' < 2 ^ 32)] at h
        omega
      exact hBlk7 curBs d' rs h100 hlen' hclen hfin
    · rename_i hbr -- 100 ≤ d' < 10000 → Block 6 → Block 7
      have h100 : 100 ≤ d' := by
        rw [trunc32_ofNat64, BitVec.ule_eq_decide] at hbr
        have h := of_decide_eq_false (Bool.eq_false_iff.mpr hbr)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' < 2 ^ 32)] at h
        omega
      have hdl := dl_ge100 h100
      let o := off + decimalLength (d' / 100)
      buf_enter; buf_pure
      rw [trunc32_ofNat64, div100_ubfx32 hd', mod100_msub32 hd',
        zext64_ofNat32 (by omega), bv64_and_ffff (by omega), bv64_shl1]
      buf_load 0
      · exact buf_read_dt tbl (d' % 100) (by omega)
      buf_pure
      rw [show off + decimalLength d' = o + 2 by omega,
        bv64_add_sub_wrap buf o 2 18446744073709551614 rfl]
      buf_store 1
      · exact buf_write_pr buf curBs o (d' % 100) (by omega) (by omega) (by dsimp only [o]; omega)
      buf_pure
      rw [zext64_ofNat32 (by omega)]
      have h1len : (writeSlice curBs o (pr (d' % 100))).length = bs.length := by
        rw [writeSlice_length (by simp [o]; omega), hclen]
      exact hBlk7 (writeSlice curBs o (pr (d' % 100))) (d' / 100) rs (by omega)
        (by rw [h1len]; omega) h1len
        (by rw [writeSlice_finish (asc_ge100 h100) (by simp; omega), hfin])
  -- Block 4: 4-digit loop (`10000 ≤ d' < 2^32`)
  have hBlk4 : ∀ (n : Nat) (vs : List Val) (rs : RegEnv) (m : BufMem),
      (∃ (curBs : List (BitVec 8)) (d' : Nat),
        10000 ≤ d' ∧ d' < 2 ^ 32 ∧ d' < 10000 * 10000 ^ (n + 1) ∧
        off + decimalLength d' ≤ curBs.length ∧ curBs.length = bs.length ∧
        writeSlice curBs off (asc d') = finalBs ∧
        vs = [.int .w64 (BitVec.ofNat 64 d'),
              .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d')),
              .int .w64 tbl, .int .w64 3518437209#64, .int .w64 4294957296#64,
              .int .w64 1374389535#64, .int .w64 100#64, .int .w64 99999999#64] ∧
        m = mkMem curBs) →
      BufReaches pfn envCtx.symAddr ab 0#64 Exit 4 vs rs m := by
    refine BufReaches.loop_nat 4
      (fun n vs _ m => ∃ (curBs : List (BitVec 8)) (d' : Nat),
        10000 ≤ d' ∧ d' < 2 ^ 32 ∧ d' < 10000 * 10000 ^ (n + 1) ∧
        off + decimalLength d' ≤ curBs.length ∧ curBs.length = bs.length ∧
        writeSlice curBs off (asc d') = finalBs ∧
        vs = [.int .w64 (BitVec.ofNat 64 d'),
              .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d')),
              .int .w64 tbl, .int .w64 3518437209#64, .int .w64 4294957296#64,
              .int .w64 1374389535#64, .int .w64 100#64, .int .w64 99999999#64] ∧
        m = mkMem curBs)
      Exit fun n vs rs m ih hInv => ?_
    rcases hInv with ⟨curBs, d', hlo', h32', hpow', hlen', hclen, hfin, rfl, rfl⟩
    have hdl := dl_ge1e4 hlo'
    let o := off + decimalLength (d' / 10000)
    buf_enter; buf_pure
    simp only [trunc32_ofNat64,
      div1e4_umull64 h32', mod1e4_madd32 h32', div100_umull64 (by omega : d' % 10000 < 10000),
      mod100_msub32 (by omega : d' % 10000 < 10000), bv64_shl1]
    buf_load 0
    · exact buf_read_dt tbl (d' % 10000 / 100) (by omega)
    buf_pure
    rw [zext64_ofNat32 (by omega), bv64_shl1]
    buf_load 0
    · exact buf_read_dt tbl (d' % 10000 % 100) (by omega)
    buf_pure
    rw [show off + decimalLength d' = o + 4 by omega,
      bv64_add_sub_wrap buf o 4 18446744073709551612 rfl]
    buf_store 1
    · exact buf_write_pr2 buf curBs o (d' % 10000 / 100) (d' % 10000 % 100)
        (by omega) (by omega) (by omega) (by dsimp only [o]; omega)
    buf_pure
    have h2len : (writeSlice curBs o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100))).length = bs.length := by
      rw [writeSlice_length (by simp [o]; omega), hclen]
    have hfin' : writeSlice (writeSlice curBs o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100)))
        off (asc (d' / 10000)) = finalBs := by
      rw [writeSlice_finish (asc_ge1e4 hlo') (by simp; omega), hfin]
    buf_branch
    · rename_i hbr -- 99999999 < d' → loop back
      have hhi : 99999999 < d' := by
        rw [BitVec.ult_eq_decide] at hbr
        have h := of_decide_eq_true hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32'] at h
        omega
      have hn : 0 < n := by
        cases n with
        | zero => simp at hpow'; omega
        | succ _ => omega
      exact ih (n - 1) (by omega) _ rs _
        ⟨_, d' / 10000, by omega, by omega, by
          have : (n - 1) + 1 = n := by omega
          rw [this]
          have hpow1 : 10000 * 10000 ^ (n + 1) = 10000 * 10000 ^ n * 10000 := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          omega, by rw [h2len]; omega, h2len, hfin', rfl, rfl⟩
    · rename_i hbr -- d' ≤ 99999999 → Block 5
      have hhi : d' ≤ 99999999 := by
        rw [BitVec.ult_eq_decide] at hbr
        have h := of_decide_eq_false (Bool.eq_false_iff.mpr hbr)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32'] at h
        omega
      exact hBlk5 _ (d' / 10000) rs (by omega) (by rw [h2len]; omega) h2len hfin'
  -- Block 2: `d' < 2^32`
  have hBlk2 : ∀ (curBs : List (BitVec 8)) (d' : Nat) (rs : RegEnv),
      d' < 2 ^ 32 → off + decimalLength d' ≤ curBs.length → curBs.length = bs.length →
      writeSlice curBs off (asc d') = finalBs →
      BufReaches pfn envCtx.symAddr ab 0#64 Exit 2
        [.int .w64 (BitVec.ofNat 64 d'),
         .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d')),
         .int .w64 tbl] rs (mkMem curBs) := by
    intro curBs d' rs h32' hlen' hclen hfin
    buf_enter; buf_pure; buf_branch
    · rename_i hbr -- d' / 16 < 625 (d' < 10000) → Block 5
      have hlt : d' < 10000 := by
        have hsr : BitVec.ofNat 32 d' >>> 4 = BitVec.ofNat 32 (d' / 16) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h32']; omega
        rw [trunc32_ofNat64, hsr, BitVec.ult_eq_decide] at hbr
        have h := of_decide_eq_true hbr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' / 16 < 2 ^ 32)] at h
        omega
      exact hBlk5 curBs d' rs hlt hlen' hclen hfin
    · rename_i hbr -- 10000 ≤ d' < 2^32 → Block 3 → Block 4
      have hlo' : 10000 ≤ d' := by
        have hsr : BitVec.ofNat 32 d' >>> 4 = BitVec.ofNat 32 (d' / 16) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h32']; omega
        rw [trunc32_ofNat64, hsr, BitVec.ult_eq_decide] at hbr
        have h := of_decide_eq_false (Bool.eq_false_iff.mpr hbr)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d' / 16 < 2 ^ 32)] at h
        omega
      buf_enter; buf_pure
      exact hBlk4 (if 99999999 < d' then 1 else 0) _ rs _
        ⟨curBs, d', hlo', h32', by split <;> omega, hlen', hclen, hfin, rfl, rfl⟩
  -- Entry Block 0 → Block 2 or Block 1
  have hReach : BufReaches pfn envCtx.symAddr ab 0#64 Exit writeMantissaLong_l2.entry
      [.int .w64 (BitVec.ofNat 64 d), .int .w64 (buf + BitVec.ofNat 64 (off + decimalLength d))]
      (initRegs Mem2RegPlan.empty) (mkMem bs) := by
    buf_enter; buf_pure; buf_branch
    · rename_i hbr -- d < 2^32 → Block 2
      have h32 : d < 2 ^ 32 := by
        have htn := congrArg BitVec.toNat (beq_iff_eq.mp hbr)
        simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)] at htn
        omega
      exact hBlk2 bs d [] h32 hlen rfl rfl
    · rename_i hbr -- 2^32 ≤ d < 10^17 → Block 1 → Block 2
      have hlo : 2 ^ 32 ≤ d := Classical.byContradiction fun hlt => by
        have h0 : BitVec.ofNat 64 d >>> 32 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega
        exact hbr (by simp [h0])
      have hdl := dl_ge1e8 (show 100000000 ≤ d by omega)
      let o := off + decimalLength (d / 100000000)
      have hc_lt : d % 100000000 < 100000000 := Nat.mod_lt _ (by decide)
      let c := d % 100000000
      have hdiv4b : (BitVec.ofNat 64 (c / 10000) * 429497#64) >>> 32 = 0#64 := by
        simpa [show (0x68db9#32).zeroExtend 64 = 429497#64 from rfl] using
          div1e4b_zero_bv (by omega : c / 10000 < 10000)
      have hmsub4 : BitVec.ofNat 32 c - BitVec.ofNat 32 (c / 10000) * 10000#32 =
          BitVec.ofNat 32 (c % 10000) := by
        have h := msub_10000_ofNat32 hc_lt; rwa [trunc32_ofNat64] at h
      let p0 := pr (c / 10000 / 100)
      let p1 := pr (c / 10000 % 100)
      let p2 := pr (c % 10000 / 100)
      let p3 := pr (c % 10000 % 100)
      buf_enter
      buf_pure 25
      rw [div1e8_mulhU hd]
      buf_pure 12
      rw [trunc32_ofNat64, trunc32_ofNat64, mod1e8_madd32 hd]
      change BufFuncMReaches _ _ _ _
      buf_pure 12
      simp only [show d % 100000000 = c from rfl,
        div1e4_umull64 (by omega : c < 2 ^ 32), trunc32_ofNat64, hdiv4b, hmsub4,
        BitVec.zero_mul, BitVec.sub_zero]
      buf_pure
      simp only [div100_ubfx32 (by omega : c % 10000 < 10000),
        mod100_msub32 (by omega : c % 10000 < 10000),
        div100_ubfx32 (by omega : c / 10000 < 10000),
        zext64_ofNat32 (by omega : c / 10000 / 100 < 2 ^ 32),
        zext64_ofNat32 (by omega : c % 10000 % 100 < 2 ^ 32),
        bv64_and_ffff (by omega : c % 10000 % 100 < 100), bv64_shl1]
      -- Load p0, load p3
      buf_load 0
      · exact buf_read_dt tbl (c / 10000 / 100) (by omega)
      buf_pure
      rw [bv64_shl1]
      buf_load 0
      · exact buf_read_dt tbl (c % 10000 % 100) (by omega)
      buf_pure
      -- Store p0 at o
      rw [show off + decimalLength d = o + 8 by omega,
        bv64_add_sub_wrap buf o 8 18446744073709551608 rfl]
      buf_store 1
      · exact buf_write_pr buf bs o (c / 10000 / 100) (by omega) (by omega) (by dsimp only [o]; omega)
      have h1len : (writeSlice bs o p0).length = bs.length := writeSlice_length (by simp [p0, o]; omega)
      generalize hbs1 : writeSlice bs o p0 = bs1 at h1len ⊢
      buf_pure
      -- Store p3 at o + 6
      rw [bv64_add_ofNat_add buf o 6]
      buf_store 1
      · exact buf_write_pr buf bs1 (o + 6) (c % 10000 % 100) (by omega) (by omega) (by rw [h1len]; dsimp only [o]; omega)
      have h2len : (writeSlice bs1 (o + 6) p3).length = bs.length :=
        (writeSlice_length (by rw [h1len]; simp [p3, o]; omega)).trans h1len
      generalize hbs2 : writeSlice bs1 (o + 6) p3 = bs2 at h2len ⊢
      buf_pure
      -- Load p2, store p2 at o + 4
      rw [zext64_ofNat32 (by omega : c % 10000 / 100 < 2 ^ 32), bv64_shl1]
      buf_load 0
      · exact buf_read_dt tbl (c % 10000 / 100) (by omega)
      buf_pure
      rw [bv64_add_ofNat_add buf o 4]
      buf_store 1
      · exact buf_write_pr buf bs2 (o + 4) (c % 10000 / 100) (by omega) (by omega) (by rw [h2len]; dsimp only [o]; omega)
      have h3len : (writeSlice bs2 (o + 4) p2).length = bs.length :=
        (writeSlice_length (by rw [h2len]; simp [p2, o]; omega)).trans h2len
      generalize hbs3 : writeSlice bs2 (o + 4) p2 = bs3 at h3len ⊢
      buf_pure
      -- Load p1, store p1 at o + 2
      rw [mod100_msub32 (by omega : c / 10000 < 10000),
        zext64_ofNat32 (by omega : c / 10000 % 100 < 2 ^ 32),
        bv64_and_ffff (by omega : c / 10000 % 100 < 100), bv64_shl1]
      buf_load 0
      · exact buf_read_dt tbl (c / 10000 % 100) (by omega)
      buf_pure
      rw [bv64_add_ofNat_add buf o 2]
      buf_store 1
      · exact buf_write_pr buf bs3 (o + 2) (c / 10000 % 100) (by omega) (by omega) (by rw [h3len]; dsimp only [o]; omega)
      buf_pure
      have h4eq : writeSlice bs3 (o + 2) p1 = writeSlice bs o (p0 ++ p1 ++ p2 ++ p3) := by
        rw [← hbs3, ← hbs2, ← hbs1]
        exact writeSlice_four_pairs bs p0 p1 p2 p3 o rfl rfl rfl rfl (by omega)
      have h4len : (writeSlice bs o (p0 ++ p1 ++ p2 ++ p3)).length = bs.length :=
        writeSlice_length (by simp [p0, p1, p2, p3, o]; omega)
      have hfin : writeSlice (writeSlice bs o (p0 ++ p1 ++ p2 ++ p3)) off (asc (d / 100000000)) = finalBs :=
        writeSlice_finish (by simp only [p0, p1, p2, p3, c]; exact asc_ge1e8 (show 100000000 ≤ d by omega))
          (by simp [p0, p1, p2, p3]; omega)
      rw [h4eq]
      exact hBlk2 _ (d / 100000000) [] (by omega) (by rw [h4len]; omega) h4len hfin
  refine bufWitness_intro (raw := BufRawSem.empty) (m₀ := mkMem bs) (m₁ := mkMem finalBs)
    (F := emp) hReach ?_ ?_
  · dsimp only [mkMem, interpBufMem, interpBufCell, arm64V4Arch, instIpmLogicAtomSep]
    refine Entails.trans (sepConj_mono_left (ptsTo buf .full bs) (ro_digit_table_loaded pl)) ?_
    exact Entails.of_eq (by sep_perm)
  · dsimp only [v4Spec, mkV4GprSpec, matchGprList, AbiSpec.withPersCtx, writeMantissaLongSpec,
      mkMem, interpBufMem, interpBufCell, arm64V4Arch, instIpmLogicAtomSep, finalBs, asc]
    refine Entails.trans (Entails.of_eq (by sep_perm :
        (ptsTo tbl .discarded digitTableBytes ∗ (ptsTo buf .full (writeSlice bs off (digitsToAscii (natToDigits10 d))) ∗ emp)) ∗ emp =
        ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full (writeSlice bs off (digitsToAscii (natToDigits10 d))))) ?_
    exact sepConj_elim_right _ _

#derive_fn_specs sym "_RNvNtNtCsjwhwT8Uq2Ur_3ryu6pretty8mantissa19write_mantissa_long"
  from write_mantissa_long_atom_ok as write_mantissa_long_sym_ok

/-- Existential subsystem interface for `ryu::pretty::mantissa::write_mantissa_long`. -/
@[expose] def ryuWriteMantissaIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtom.id) where
  Ctx := writeMantissaCtx pl
  wm_ok := write_mantissa_long_atom_ok onExit pl

end CaseStudies.Ryu.Proofs.V2

end
