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
import ProofLib.Arm64.VDec.V2
import CaseStudies.Ryu.Generated.WriteMantissaDecomp
import CaseStudies.Ryu.Proofs.Shared.WriteMantissaDigits

/-!
# Machine Proof of `ryu::pretty::mantissa::write_mantissa_long` (`CaseStudies.Ryu.Proofs.WriteMantissa`)

- **Role:** `Role::Proof` (untrusted).
- **Architecture:** Proves the 64-bit, 32-bit, 4-digit loop, and tail cases directly over
  `writeMantissaLongIR` in `WriteMantissaDecomp` using `ProofLib.VDec.V2`, `ProofLib.ABI.V2`,
  and `ProofLib.IPM`, lifting via `VDec.V2.liftFn_abiCallOk_decompiled_noCallRelocs`.
- **Exports:** `writeMantissaLongAtom`, `writeMantissaCtx`, `instSepPersistentWriteMantissaCtx`,
  `write_mantissa_long_atom_ok`, `write_mantissa_long_sym_ok`, `ryuWriteMantissaIface`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink AtomSep.Pure
open CaseStudies.Ryu.Wml VDec.IR VDec.Lift VDec.V2 CaseStudies.Ryu.Generated.WriteMantissaDecomp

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

private theorem bv64_ofNat_sub_wrap (a k c : Nat) (hc : (k + c) % 2 ^ 64 = 0) :
    BitVec.ofNat 64 (a + k + c) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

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

private theorem leBytes16_zext32_word16 (i : Nat) :
    Arm64.leBytes16 (((Arm64.word16OfBytesLE (pr i) 0).zeroExtend 32).truncate 16) = pr i := by
  rw [show ∀ w : BitVec 16, (w.zeroExtend 32).truncate 16 = w from fun w => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth],
      leBytes16_word16OfBytesLE_pair]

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
    (0x0#64 + (BitVec.ofNat 32 n).zeroExtend 64 * (0xd1b71759#32).zeroExtend 64) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  simpa only [BitVec.zero_add, show (3518437209#64).truncate 32 = 0xd1b71759#32 from rfl] using
    div1e4_umull32_bv hn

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

private theorem focus2_wand_pr {buf : BitVec 64} {bs : List (BitVec 8)} {o i : Nat} :
    (∀ₛ bs', ⌜bs'.length = 2⌝ -∗ ptsTo (buf + BitVec.ofNat 64 o) .full bs' -∗
      ptsTo buf .full (bs.take o ++ bs' ++ bs.drop (o + 2))) ⊢
    (ptsTo (buf + BitVec.ofNat 64 o) .full (pr i) -∗
      ptsTo buf .full (writeSlice bs o (pr i))) := by
  refine Entails.trans (sepForall_elim _ (pr i)) ?_
  refine Entails.trans ?_ (sepImp_mp ⌜(pr i).length = 2⌝ _)
  exact Entails.trans (Entails.of_eq (by sep_perm : _ = _ ∗ emp))
    (sepConj_mono_right _ (pure_intro rfl))

private theorem digitTable_focus2 {tbl : BitVec 64} {i : Nat} (hi : i < 100) :
    ptsTo tbl .discarded digitTableBytes ⊢
      ptsTo (tbl + BitVec.ofNat 64 (2 * i)) .discarded (pr i) := by
  rw [ptsTo_focus_eq (off := 2 * i) (len := 2) rfl (by rw [digitTableBytes_length]; omega),
      digitTable_readSlice i hi]
  exact sepConj_elim_left _ _

/-! ## 2. ProofLib V2 Block Proofs (`writeMantissaLongIR`) -/

private abbrev writeMantissaLongCallSpec (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat) :
    CallSpec :=
  .fn2_void 0 .sysv
    (fun x0 x1 =>
      ⌜x0 = BitVec.ofNat 64 d ∧
       x1 = buf + BitVec.ofNat 64 (off + decimalLength d) ∧
       d < 10 ^ 17 ∧
       off + decimalLength d ≤ bs.length ∧
       buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo buf .full bs)
    (fun _ _ =>
      ptsTo buf .full (AtomSep.Pure.writeSlice bs off (digitsToAscii (natToDigits10 d))))

private theorem wm_blk7 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (tbl buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hd : d < 100) (hlen : off + decimalLength d ≤ bs.length) :
    (ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full bs) ⊢
      wpBlock onExit cfg writeMantissaLongIR allocaBase
        (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) 7
        [.i64 (BitVec.ofNat 64 d), .i64 (buf + BitVec.ofNat 64 (off + decimalLength d)), .i64 tbl]
        tailPost := by
  ipm enter
  wp_steps
  wp_branch
  · intro hbr -- d ≤ 9 (Block 9: 1-byte store)
    have h10 : d < 10 := by
      simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at hbr
      omega
    have hdl := dl_lt10 h10
    rw [hdl]
    iterate 6 wp_step
    rw [bv64_ofNat_sub_wrap off 1 18446744073709551615 rfl]
    ipm have [hSub, hBack] by
      EnvsEntails.ptsTo_focus_byte_rw (base := buf) (bs := bs) (off := off) (by omega)
    wp_step
    ipm have hbuf' from hyp hBack with [val (((BitVec.ofNat 64 d).truncate 32 ||| 0x30#32).truncate 8), hyp hSub]
    wp_ret
    rw [trunc32_ofNat64, orr32_0x30_trunc8 h10, writeSlice_eq_set (by omega), asc_lt10 h10]
    ipm goal exact hbuf'
  · intro hbr -- 10 ≤ d < 100 (Block 8: 2-byte load from DIGIT_TABLE + 2-byte store)
    have h10 : 10 ≤ d := by
      simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at hbr
      omega
    have hdl := dl_2 h10 hd
    rw [hdl]
    wp_steps
    rw [trunc32_ofNat64, zext64_ofNat32 (by omega), bv64_shl1]
    ipm have pers hdt by digitTable_focus2 (tbl := tbl) hd
    wp_step
    iterate 2 wp_step
    rw [bv64_ofNat_sub_wrap off 2 18446744073709551614 rfl]
    ipm have [hSub, hBack] consuming H1 by ptsTo_slice off 2 (by rw [hdl] at hlen; omega)
    have hsublen : (List.take 2 (List.drop off bs)).length = 2 := by simp; omega
    wp_step
    rw [leBytes16_zext32_word16]
    ipm have hBack' consuming hBack by focus2_wand_pr (buf := buf) (bs := bs) (o := off) (i := d)
    ipm have hbuf' from hyp hBack' with [hyp hSub]
    wp_ret
    rw [asc_2 h10 hd]
    ipm goal exact hbuf'

private theorem wm_blk5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (tbl buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hd : d < 10000) (hlen : off + decimalLength d ≤ bs.length) :
    (ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full bs) ⊢
      wpBlock onExit cfg writeMantissaLongIR allocaBase
        (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) 5
        [.i64 (BitVec.ofNat 64 d), .i64 tbl, .i64 (buf + BitVec.ofNat 64 (off + decimalLength d))]
        tailPost := by
  ipm enter
  wp_steps
  wp_branch
  · intro hbr -- d ≤ 99 -> Block 7
    have h100 : d < 100 := by
      simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at hbr
      omega
    ipm goal apply by wm_blk7 tbl buf bs d off h100 hlen
    ipm frame!
  · intro hbr -- 100 ≤ d < 10000 -> Block 6 -> Block 7
    have h100 : 100 ≤ d := by
      simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at hbr
      omega
    have hdl := dl_ge100 h100
    let o := off + decimalLength (d / 100)
    wp_steps
    rw [trunc32_ofNat64, div100_ubfx32 hd, mod100_msub32 hd,
        zext64_ofNat32 (by omega), bv64_and_ffff (by omega), bv64_shl1]
    ipm have pers hdt by digitTable_focus2 (tbl := tbl) (by omega : d % 100 < 100)
    wp_step
    iterate 2 wp_step
    rw [show off + decimalLength d = o + 2 by omega,
        bv64_ofNat_sub_wrap o 2 18446744073709551614 rfl]
    have hbo : o + 2 ≤ bs.length := by dsimp only [o]; omega
    ipm have [hSub, hBack] consuming H1 by ptsTo_slice o 2 hbo
    have hsublen : (List.take 2 (List.drop o bs)).length = 2 := by simp; omega
    wp_step
    rw [leBytes16_zext32_word16]
    ipm have hBack' consuming hBack by focus2_wand_pr (buf := buf) (bs := bs) (o := o) (i := d % 100)
    ipm have hbuf' from hyp hBack' with [hyp hSub]
    wp_step
    wp_jump
    rw [zext64_ofNat32 (by omega)]
    have hlen' : off + decimalLength (d / 100) ≤ (writeSlice bs o (pr (d % 100))).length := by
      rw [writeSlice_length (by simp; omega)]; omega
    rw [← writeSlice_finish (asc_ge100 h100) (by simp; omega)]
    ipm goal apply by wm_blk7 tbl buf (writeSlice bs o (pr (d % 100))) (d / 100) off (by omega) hlen'
    ipm frame!

private theorem wm_blk4 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (tbl buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hlo : 10000 ≤ d) (h32 : d < 2 ^ 32) (hlen : off + decimalLength d ≤ bs.length) :
    (ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full bs) ⊢
      wpBlock onExit cfg writeMantissaLongIR allocaBase
        (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) 4
        [.i64 (BitVec.ofNat 64 d), .i64 0xd1b71759#64, .i64 0x05f5e0ff#64, .i64 0xffffd8f0#64,
         .i64 0x51eb851f#64, .i64 0x64#64, .i64 tbl,
         .i64 (buf + BitVec.ofNat 64 (off + decimalLength d))]
        tailPost := by
  let Inv : Nat → BlockId → List Val → SepProp := fun n bid args =>
    ∃ₛ (bs' : List (BitVec 8)) (d' : Nat),
      ⌜bid = 4 ∧
       args = [.i64 (BitVec.ofNat 64 d'), .i64 0xd1b71759#64, .i64 0x05f5e0ff#64,
               .i64 0xffffd8f0#64, .i64 0x51eb851f#64, .i64 0x64#64, .i64 tbl,
               .i64 (buf + BitVec.ofNat 64 (off + decimalLength d'))] ∧
       10000 ≤ d' ∧ d' < 2 ^ 32 ∧ d' < 10000 * 10000 ^ (n + 1) ∧
       off + decimalLength d' ≤ bs'.length ∧
       writeSlice bs' off (asc d') = writeSlice bs off (asc d)⌝ ∗
      ptsTo tbl .discarded digitTableBytes ∗
      ptsTo buf .full bs'
  ipm enter
  wp_nat_loop Inv with (if 99999999 < d then 1 else 0)
  · intro n bid args ih
    dsimp only [Inv]
    ipm enter
    ipm have exists bs', exists d', [pure hpure, pers htbl', hbuf'] from hyp H
    rcases hpure with ⟨rfl, rfl, hlo', h32', hpow', hlen', hfin⟩
    have hdl := dl_ge1e4 hlo'
    let o := off + decimalLength (d' / 10000)
    have hmod4 : BitVec.ofNat 32 d' + BitVec.ofNat 32 (d' / 10000) * 0xffffd8f0#32 =
        BitVec.ofNat 32 (d' % 10000) := by
      have h := mod1e4_madd_bv h32'
      rwa [trunc32_ofNat64, trunc32_ofNat64,
          show (4294957296#64).truncate 32 = 0xffffd8f0#32 from rfl] at h
    have hdiv100 : (0x0#64 + (BitVec.ofNat 32 (d' % 10000)).zeroExtend 64 *
        (0x51eb851f#32).zeroExtend 64) >>> 37 = BitVec.ofNat 64 (d' % 10000 / 100) := by
      simpa only [BitVec.zero_add,
          show (1374389535#64).truncate 32 = 0x51eb851f#32 from rfl] using
        div100_umull_bv (by omega : d' % 10000 < 10000)
    wp_steps
    simp only [trunc32_ofNat64, show (0xd1b71759#64).truncate 32 = 0xd1b71759#32 from rfl,
      show (0x05f5e0ff#64).truncate 32 = 0x05f5e0ff#32 from rfl,
      show (0xffffd8f0#64).truncate 32 = 0xffffd8f0#32 from rfl,
      show (0x51eb851f#64).truncate 32 = 0x51eb851f#32 from rfl,
      show (0x64#64).truncate 32 = 0x64#32 from rfl,
      div1e4_umull64 h32', hmod4, hdiv100, mod100_msub32 (by omega : d' % 10000 < 10000),
      bv64_shl1]
    ipm have pers hdt0 by digitTable_focus2 (tbl := tbl) (by omega : d' % 10000 / 100 < 100)
    wp_step
    wp_steps
    rw [zext64_ofNat32 (by omega), bv64_shl1]
    ipm have pers hdt1 by digitTable_focus2 (tbl := tbl) (by omega : d' % 10000 % 100 < 100)
    wp_step
    iterate 2 wp_step
    rw [show off + decimalLength d' = o + 4 by omega,
        bv64_ofNat_sub_wrap o 4 18446744073709551612 rfl]
    have hbo0 : o + 2 ≤ bs'.length := by dsimp only [o]; omega
    ipm have [hSub0, hBack0] consuming hbuf' by ptsTo_slice o 2 hbo0
    have hsublen0 : (List.take 2 (List.drop o bs')).length = 2 := by simp; omega
    wp_step
    rw [leBytes16_zext32_word16]
    ipm have hBack0' consuming hBack0 by focus2_wand_pr (buf := buf) (bs := bs') (o := o) (i := d' % 10000 / 100)
    ipm have hbuf1 from hyp hBack0' with [hyp hSub0]
    iterate 2 wp_step
    have h1len : (writeSlice bs' o (pr (d' % 10000 / 100))).length = bs'.length :=
      writeSlice_length (by simp; omega)
    have hbo1 : o + 2 + 2 ≤ (writeSlice bs' o (pr (d' % 10000 / 100))).length := by rw [h1len]; omega
    ipm have [hSub1, hBack1] consuming hbuf1 by ptsTo_slice (o + 2) 2 hbo1
    have hsublen1 : (List.take 2 (List.drop (o + 2) (writeSlice bs' o (pr (d' % 10000 / 100))))).length = 2 := by
      simp [h1len]; omega
    wp_step
    rw [leBytes16_zext32_word16]
    ipm have hBack1' consuming hBack1 by focus2_wand_pr (buf := buf) (bs := writeSlice bs' o (pr (d' % 10000 / 100)))
      (o := o + 2) (i := d' % 10000 % 100)
    ipm have hbuf2 from hyp hBack1' with [hyp hSub1]
    have hbuf2_eq : writeSlice (writeSlice bs' o (pr (d' % 10000 / 100))) (o + 2)
        (pr (d' % 10000 % 100)) =
        writeSlice bs' o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100)) :=
      writeSlice_two_pairs bs' _ _ o rfl rfl (by omega)
    rw [hbuf2_eq]
    wp_branch
    · intro hbr -- 99999999 < d' -> loop back to Block 4 with n - 1
      have hhi : 99999999 < d' := by
        simp [BitVec.lt_def, Nat.mod_eq_of_lt h32'] at hbr
        omega
      have hn : 0 < n := by
        cases n with
        | zero => simp at hpow'; omega
        | succ _ => omega
      have hfin' : writeSlice (writeSlice bs' o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100)))
          off (asc (d' / 10000)) = writeSlice bs off (asc d) := by
        rw [writeSlice_finish (asc_ge1e4 hlo') (by simp; omega), hfin]
      ipm goal apply by ih (n - 1) (by omega) 4 _
      dsimp only [Inv]
      ipm goal exists (writeSlice bs' o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100))), (d' / 10000)
      ipm goal split
      · refine ⟨rfl, rfl, by omega, by omega, ?_, ?_, hfin'⟩
        · have : (n - 1) + 1 = n := by omega
          rw [this]
          have hpow1 : 10000 * 10000 ^ (n + 1) = 10000 * 10000 ^ n * 10000 := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          omega
        · rw [writeSlice_length (by simp; omega)]; omega
      · ipm frame!
    · intro hbr -- d' ≤ 99999999 -> Block 5
      have hhi : d' ≤ 99999999 := by
        simp [BitVec.lt_def, Nat.mod_eq_of_lt h32'] at hbr
        omega
      have hlen' : off + decimalLength (d' / 10000) ≤
          (writeSlice bs' o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100))).length := by
        rw [writeSlice_length (by simp; omega)]; omega
      rw [← hfin, ← writeSlice_finish (asc_ge1e4 hlo') (by simp; omega)]
      ipm goal apply by wm_blk5 tbl buf (writeSlice bs' o (pr (d' % 10000 / 100) ++ pr (d' % 10000 % 100)))
        (d' / 10000) off (by omega) hlen'
      ipm frame!
  · -- Loop entry invariant
    dsimp only [Inv]
    ipm goal exists bs, d
    ipm goal split
    · refine ⟨rfl, rfl, hlo, h32, ?_, hlen, rfl⟩
      split <;> omega
    · ipm frame!

private theorem wm_blk2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (tbl buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hd : d < 2 ^ 32) (hlen : off + decimalLength d ≤ bs.length) :
    (ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full bs) ⊢
      wpBlock onExit cfg writeMantissaLongIR allocaBase
        (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) 2
        [.i64 (BitVec.ofNat 64 d), .i64 tbl, .i64 (buf + BitVec.ofNat 64 (off + decimalLength d))]
        tailPost := by
  ipm enter
  wp_steps
  wp_branch
  · intro hbr -- d / 16 < 625 (d < 10000) -> Block 5
    have hlt : d < 10000 := by
      have hsr : BitVec.ofNat 32 d >>> 4 = BitVec.ofNat 32 (d / 16) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]; omega
      rw [trunc32_ofNat64, hsr] at hbr
      simp [BitVec.lt_def, Nat.mod_eq_of_lt (by omega : d / 16 < 2 ^ 32)] at hbr
      omega
    ipm goal apply by wm_blk5 tbl buf bs d off hlt hlen
    ipm frame!
  · intro hbr -- 10000 ≤ d < 2^32 -> Block 3 -> Block 4
    have hlo : 10000 ≤ d := by
      have hsr : BitVec.ofNat 32 d >>> 4 = BitVec.ofNat 32 (d / 16) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]; omega
      rw [trunc32_ofNat64, hsr] at hbr
      simp [BitVec.lt_def, Nat.mod_eq_of_lt (by omega : d / 16 < 2 ^ 32)] at hbr
      omega
    wp_steps
    wp_jump
    simp only [
      show BitVec.zeroExtend 64 (0x1759#32 &&& 0xffff#32 ||| 0xd1b70000#32) = 0xd1b71759#64 from rfl,
      show BitVec.zeroExtend 64 (0xe0ff#32 &&& 0xffff#32 ||| 0x5f50000#32) = 0x05f5e0ff#64 from rfl,
      show BitVec.zeroExtend 64 0xffffd8f0#32 = 0xffffd8f0#64 from rfl,
      show BitVec.zeroExtend 64 (0x851f#32 &&& 0xffff#32 ||| 0x51eb0000#32) = 0x51eb851f#64 from rfl,
      show BitVec.zeroExtend 64 0x64#32 = 0x64#64 from rfl]
    ipm goal apply by wm_blk4 tbl buf bs d off hlo hd hlen
    ipm frame!

private theorem wm_blk1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (tbl buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat)
    (hlo : 2 ^ 32 ≤ d) (hd : d < 10 ^ 17) (hlen : off + decimalLength d ≤ bs.length) :
    (ptsTo tbl .discarded digitTableBytes ∗ ptsTo buf .full bs) ⊢
      wpBlock onExit cfg writeMantissaLongIR allocaBase
        (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) 1
        [.i64 (BitVec.ofNat 64 d), .i64 tbl, .i64 (buf + BitVec.ofNat 64 (off + decimalLength d))]
        tailPost := by
  ipm enter
  have hdl := dl_ge1e8 (show 100000000 ≤ d by omega)
  let o := off + decimalLength (d / 100000000)
  have hdiv1e8 : (((BitVec.ofNat 64 d).zeroExtend 128 *
      (0xabcc77118461cefd#64).zeroExtend 128) >>> 64).truncate 64 >>> 26 =
      BitVec.ofNat 64 (d / 100000000) := by
    simpa only [show (0xabcc77118461cefd#64).zeroExtend 128 = 12379400392853802749#128 by decide]
      using div1e8_umulh_bv hd
  have hmod1e8 : BitVec.ofNat 32 d + BitVec.ofNat 32 (d / 100000000) * 0xfa0a1f00#32 =
      BitVec.ofNat 32 (d % 100000000) := by
    have h := mod1e8_madd_bv hd; rwa [trunc32_ofNat64, trunc32_ofNat64] at h
  wp_steps
  simp only [show ((((0xcefd#64 &&& 0xffffffff0000ffff#64) ||| 0x84610000#64) &&&
        0xffff0000ffffffff#64) ||| 0x771100000000#64) &&&
        0xffffffffffff#64 ||| 0xabcc000000000000#64 = 0xabcc77118461cefd#64 from rfl,
    show (0x1f00#32 &&& 0xffff#32) ||| 0xfa0a0000#32 = 0xfa0a1f00#32 from rfl,
    show (0x1759#32 &&& 0xffff#32) ||| 0xd1b70000#32 = 0xd1b71759#32 from rfl,
    show (0x8db9#32 &&& 0xffff#32) ||| 0x60000#32 = 0x68db9#32 from rfl,
    hdiv1e8, trunc32_ofNat64, hmod1e8]
  have hc_lt : d % 100000000 < 100000000 := Nat.mod_lt _ (by decide)
  generalize hc : d % 100000000 = c at hc_lt ⊢
  have hdiv4b : (BitVec.ofNat 64 (c / 10000) * (0x68db9#32).zeroExtend 64) >>> 32 = 0#64 := by
    simpa using div1e4b_zero_bv (by omega : c / 10000 < 10000)
  have hmsub4 : BitVec.ofNat 32 c - BitVec.ofNat 32 (c / 10000) * 0x2710#32 =
      BitVec.ofNat 32 (c % 10000) := by
    have h := msub_10000_ofNat32 hc_lt; rwa [trunc32_ofNat64] at h
  let p0 := pr (c / 10000 / 100)
  let p1 := pr (c / 10000 % 100)
  let p2 := pr (c % 10000 / 100)
  let p3 := pr (c % 10000 % 100)
  simp only [div1e4_umull64 (by omega : c < 2 ^ 32), hdiv4b, trunc32_ofNat64, hmsub4,
    BitVec.zero_mul, BitVec.sub_zero,
    div100_ubfx32 (by omega : c % 10000 < 10000), mod100_msub32 (by omega : c % 10000 < 10000),
    div100_ubfx32 (by omega : c / 10000 < 10000),
    zext64_ofNat32 (by omega : c / 10000 / 100 < 2 ^ 32),
    zext64_ofNat32 (by omega : c % 10000 % 100 < 2 ^ 32),
    bv64_and_ffff (by omega : c % 10000 % 100 < 100), bv64_shl1]
  -- Load p0, load p3
  ipm have pers hdt0 by digitTable_focus2 (tbl := tbl) (by omega : c / 10000 / 100 < 100)
  wp_step
  wp_steps
  rw [bv64_shl1]
  ipm have pers hdt3 by digitTable_focus2 (tbl := tbl) (by omega : c % 10000 % 100 < 100)
  wp_step
  iterate 3 wp_step
  -- Store p0 at o
  rw [show off + decimalLength d = o + 8 by omega,
      bv64_ofNat_sub_wrap o 8 18446744073709551608 rfl]
  have hbo0 : o + 2 ≤ bs.length := by dsimp only [o]; omega
  ipm have [hSub0, hBack0] consuming H1 by ptsTo_slice o 2 hbo0
  have : (List.take 2 (List.drop o bs)).length = 2 := by simp only [List.length_take, List.length_drop]; omega
  wp_step; rw [leBytes16_zext32_word16]
  ipm have hBack0' consuming hBack0 by focus2_wand_pr (buf := buf) (bs := bs) (o := o) (i := c / 10000 / 100)
  ipm have hbuf1 from hyp hBack0' with [hyp hSub0]
  have h1len : (writeSlice bs o p0).length = bs.length := writeSlice_length (by simp [p0]; omega)
  generalize hbs1 : writeSlice bs o p0 = bs1 at h1len ⊢
  iterate 2 wp_step
  -- Store p3 at o + 6
  have hbo3 : o + 6 + 2 ≤ bs1.length := by dsimp only [o]; omega
  ipm have [hSub3, hBack3] consuming hbuf1 by ptsTo_slice (o + 6) 2 hbo3
  have : (List.take 2 (List.drop (o + 6) bs1)).length = 2 := by simp only [List.length_take, List.length_drop, h1len]; omega
  wp_step; rw [leBytes16_zext32_word16]
  ipm have hBack3' consuming hBack3 by focus2_wand_pr (buf := buf) (bs := bs1) (o := o + 6) (i := c % 10000 % 100)
  ipm have hbuf2 from hyp hBack3' with [hyp hSub3]
  have h2len : (writeSlice bs1 (o + 6) p3).length = bs.length := (writeSlice_length (by rw [h1len]; simp [p3]; omega)).trans h1len
  generalize hbs2 : writeSlice bs1 (o + 6) p3 = bs2 at h2len ⊢
  wp_steps
  -- Load p2, store p2 at o + 4
  rw [zext64_ofNat32 (by omega : c % 10000 / 100 < 2 ^ 32), bv64_shl1]
  ipm have pers hdt2 by digitTable_focus2 (tbl := tbl) (by omega : c % 10000 / 100 < 100)
  wp_step; iterate 2 wp_step
  have hbo2 : o + 4 + 2 ≤ bs2.length := by dsimp only [o]; omega
  ipm have [hSub2, hBack2] consuming hbuf2 by ptsTo_slice (o + 4) 2 hbo2
  have : (List.take 2 (List.drop (o + 4) bs2)).length = 2 := by simp only [List.length_take, List.length_drop, h2len]; omega
  wp_step; rw [leBytes16_zext32_word16]
  ipm have hBack2' consuming hBack2 by focus2_wand_pr (buf := buf) (bs := bs2) (o := o + 4) (i := c % 10000 / 100)
  ipm have hbuf3 from hyp hBack2' with [hyp hSub2]
  have h3len : (writeSlice bs2 (o + 4) p2).length = bs.length := (writeSlice_length (by rw [h2len]; simp [p2]; omega)).trans h2len
  generalize hbs3 : writeSlice bs2 (o + 4) p2 = bs3 at h3len ⊢
  wp_steps
  -- Load p1, store p1 at o + 2
  rw [mod100_msub32 (by omega : c / 10000 < 10000),
      zext64_ofNat32 (by omega : c / 10000 % 100 < 2 ^ 32),
      bv64_and_ffff (by omega : c / 10000 % 100 < 100), bv64_shl1]
  ipm have pers hdt1 by digitTable_focus2 (tbl := tbl) (by omega : c / 10000 % 100 < 100)
  wp_step; iterate 2 wp_step
  have hbo1 : o + 2 + 2 ≤ bs3.length := by dsimp only [o]; omega
  ipm have [hSub1, hBack1] consuming hbuf3 by ptsTo_slice (o + 2) 2 hbo1
  have : (List.take 2 (List.drop (o + 2) bs3)).length = 2 := by simp only [List.length_take, List.length_drop, h3len]; omega
  wp_step; rw [leBytes16_zext32_word16]
  ipm have hBack1' consuming hBack1 by focus2_wand_pr (buf := buf) (bs := bs3) (o := o + 2) (i := c / 10000 % 100)
  ipm have hbuf4 from hyp hBack1' with [hyp hSub1]
  wp_jump
  -- Jump to Block 2
  have h4eq : writeSlice bs3 (o + 2) p1 = writeSlice bs o (p0 ++ p1 ++ p2 ++ p3) := by
    rw [← hbs3, ← hbs2, ← hbs1]
    exact writeSlice_four_pairs bs p0 p1 p2 p3 o rfl rfl rfl rfl (by omega)
  have hlen' : off + decimalLength (d / 100000000) ≤
      (writeSlice bs o (p0 ++ p1 ++ p2 ++ p3)).length := by
    rw [writeSlice_length (by simp [p0, p1, p2, p3]; omega)]; omega
  have hfin : writeSlice (writeSlice bs o (p0 ++ p1 ++ p2 ++ p3)) off (asc (d / 100000000)) =
      writeSlice bs off (asc d) :=
    writeSlice_finish (by simp only [p0, p1, p2, p3, ← hc]; exact asc_ge1e8 (show 100000000 ≤ d by omega))
      (by simp [p0, p1, p2, p3]; omega)
  rw [h4eq, ← hfin]
  ipm goal apply by wm_blk2 tbl buf (writeSlice bs o (p0 ++ p1 ++ p2 ++ p3)) (d / 100000000) off
    (by omega) hlen'
  ipm frame!

/-! ## 3. Top-Level `write_mantissa_long` Contract, `@[fn_spec]`, & Existential Interface -/

/-- Placement-generic AAPCS64 proof of `ryu::pretty::mantissa::write_mantissa_long`. -/
theorem write_mantissa_long_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat) :
    AbiCallOk onExit (pl.atomAddr writeMantissaLongAtom.id)
      (writeMantissaCtx pl) (writeMantissaLongSpec buf bs d off) := by
  let tbl := pl.atomAddr digitTableAtomId
  refine liftFn_abiCallOk_decompiled_noCallRelocs writeMantissaLongAtom
    writeMantissaLongMachCFG writeMantissaLongHints writeMantissaLongIR
    (writeMantissaLongCallSpec buf bs d off)
    (sepConj_elim_left _ _) writeMantissaLong_decompiled ?_
    (hnoCall := by rw [writeMantissaLong_relocs_eq]; decide)
    (hchkSpec := by dsimp only [writeMantissaLongCallSpec, CallSpec.fn2_void]; decide)
  v2_start
  ipm ctx unfold [writeMantissaCtx]
  ipm ctx norm
  ipm have pers htbl by ro_digit_table_loaded pl
  have hpost : (fun _ : List Val =>
      ptsTo buf .full (writeSlice bs off (digitsToAscii (natToDigits10 d))) ∗ emp) =
      (fun _ => ptsTo buf .full (writeSlice bs off (asc d))) :=
    funext fun _ => by sep_perm
  rw [hpost]
  ipm ctx norm
  ipm have pure hpre from hyp H1
  rcases hpre with ⟨hx0, hx1, hd, hlen, _⟩
  subst a0 a1
  wp_steps
  dsimp only [writeMantissaLongMachCFG, List.getElem?_cons_zero]
  rw [show pl.atomAddr digitTableAtomId + BitVec.ofNat 64 0 = tbl from BitVec.add_zero _]
  wp_branch
  · intro hbr -- d < 2^32 -> Block 2
    have h32 : d < 2 ^ 32 := by
      have htn := congrArg BitVec.toNat (beq_iff_eq.mp hbr)
      simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)] at htn
      omega
    ipm goal apply by wm_blk2 tbl buf bs d off h32 hlen
    ipm frame!
  · intro hbr -- 2^32 ≤ d < 10^17 -> Block 1
    have hlo : 2 ^ 32 ≤ d := by
      by_cases h32 : d < 2 ^ 32
      · have h0 : BitVec.ofNat 64 d >>> 32 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega
        simp [h0] at hbr
      · omega
    ipm goal apply by wm_blk1 tbl buf bs d off hlo hd hlen
    ipm frame!

#derive_fn_specs sym "_RNvNtNtCsjwhwT8Uq2Ur_3ryu6pretty8mantissa19write_mantissa_long"
  from write_mantissa_long_atom_ok as write_mantissa_long_sym_ok

/-- Existential subsystem interface for `ryu::pretty::mantissa::write_mantissa_long`. -/
@[expose] def ryuWriteMantissaIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtom.id) where
  Ctx := writeMantissaCtx pl
  wm_ok := write_mantissa_long_atom_ok onExit pl

end CaseStudies.Ryu.Proofs.V2

end
