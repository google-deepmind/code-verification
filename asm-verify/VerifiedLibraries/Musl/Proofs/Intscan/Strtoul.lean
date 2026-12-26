/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Intscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Pure.StrtoInt

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.IntscanStrtoulV4
import VerifiedLibraries.Musl.Proofs.AtomTemplate

/-!
# Verified Stock Zig 0.17.1 `strtoul` (`VerifiedLibraries.Musl.Proofs.Intscan.Strtoul`)

Callee-parametric ProofLib V5 (`MidProg`) machine-code verification of stock Zig 0.17.1
`c.stdlib.strtoul` (`strtoulCanonAtom`, `140` insns, `16` B frame, `2` relocs to
`__errno_location`), aliased to `strtoul`, `strtoull`, `strtoumax`, `__strtoul_internal`,
`__strtoull_internal`, and `__strtoumax_internal`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.IntscanStrtoulV4

/-! ## 1. Specifications -/

public section

/-- Stack frame requirement in bytes for stock Zig 0.17.1 `c.stdlib.strtoul`. -/
@[expose] def strtoulStackNeed (errnoStack : Nat := 0) : Nat := 16 + errnoStack

/-- Contract for `strtoul(s, endptr, base)` over a NUL-terminated buffer `s ++ [0#8] ++ tail`
    at arbitrary fraction `dq : Dfrac`, supporting both `NULL` and non-null writable `endPtr`. -/
@[expose] def strtoulPaddedSpec (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s tail : List (BitVec 8)) (base : BitVec 32) (oldErrno : BitVec 32)
    (stackNeed : Nat := strtoulStackNeed) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ rb.x2.truncate 32 = base ∧
      0#8 ∉ s ∧ sPtr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗ Floatscan.optEndPtrPre endPtr ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
  post := fun _ rb' =>
    let res := strtoulPure (s ++ [0#8]) base
    ⌜rb'.x0 = res.val⌝ ∗ ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗
    Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)

/-- Contract for `strtoul(s, endptr, base)` over an exact NUL-terminated C string `s ++ [0#8]`. -/
@[expose] def strtoulSpec (dq : Dfrac) (sPtr endPtr tp : BitVec 64)
    (s : List (BitVec 8)) (base : BitVec 32) (oldErrno : BitVec 32)
    (stackNeed : Nat := strtoulStackNeed) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = endPtr ∧ rb.x2.truncate 32 = base ∧
      0#8 ∉ s ∧ sPtr.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dq (s ++ [0#8]) ∗ Floatscan.optEndPtrPre endPtr ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
  post := fun _ rb' =>
    let res := strtoulPure (s ++ [0#8]) base
    ⌜rb'.x0 = res.val⌝ ∗ ptsTo sPtr dq (s ++ [0#8]) ∗
    Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)

#derive_abi_frames strtoulPaddedSpec strtoulSpec

end

/-! ## 2. Pure Buffer & Bit-Level Helpers -/

private theorem buf_getElem_eq_bs_getD {s tail : List (BitVec 8)} {i : Nat} (hi : i ≤ s.length)
    (hLt : i < (s ++ [0#8] ++ tail).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) :
    (s ++ [0#8] ++ tail)[i]'hLt = (s ++ [0#8]).getD i 0#8 := by
  have hi' : i < (s ++ [0#8]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [List.getElem_append_left hi']; simp [List.getD, List.getElem?_eq_getElem hi']

private theorem bs_getD_self_len (s : List (BitVec 8)) : (s ++ [0#8]).getD s.length 0#8 = 0#8 := by
  simp [List.getD]

private theorem lt_of_bs_getD_ne_nul {s : List (BitVec 8)} {i : Nat}
    (hi : i ≤ s.length) (hne : (s ++ [0#8]).getD i 0#8 ≠ 0#8) : i < s.length :=
  (Nat.lt_or_eq_of_le hi).elim id fun h => False.elim (hne (h ▸ bs_getD_self_len s))

private theorem bv64_add_ofNat_k (p : BitVec 64) (n k : Nat) :
    p + BitVec.ofNat 64 n + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (n + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_sub_one (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n by
    rw [BitVec.ofNat_add]; bv_omega]

private theorem bv64_add_ofNat_sub_one' (p : BitVec 64) (n : Nat) :
    p + BitVec.ofNat 64 (n + 1) - 1#64 = p + BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 by rw [BitVec.ofNat_add]]; bv_omega

private theorem isAsciiSpace_eq_u32 (b : BitVec 8) :
    isAsciiSpace b = (BitVec.ult (b.zeroExtend 32 - 9#32) 5#32 || (b.zeroExtend 32 == 0x20#32)) := by
  revert b; decide +kernel

private theorem isX_eq_u32 (b : BitVec 8) :
    ((b ||| 0x20#8) == 0x78#8) =
      (((if BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
        b.zeroExtend 32) == 0x78#32) := by revert b; decide +kernel

private theorem isHexDigit_eq_u32 (b : BitVec 8) :
    isHexDigit b = (BitVec.ult (b.zeroExtend 32 - 0x30#32) 10#32 ||
      BitVec.ult ((b.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32) := by revert b; decide +kernel

private theorem base_zero_or_16_iff {base : BitVec 32} (hLe : base.toNat ≤ 36) :
    (base &&& 0xffffffef#32 == 0#32) = (base == 0#32 || base == 16#32) := by
  have hFin : ∀ n : Fin 37, (BitVec.ofNat 32 n.val &&& 0xffffffef#32 == 0#32) =
      (BitVec.ofNat 32 n.val == 0#32 || BitVec.ofNat 32 n.val == 16#32) := by decide +kernel
  simpa [show BitVec.ofNat 32 base.toNat = base by simp] using hFin ⟨base.toNat, by omega⟩

private theorem base_mask3f {n : Nat} (hn : n ≤ 36) :
    ((BitVec.ofNat 64 n).truncate 32 &&& 0x3f#32).zeroExtend 64 = BitVec.ofNat 64 n :=
  (by decide +kernel : ∀ k : Fin 37,
    ((BitVec.ofNat 64 k.val).truncate 32 &&& 0x3f#32).zeroExtend 64 = BitVec.ofNat 64 k.val) ⟨n, by omega⟩

private theorem base_trunc_zext {n : Nat} (hn : n ≤ 36) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n :=
  (by decide +kernel : ∀ k : Fin 37,
    ((BitVec.ofNat 64 k.val).truncate 32).zeroExtend 64 = BitVec.ofNat 64 k.val) ⟨n, by omega⟩

private theorem toNat_and_ff (x : BitVec 32) : (x &&& 0xff#32).toNat = (x.truncate 8).toNat := by
  simp only [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth,
    show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem ule_base_trunc8_iff {realBase : Nat} (hLe : realBase ≤ 36) (x : BitVec 32) :
    BitVec.ule ((BitVec.ofNat 64 realBase).truncate 32) (((x.zeroExtend 64).truncate 8).zeroExtend 32) =
      decide (realBase ≤ (x.truncate 8).toNat) := by
  rw [show (x.zeroExtend 64).truncate 8 = x.truncate 8 by bv_omega]; have hd := (x.truncate 8).isLt
  simp only [BitVec.ule, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 64), Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 8 < 2 ^ 32)]

private theorem ult_trunc8_base_iff {realBase : Nat} (hLe : realBase ≤ 36) (x : BitVec 32) :
    BitVec.ult ((x.truncate 8).zeroExtend 32) ((BitVec.ofNat 64 realBase).truncate 32) =
      decide ((x.truncate 8).toNat < realBase) := by
  have hd := (x.truncate 8).isLt
  simp only [BitVec.ult, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 64), Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 8 < 2 ^ 32)]

private theorem ule_base8_andff_iff {realBase : Nat} (hLe : realBase ≤ 36) (x : BitVec 32) :
    BitVec.ule (((BitVec.ofNat 64 realBase).truncate 8).zeroExtend 32) (x &&& 0xff#32) =
      decide (realBase ≤ (x.truncate 8).toNat) := by
  simp only [BitVec.ule, toNat_and_ff, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 64), Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32)]

private theorem ult_andff_base8_iff {realBase : Nat} (hLe : realBase ≤ 36) (x : BitVec 32) :
    BitVec.ult (x &&& 0xff#32) (((BitVec.ofNat 64 realBase).truncate 8).zeroExtend 32) =
      decide ((x.truncate 8).toNat < realBase) := by
  simp only [BitVec.ult, toNat_and_ff, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 64), Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : realBase < 2 ^ 32)]

private theorem trunc32_zext64_b8 (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by bv_omega

private theorem trunc8_zext64_toNat (x : BitVec 32) :
    ((x.zeroExtend 64).truncate 8).toNat = (x.truncate 8).toNat := congrArg BitVec.toNat (by bv_omega)

private theorem zext32_ne_const {b c : BitVec 8} (h : b ≠ c) : b.zeroExtend 32 ≠ c.zeroExtend 32 := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  have hEqNat := congrArg BitVec.toNat heq; have := b.isLt; have := c.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at hEqNat; omega

private theorem mulhU64_ne_zero_iff (acc : BitVec 64) {realBase : Nat} (hLe : realBase ≤ 36) :
    (0#64 != evalBinOp .mulhU .w64 acc (BitVec.ofNat 64 realBase)) =
      decide (acc.toNat * realBase ≥ 2 ^ 64) := by
  have hAcc := acc.isLt
  have hB : (BitVec.ofNat 64 realBase).toNat = realBase := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [evalBinOp, W.bits, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.zero_mod, hB]
  have hDiv : acc.toNat * realBase / 2 ^ 64 < 2 ^ 64 := by
    have : acc.toNat * realBase ≤ acc.toNat * 36 := Nat.mul_le_mul_left _ hLe
    omega
  rw [Nat.mod_eq_of_lt hDiv]; omega

private theorem ule_1a_of_ult {x : BitVec 32} (h : BitVec.ult x 0x1a#32 = true) :
    BitVec.ule 0x1a#32 x = false := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega

private theorem ule_1a_of_ult_false {x : BitVec 32} (h : BitVec.ult x 0x1a#32 = false) :
    BitVec.ule 0x1a#32 x = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢; omega

private theorem ult_9_of_ule {x : BitVec 32} (h : BitVec.ule x 9#32 = true) :
    BitVec.ult 9#32 x = false := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega

private theorem ult_9_of_ule_false {x : BitVec 32} (h : BitVec.ule x 9#32 = false) :
    BitVec.ult 9#32 x = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢; omega

private theorem charDigitVal?_of_dec (b : BitVec 8) (h : BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = true) :
    charDigitVal? b = some ((b.zeroExtend 32 - 0x30#32).truncate 8).toNat := by revert b h; decide +kernel

private theorem charDigitVal?_of_upper (b : BitVec 8)
    (h1 : BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = false)
    (h2 : BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 = true) :
    charDigitVal? b = some ((b.zeroExtend 32 - 0x37#32).truncate 8).toNat := by revert b h1 h2; decide +kernel

private theorem charDigitVal?_of_lower (b : BitVec 8)
    (h1 : BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = false)
    (h2 : BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 = false)
    (h3 : BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32 = true) :
    charDigitVal? b = some ((b.zeroExtend 32 - 0x57#32).truncate 8).toNat := by revert b h1 h2 h3; decide +kernel

private theorem charDigitVal?_none_of_other (b : BitVec 8)
    (h1 : BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = false)
    (h2 : BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 = false)
    (h3 : BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32 = false) :
    charDigitVal? b = none := by revert b h1 h2 h3; decide +kernel

private theorem charToDigit?_of_val_lt {b : BitVec 8} {base d : Nat}
    (hv : charDigitVal? b = some d) (h : d < base) : charToDigit? b base = some d := by
  simp [charToDigit?, hv, h]

private theorem charToDigit?_of_val_ge {b : BitVec 8} {base d : Nat}
    (hv : charDigitVal? b = some d) (h : ¬d < base) : charToDigit? b base = none := by
  simp [charToDigit?, hv, h]

private theorem charToDigit?_of_none {b : BitVec 8} {base : Nat} (hv : charDigitVal? b = none) :
    charToDigit? b base = none := by simp [charToDigit?, hv]

private theorem ptsTo_encodeLE_w64_eq (a v : BitVec 64) :
    ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := rfl

private theorem ptsTo_encodeLE_w32_eq (a : BitVec 64) (v : BitVec 32) :
    ptsTo a .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a .full v := rfl

private theorem veneers_of_remap {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hId : idMap canon.id = atom.id) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
  change pl.veneerAt (idMap canon.id) off = none; rw [hId]; exact hven off

/-! ## 3. Bundled `MidBlockCtx` & Exit Block Lemmas -/

private abbrev strtoulErrnoV4Spec (tp : BitVec 64) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 1 0 1
    (fun _ => tpidrOwn .discarded tp)
    (fun _ rs => match rs with | [r0] => tpidrOwn .discarded tp ∗ ⌜r0 = tp - 0xa4#64⌝ | _ => ⌜False⌝)

private structure StrtoulEnv where
  prog : MidProg
  ext : Arm64EnvCtx
  cfg : Arm64CallCfg
  onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop
  ab : AllocaId → BitVec 64
  dq : Dfrac
  sPtr : BitVec 64
  endPtr : BitVec 64
  tp : BitVec 64
  s : List (BitVec 8)
  tail : List (BitVec 8)
  oldErrno : BitVec 32
  hNoWrap : sPtr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64
  hProg0 : prog.fns 0 = none
  hErrnoCall : ext.calls 0 1 (strtoulErrnoV4Spec tp)

private abbrev StrtoulEnv.mem (E : StrtoulEnv) : SepProp :=
  ptsTo E.sPtr E.dq (E.s ++ [0#8] ++ E.tail) ∗ Floatscan.optEndPtrPre E.endPtr ∗
  tpidrOwn .discarded E.tp ∗ ptsToU32 (E.tp - 0xa4#64) .full E.oldErrno

private def StrtoulEnv.post (E : StrtoulEnv) (res : StrtoResult) : List Val → SepProp
  | [.int .w64 rv] =>
    ⌜rv = res.val⌝ ∗ ptsTo E.sPtr E.dq (E.s ++ [0#8] ++ E.tail) ∗
    Floatscan.optEndPtrPost E.endPtr (E.sPtr + BitVec.ofNat 64 res.consumed) ∗
    tpidrOwn .discarded E.tp ∗ ptsToU32 (E.tp - 0xa4#64) .full (res.errnoOpt.getD E.oldErrno)
  | _ => ⌜False⌝

private abbrev StrtoulEnv.ctx (E : StrtoulEnv) (res : StrtoResult) :
    MidBlockCtx arm64V4Arch .erased where
  prog := E.prog; ext := E.ext; cfg := E.cfg; onExit := E.onExit
  fn := strtoul_l2; ab := E.ab; post := E.post res

private theorem StrtoulEnv.hBufLen (E : StrtoulEnv) :
    (E.s ++ [0#8] ++ E.tail).length = E.s.length + 1 + E.tail.length := by
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- Blocks 14..16: invalid base (`EINVAL`, `*endptr = sPtr`, return `0`). -/
private theorem wp_blk14 (E : StrtoulEnv) :
    E.mem ⊢ (E.ctx ⟨0#64, 0, some errnoEinval⟩).wpBlk 14 [.int .w64 E.sPtr, .int .w64 E.endPtr] := by
  have _ := E.hProg0; have hErr := E.hErrnoCall
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  by_cases hp : E.endPtr = 0#64
  · prog_branch_true; prog_steps; prog_ext_call! hErr => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_some,
      errnoEinval]; rw [hp]; simp only [↓reduceIte]; rw [ptsTo_encodeLE_w32_eq]
    ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!
  · prog_branch_false; dsimp only [Floatscan.optEndPtrPre]; simp only [hp, ↓reduceIte]
    prog_steps; prog_ext_call! hErr => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPost, Option.getD_some, errnoEinval]
    simp only [hp, ↓reduceIte, BitVec.add_zero]; rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq]
    ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!

/-- Blocks 28..30: no valid digits (`*endptr = sPtr`, `errno` unchanged, return `0`). -/
private theorem wp_blk28 (E : StrtoulEnv) :
    E.mem ⊢ (E.ctx ⟨0#64, 0, none⟩).wpBlk 28 [.int .w64 E.sPtr, .int .w64 E.endPtr] := by
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  by_cases hp : E.endPtr = 0#64
  · prog_branch_true; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_none]
    rw [hp]; simp only [↓reduceIte]; ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!
  · prog_branch_false; dsimp only [Floatscan.optEndPtrPre]; simp only [hp, ↓reduceIte]
    prog_steps; dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPost, Option.getD_none]
    simp only [hp, ↓reduceIte, BitVec.add_zero]; rw [ptsTo_encodeLE_w64_eq]
    ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!

/-- Blocks 44..46: overflow (`ERANGE`, `*endptr = sPtr + (pos + 1)`, return `uint64Max`). -/
private theorem wp_blk44 (E : StrtoulEnv) (pos : Nat) :
    E.mem ⊢ (E.ctx ⟨uint64Max, pos + 1, some errnoErange⟩).wpBlk 44
      [.int .w64 E.endPtr, .int .w64 (E.sPtr + BitVec.ofNat 64 pos)] := by
  have _ := E.hProg0; have hErr := E.hErrnoCall
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  by_cases hp : E.endPtr = 0#64
  · prog_branch_true; prog_steps; prog_ext_call! hErr => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_some,
      errnoErange, uint64Max]; rw [hp]; simp only [↓reduceIte]; rw [ptsTo_encodeLE_w32_eq]
    ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!
  · prog_branch_false; dsimp only [Floatscan.optEndPtrPre]; simp only [hp, ↓reduceIte]
    prog_steps; prog_ext_call! hErr => r0
    ipm enter as [[hTp, pure hr0], hRest]; subst hr0; ipm exit; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPost, Option.getD_some, errnoErange, uint64Max]
    simp only [hp, ↓reduceIte]
    rw [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, bv64_add_ofNat_k E.sPtr pos 1]
    ipm enter; ipm goal split; · ipm goal pure; trivial
    · ipm frame!

/-- Blocks 47..49: normal return (`*endptr = sPtr + pos`, return `if neg then -acc else acc`). -/
private theorem wp_blk47 (E : StrtoulEnv) (pos : Nat) (neg : Bool) (acc : BitVec 64) :
    E.mem ⊢ (E.ctx ⟨if neg then 0#64 - acc else acc, pos, none⟩).wpBlk 47
      [.int .w64 E.endPtr, .int .w64 acc, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
       .int .w64 (if neg then 1#64 else 0#64)] := by
  have hNegRet : (if ((if neg then (1#64 : BitVec 64) else 0#64).truncate 32 == 0#32) = true
      then acc else -acc) = (if neg then 0#64 - acc else acc) := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte, BitVec.zero_sub]; rfl
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  by_cases hp : E.endPtr = 0#64
  · prog_branch_true; prog_steps
    dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPre, Floatscan.optEndPtrPost, Option.getD_none]
    rw [hp]; simp only [↓reduceIte]; ipm enter; ipm goal split; · ipm goal pure; exact hNegRet
    · ipm frame!
  · prog_branch_false; dsimp only [Floatscan.optEndPtrPre]; simp only [hp, ↓reduceIte]
    prog_steps; dsimp only [StrtoulEnv.post, Floatscan.optEndPtrPost, Option.getD_none]
    simp only [hp, ↓reduceIte]; rw [ptsTo_encodeLE_w64_eq]
    ipm enter; ipm goal split; · ipm goal pure; exact hNegRet
    · ipm frame!

/-! ## 4. Digit Accumulation Loop (Blocks 33..43) -/

private def digitLoopResult (s : List (BitVec 8)) (pos realBase : Nat) (neg : Bool)
    (acc : BitVec 64) : StrtoResult :=
  let r := zigParseDigitsU64 (s ++ [0#8]) pos realBase acc
  if r.1 then ⟨uint64Max, r.2.2, some errnoErange⟩
  else ⟨if neg then 0#64 - r.2.1 else r.2.1, r.2.2, none⟩

private theorem digitLoopResult_stop {s : List (BitVec 8)} {pos realBase : Nat} {neg : Bool}
    {acc : BitVec 64} (h : charToDigit? ((s ++ [0#8]).getD pos 0#8) realBase = none) :
    digitLoopResult s pos realBase neg acc = ⟨if neg then 0#64 - acc else acc, pos, none⟩ := by
  simp only [digitLoopResult, zigParseDigitsU64_stop h]; rfl

/-- Digit loop invariant covering both block 39 (`'0'..'9'`) and block 34 (other bytes). -/
private theorem wp_digit_dispatch (E : StrtoulEnv) (neg : Bool) (realBase : Nat)
    (hBaseLe : realBase ≤ 36) :
    ∀ (rem pos : Nat) (acc : BitVec 64),
      E.s.length - pos = rem → pos ≤ E.s.length →
      let b := (E.s ++ [0#8]).getD pos 0#8
      let c := E.ctx (digitLoopResult E.s pos realBase neg acc)
      let neg64 : BitVec 64 := if neg then 1#64 else 0#64
      let b64 : BitVec 64 := BitVec.ofNat 64 realBase
      E.mem ⊢
        if BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 then
          c.wpBlk 39 [.int .w64 E.endPtr, .int .w64 acc, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
            .int .w64 neg64, .int .w64 b64, .int .w64 b64,
            .int .w64 ((b.zeroExtend 32 - 0x30#32).zeroExtend 64)]
        else
          c.wpBlk 34 [.int .w64 E.endPtr, .int .w64 acc, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
            .int .w64 neg64, .int .w64 b64, .int .w64 b64, .int .w64 (b.zeroExtend 64)] := by
  have _ := E.hNoWrap; have _ := E.hBufLen
  intro rem
  induction rem with
  | zero =>
    intro pos acc hrem hpos
    have hposEq : pos = E.s.length := by omega
    subst hposEq; dsimp only
    have hb0 : (E.s ++ [0#8]).getD E.s.length 0#8 = 0#8 := bs_getD_self_len E.s
    rw [digitLoopResult_stop (by rw [hb0, charToDigit?_nul]), hb0]
    simp only [show BitVec.ule ((0#8 : BitVec 8).zeroExtend 32 - 0x30#32) 9#32 = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [StrtoulEnv.mem]; prog_steps_block; prog_branch_true; prog_steps_block; prog_branch_true
    exact wp_blk47 E E.s.length neg acc
  | succ rem ih =>
    intro pos acc hrem hpos; dsimp only
    let b := (E.s ++ [0#8]).getD pos 0#8
    have step40 : ∀ (d64 : BitVec 64) (d : Nat),
        (d64.truncate 8).toNat = d → charToDigit? b realBase = some d →
        E.mem ⊢ (E.ctx (digitLoopResult E.s pos realBase neg acc)).wpBlk 40
          [.int .w64 E.endPtr, .int .w64 acc, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
           .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 realBase),
           .int .w64 (BitVec.ofNat 64 realBase), .int .w64 d64] := by
      intro d64 d hdEq hcd
      have hd64 : (d64.truncate 8).zeroExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq; have := (d64.truncate 8).isLt
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdEq]
      dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [mulhU64_ne_zero_iff acc hBaseLe]
      by_cases hMulOvf : acc.toNat * realBase ≥ 2 ^ 64
      · have : decide (acc.toNat * realBase ≥ 2 ^ 64) = true := by simp [hMulOvf]
        prog_branch_true
        rw [show digitLoopResult E.s pos realBase neg acc = ⟨uint64Max, pos + 1, some errnoErange⟩ by
          simp only [digitLoopResult, zigParseDigitsU64_mul_ovf hcd hMulOvf]; rfl]
        exact wp_blk44 E pos
      · have hMulOk : acc.toNat * realBase < 2 ^ 64 := by omega
        have : decide (acc.toNat * realBase ≥ 2 ^ 64) = false := by simp [hMulOvf]
        prog_branch_false; prog_steps_block; rw [hd64]
        have hdLt64 : (BitVec.ofNat 64 d).toNat = d := by
          have := charToDigit?_lt_36 hcd; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hAddOvf : (acc * BitVec.ofNat 64 realBase).toNat + d ≥ 2 ^ 64
        · have : decide (2 ^ 64 ≤ (acc * BitVec.ofNat 64 realBase).toNat + (BitVec.ofNat 64 d).toNat) = true := by
            rw [hdLt64, decide_eq_true_eq]; exact hAddOvf
          prog_branch_true
          rw [show digitLoopResult E.s pos realBase neg acc = ⟨uint64Max, pos + 1, some errnoErange⟩ by
            simp only [digitLoopResult, zigParseDigitsU64_add_ovf hcd hMulOk hAddOvf]; rfl]
          exact wp_blk44 E pos
        · have hAddOk : (acc * BitVec.ofNat 64 realBase).toNat + d < 2 ^ 64 := by omega
          have : decide (2 ^ 64 ≤ (acc * BitVec.ofNat 64 realBase).toNat + (BitVec.ofNat 64 d).toNat) = false := by
            rw [hdLt64, decide_eq_false_iff_not]; omega
          prog_branch_false
          have hPosLt : pos < E.s.length := lt_of_bs_getD_ne_nul hpos fun h0 => by
            rw [show b = 0#8 from h0, charToDigit?_nul] at hcd; cases hcd
          rw [show digitLoopResult E.s pos realBase neg acc =
              digitLoopResult E.s (pos + 1) realBase neg (acc * BitVec.ofNat 64 realBase + BitVec.ofNat 64 d) by
            simp only [digitLoopResult, zigParseDigitsU64_step hcd hMulOk hAddOk]]
          prog_enter; prog_pure_n 2; rw [bv64_add_ofNat_k E.sPtr pos 1]; prog_steps_block
          rw [buf_getElem_eq_bs_getD (by omega)]
          have hRec := ih (pos + 1) (acc * BitVec.ofNat 64 realBase + BitVec.ofNat 64 d) (by omega) (by omega)
          dsimp only at hRec
          by_cases hDec' : BitVec.ule (((E.s ++ [0#8]).getD (pos + 1) 0#8).zeroExtend 32 - 0x30#32) 9#32 = true
          · have := ult_9_of_ule hDec'
            prog_branch_false; prog_steps_block; simp only [hDec', ↓reduceIte] at hRec; exact hRec
          · have hDecF : BitVec.ule (((E.s ++ [0#8]).getD (pos + 1) 0#8).zeroExtend 32 - 0x30#32) 9#32 = false :=
              Bool.eq_false_iff.mpr hDec'
            have := ult_9_of_ule_false hDecF
            prog_branch_true; simp only [hDecF, Bool.false_eq_true, ↓reduceIte] at hRec; exact hRec
    have go39 : ∀ (x : BitVec 32), charDigitVal? b = some (x.truncate 8).toNat →
        E.mem ⊢ (E.ctx (digitLoopResult E.s pos realBase neg acc)).wpBlk 39
          [.int .w64 E.endPtr, .int .w64 acc, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
           .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 realBase),
           .int .w64 (BitVec.ofNat 64 realBase), .int .w64 (x.zeroExtend 64)] := by
      intro x hv; let d := (x.truncate 8).toNat
      dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [ule_base_trunc8_iff hBaseLe]
      by_cases hLtB : d < realBase
      · have : decide (realBase ≤ d) = false := by simp [show ¬(realBase ≤ d) by omega]
        prog_branch_false; exact step40 _ d (trunc8_zext64_toNat _) (charToDigit?_of_val_lt hv hLtB)
      · have : decide (realBase ≤ d) = true := by simp [show realBase ≤ d by omega]
        prog_branch_true; rw [digitLoopResult_stop (charToDigit?_of_val_ge hv hLtB)]; exact wp_blk47 E pos neg acc
    by_cases hDec : BitVec.ule (((E.s ++ [0#8]).getD pos 0#8).zeroExtend 32 - 0x30#32) 9#32 = true
    · simp only [hDec, ↓reduceIte]; exact go39 _ (charDigitVal?_of_dec b hDec)
    · have hDecF : BitVec.ule (((E.s ++ [0#8]).getD pos 0#8).zeroExtend 32 - 0x30#32) 9#32 = false :=
        Bool.eq_false_iff.mpr hDec
      simp only [hDecF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [trunc32_zext64_b8]
      by_cases hUp : BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 = true
      · have := ule_1a_of_ult hUp; prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
        exact go39 _ (charDigitVal?_of_upper b hDecF hUp)
      · have hUpF : BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 = false := Bool.eq_false_iff.mpr hUp
        have := ule_1a_of_ult_false hUpF; prog_branch_true; prog_steps_block; rw [trunc32_zext64_b8]
        by_cases hLo : BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32 = true
        · have := ule_1a_of_ult hLo; prog_branch_false; prog_steps_block
          rw [trunc32_zext64_b8, ult_trunc8_base_iff hBaseLe]
          let d := ((b.zeroExtend 32 - 0x57#32).truncate 8).toNat
          have hv := charDigitVal?_of_lower b hDecF hUpF hLo
          by_cases hLtB : d < realBase
          · have : decide (d < realBase) = true := by simp [hLtB]
            prog_branch_true; exact step40 _ d (trunc8_zext64_toNat _) (charToDigit?_of_val_lt hv hLtB)
          · have : decide (d < realBase) = false := by simp [hLtB]
            prog_branch_false; prog_steps_block
            rw [digitLoopResult_stop (charToDigit?_of_val_ge hv hLtB)]; exact wp_blk47 E pos neg acc
        · have hLoF : BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32 = false := Bool.eq_false_iff.mpr hLo
          have := ule_1a_of_ult_false hLoF; prog_branch_true
          rw [digitLoopResult_stop (charToDigit?_of_none (charDigitVal?_none_of_other b hDecF hUpF hLoF))]
          exact wp_blk47 E pos neg acc

/-- Block 33: digit loop entry (`acc := 0`, load first digit, dispatch to `wp_digit_dispatch`). -/
private theorem wp_blk33 (E : StrtoulEnv) (pos : Nat) (hpos : pos ≤ E.s.length)
    (neg : Bool) (realBase : Nat) (hBaseLe : realBase ≤ 36) :
    E.mem ⊢ (E.ctx (digitLoopResult E.s pos realBase neg 0#64)).wpBlk 33
      [.int .w64 E.endPtr, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
       .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 realBase)] := by
  have _ := E.hNoWrap; have _ := E.hBufLen
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  rw [base_mask3f hBaseLe, base_trunc_zext hBaseLe, buf_getElem_eq_bs_getD hpos]
  have hDisp := wp_digit_dispatch E neg realBase hBaseLe (E.s.length - pos) pos 0#64 rfl hpos
  dsimp only at hDisp
  by_cases hDec : BitVec.ule (((E.s ++ [0#8]).getD pos 0#8).zeroExtend 32 - 0x30#32) 9#32 = true
  · prog_branch_true; simp only [hDec, ↓reduceIte] at hDisp; exact hDisp
  · have hDecF : BitVec.ule (((E.s ++ [0#8]).getD pos 0#8).zeroExtend 32 - 0x30#32) 9#32 = false :=
      Bool.eq_false_iff.mpr hDec
    prog_branch_false; simp only [hDecF, Bool.false_eq_true, ↓reduceIte] at hDisp; exact hDisp

/-! ## 5. Base Prefix, Sign, Whitespace Loop, & Entry (Blocks 0..32) -/

private def afterSignResult (s : List (BitVec 8)) (base : BitVec 32)
    (pos : Nat) (neg : Bool) : StrtoResult :=
  let bs := s ++ [0#8]
  if bs.getD pos 0#8 == 0x30#8 then
    if (base == 0#32 || base == 16#32) && ((bs.getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit (bs.getD (pos + 2) 0#8) then digitLoopResult s (pos + 2) 16 neg 0#64
    else if base == 0#32 then digitLoopResult s pos 8 neg 0#64
    else digitLoopResult s pos base.toNat neg 0#64
  else
    let realBase := if base == 0#32 then 10 else base.toNat
    if (charToDigit? (bs.getD pos 0#8) realBase).isNone then ⟨0#64, 0, none⟩
    else digitLoopResult s pos realBase neg 0#64

/-- Blocks 18..23, 31..32: leading `'0'` (`0x`/`0X` hex prefix, octal if `base = 0`, else `base`). -/
private theorem wp_blk18 (E : StrtoulEnv) (base64 : BitVec 64)
    (hBaseOk : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (pos : Nat) (hpos : pos ≤ E.s.length) (neg : Bool)
    (hc0 : (E.s ++ [0#8]).getD pos 0#8 = 0x30#8) :
    E.mem ⊢ (E.ctx (afterSignResult E.s (base64.truncate 32) pos neg)).wpBlk 18
      [.int .w64 E.endPtr, .int .w64 base64, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
       .int .w64 (if neg then 1#64 else 0#64)] := by
  have _ := E.hNoWrap; have _ := E.hBufLen
  let base := base64.truncate 32
  have hBaseLe : base.toNat ≤ 36 := hBaseOk.1
  have hBaseZext : base.zeroExtend 64 = BitVec.ofNat 64 base.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hPosLt : pos < E.s.length := lt_of_bs_getD_ne_nul hpos (by rw [hc0]; decide)
  have hFallback : ∀ (hHexF : ((base == 0#32 || base == 16#32) &&
      (((E.s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
      isHexDigit ((E.s ++ [0#8]).getD (pos + 2) 0#8)) = false),
      E.mem ⊢ (E.ctx (afterSignResult E.s base pos neg)).wpBlk 22
        [.int .w64 E.endPtr, .int .w64 base64, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
         .int .w64 (if neg then 1#64 else 0#64)] := by
    intro hHexF; dsimp only [StrtoulEnv.mem]; prog_steps_block
    by_cases hb0 : base = 0#32
    · prog_branch_true; prog_steps_block; prog_steps_block
      have hRes : afterSignResult E.s base pos neg = digitLoopResult E.s pos 8 neg 0#64 := by
        simp only [afterSignResult, hc0, beq_self_eq_true, ↓reduceIte, hHexF, Bool.false_eq_true]
        simp only [hb0, beq_self_eq_true, ↓reduceIte]
      rw [hRes]; exact wp_blk33 E pos hpos neg 8 (by omega)
    · prog_branch_false; prog_steps_block
      have hRes : afterSignResult E.s base pos neg = digitLoopResult E.s pos base.toNat neg 0#64 := by
        simp only [afterSignResult, hc0, beq_self_eq_true, ↓reduceIte, hHexF, Bool.false_eq_true]
        simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      rw [hRes, hBaseZext]; exact wp_blk33 E pos hpos neg base.toNat hBaseLe
  dsimp only [StrtoulEnv.mem]; prog_steps_block
  by_cases h016 : (base == 0#32 || base == 16#32) = true
  · have : (base &&& 0xffffffef#32 != 0#32) = false := by
      simp [beq_iff_eq.mp (by rw [base_zero_or_16_iff hBaseLe]; exact h016)]
    prog_branch_false; prog_enter; prog_pure_n 2; rw [bv64_add_ofNat_k E.sPtr pos 1]
    prog_steps_block; rw [buf_getElem_eq_bs_getD (by omega)]
    let c1 := (E.s ++ [0#8]).getD (pos + 1) 0#8
    by_cases hX : (((E.s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) = true
    · have hX32 : (((if BitVec.ult (c1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          c1.zeroExtend 32) == 0x78#32) = true := by rw [← isX_eq_u32]; exact hX
      have : (((if BitVec.ult (c1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          c1.zeroExtend 32) != 0x78#32) = false := by simp [beq_iff_eq.mp hX32]
      prog_branch_false
      have hPos1Lt : pos + 1 < E.s.length := lt_of_bs_getD_ne_nul (by omega) fun h0 => by
        rw [h0] at hX; simp at hX
      prog_enter; prog_pure_n 4; rw [bv64_add_ofNat_k E.sPtr pos 2]
      prog_steps_block; rw [buf_getElem_eq_bs_getD (by omega)]
      let c2 := (E.s ++ [0#8]).getD (pos + 2) 0#8
      by_cases hDec2 : BitVec.ult (c2.zeroExtend 32 - 0x30#32) 10#32 = true
      · prog_branch_true
        have hHex2 : isHexDigit ((E.s ++ [0#8]).getD (pos + 2) 0#8) = true := by rw [isHexDigit_eq_u32, hDec2]; rfl
        have hRes : afterSignResult E.s base pos neg = digitLoopResult E.s (pos + 2) 16 neg 0#64 := by
          simp only [afterSignResult, hc0, beq_self_eq_true, ↓reduceIte, h016, hX, hHex2, Bool.and_self]
        rw [hRes]; exact wp_blk33 E (pos + 2) (by omega) neg 16 (by omega)
      · have hDec2F : BitVec.ult (c2.zeroExtend 32 - 0x30#32) 10#32 = false := Bool.eq_false_iff.mpr hDec2
        prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
        by_cases hHexA : BitVec.ult ((c2.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32 = true
        · prog_branch_true
          have hHex2 : isHexDigit ((E.s ++ [0#8]).getD (pos + 2) 0#8) = true := by
            rw [isHexDigit_eq_u32, hHexA, Bool.or_true]
          have hRes : afterSignResult E.s base pos neg = digitLoopResult E.s (pos + 2) 16 neg 0#64 := by
            simp only [afterSignResult, hc0, beq_self_eq_true, ↓reduceIte, h016, hX, hHex2, Bool.and_self]
          rw [hRes]; exact wp_blk33 E (pos + 2) (by omega) neg 16 (by omega)
        · have hHexAF : BitVec.ult ((c2.zeroExtend 32 &&& 0xffffffdf#32) - 0x41#32) 6#32 = false :=
            Bool.eq_false_iff.mpr hHexA
          prog_branch_false
          have hHex2F : isHexDigit ((E.s ++ [0#8]).getD (pos + 2) 0#8) = false := by
            rw [isHexDigit_eq_u32, hDec2F, hHexAF]; rfl
          exact hFallback (by simp only [hHex2F, Bool.and_false])
    · have hXF : (((E.s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) = false := Bool.eq_false_iff.mpr hX
      have hX32F : (((if BitVec.ult (c1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          c1.zeroExtend 32) == 0x78#32) = false := by rw [← isX_eq_u32]; exact hXF
      have : (((if BitVec.ult (c1.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
          c1.zeroExtend 32) != 0x78#32) = true := by simp only [bne_iff_ne]; intro heq; simp [heq] at hX32F
      prog_branch_true; exact hFallback (by simp only [hXF, Bool.and_false, Bool.false_and])
  · have h016F : (base == 0#32 || base == 16#32) = false := Bool.eq_false_iff.mpr h016
    have hAnd0F : (base &&& 0xffffffef#32 == 0#32) = false := by rw [base_zero_or_16_iff hBaseLe]; exact h016F
    have : (base &&& 0xffffffef#32 != 0#32) = true := by simp only [bne_iff_ne]; intro heq; simp [heq] at hAnd0F
    prog_branch_true; prog_steps_block
    have hb0Ne : base ≠ 0#32 := fun h => by simp [h] at h016F
    have hRes : afterSignResult E.s base pos neg = digitLoopResult E.s pos base.toNat neg 0#64 := by
      unfold afterSignResult
      simp only [hc0, beq_self_eq_true, ↓reduceIte, h016F, Bool.false_and, Bool.false_eq_true]
      simp only [beq_false_of_ne hb0Ne, Bool.false_eq_true, ↓reduceIte]
    rw [hRes, hBaseZext]; exact wp_blk33 E pos hpos neg base.toNat hBaseLe

/-- Blocks 9..13, 26..27: non-`'0'` first byte (`c0 ≠ '0'`); validates at least one digit. -/
private theorem wp_blk9 (E : StrtoulEnv) (base64 : BitVec 64)
    (hBaseOk : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (pos : Nat) (hpos : pos ≤ E.s.length) (neg : Bool)
    (hc0 : (E.s ++ [0#8]).getD pos 0#8 ≠ 0x30#8) :
    E.mem ⊢ (E.ctx (afterSignResult E.s (base64.truncate 32) pos neg)).wpBlk 9
      [.int .w64 E.sPtr, .int .w64 E.endPtr, .int .w64 base64,
       .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
       .int .w64 (((E.s ++ [0#8]).getD pos 0#8).zeroExtend 64),
       .int .w64 (if neg then 1#64 else 0#64),
       .int .w64 ((((E.s ++ [0#8]).getD pos 0#8).zeroExtend 32 - 0x30#32).zeroExtend 64)] := by
  let base := base64.truncate 32
  have hBaseLe : base.toNat ≤ 36 := hBaseOk.1; have hBaseNe1 : base.toNat ≠ 1 := hBaseOk.2
  let c0 := (E.s ++ [0#8]).getD pos 0#8
  let rbNat := if base == 0#32 then 10 else base.toNat
  have hRbBounds : 2 ≤ rbNat ∧ rbNat ≤ 36 := by
    dsimp only [rbNat]; split; · omega
    · rename_i hne
      have : base.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (by apply BitVec.eq_of_toNat_eq; simpa using h))
      omega
  have hRbVal : (if base == 0#32 then (10#32 : BitVec 32) else base).zeroExtend 64 = BitVec.ofNat 64 rbNat := by
    dsimp only [rbNat]; split; · decide
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show afterSignResult E.s base pos neg =
      if (charToDigit? c0 rbNat).isNone then ⟨0#64, 0, none⟩ else digitLoopResult E.s pos rbNat neg 0#64 by
    simp only [afterSignResult, beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte, rbNat, c0]]
  have go13 : (charToDigit? c0 rbNat).isNone = false →
      E.mem ⊢ (E.ctx (if (charToDigit? c0 rbNat).isNone then ⟨0#64, 0, none⟩
        else digitLoopResult E.s pos rbNat neg 0#64)).wpBlk 13
        [.int .w64 E.endPtr, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
         .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 rbNat)] := by
    intro hSome; simp only [hSome, Bool.false_eq_true, ↓reduceIte]
    dsimp only [StrtoulEnv.mem]; prog_steps_block; prog_steps_block; rw [base_mask3f hRbBounds.2]
    exact wp_blk33 E pos hpos neg rbNat hRbBounds.2
  have go12 : ∀ (d32 : BitVec 32), charDigitVal? c0 = some (d32.truncate 8).toNat →
      E.mem ⊢ (E.ctx (if (charToDigit? c0 rbNat).isNone then ⟨0#64, 0, none⟩
        else digitLoopResult E.s pos rbNat neg 0#64)).wpBlk 12
        [.int .w64 E.sPtr, .int .w64 E.endPtr, .int .w64 (E.sPtr + BitVec.ofNat 64 pos),
         .int .w64 (if neg then 1#64 else 0#64), .int .w64 (d32.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 rbNat)] := by
    intro d32 hv; let d := (d32.truncate 8).toNat
    dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [ule_base8_andff_iff hRbBounds.2]
    by_cases hLtB : d < rbNat
    · have : decide (rbNat ≤ d) = false := by simp [show ¬(rbNat ≤ d) by omega]
      prog_branch_false; exact go13 (by rw [charToDigit?_of_val_lt hv hLtB]; rfl)
    · have : decide (rbNat ≤ d) = true := by simp [show rbNat ≤ d by omega]
      prog_branch_true
      simp only [charToDigit?_of_val_ge hv hLtB, Option.isNone_none, ↓reduceIte]; exact wp_blk28 E
  dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [hRbVal]
  by_cases hDec : BitVec.ule (c0.zeroExtend 32 - 0x30#32) 9#32 = true
  · prog_branch_true; exact go12 _ (charDigitVal?_of_dec c0 hDec)
  · have hDecF : BitVec.ule (c0.zeroExtend 32 - 0x30#32) 9#32 = false := Bool.eq_false_iff.mpr hDec
    prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
    by_cases hUp : BitVec.ult (c0.zeroExtend 32 - 0x41#32) 0x1a#32 = true
    · have := ule_1a_of_ult hUp; prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
      exact go12 _ (charDigitVal?_of_upper c0 hDecF hUp)
    · have hUpF : BitVec.ult (c0.zeroExtend 32 - 0x41#32) 0x1a#32 = false := Bool.eq_false_iff.mpr hUp
      have := ule_1a_of_ult_false hUpF; prog_branch_true; prog_steps_block; rw [trunc32_zext64_b8]
      by_cases hLo : BitVec.ult (c0.zeroExtend 32 - 0x61#32) 0x1a#32 = true
      · have := ule_1a_of_ult hLo; prog_branch_false; prog_steps_block
        rw [trunc32_zext64_b8, ult_andff_base8_iff hRbBounds.2]
        let d := ((c0.zeroExtend 32 - 0x57#32).truncate 8).toNat
        have hv := charDigitVal?_of_lower c0 hDecF hUpF hLo
        by_cases hLtB : d < rbNat
        · have : decide (d < rbNat) = true := by simp [hLtB]
          prog_branch_true; exact go13 (by rw [charToDigit?_of_val_lt hv hLtB]; rfl)
        · have : decide (d < rbNat) = false := by simp [hLtB]
          prog_branch_false
          simp only [charToDigit?_of_val_ge hv hLtB, Option.isNone_none, ↓reduceIte]; exact wp_blk28 E
      · have hLoF : BitVec.ult (c0.zeroExtend 32 - 0x61#32) 0x1a#32 = false := Bool.eq_false_iff.mpr hLo
        have := ule_1a_of_ult_false hLoF; prog_branch_true
        simp only [charToDigit?_of_none (charDigitVal?_none_of_other c0 hDecF hUpF hLoF),
          Option.isNone_none, ↓reduceIte]; exact wp_blk28 E

private theorem strtoulPure_eq_afterSign_aux (s : List (BitVec 8)) (base : BitVec 32)
    (op : Option (Bool × Nat × Nat)) (pos : Nat) (neg : Bool)
    (hOp : op = let bs := s ++ [0#8]
      if bs.getD pos 0#8 == 0x30#8 then
        if (base == 0#32 || base == 16#32) && ((bs.getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
            isHexDigit (bs.getD (pos + 2) 0#8) then some (neg, 16, pos + 2)
        else if base == 0#32 then some (neg, 8, pos) else some (neg, base.toNat, pos)
      else if (charToDigit? (bs.getD pos 0#8) (if base == 0#32 then 10 else base.toNat)).isNone then none
      else some (neg, if base == 0#32 then 10 else base.toNat, pos)) :
    (if hp : op.isSome then
      let t := op.get hp; let r := zigParseDigitsU64 (s ++ [0#8]) t.2.2 t.2.1 0#64
      if r.1 then ⟨uint64Max, r.2.2, some errnoErange⟩
      else ⟨if t.1 then 0#64 - r.2.1 else r.2.1, r.2.2, none⟩
     else ⟨0#64, 0, none⟩) = afterSignResult s base pos neg := by
  subst hOp; unfold afterSignResult digitLoopResult
  by_cases hc : ((s ++ [0#8]).getD pos 0#8 == 0x30#8) = true
  · simp only [hc, ↓reduceIte]
    by_cases hh : ((base == 0#32 || base == 16#32) &&
        (((s ++ [0#8]).getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit ((s ++ [0#8]).getD (pos + 2) 0#8)) = true
    · simp only [hh, ↓reduceIte, Option.isSome_some, ↓reduceDIte, Option.get_some]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : (base == 0#32) = true <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, ↓reduceDIte, Option.get_some]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : (charToDigit? ((s ++ [0#8]).getD pos 0#8)
        (if base == 0#32 then 10 else base.toNat)).isNone = true <;>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some,
        ↓reduceDIte, Option.get_some]

private theorem strtoulPure_eq_afterSign (s : List (BitVec 8)) (base : BitVec 32)
    (hBaseOk : base.toNat ≤ 36 ∧ base.toNat ≠ 1) :
    let bs := s ++ [0#8]; let pos0 := skipSpaces bs 0; let b0 := bs.getD pos0 0#8
    strtoulPure bs base =
      afterSignResult s base (if b0 == 0x2d#8 || b0 == 0x2b#8 then pos0 + 1 else pos0) (b0 == 0x2d#8) := by
  have hInv : (base.toNat > 36 || base.toNat == 1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
  unfold strtoulPure; simp only [hInv, Bool.false_eq_true, ↓reduceIte]
  exact strtoulPure_eq_afterSign_aux s base (parseDigitPrefix (s ++ [0#8]) base) _ _ rfl

/-- Blocks 6..8, 17, 24..25: sign check (`+`, `-`, or unsigned). -/
private theorem wp_blk6 (E : StrtoulEnv) (base64 : BitVec 64)
    (hBaseOk : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1)
    (pos0 : Nat) (hpos0 : pos0 ≤ E.s.length) (hPos0Eq : skipSpaces (E.s ++ [0#8]) 0 = pos0) :
    E.mem ⊢ (E.ctx (strtoulPure (E.s ++ [0#8]) (base64.truncate 32))).wpBlk 6
      [.int .w64 E.sPtr, .int .w64 E.endPtr, .int .w64 base64,
       .int .w64 (E.sPtr + BitVec.ofNat 64 (pos0 + 1)),
       .int .w64 (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 64)] := by
  have _ := E.hNoWrap; have _ := E.hBufLen
  rw [strtoulPure_eq_afterSign E.s (base64.truncate 32) hBaseOk, hPos0Eq]
  dsimp only [StrtoulEnv.mem]; prog_steps_block; rw [trunc32_zext64_b8]
  by_cases hPlus : (E.s ++ [0#8]).getD pos0 0#8 = 0x2b#8
  · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 == 0x2b#32) = true := by rw [hPlus]; decide
    prog_branch_true
    have hPos0Lt : pos0 < E.s.length := lt_of_bs_getD_ne_nul hpos0 (by rw [hPlus]; decide)
    prog_steps_block; rw [buf_getElem_eq_bs_getD (by omega), hPlus]
    simp only [show (0x2b#8 == 0x2d#8) = false by decide, show (0x2b#8 == 0x2b#8) = true by decide,
      Bool.false_or, ↓reduceIte]
    by_cases hc0 : (E.s ++ [0#8]).getD (pos0 + 1) 0#8 = 0x30#8
    · have : (((E.s ++ [0#8]).getD (pos0 + 1) 0#8).zeroExtend 32 != 0x30#32) = false := by rw [hc0]; decide
      prog_branch_false; exact wp_blk18 E base64 hBaseOk (pos0 + 1) (by omega) false hc0
    · have : (((E.s ++ [0#8]).getD (pos0 + 1) 0#8).zeroExtend 32 != 0x30#32) = true := by
        simp only [bne_iff_ne]; exact zext32_ne_const hc0
      prog_branch_true; exact wp_blk9 E base64 hBaseOk (pos0 + 1) (by omega) false hc0
  · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 == 0x2b#32) = false := by
      simp only [beq_eq_false_iff_ne]; exact zext32_ne_const hPlus
    prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
    by_cases hMinus : (E.s ++ [0#8]).getD pos0 0#8 = 0x2d#8
    · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 != 0x2d#32) = false := by rw [hMinus]; decide
      prog_branch_false
      have hPos0Lt : pos0 < E.s.length := lt_of_bs_getD_ne_nul hpos0 (by rw [hMinus]; decide)
      prog_steps_block; rw [buf_getElem_eq_bs_getD (by omega), hMinus]
      simp only [show (0x2d#8 == 0x2d#8) = true by decide, Bool.true_or, ↓reduceIte]
      by_cases hc0 : (E.s ++ [0#8]).getD (pos0 + 1) 0#8 = 0x30#8
      · have : (((E.s ++ [0#8]).getD (pos0 + 1) 0#8).zeroExtend 32 == 0x30#32) = true := by rw [hc0]; decide
        prog_branch_true; exact wp_blk18 E base64 hBaseOk (pos0 + 1) (by omega) true hc0
      · have : (((E.s ++ [0#8]).getD (pos0 + 1) 0#8).zeroExtend 32 == 0x30#32) = false := by
          simp only [beq_eq_false_iff_ne]; exact zext32_ne_const hc0
        prog_branch_false; exact wp_blk9 E base64 hBaseOk (pos0 + 1) (by omega) true hc0
    · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 != 0x2d#32) = true := by
        simp only [bne_iff_ne]; exact zext32_ne_const hMinus
      prog_branch_true; prog_steps_block; rw [trunc32_zext64_b8, bv64_add_ofNat_sub_one']
      simp only [beq_false_of_ne hMinus, beq_false_of_ne hPlus, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hc0 : (E.s ++ [0#8]).getD pos0 0#8 = 0x30#8
      · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 == 0x30#32) = true := by rw [hc0]; decide
        prog_branch_true; exact wp_blk18 E base64 hBaseOk pos0 hpos0 false hc0
      · have : (((E.s ++ [0#8]).getD pos0 0#8).zeroExtend 32 == 0x30#32) = false := by
          simp only [beq_eq_false_iff_ne]; exact zext32_ne_const hc0
        prog_branch_false; prog_steps_block; exact wp_blk9 E base64 hBaseOk pos0 hpos0 false hc0

/-- Blocks 3..5: ASCII whitespace skipping loop. -/
private theorem wp_blk4 (E : StrtoulEnv) (base64 : BitVec 64)
    (hBaseOk : (base64.truncate 32).toNat ≤ 36 ∧ (base64.truncate 32).toNat ≠ 1) :
    ∀ (rem pos : Nat), E.s.length - pos = rem → pos ≤ E.s.length →
      skipSpaces (E.s ++ [0#8]) 0 = skipSpaces (E.s ++ [0#8]) pos →
      E.mem ⊢ (E.ctx (strtoulPure (E.s ++ [0#8]) (base64.truncate 32))).wpBlk 4
        [.int .w64 E.sPtr, .int .w64 E.endPtr, .int .w64 base64,
         .int .w64 (E.sPtr + BitVec.ofNat 64 (pos + 1))] := by
  have _ := E.hNoWrap; have _ := E.hBufLen
  intro rem
  induction rem with
  | zero =>
    intro pos hrem hpos hSkipEq
    have hposEq : pos = E.s.length := by omega
    subst hposEq
    have hb0 : (E.s ++ [0#8]).getD E.s.length 0#8 = 0#8 := bs_getD_self_len E.s
    have hStop : skipSpaces (E.s ++ [0#8]) E.s.length = E.s.length :=
      skipSpaces_step_stop (by rw [hb0, isAsciiSpace_nul])
    dsimp only [StrtoulEnv.mem]; prog_enter; prog_pure_n 2; rw [bv64_add_ofNat_sub_one]
    prog_steps_block; rw [buf_getElem_eq_bs_getD (Nat.le_refl _), hb0]
    prog_branch_false; prog_steps_block; prog_branch_false
    have hBk := wp_blk6 E base64 hBaseOk E.s.length (Nat.le_refl _) (by rw [hSkipEq, hStop])
    rw [hb0] at hBk; exact hBk
  | succ rem ih =>
    intro pos hrem hpos hSkipEq; let b := (E.s ++ [0#8]).getD pos 0#8
    dsimp only [StrtoulEnv.mem]; prog_enter; prog_pure_n 2; rw [bv64_add_ofNat_sub_one]
    prog_steps_block; rw [buf_getElem_eq_bs_getD hpos]
    by_cases hCtrl : BitVec.ult (b.zeroExtend 32 - 9#32) 5#32 = true
    · prog_branch_true; prog_steps_block; rw [bv64_add_ofNat_k E.sPtr (pos + 1) 1]
      have hSp : isAsciiSpace b = true := by rw [isAsciiSpace_eq_u32, hCtrl]; rfl
      have hPosLt : pos < E.s.length := lt_of_bs_getD_ne_nul hpos fun h0 => by
        rw [show b = 0#8 from h0, isAsciiSpace_nul] at hSp; exact Bool.false_ne_true hSp
      exact ih (pos + 1) (by omega) (by omega) (by rw [hSkipEq, skipSpaces_step_space hSp])
    · have hCtrlF : BitVec.ult (b.zeroExtend 32 - 9#32) 5#32 = false := Bool.eq_false_iff.mpr hCtrl
      prog_branch_false; prog_steps_block; rw [trunc32_zext64_b8]
      by_cases hSp20 : (b.zeroExtend 32 == 0x20#32) = true
      · prog_branch_true; prog_steps_block; rw [bv64_add_ofNat_k E.sPtr (pos + 1) 1]
        have hSp : isAsciiSpace b = true := by rw [isAsciiSpace_eq_u32, hSp20, Bool.or_true]
        have hPosLt : pos < E.s.length := lt_of_bs_getD_ne_nul hpos fun h0 => by
          rw [show b = 0#8 from h0, isAsciiSpace_nul] at hSp; exact Bool.false_ne_true hSp
        exact ih (pos + 1) (by omega) (by omega) (by rw [hSkipEq, skipSpaces_step_space hSp])
      · have hSp20F : (b.zeroExtend 32 == 0x20#32) = false := Bool.eq_false_iff.mpr hSp20
        prog_branch_false
        have hNotSp : isAsciiSpace b = false := by rw [isAsciiSpace_eq_u32, hCtrlF, hSp20F]; rfl
        exact wp_blk6 E base64 hBaseOk pos hpos (by rw [hSkipEq, skipSpaces_step_stop hNotSp])

/-- Entry (Block 0): validates `base`, skips spaces, and parses sign/prefix/digits. -/
private theorem wp_entry (E : StrtoulEnv) (base64 : BitVec 64) :
    E.mem ⊢ (E.ctx (strtoulPure (E.s ++ [0#8]) (base64.truncate 32))).wpBlk 0
      [.int .w64 E.sPtr, .int .w64 E.endPtr, .int .w64 base64] := by
  let base := base64.truncate 32
  prog_steps_block
  by_cases hGt : base.toNat > 36
  · have : BitVec.ult 0x24#32 base = true := by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    prog_branch_true
    rw [show strtoulPure (E.s ++ [0#8]) base = ⟨0#64, 0, some errnoEinval⟩ by unfold strtoulPure; simp [hGt]]
    exact wp_blk14 E
  · have hLe : base.toNat ≤ 36 := by omega
    have : BitVec.ult 0x24#32 base = false := by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    prog_branch_false; prog_steps_block
    by_cases hEq1 : base = 1#32
    · prog_branch_true
      rw [show strtoulPure (E.s ++ [0#8]) base = ⟨0#64, 0, some errnoEinval⟩ by unfold strtoulPure; simp [hEq1]]
      exact wp_blk14 E
    · prog_branch_false; prog_steps_block
      have hNe1 : base.toNat ≠ 1 := fun h => hEq1 (by apply BitVec.eq_of_toNat_eq; simpa using h)
      exact wp_blk4 E base64 ⟨hLe, hNe1⟩ E.s.length 0 (Nat.sub_zero _) (Nat.zero_le _) rfl

/-! ## 6. Public Callee-Parametric Machine Theorems -/

public section

/-- Callee-parametric ProofLib V5 verification of stock Zig 0.17.1 `c.stdlib.strtoul` over any
    matching `CodeAtom` and caller-supplied `__errno_location` contract (padded buffer). -/
theorem strtoulPadded_of_callee_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32) {errnoStack : Nat}
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx
      { errnoLocationSpec tp with stackNeed := errnoStack } .sysv)
    (hMatch : matchesStrtoul atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoulPaddedSpec dq sPtr endPtr tp s tail base oldErrno (strtoulStackNeed errnoStack))
      .sysv := by
  let idMap := strtoulIdMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hIdCode : idMap strtoulCanonAtom.id = atom.id := by
    change idMap strtoulCanonId = atom.id; simp [idMap, strtoulIdMap]
  have hCode' : ctx ⊢ CodeAtomLoaded strtoulCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strtoulCanonAtom pl' := veneers_of_remap hIdCode hven
  let errnoCallee : Arm64ExtCallee onExit ctx strtoul_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk (ccTable := strtoul_ccTable) 0 1 0 1 (pl'.symAddr "__errno_location")
      (fun _ => tpidrOwn .discarded tp)
      (fun _ rs => match rs with | [r0] => tpidrOwn .discarded tp ∗ ⌜r0 = tp - 0xa4#64⌝ | _ => ⌜False⌝)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hErrno
  let preFn : List (BitVec 64) → SepProp := fun xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = sPtr ∧ x1 = endPtr ∧ x2.truncate 32 = base ∧
        0#8 ∉ s ∧ sPtr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗ Floatscan.optEndPtrPre endPtr ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      let res := strtoulPure (s ++ [0#8]) base
      ⌜r0 = res.val⌝ ∗ ptsTo sPtr dq (s ++ [0#8] ++ tail) ∗
      Floatscan.optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 res.consumed) ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno)
    | _ => ⌜False⌝
  have hRaw : AbiCallOk onExit (pl'.atomAddr strtoulCanonAtom.id) ctx
      (strtoulPaddedSpec dq sPtr endPtr tp s tail base oldErrno (strtoulStackNeed errnoStack))
      .sysv :=
    abiCallOk_of_midFn_ext (ccTable := strtoul_ccTable) 1 0 3 1 strtoul_l2 [errnoCallee]
      (strtoulStackNeed errnoStack) preFn postFn
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (fun envCtx _ _ _ hEnvCalls =>
        strtoul_lowerSoundWith onExit pl' ctx envCtx errnoStack
          (fun d => Arm64ExtCallee.stackOf 1 (strtoulStackNeed errnoStack) [errnoCallee] d.sym)
          hCode' hVen'
          (by intro d hd; simp only [strtoul_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              subst hd; exact Nat.le_refl errnoStack)
          (Arm64ExtCallee.lowerCallsBridge (pl := pl') (calleesDesc := strtoul_hints.callees)
            hEnvCalls (by
              intro d hd; simp only [strtoul_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              subst hd; exact ⟨rfl, rfl, LinkPlacement.resolveTarget_sym_zero pl' "__errno_location" false⟩)))
      (fun xs hLen => by
        match xs, hLen with
        | [x0, x1, x2], _ =>
          dsimp only [preFn]
          ipm enter as [_, [pure hPre, hBuf, hEnd, hTp, hErr]]
          rcases hPre with ⟨rfl, rfl, rfl, _, hNoWrap⟩
          ipm exit; prog_inline; intro ab _
          let E : StrtoulEnv := {
            prog := Arm64ExtCallee.progOf 1 0 strtoul_l2
              (FrameChunksAbLayout strtoul_hints.frameSize strtoul_hints.chunks)
            ext := Arm64ExtCallee.envCtxOf 1 (pl'.atomAddr strtoulCanonAtom.id) [errnoCallee]
            cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o, ab := ab
            dq := dq, sPtr := x0, endPtr := x1, tp := tp, s := s, tail := tail, oldErrno := oldErrno
            hNoWrap := hNoWrap, hProg0 := rfl, hErrnoCall := Arm64EnvCtx.withCall_self _ 0 1 _ }
          have hPostImp : ∀ rs, E.post (strtoulPure (s ++ [0#8]) (x2.truncate 32)) rs ⊢
              matchGprList 1 rs (postFn [x0, x1, x2]) := fun rs => by
            match rs with
            | [.int .w64 _] => exact Entails.refl _
            | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
            | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ =>
              dsimp only [StrtoulEnv.post]; exact pure_elim False.elim
          refine Entails.trans ?_ (Entails.trans (wp_entry E x2) (wpBlockTerm_mono_sep hPostImp hPostImp))
          dsimp only [StrtoulEnv.mem]; sep_perm)
      (hNodup := by simp) (hSelfNotIn := by simp [errnoCallee, Arm64ExtCallee.ofAbiCallOk])
  have hAddr : pl'.atomAddr strtoulCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap strtoulCanonAtom.id) = pl.atomAddr atom.id; rw [hIdCode]
  rw [hAddr] at hRaw; exact hRaw

/-- Callee-parametric ProofLib V5 verification of stock Zig 0.17.1 `c.stdlib.strtoul` over an exact
    NUL-terminated C string `s ++ [0#8]`. -/
theorem strtoul_of_callee_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32) {errnoStack : Nat}
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx
      { errnoLocationSpec tp with stackNeed := errnoStack } .sysv)
    (hMatch : matchesStrtoul atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno (strtoulStackNeed errnoStack)) .sysv :=
  AbiCallOk.conseq (spec := strtoulPaddedSpec dq sPtr endPtr tp s [] base oldErrno
      (strtoulStackNeed errnoStack))
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [strtoulSpec, strtoulPaddedSpec]
      simp only [List.append_nil, List.length_nil, Nat.add_zero]; exact Entails.refl _)
    (fun _ _ => by
      dsimp only [strtoulSpec, strtoulPaddedSpec]; simp only [List.append_nil]; exact Entails.refl _)
    (strtoulPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s [] base oldErrno
      hErrno hMatch)

/-- Symbol-addressed wrapper for `strtoulPadded_of_callee_codeAtom_ok`, covering any alias symbol
    (`"strtoul"`, `"strtoull"`, `"strtoumax"`, `"__strtoul_internal"`, `"__strtoull_internal"`,
    `"__strtoumax_internal"`). -/
theorem strtoulPadded_of_callee_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (symName : String) (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s tail : List (BitVec 8))
    (base oldErrno : BitVec 32) {errnoStack : Nat}
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx
      { errnoLocationSpec tp with stackNeed := errnoStack } .sysv)
    (hMatch : matchesStrtoul atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoulPaddedSpec dq sPtr endPtr tp s tail base oldErrno (strtoulStackNeed errnoStack))
      .sysv := by
  rw [hSym]
  exact strtoulPadded_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s tail base oldErrno
    hErrno hMatch

/-- Symbol-addressed wrapper for `strtoul_of_callee_codeAtom_ok`, covering any alias symbol
    (`"strtoul"`, `"strtoull"`, `"strtoumax"`, `"__strtoul_internal"`, `"__strtoull_internal"`,
    `"__strtoumax_internal"`). -/
theorem strtoul_of_callee_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (symName : String) (hSym : pl.symAddr symName = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (dq : Dfrac) (sPtr endPtr tp : BitVec 64) (s : List (BitVec 8))
    (base oldErrno : BitVec 32) {errnoStack : Nat}
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx
      { errnoLocationSpec tp with stackNeed := errnoStack } .sysv)
    (hMatch : matchesStrtoul atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (strtoulSpec dq sPtr endPtr tp s base oldErrno (strtoulStackNeed errnoStack)) .sysv := by
  rw [hSym]
  exact strtoul_of_callee_codeAtom_ok atom hcode hven dq sPtr endPtr tp s base oldErrno
    hErrno hMatch

end

end VerifiedLibraries.Musl.Intscan
