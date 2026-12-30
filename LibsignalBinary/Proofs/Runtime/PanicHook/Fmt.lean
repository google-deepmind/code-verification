/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralSigned
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.PhV5U32DisplayDecomp
import GeneratedLean.VDec.PhV5AdapterStderrDecomp
import GeneratedLean.VDec.PhV5AdapterCursorDecomp

/-!
# PanicHook Formatting Atoms (`LibsignalBinary.Proofs.Runtime.PanicHook.Fmt`)

Clean-room ProofLib V5 (`MidProg` + `Arm64AbiLowerSoundTermNoTpidrWith`) verification of:

1. `<u32 as core::fmt::Display>::fmt`
2. `<std::io::default_write_fmt::Adapter<Stderr> as core::fmt::Write>::write_str`
3. `<std::io::default_write_fmt::Adapter<Cursor<&mut [u8]>> as core::fmt::Write>::write_str`

The linked string-formatting cluster (`Formatter::pad`, `<str as Display>::fmt`,
`<&str as Display>::fmt`) lives in `LibsignalBinary.Proofs.Runtime.PanicHook.FmtPad`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHook.Fmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded ptsTo ptsToU64 ptsToU32 ptsToUninit stderrStream emp
  sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  pure_elim bupd_intro)
open AtomSep.ABI.V2 (AtomVeneersLoaded)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec syscallErrThreshold)
open VerifiedLibraries.RustStd (FmtWriteVtable fmtWriteStrSpec formatterBytes
  fmtArgSpec defaultFmtFlags padIntegralUnpaddedSpec pad_integral_unpadded_atom_ok)
open VerifiedLibraries.RustStd.Pure (decDigitsLut digitAscii twoDigitsAscii fourDigitsAscii
  div_100_magic decDigitsLut_length decDigitsLut_odd decDigitsLut_pair
  formatDecimalNat_lt_10 formatDecimalNat_10_to_99 formatDecimalNat_100_to_999
  formatDecimalNat_ge_1000 formatDecimalNat_length_pos formatDecimalNat_length_le_pow)
open ProofLib.V4 (Val SymId CallConvId CallConv CallConvTable V4CallSpec)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch remapV4Fn wpProgCall_enter)
open ProofLib.Arm64.V5 (arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  arm64NoTpidrWith_mono_stackNeed arm64NoTpidrWith_remapSyms aapcs64GprVals)
open GeneratedLean.VDec.PhV5U32DisplayDecomp (phU32Display_l1 phU32Display_l2 phU32Display_hints
  phU32Display_ccTable phU32Display_ccEntries phU32Display_lowerSoundWith)
open GeneratedLean.VDec.PhV5AdapterStderrDecomp (phAdapterStderr_l1 phAdapterStderr_l2
  phAdapterStderr_hints phAdapterStderr_ccTable phAdapterStderr_ccEntries
  phAdapterStderr_lowerSoundWith)
open GeneratedLean.VDec.PhV5AdapterCursorDecomp (phAdapterCursor_l1 phAdapterCursor_l2
  phAdapterCursor_hints phAdapterCursor_ccTable phAdapterCursor_ccEntries
  phAdapterCursor_lowerSoundWith)

/-! ## 1. Public Specifications -/

/-- Specialized `fmtArgSpec` for append-only `List (BitVec 8)` `FmtWriteVtable`s. -/
@[expose] def fmtBytesArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64)
    (s : List (BitVec 8)) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
      ⌜(failed = false → s' = s ++ argBytes) ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtBytesArgSpec

/-- Any `fmtArgSpec` contract on an append-only byte-stream `FmtWriteVtable` entails
`fmtBytesArgSpec`. -/
theorem fmtBytesArgSpec_of_fmtArgSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (vt : FmtWriteVtable onExit ctx (List (BitVec 8)))
    (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (valPtr fmtPtr dataPtr : BitVec 64) (s : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx
      (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit entry ctx
      (fmtBytesArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s) := by
  refine hok.conseq (by dsimp [fmtArgSpec, fmtBytesArgSpec]; exact Nat.le_refl _)
    (fun _ => by dsimp only [fmtArgSpec, fmtBytesArgSpec]; exact Entails.refl _) (fun _ rb' => ?_)
  dsimp only [fmtArgSpec, fmtBytesArgSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_elim fun failed => sepExists_elim fun s' =>
      pure_sepConj_elim_left fun ⟨hw, hr⟩ => ?_))
  refine Entails.trans ?_ (sepExists_intro _ failed)
  refine Entails.trans ?_ (sepExists_intro _ s')
  exact pure_sepConj_intro_left ⟨fun hf => by subst hf; exact happend s argBytes s' hw, hr⟩
    (Entails.refl _)

/-- Callee contract for `core::fmt::Formatter::pad_integral` invoked by `<u32 as Display>::fmt`. -/
@[expose] def u32PadCallSpec (extraStack : Nat) (fmtPtr digitsPtr : BitVec 64)
    (digits : List (BitVec 8)) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := extraStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧ rb.x5 = BitVec.ofNat 64 digits.length ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗ ptsTo digitsPtr .full digits ∗ fmtPre
  post := fun _ rb' => ptsTo digitsPtr .full digits ∗ fmtPost rb'.x0

#derive_abi_frames u32PadCallSpec

/-- Generic `<u32 as Display>::fmt` contract parameterized by `Formatter` pre/post resources. -/
@[expose] def u32DisplayCoreSpec (extraStack : Nat) (valPtr : BitVec 64) (vdq : Dfrac)
    (v : BitVec 32) (fmtPtr : BitVec 64) (fmtPre : SepProp)
    (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 32 + extraStack
  pre := fun rb => ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ fmtPre
  post := fun _ rb' => ptsToU32 valPtr vdq v ∗ fmtPost rb'.x0

#derive_abi_frames u32DisplayCoreSpec

/-- Contract for `std::sys::stdio::unix::Stderr::write_all` writing `bs` to `stderrStream`. -/
@[expose] def unixStderrWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsTo bufPtr dq bs ∗ stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)

#derive_abi_frames unixStderrWriteAllSpec

/-- `FmtWriteVtable` receiver predicate for `Adapter<Stderr>`. -/
@[expose] def stderrRecv (_dataPtr : BitVec 64) (errBytes : List (BitVec 8))
    (failed : Bool) : SepProp :=
  ⌜failed = false⌝ ∗ stderrStream errBytes

/-- `FmtWriteVtable` receiver predicate for `Adapter<Cursor<&mut [u8]>>` backed by a 512-byte
buffer at `bufPtr`, writing static `WriteZero` error tag `errPtr` on overflow. -/
@[expose] def cursorRecv (errPtr cursorPtr bufPtr dataPtr : BitVec 64)
    (written : List (BitVec 8)) (failed : Bool) : SepProp :=
  if failed then
    ptsToU64 dataPtr .full cursorPtr ∗ ptsToU64 (dataPtr + 8#64) .full errPtr ∗
    ptsToUninit cursorPtr 24 ∗ ptsToUninit bufPtr 512
  else
    ⌜written.length ≤ 512 ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 16 ≤ 2 ^ 64 ∧
      cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64⌝ ∗
    ptsToU64 dataPtr .full cursorPtr ∗ ptsToU64 (dataPtr + 8#64) .full 0#64 ∗
    ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
    ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 written.length) ∗
    ptsTo bufPtr .full written ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (512 - written.length)

/-! ## 2. Private Helpers -/

private theorem resolveTarget_zero (pl : LinkPlacement) (t : AtomSep.ObjLink.TargetRef) :
    pl.resolveTarget t 0 = pl.targetBase t := by
  dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget]
  exact BitVec.add_zero _

private theorem resolveTarget_zero_atom (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem ptsTo_length_le_userVa (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜bs.length ≤ Arm64.USER_VA_LIMIT⌝ := by
  cases bs with
  | nil => exact AtomSep.pure_intro (Nat.zero_le _)
  | cons b rest =>
    refine Entails.trans (AtomSep.ptsTo_va_bound (List.cons_ne_nil b rest))
      (pure_elim fun h => AtomSep.pure_intro (by omega))

/-! ## 3. `<u32 as core::fmt::Display>::fmt` -/

abbrev u32DispAtom :=
  LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom

abbrev decLutAtom :=
  LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

/-- Exactness of the `u32` division-by-10000 magic multiplier `0xd1b71759` shifted right by 45. -/
theorem div_10000_u32_magic {n : Nat} (hn : n < 2 ^ 32) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 := by
  omega

private theorem ptsTo_slice_discarded {addr : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr .discarded bs ⊢ ptsTo (addr + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h2 := (List.take_append_drop len (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [← h2]; exact (List.take_append_drop off bs).symm
  have ht1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have ht2 : ((bs.drop off).take len).length = len := List.length_take_of_le (by simp; omega)
  rw [show ptsTo addr .discarded bs = ptsTo addr .discarded (bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)))
      from by rw [← hsplit],
    AtomSep.ptsTo_append (by simp [ht1, ht2]; omega), ht1,
    AtomSep.ptsTo_append (by simp [ht2]; omega), ht2]
  sep_cancel

private theorem decDigitsLut_slice2 {lutPtr : BitVec 64} {k : Nat} (hk : k < 100) :
    ptsTo lutPtr .discarded decDigitsLut ⊢
      ptsTo (lutPtr + BitVec.ofNat 64 (2 * k)) .discarded [digitAscii (k / 10), digitAscii (k % 10)] := by
  have h := ptsTo_slice_discarded (addr := lutPtr) (bs := decDigitsLut) (off := 2 * k) (len := 2)
    (by rw [decDigitsLut_length]; omega) (by rw [decDigitsLut_length]; omega)
  rwa [decDigitsLut_pair hk] at h

private theorem decDigitsLut_slice2_pair {lutPtr : BitVec 64} {k1 k2 : Nat}
    (hk1 : k1 < 100) (hk2 : k2 < 100) :
    ptsTo lutPtr .discarded decDigitsLut ⊢
      ptsTo (lutPtr + BitVec.ofNat 64 (2 * k1)) .discarded [digitAscii (k1 / 10), digitAscii (k1 % 10)] ∗
      ptsTo (lutPtr + BitVec.ofNat 64 (2 * k2)) .discarded [digitAscii (k2 / 10), digitAscii (k2 % 10)] :=
  Entails.trans (AtomSep.extract_pers (decDigitsLut_slice2 hk1))
    (sepConj_mono_right _ (decDigitsLut_slice2 hk2))

private theorem decDigitsLut_slice1 {lutPtr : BitVec 64} {d : Nat} (hd : d < 10) :
    ptsTo lutPtr .discarded decDigitsLut ⊢
      ptsTo (lutPtr + BitVec.ofNat 64 (2 * d + 1)) .discarded [digitAscii d] := by
  have h := ptsTo_slice_discarded (addr := lutPtr) (bs := decDigitsLut) (off := 2 * d + 1) (len := 1)
    (by rw [decDigitsLut_length]; omega) (by rw [decDigitsLut_length]; omega)
  have hdrop : (decDigitsLut.drop (2 * d + 1)).take 1 = [digitAscii d] := by
    have hlt : 2 * d + 1 < decDigitsLut.length := by rw [decDigitsLut_length]; omega
    have hget : decDigitsLut[2 * d + 1]'hlt = digitAscii d := by
      have ho := decDigitsLut_odd (k := d) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at ho
      rw [Nat.mod_eq_of_lt hd] at ho; exact ho
    rw [List.drop_eq_getElem_cons hlt]; simp [hget]
  rwa [hdrop] at h

private theorem encode16_decode16 (b0 b1 : BitVec 8) :
    Val.encodeLE .w16 (Val.decodeLE .w16 [b0, b1]) = [b0, b1] := by
  simp only [Val.encodeLE, Val.decodeLE, Val.asInt, leBytes16, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.cons.injEq, and_true]
  exact ⟨by bv_solve, by bv_solve⟩

private theorem u32_sub_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]; omega

private theorem u32_add_add_ofNat (base : BitVec 64) {a b c : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (h : a + b = c) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]; omega

private theorem u32_trunc32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem u32_zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem u32_lut_off_u16 {n : Nat} (hn : n < 100) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) &&& 65535#64) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) &&& 65535#64).toNat = n := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : n < 2 ^ 16)]
  rw [BitVec.toNat_shiftLeft, hand, Nat.shiftLeft_eq]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

private theorem u32_dst_off (base : BitVec 64) {pos k : Nat}
    (hp : pos ≤ 10) (hk : k ≤ 10) (hle : 10 - k ≤ pos) :
    (base + (BitVec.ofNat 64 pos - 10#64)) + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (pos - (10 - k)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : pos - (10 - k) < 2 ^ 64)]; omega

private theorem matchGprList_one_elim {f : List (BitVec 64) → SepProp} {P Q : SepProp}
    {rets : List Val} (h : ∀ r0 : BitVec 64, rets = [.int .w64 r0] → (f [r0] ∗ P) ⊢ Q) :
    (matchGprList 1 rets f ∗ P) ⊢ Q := by
  rcases rets with _ | ⟨v0, _ | _⟩
  · dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w r0 => cases w with
      | w64 => exact h r0 rfl
      | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
    | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w _ => cases w <;> (dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim)
    | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left False.elim

private theorem div100_bitvec_eq {r : Nat} (hr : r < 10000) :
    ((BitVec.ofNat 32 r >>> 2 &&& 16383#32) * 5243#32) >>> 17 = BitVec.ofNat 32 (r / 100) := by
  apply BitVec.eq_of_toNat_eq
  have hr4 : (BitVec.ofNat 32 r >>> 2 &&& 16383#32).toNat = r / 4 := by
    have hsh : (BitVec.ofNat 32 r >>> 2).toNat = r / 4 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 32)]
    rw [BitVec.toNat_and, show (16383#32 : BitVec 32).toNat = 2 ^ 14 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : (BitVec.ofNat 32 r >>> 2).toNat < 2 ^ 14), hsh]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hr4]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32)]
  change (r / 4 * 5243 % 2 ^ 32) / 131072 = r / 100
  rw [Nat.mod_eq_of_lt (by omega : r / 4 * 5243 < 2 ^ 32)]; exact div_100_magic hr

private theorem mod100_bitvec_eq {r : Nat} (hr : r < 10000) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 100#32 = BitVec.ofNat 32 (r % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : (r / 100) * 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r % 100 < 2 ^ 32)]; omega

private theorem div10000_bitvec_eq {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n * 3518437209#64) >>> 45 = BitVec.ofNat 64 (n / 10000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 64)]
  change (n * 0xd1b71759 % 2 ^ 64) / 2 ^ 45 = n / 10000
  rw [Nat.mod_eq_of_lt (by omega : n * 0xd1b71759 < 2 ^ 64)]; exact div_10000_u32_magic hn

private theorem mod10000_bitvec_eq {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n / 10000 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : (n / 10000) * 10000 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 32)]; omega

private def u32SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decLutAtom.id
  | 1 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
  | 2 => pl.atomAddr u32DispAtom.id
  | _ => 0#64

private def u32StackOf (extraStack : Nat) : SymId → Nat | 1 => extraStack | _ => 32 + extraStack

private def u32PadAnyPtrSpec (extraStack : Nat) (fmtPtr : BitVec 64)
    (digits : List (BitVec 8)) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := extraStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3 = 0#64 ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧ rb.x4.toNat + digits.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x4 .full digits ∗ fmtPre
  post := fun rb rb' => ptsTo rb.x4 .full digits ∗ fmtPost rb'.x0

/-- Atom-level V5 verification of `<u32 as core::fmt::Display>::fmt` parameterized over any
`pad_integral` contract. -/
theorem u32_display_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr : BitVec 64)
    (extraStack : Nat) (fmtPre : SepProp) (fmtPost : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded u32DispAtom pl) (hven : ctx ⊢ AtomVeneersLoaded u32DispAtom pl)
    (hlut : ctx ⊢ ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut)
    (hpad : ∀ (digitsPtr : BitVec 64) (digits : List (BitVec 8)),
      digits = formatDecimalNat v.toNat → digits.length ≤ 10 →
      AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
        (u32PadCallSpec extraStack fmtPtr digitsPtr digits fmtPre fmtPost)) :
    AbiCallOk onExit (pl.atomAddr u32DispAtom.id) ctx
      (u32DisplayCoreSpec extraStack valPtr vdq v fmtPtr fmtPre fmtPost) := by
  let digits := formatDecimalNat v.toNat
  have hdig_len_pos : 1 ≤ digits.length := formatDecimalNat_length_pos v.toNat
  have hdig_len_le : digits.length ≤ 10 :=
    formatDecimalNat_length_le_pow 10 v.toNat (by omega) (by have := v.isLt; omega)
  have hPadAny : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (u32PadAnyPtrSpec extraStack fmtPtr digits fmtPre fmtPost) := by
    intro rb0 cap hsp hcap
    dsimp only [u32PadAnyPtrSpec] at hcap ⊢
    have hk := hpad rb0.x4 digits rfl hdig_len_le rb0 cap hsp hcap
    dsimp only [u32PadCallSpec] at hk
    refine hk.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun ⟨h0, h1, h3, h5, hbnd⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h3, rfl, h5, hbnd⟩ (Entails.refl _))))) (fun _ => Entails.refl _)
  let u32Mf : ProofLib.Core.V5.MidFn :=
    { fn := phU32Display_l2, cc := 0,
      abPred := FrameChunksAbLayout phU32Display_hints.frameSize phU32Display_hints.chunks }
  let padPreFn : List (BitVec 64) → SepProp := fun xs => match xs with
    | [b0, b1, _, b3, b4, b5] =>
      ⌜b0 = fmtPtr ∧ b1.truncate 32 = 1#32 ∧ b3 = 0#64 ∧
        b5 = BitVec.ofNat 64 digits.length ∧ b4.toNat + digits.length ≤ 2 ^ 64⌝ ∗
      ptsTo b4 .full digits ∗ fmtPre
    | _ => ⌜False⌝
  let padPostFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs => match xs, rs with
    | [_, _, _, _, b4, _], [r0] => ptsTo b4 .full digits ∗ fmtPost r0
    | _, _ => ⌜False⌝
  let u32Ext : ProofLib.Arm64.V4.Arm64EnvCtx :=
    (ProofLib.Arm64.V4.Arm64EnvCtx.empty (u32SymAddr pl) phU32Display_ccTable).withCall 1 1
      (mkV4GprSpec 1 6 1 padPreFn padPostFn)
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx u32Ext (u32StackOf extraStack) :=
    arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 6) (nRets := 1)
      (arm64ExtSound_empty (u32SymAddr pl) phU32Display_ccTable (u32StackOf extraStack))
      rfl (Nat.le_refl _) (preFn := padPreFn) (postFn := padPostFn)
      (fun rb => by dsimp [padPreFn, u32PadAnyPtrSpec, aapcs64GprVals]; exact Entails.refl _)
      (fun rb rb' => by dsimp [padPostFn, u32PadAnyPtrSpec, aapcs64GprVals]; exact Entails.refl _)
      hPadAny
  have hLinked := arm64ProgLinked_add (sym := 2) (mf := u32Mf)
    (arm64ProgLinked_empty hExt) rfl
    fun envCtx hSym hInd hConv hEnv => by
      have hL := phU32Display_lowerSoundWith onExit pl ctx envCtx
        extraStack (fun _ => extraStack) hcode hven (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hLk hSig hCall => by
          simp only [phU32Display_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          have hcc : calleeCc = aapcs64CallConv 6 1 0 0 false := by
            dsimp [phU32Display_ccTable, phU32Display_ccEntries] at hLk; cases hLk; rfl
          subst hcc
          refine ⟨rfl, ?_⟩
          rw [resolveTarget_zero]
          exact hEnv 1 1 (aapcs64CallConv 6 1 0 0 false) sig spec rfl hSig hCall)
        (fun desc hmem => by
          simp only [phU32Display_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem
          rw [hSym, resolveTarget_zero_atom]; rfl)
      exact arm64NoTpidrWith_mono_stackNeed
        (by change 32 + extraStack ≤ 32 + extraStack; exact Nat.le_refl _) hL
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1] => ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗ ptsToU32 valPtr vdq v ∗ fmtPre
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ptsToU32 valPtr vdq v ∗ fmtPost r0
      | _ => ⌜False⌝)
    (fun rb => by dsimp [u32DisplayCoreSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [u32DisplayCoreSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      dsimp only
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, ha1⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ ptsToU32 a0 vdq v ∗ fmtPre)) ?_
      refine Entails.trans (sepConj_mono_left _ hlut) ?_
      refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => ?_
      have hAlloca : ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic phU32Display_l2.allocas ab =
          (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
      rw [hAlloca]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗ ptsToU32 a0 vdq v ∗ fmtPre) ∗
        (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp)) ⊢ _
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗
            ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗
            ptsToU32 a0 vdq v ∗ fmtPre)) ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      have hab_split : ptsToUninit (ab 0) 16 =
          (ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) 10) := by
        rw [← AtomSep.ptsToUninit_add (m := 6) (n := 10) (by omega)]
      refine Entails.trans (sepConj_mono_left _ (by rw [hab_split]; exact Entails.refl _)) ?_
      let u32Post : List Val → SepProp := fun rets =>
        AtomSep.bupd
          ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
            matchGprList 1 rets fun rs => match rs with
              | [r0] => ptsToU32 a0 vdq v ∗ fmtPost r0
              | _ => ⌜False⌝)
      let wpBlk : ProofLib.V4.BlockId → List Val → SepProp :=
        ProofLib.V4.wpBlockTerm
          (progArch arm64V4Arch .erased (MidProg.empty.add 2 u32Mf)
            u32Ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased u32Ext { tlsBase := 0#64 } phU32Display_l2 ab u32Post u32Post (fun o _ => onExit o)
      have hfn : u32Mf.fn = phU32Display_l2 := rfl
      rw [hfn]
      dsimp only [List.map]
      prog_enter
      -- Let's prove blocks 10, 7-9, 6, 2 cleanly bottom-up!
      let bufSt (pos : Nat) (suf : List (BitVec 8)) : SepProp :=
        ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) pos ∗
          ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf ∗
          ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗ ptsToU32 a0 vdq v ∗ fmtPre
      -- Helper 1: Block 10 (`pad_integral` call + reclaim `ab 0` 16B)
      have hBlk10 : ∀ (pos : Nat), pos + digits.length = 10 →
          bufSt pos digits ⊢ wpBlk 10 [.int .w64 a1, .int .w64 (BitVec.ofNat 64 pos)] := by
        intro pos hpos
        dsimp only [bufSt]
        prog_enter; prog_steps_block
        have hlen_sub : 10#64 - BitVec.ofNat 64 pos = BitVec.ofNat 64 digits.length := by
          rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl,
              u32_sub_ofNat (by omega) (by omega)]; congr 1; omega
        have hdig_bnd : ((ab 0 + 6#64) + BitVec.ofNat 64 pos).toNat + digits.length ≤ 2 ^ 64 := by
          have : ((ab 0 + 6#64) + BitVec.ofNat 64 pos).toNat = (ab 0).toNat + 6 + pos := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hlen_sub]
        prog_ext_call! => _
        intro rets
        dsimp only [mkV4GprSpec, matchGprList]
        refine matchGprList_one_elim (rets := rets) fun r0 hr => ?_
        subst hr
        dsimp only [padPostFn, List.reverse, List.reverseAux, List.append]
        prog_steps_block
        have hrec : (ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) pos ∗
            ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full digits) ⊢ |==> ptsToUninit (ab 0) 16 := by
          refine Entails.trans (AtomSep.bupd_sep_pair (bupd_intro _) (AtomSep.bupd_sep_pair (bupd_intro _)
            (AtomSep.ptsTo_uninit_of_full _ digits))) (AtomSep.bupd_mono ?_)
          rw [← AtomSep.ptsToUninit_add (by omega), hpos, ← AtomSep.ptsToUninit_add (m := 6) (n := 10) (by omega)]
          exact Entails.refl _
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) pos ∗
                ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full digits) ∗ (ptsToU32 a0 vdq v ∗ fmtPost r0))) ?_
        refine Entails.trans (AtomSep.bupd_sep_pair hrec (bupd_intro _)) (AtomSep.bupd_mono ?_)
        dsimp only [u32Post, matchGprList]
        exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 16 ∗ (ptsToU32 a0 vdq v ∗ fmtPost r0)))
          (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.refl _)))
      -- Helper 2: Block 9 (writes 1 digit `d < 10` at `pos - 1` → Block 10)
      have hBlk9 : ∀ (pos d : Nat) (suf : List (BitVec 8)),
          d < 10 → 1 ≤ pos → pos + suf.length = 10 → digits = digitAscii d :: suf →
          bufSt pos suf ⊢ wpBlk 9 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id),
            .int .w64 (BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 d)] := by
        intro pos d suf hd hpos1 hpos hdig
        dsimp only [bufSt]
        have hsp : ptsToUninit (ab 0 + 6#64) pos =
            (ptsToUninit (ab 0 + 6#64) (pos - 1) ∗ ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 1)) 1) := by
          rw [← AtomSep.ptsToUninit_add (by omega)]; congr 1; omega
        rw [hsp]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗
               ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) (pos - 1) ∗
               ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 1)) 1 ∗
               ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf ∗ ptsToU32 a0 vdq v ∗ fmtPre)) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (decDigitsLut_slice1 hd))) ?_
        have hpos_sub : BitVec.ofNat 64 pos - 1#64 = BitVec.ofNat 64 (pos - 1) :=
          u32_sub_ofNat (by omega) hpos1
        prog_enter; prog_steps_block
        have haddr_lut : (pl.atomAddr decLutAtom.id +
            BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 d) &&& 15#32) <<< 1)) + 1#64 =
            pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * d + 1) := by
          have hsh : BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 d) &&& 15#32) <<< 1) =
              BitVec.ofNat 64 (2 * d) := by
            apply BitVec.eq_of_toNat_eq
            have h15 : (BitVec.truncate 32 (BitVec.ofNat 64 d) &&& 15#32).toNat = d := by
              rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
                  show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide,
                  Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : d < 2 ^ 4)]
            rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, h15, Nat.shiftLeft_eq]
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d * 2 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ 64)]; omega
          rw [hsh]; exact u32_add_add_ofNat _ (by omega) (by omega) (by omega) (by omega)
        simp only [haddr_lut, hpos_sub]
        prog_load; prog_pure; prog_store; prog_term
        dsimp only [Val.encodeLE, Val.asInt]
        have hjoin : (ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 1)) .full [digitAscii d] ∗
            ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf) =
            ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 1)) .full digits := by
          rw [hdig, show digitAscii d :: suf = [digitAscii d] ++ suf from rfl,
              AtomSep.ptsTo_append (by simp; omega), List.length_singleton,
              u32_add_add_ofNat (ab 0 + 6#64) (a := pos - 1) (b := 1) (c := pos)
                (by omega) (by omega) (by omega) (by omega)]
        exact Entails.trans (by dsimp only [bufSt]; rw [← hjoin]; sep_perm)
          (hBlk10 (pos - 1) (by rw [hdig]; simp; omega))
      -- Helper 3: Block 7 (checks `v = 0` / `cur = 0`, dispatches to Block 9 or Block 10)
      have hBlk7 : ∀ (pos cur : Nat) (suf : List (BitVec 8)),
          cur < 10 → pos + suf.length = 10 →
          ((v = 0#32 ∧ cur = 0 ∧ suf = [] ∧ pos = 10) ∨
           (v ≠ 0#32 ∧ (cur = 0 → digits = suf) ∧ (0 < cur → 1 ≤ pos ∧ digits = digitAscii cur :: suf))) →
          bufSt pos suf ⊢ wpBlk 7 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id),
            .int .w64 (BitVec.zeroExtend 64 v), .int .w64 (BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 cur)] := by
        intro pos cur suf hcur hpos hcase
        prog_enter; prog_steps_block
        rcases hcase with ⟨hv0, rfl, rfl, rfl⟩ | ⟨hvne, h0, hgt⟩
        · prog_branch_true by simp [hv0]
          exact hBlk9 10 0 [] (by omega) (by omega) rfl (by simp [digits, hv0, formatDecimalNat_lt_10])
        · prog_branch_false by simp only [beq_eq_false_iff_ne, ne_eq]; exact hvne
          prog_enter; prog_steps_block
          by_cases hc0 : cur = 0
          · subst hc0; prog_branch_true by decide
            rw [← h0 rfl]; exact hBlk10 pos (by rw [h0 rfl]; exact hpos)
          · prog_branch_false by
              simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
              have := congrArg BitVec.toNat heq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32)] at this; omega
            have ⟨hp1, hdig⟩ := hgt (by omega)
            exact hBlk9 pos cur suf hcur hp1 hpos hdig
      -- Helper 4: Block 6 (writes 2 digits `twoDigitsAscii (cur % 100)` for `10 ≤ cur < 1000`)
      have hBlk6 : ∀ (pos cur : Nat) (suf : List (BitVec 8)),
          10 ≤ cur → cur < 1000 → 2 ≤ pos → pos + suf.length = 10 →
          v ≠ 0#32 → digits = formatDecimalNat cur ++ suf →
          bufSt pos suf ⊢ wpBlk 6 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id),
            .int .w64 (BitVec.zeroExtend 64 v), .int .w64 (BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 cur)] := by
        intro pos cur suf hlo hhi hpos2 hpos hvne hdig
        dsimp only [bufSt]
        have hsp : ptsToUninit (ab 0 + 6#64) pos =
            (ptsToUninit (ab 0 + 6#64) (pos - 2) ∗ ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2) := by
          rw [← AtomSep.ptsToUninit_add (by omega)]; congr 1; omega
        rw [hsp]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗
               ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) (pos - 2) ∗
               ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2 ∗
               ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf ∗ ptsToU32 a0 vdq v ∗ fmtPre)) ?_
        refine Entails.trans
          (sepConj_mono_left _ (AtomSep.extract_pers (decDigitsLut_slice2 (k := cur % 100) (by omega)))) ?_
        have htr := u32_trunc32_ofNat64 (n := cur) (by omega)
        have hq := div100_bitvec_eq (r := cur) (by omega)
        have hr := mod100_bitvec_eq (r := cur) (by omega)
        have hpos_sub : BitVec.ofNat 64 pos - 2#64 = BitVec.ofNat 64 (pos - 2) := u32_sub_ofNat (by omega) hpos2
        have hlut_off := u32_lut_off_u16 (n := cur % 100) (by omega)
        prog_enter; prog_steps_block
        simp only [htr, hq, hr, hpos_sub, hlut_off]
        prog_load; prog_pure; prog_store; prog_pure; prog_term
        rw [encode16_decode16, u32_zext64_ofNat32 (by omega)]
        have hjoin : (ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full
              [digitAscii ((cur % 100) / 10), digitAscii ((cur % 100) % 10)] ∗
            ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf) =
            ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full (twoDigitsAscii (cur % 100) ++ suf) := by
          rw [AtomSep.ptsTo_append (by simp; omega)]
          simp only [twoDigitsAscii, List.length_cons, List.length_nil,
            u32_add_add_ofNat (ab 0 + 6#64) (a := pos - 2) (b := 2) (c := pos)
              (by omega) (by omega) (by omega) (by omega)]
        refine Entails.trans (by dsimp only [bufSt]; rw [← hjoin]; sep_perm)
          (hBlk7 (pos - 2) (cur / 100) (twoDigitsAscii (cur % 100) ++ suf) (by omega)
            (by simp [twoDigitsAscii]; omega) (Or.inr ⟨hvne, fun h0 => ?_, fun hgt => ?_⟩))
        · have hcur_lt100 : cur < 100 := by omega
          rw [hdig, formatDecimalNat_10_to_99 hlo hcur_lt100, Nat.mod_eq_of_lt hcur_lt100]
        · refine ⟨?_, by rw [hdig, formatDecimalNat_100_to_999 (by omega) hhi]; rfl⟩
          rw [formatDecimalNat_100_to_999 (by omega) hhi] at hdig
          have := congrArg List.length hdig; simp [twoDigitsAscii] at this; omega
      -- Helper 5: Block 3 (loop exit → Block 6 if `cur > 9` else Block 4 → Block 7)
      have hBlk3 : ∀ (pos cur : Nat) (suf : List (BitVec 8)),
          cur < 1000 → pos ∈ ([6, 2] : List Nat) → pos + suf.length = 10 →
          v ≠ 0#32 → digits = (if cur = 0 then [] else formatDecimalNat cur) ++ suf →
          bufSt pos suf ⊢ wpBlk 3 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id),
            .int .w64 (BitVec.zeroExtend 64 v), .int .w64 (BitVec.ofNat 64 pos - 10#64), .int .w64 (BitVec.ofNat 64 cur)] := by
        intro pos cur suf hhi hpos_mem hpos hvne hdig
        have hpos_ge2 : 2 ≤ pos := by simp at hpos_mem; omega
        prog_enter; prog_steps_block
        by_cases hgt9 : 9 < cur
        · prog_branch_true by
            simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32)]; omega
          exact hBlk6 pos cur suf (by omega) hhi hpos_ge2 hpos hvne (by simp [show cur ≠ 0 by omega] at hdig; exact hdig)
        · prog_branch_false by
            simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32)]; omega
          prog_steps_block
          exact hBlk7 pos cur suf (by omega) hpos (Or.inr ⟨hvne,
            fun h0 => by simp [h0] at hdig; exact hdig,
            fun hgt => ⟨by omega, by
              simp [show cur ≠ 0 by omega, formatDecimalNat_lt_10 (by omega : cur < 10)] at hdig; exact hdig⟩⟩)
      -- Helper 6: Block 2 (`fourDigitsAscii (cur % 10000)` loop, ≤ 2 iterations for `u32`)
      let wpBlk2 (pos cur : Nat) : SepProp :=
        wpBlk 2 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.zeroExtend 64 v),
          .int .w64 (BitVec.ofNat 64 pos - 10#64), .int .w64 (BitVec.ofNat 64 cur), .int .w64 3518437209#64,
          .int .w64 10000#64, .int .w64 5243#64, .int .w64 100#64, .int .w64 (ab 0 + 6#64), .int .w64 9999999#64]
      have hBlk2 : ∀ (pos cur : Nat) (suf : List (BitVec 8)),
          1000 ≤ cur → cur < 2 ^ 32 →
          (pos = 10 ∨ (pos = 6 ∧ cur ≤ 9999999)) → pos + suf.length = 10 →
          v ≠ 0#32 → digits = formatDecimalNat cur ++ suf → bufSt pos suf ⊢ wpBlk2 pos cur := by
        have hStep : ∀ (pos cur : Nat) (suf : List (BitVec 8)),
            1000 ≤ cur → cur < 2 ^ 32 → 4 ≤ pos → pos ≤ 10 → pos + suf.length = 10 →
            (cur > 9999999 → bufSt (pos - 4) (fourDigitsAscii (cur % 10000) ++ suf) ⊢ wpBlk2 (pos - 4) (cur / 10000)) →
            (cur ≤ 9999999 → bufSt (pos - 4) (fourDigitsAscii (cur % 10000) ++ suf) ⊢
              wpBlk 3 [.int .w64 a1, .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.zeroExtend 64 v),
                .int .w64 (BitVec.ofNat 64 (pos - 4) - 10#64), .int .w64 (BitVec.ofNat 64 (cur / 10000))]) →
            bufSt pos suf ⊢ wpBlk2 pos cur := by
          intro pos cur suf hlo hhi hpos4 hpos10 hpos hkLoop hkExit
          dsimp only [bufSt, wpBlk2]
          let r4 := cur % 10000; let d1 := r4 / 100; let d2 := r4 % 100
          have hsp : ptsToUninit (ab 0 + 6#64) pos =
              (ptsToUninit (ab 0 + 6#64) (pos - 4) ∗
                ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 4)) 2 ∗
                ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2) := by
            rw [← u32_add_add_ofNat (ab 0 + 6#64) (a := pos - 4) (b := 2) (c := pos - 2)
                  (by omega) (by omega) (by omega) (by omega),
                ← AtomSep.ptsToUninit_add (m := 2) (n := 2) (by omega), ← AtomSep.ptsToUninit_add (by omega)]
            congr 1; omega
          rw [hsp]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗
                 ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) (pos - 4) ∗
                 ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 4)) 2 ∗
                 ptsToUninit ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) 2 ∗
                 ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf ∗ ptsToU32 a0 vdq v ∗ fmtPre)) ?_
          refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers
            (decDigitsLut_slice2_pair (k1 := d1) (k2 := d2) (by omega) (by omega)))) ?_
          have htr_cur := u32_trunc32_ofNat64 hhi
          have hzext_cur := u32_zext64_ofNat32 hhi
          have htr_q4 := u32_trunc32_ofNat64 (n := cur / 10000) (by omega)
          have hq4 := div10000_bitvec_eq hhi
          have hr4 := mod10000_bitvec_eq hhi
          have hd1 := div100_bitvec_eq (r := cur % 10000) (by omega)
          have hd2 := mod100_bitvec_eq (r := cur % 10000) (by omega)
          have hdst1 : ((ab 0 + 6#64) + (BitVec.ofNat 64 pos - 10#64)) + 6#64 =
              (ab 0 + 6#64) + BitVec.ofNat 64 (pos - 4) := u32_dst_off _ hpos10 (by omega) (by omega)
          have hdst2 : ((ab 0 + 6#64) + (BitVec.ofNat 64 pos - 10#64)) + 8#64 =
              (ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2) := u32_dst_off _ hpos10 (by omega) (by omega)
          have hneg' : BitVec.ofNat 64 pos - 14#64 = BitVec.ofNat 64 (pos - 4) - 10#64 := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pos - 4 < 2 ^ 64)]; omega
          have hlut1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ((cur % 10000) / 100)) <<< 1 =
              BitVec.ofNat 64 (2 * d1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64), Nat.shiftLeft_eq]
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * d1 < 2 ^ 64)]; omega
          have hlut2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((cur % 10000) % 100)) &&& 65535#64) <<< 1 =
              BitVec.ofNat 64 (2 * d2) := u32_lut_off_u16 (by omega)
          prog_enter; prog_steps_block
          simp only [htr_cur, hzext_cur, hq4, htr_q4, hr4, hd1, hd2, hlut1, hneg']
          prog_load; prog_pure_n 2; simp only [hdst1]; prog_store
          prog_pure_n 5; simp only [hlut2]; prog_load; prog_pure_n 2; simp only [hdst2]; prog_store
          prog_pure; prog_term; prog_term
          rw [encode16_decode16, encode16_decode16]
          have hjoin :
              (ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 4)) .full [digitAscii (d1 / 10), digitAscii (d1 % 10)] ∗
               ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 2)) .full [digitAscii (d2 / 10), digitAscii (d2 % 10)] ∗
               ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 pos) .full suf) =
              ptsTo ((ab 0 + 6#64) + BitVec.ofNat 64 (pos - 4)) .full (fourDigitsAscii r4 ++ suf) := by
            have h4 : fourDigitsAscii r4 = [digitAscii (d1 / 10), digitAscii (d1 % 10)] ++
                [digitAscii (d2 / 10), digitAscii (d2 % 10)] := rfl
            rw [h4, List.append_assoc, AtomSep.ptsTo_append (by simp; omega), AtomSep.ptsTo_append (by simp; omega)]
            simp only [List.length_cons, List.length_nil,
              u32_add_add_ofNat (ab 0 + 6#64) (a := pos - 4) (b := 2) (c := pos - 2)
                (by omega) (by omega) (by omega) (by omega),
              u32_add_add_ofNat (ab 0 + 6#64) (a := pos - 2) (b := 2) (c := pos)
                (by omega) (by omega) (by omega) (by omega)]
          by_cases hgt : 9999999 < cur
          · prog_branch_true by simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]; omega
            exact Entails.trans (by dsimp only [bufSt]; rw [← hjoin]; sep_perm) (hkLoop hgt)
          · prog_branch_false by simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]; omega
            exact Entails.trans (by dsimp only [bufSt]; rw [← hjoin]; sep_perm) (hkExit (by omega))
        intro pos cur suf hlo hhi hpos_ok hpos hvne hdig
        refine hStep pos cur suf hlo hhi (by rcases hpos_ok with rfl | ⟨rfl, _⟩ <;> omega)
          (by rcases hpos_ok with rfl | ⟨rfl, _⟩ <;> omega) hpos (fun hgt => ?_) (fun hle => ?_)
        · have hp10 : pos = 10 := by rcases hpos_ok with rfl | ⟨_, hle⟩; rfl; omega
          subst hp10
          have hdig' : digits = formatDecimalNat (cur / 10000) ++ (fourDigitsAscii (cur % 10000) ++ suf) := by
            rw [hdig, formatDecimalNat_ge_1000 hlo, ite_eq_right_iff.mpr (fun h => by omega), List.append_assoc]
          exact hStep 6 (cur / 10000) (fourDigitsAscii (cur % 10000) ++ suf)
            (by omega) (by omega) (by omega) (by omega) (by simp [fourDigitsAscii]; omega)
            (fun hgt2 => by omega)
            (fun hle2 => hBlk3 2 ((cur / 10000) / 10000)
              (fourDigitsAscii ((cur / 10000) % 10000) ++ (fourDigitsAscii (cur % 10000) ++ suf))
              (by omega) (by simp) (by simp [fourDigitsAscii]; omega) hvne (by
                rw [hdig', formatDecimalNat_ge_1000 (by omega), List.append_assoc]))
        · exact hBlk3 (pos - 4) (cur / 10000) (fourDigitsAscii (cur % 10000) ++ suf)
            (by omega) (by rcases hpos_ok with rfl | ⟨rfl, _⟩ <;> simp)
            (by simp [fourDigitsAscii]; omega) hvne (by rw [hdig, formatDecimalNat_ge_1000 hlo, List.append_assoc])
      -- Entry Block 0: load `v`, dispatch `< 1000` (Block 5) vs `≥ 1000` (Block 1 → Block 2)
      prog_steps_block
      have hadd_nil : (ptsToUninit (ab 0) 6 ∗ ptsToUninit (ab 0 + 6#64) 10) ∗
            ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut ∗ ptsToU32 a0 vdq v ∗ fmtPre ⊢
          bufSt 10 [] := by
        dsimp only [bufSt]; rw [AtomSep.ptsTo_nil]; sep_perm
      have hv_ofNat : BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega : v.toNat < 2 ^ 64)]
      have hSym0 : (progArch arm64V4Arch .erased (MidProg.empty.add 2 u32Mf) u32Ext
          { tlsBase := 0#64 } fun o _ => onExit o).symAddr u32Ext 0 = pl.atomAddr decLutAtom.id := rfl
      by_cases hlt1000 : v.toNat < 1000
      · prog_branch_true by simp [BitVec.ult]; omega
        prog_enter; prog_steps_block
        by_cases hle9 : v.toNat ≤ 9
        · prog_branch_true by simp [BitVec.ule]; omega
          rw [hSym0]
          have hb := hBlk7 10 v.toNat [] (by omega) rfl (by
            by_cases hv0 : v = 0#32
            · exact Or.inl ⟨hv0, by simp [hv0], rfl, rfl⟩
            · refine Or.inr ⟨hv0, fun h0 => ?_, fun _ => ⟨by omega, ?_⟩⟩
              · exfalso; exact hv0 (BitVec.eq_of_toNat_eq (by simp [h0]))
              · simp [digits, formatDecimalNat_lt_10 (by omega : v.toNat < 10)])
          rw [← hv_ofNat] at hb; exact Entails.trans hadd_nil hb
        · prog_branch_false by simp [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
          rw [hSym0]
          have hb := hBlk6 10 v.toNat [] (by omega) hlt1000 (by omega) rfl (fun h => by simp [h] at hle9) (by simp [digits])
          rw [← hv_ofNat] at hb; exact Entails.trans hadd_nil hb
      · prog_branch_false by simp [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
        prog_enter; repeat prog_pure
        prog_term; prog_term
        have hzero_sub : (0#64 : BitVec 64) = BitVec.ofNat 64 10 - 10#64 := by decide
        rw [hSym0]
        have hb := hBlk2 10 v.toNat [] (by omega) v.isLt (Or.inl rfl) rfl (fun h => by simp [h] at hlt1000) (by simp [digits])
        dsimp only [wpBlk2] at hb
        rw [← hv_ofNat, ← hzero_sub] at hb; exact Entails.trans hadd_nil hb)

/-- Symbol-level `<u32 as Display>::fmt` `fmtArgSpec` contract using `pad_integral_unpadded_atom_ok`. -/
theorem u32_display_fmtArg_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (s : σ)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hsym_u32 : pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" = pl.atomAddr u32DispAtom.id)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_u32 : ctx ⊢ CodeAtomLoaded u32DispAtom pl) (hven_u32 : ctx ⊢ AtomVeneersLoaded u32DispAtom pl)
    (hlut : ctx ⊢ ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut)
    (hcode_pad : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt") ctx
      (fmtArgSpec vt (32 + Nat.max 160 vt.stackNeed) (ptsToU32 valPtr vdq v)
        (formatDecimalNat v.toNat) valPtr fmtPtr dataPtr s) := by
  rw [hsym_u32]
  have hcore := u32_display_core_atom_ok valPtr vdq v fmtPtr (Nat.max 160 vt.stackNeed)
    (ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗ vt.recv dataPtr s false)
    (fun r0 => ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)
    hcode_u32 hven_u32 hlut (fun digitsPtr digits hdig _ => by
      rw [hsym_pad, hdig]
      refine (pad_integral_unpadded_atom_ok onExit pl ctx vt fmtPtr dataPtr .full defaultFmtFlags 0#16
        digitsPtr .full (formatDecimalNat v.toNat) s hcode_pad hcode_wp hven_wp).conseq
        (by dsimp [padIntegralUnpaddedSpec, u32PadCallSpec]; exact Nat.le_refl _)
        (fun rb => by
          dsimp only [padIntegralUnpaddedSpec, u32PadCallSpec]
          exact pure_sepConj_elim_left fun ⟨h0, h1, _, h4, h5, hbnd⟩ =>
            Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨h0, h1, h4, h5, hfmt_align, hfmt_bnd, hbnd, by decide, by decide⟩ (Entails.refl _)))
        (fun _ _ => by dsimp only [padIntegralUnpaddedSpec, u32PadCallSpec]; sep_perm))
  exact hcore.conseq (by dsimp [u32DisplayCoreSpec, fmtArgSpec]; exact Nat.le_refl _)
    (fun _ => by dsimp only [u32DisplayCoreSpec, fmtArgSpec]; sep_perm)
    (fun _ _ => by dsimp only [u32DisplayCoreSpec, fmtArgSpec]; sep_perm)

/-- Symbol-level `<u32 as Display>::fmt` `fmtBytesArgSpec` contract for append-only `FmtWriteVtable`s. -/
theorem u32_display_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (vt : FmtWriteVtable onExit ctx (List (BitVec 8))) (happend : ∀ s bs s', vt.onWrite s bs s' false → s' = s ++ bs)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32) (fmtPtr dataPtr : BitVec 64) (s : List (BitVec 8))
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hsym_u32 : pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" = pl.atomAddr u32DispAtom.id)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_u32 : ctx ⊢ CodeAtomLoaded u32DispAtom pl) (hven_u32 : ctx ⊢ AtomVeneersLoaded u32DispAtom pl)
    (hlut : ctx ⊢ ptsTo (pl.atomAddr decLutAtom.id) .discarded decDigitsLut)
    (hcode_pad : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt") ctx
      (fmtBytesArgSpec vt (32 + Nat.max 160 vt.stackNeed) (ptsToU32 valPtr vdq v)
        (formatDecimalNat v.toNat) valPtr fmtPtr dataPtr s) :=
  fmtBytesArgSpec_of_fmtArgSpec vt happend _ _ _ valPtr fmtPtr dataPtr s
    (u32_display_fmtArg_sym_ok vt valPtr vdq v fmtPtr dataPtr s hfmt_align hfmt_bnd
      hsym_u32 hsym_pad hcode_u32 hven_u32 hlut hcode_pad hcode_wp hven_wp)

/-! ## 4. `Adapter<Stderr>::write_str` -/

abbrev adapterStderrAtom :=
  LibsignalBinary.Generated.PanicHook.rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom

abbrev stderrWriteAllAtom :=
  LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

private def stderrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr stderrWriteAllAtom.id
  | 1 => pl.symAddr "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"
  | 2 => pl.atomAddr adapterStderrAtom.id
  | _ => 0#64

private def stderrStackOf : SymId → Nat | 0 => 144 | 1 => 0 | _ => 192

/-- Atom-level V5 verification of `<Adapter<Stderr> as core::fmt::Write>::write_str`. -/
theorem adapter_stderr_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded adapterStderrAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded adapterStderrAtom pl)
    (hwrite_all : AbiCallOk onExit (pl.atomAddr stderrWriteAllAtom.id) ctx
      (unixStderrWriteAllSpec strPtr sdq bs errBytes)) :
    AbiCallOk onExit (pl.atomAddr adapterStderrAtom.id) ctx
      (fmtWriteStrSpec 192 stderrRecv (fun s bs s' f => f = false ∧ s' = s ++ bs)
        dataPtr strPtr sdq bs errBytes) := by
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1)
    (arm64ExtSound_empty (stderrSymAddr pl) phAdapterStderr_ccTable stderrStackOf)
    rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [_, a1, a2] =>
        ⌜a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsTo strPtr sdq bs ∗ stderrStream errBytes
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ⌜r0 = 0#64⌝ ∗ ptsTo strPtr sdq bs ∗ stderrStream (errBytes ++ bs)
      | _ => ⌜False⌝)
    (fun rb => by dsimp [unixStderrWriteAllSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [unixStderrWriteAllSpec, aapcs64GprVals]; exact Entails.refl _)
    hwrite_all
  have hLinked := arm64ProgLinked_add (sym := 2)
    (mf := { fn := phAdapterStderr_l2, cc := 0,
             abPred := FrameChunksAbLayout phAdapterStderr_hints.frameSize phAdapterStderr_hints.chunks })
    (arm64ProgLinked_empty hExt) rfl
    fun envCtx hSym hInd hConv hEnv => by
      have hL := phAdapterStderr_lowerSoundWith onExit pl ctx envCtx 144
        (fun d => if d.sym == 0 then 144 else 0) hcode hven
        (fun d hd => by
          simp only [phAdapterStderr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hmem hLk hSig hCall => by
          simp only [phAdapterStderr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
              dsimp [phAdapterStderr_ccTable, phAdapterStderr_ccEntries] at hLk; cases hLk; rfl
            subst hcc; refine ⟨rfl, ?_⟩; rw [resolveTarget_zero_atom]
            exact hEnv 0 1 (aapcs64CallConv 3 1 0 0 false) sig spec rfl hSig hCall
          · have hcc : calleeCc = aapcs64CallConv 1 0 0 0 false := by
              dsimp [phAdapterStderr_ccTable, phAdapterStderr_ccEntries] at hLk; cases hLk; rfl
            subst hcc; refine ⟨rfl, ?_⟩; rw [resolveTarget_zero]
            exact hEnv 1 2 (aapcs64CallConv 1 0 0 0 false) sig spec rfl hSig hCall)
      exact arm64NoTpidrWith_mono_stackNeed (by decide) hL
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr sdq bs ∗ stderrRecv dataPtr errBytes false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜(failed = false ∧ s' = errBytes ++ bs) ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          stderrRecv dataPtr s' failed
      | _ => ⌜False⌝)
    (fun rb => by dsimp [fmtWriteStrSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [fmtWriteStrSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
      dsimp only [stderrRecv]
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, rfl, ha2, hsb⟩ => ?_
      subst ha2
      refine Entails.trans (by sep_perm : _ ⊢ (⌜false = false⌝ ∗ ptsTo a1 sdq bs ∗ stderrStream errBytes ∗ ctx)) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_length_le_userVa a1 sdq bs))) ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hva => ?_
      have hlt : bs.length < syscallErrThreshold.toNat := by
        have : Arm64.USER_VA_LIMIT < syscallErrThreshold.toNat := by decide
        omega
      refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => ?_
      dsimp only [List.map]
      prog_enter; prog_steps_block
      prog_ext_call! => r0
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hr0 => ?_
      subst hr0
      prog_steps
      dsimp only [matchGprList]
      refine Entails.trans (bupd_intro _) (AtomSep.bupd_mono ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic phAdapterStderr_l2.allocas ab ∗
             ptsTo a1 sdq bs ∗ stderrStream (errBytes ++ bs))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ false)
      refine Entails.trans ?_ (sepExists_intro _ (errBytes ++ bs))
      exact pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, by decide⟩ (pure_sepConj_intro_left rfl (Entails.refl _)))

/-! ## 5. `Adapter<Cursor<&mut [u8]>>::write_str` -/

abbrev adapterCursorAtom :=
  LibsignalBinary.Generated.PanicHook.rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB15_3fmt5Write9write_strB6Atom

abbrev writeZeroErrAtom :=
  LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom

private def cursorSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy"
  | 1 => pl.symAddr "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"
  | 2 => pl.atomAddr writeZeroErrAtom.id
  | 3 => pl.atomAddr adapterCursorAtom.id
  | _ => 0#64

private def cursorStackOf : SymId → Nat | 0 => 0 | 1 => 0 | _ => 80

private theorem reclaim_cursor_and_buf (cursorPtr bufPtr len : BitVec 64)
    (written tail : List (BitVec 8)) (hlen : written.length + tail.length = 512) :
    (ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
      ptsToU64 (cursorPtr + 16#64) .full len ∗
      ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full tail) ⊢
      |==> (ptsToUninit cursorPtr 24 ∗ ptsToUninit bufPtr 512) := by
  have hcur : (ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
      ptsToU64 (cursorPtr + 16#64) .full len) ⊢ |==> ptsToUninit cursorPtr 24 := by
    refine Entails.trans (AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _)
      (AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _) (AtomSep.ptsToU64_to_uninit _ _)))
      (AtomSep.bupd_mono ?_)
    have h88 : (cursorPtr + 8#64) + BitVec.ofNat 64 8 = cursorPtr + 16#64 := by bv_omega
    rw [← h88, ← AtomSep.ptsToUninit_add (m := 8) (n := 8) (by omega),
        ← AtomSep.ptsToUninit_add (m := 8) (n := 16) (by omega)]; exact Entails.refl _
  have hbuf : (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full tail) ⊢
      |==> ptsToUninit bufPtr 512 := by
    refine Entails.trans (AtomSep.bupd_sep_pair (AtomSep.ptsTo_uninit_of_full _ written)
      (AtomSep.ptsTo_uninit_of_full _ tail)) (AtomSep.bupd_mono ?_)
    rw [← AtomSep.ptsToUninit_add (by omega), hlen]; exact Entails.refl _
  exact Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
          ptsToU64 (cursorPtr + 16#64) .full len) ∗
         (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full tail)))
    (AtomSep.bupd_sep_pair hcur hbuf)

/-- Atom-level V5 verification of `<Adapter<Cursor<&mut [u8]>> as core::fmt::Write>::write_str`. -/
theorem adapter_cursor_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (cursorPtr bufPtr dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs written : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded adapterCursorAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded adapterCursorAtom pl)
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec sdq srcBs)) :
    AbiCallOk onExit (pl.atomAddr adapterCursorAtom.id) ctx
      (fmtWriteStrSpec 80 (cursorRecv (pl.atomAddr writeZeroErrAtom.id) cursorPtr bufPtr)
        (fun s bs s' f => (f = false ∧ s' = s ++ bs) ∨ f = true) dataPtr strPtr sdq bs written) := by
  let n := Nat.min (512 - written.length) bs.length
  let srcBs := bs.take n
  have hn_le_rem : n ≤ 512 - written.length := Nat.min_le_left _ _
  have hn_le_bs : n ≤ bs.length := Nat.min_le_right _ _
  have hsrc_len : srcBs.length = n := by simp [srcBs, n, hn_le_bs]
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1)
    (arm64ExtSound_empty (cursorSymAddr pl) phAdapterCursor_ccTable cursorStackOf)
    rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a2 = BitVec.ofNat 64 n ∧ a0.toNat + n ≤ 2 ^ 64 ∧ a1.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToUninit a0 n ∗ ptsTo a1 sdq srcBs
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [a0, a1, _], [r0] => ptsTo a0 .full srcBs ∗ ptsTo a1 sdq srcBs ∗ ⌜r0 = a0⌝
      | _, _ => ⌜False⌝)
    (fun rb => by
      dsimp [memcpyUninitSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨ha2, h0, h1⟩ => ?_
      rw [ha2, hn_toNat]; exact pure_sepConj_intro_left ⟨hsrc_len, h0, h1⟩ (Entails.refl _))
    (fun rb rb' => by dsimp [memcpyUninitSpec, aapcs64GprVals]; exact Entails.refl _)
    (hmemcpy srcBs)
  have hLinked := arm64ProgLinked_add (sym := 3)
    (mf := { fn := phAdapterCursor_l2, cc := 0,
             abPred := FrameChunksAbLayout phAdapterCursor_hints.frameSize phAdapterCursor_hints.chunks })
    (arm64ProgLinked_empty hExt) rfl
    fun envCtx hSym hInd hConv hEnv => by
      have hL := phAdapterCursor_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0) hcode hven
        (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hLk hSig hCall => by
          simp only [phAdapterCursor_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
              dsimp [phAdapterCursor_ccTable, phAdapterCursor_ccEntries] at hLk; cases hLk; rfl
            subst hcc; refine ⟨rfl, ?_⟩; rw [resolveTarget_zero]
            exact hEnv 0 1 (aapcs64CallConv 3 1 0 0 false) sig spec rfl hSig hCall
          · have hcc : calleeCc = aapcs64CallConv 1 0 0 0 false := by
              dsimp [phAdapterCursor_ccTable, phAdapterCursor_ccEntries] at hLk; cases hLk; rfl
            subst hcc; refine ⟨rfl, ?_⟩; rw [resolveTarget_zero]
            exact hEnv 1 2 (aapcs64CallConv 1 0 0 0 false) sig spec rfl hSig hCall)
        (fun desc hmem => by
          simp only [phAdapterCursor_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem; rw [hSym, resolveTarget_zero_atom]; rfl)
      exact arm64NoTpidrWith_mono_stackNeed (by decide) hL
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (preFn := fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr sdq bs ∗ cursorRecv (pl.atomAddr writeZeroErrAtom.id) cursorPtr bufPtr dataPtr written false
      | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with
      | [r0] => ptsTo strPtr sdq bs ∗ ∃ₛ failed : Bool, ∃ₛ s' : List (BitVec 8),
          ⌜((failed = false ∧ s' = written ++ bs) ∨ failed = true) ∧
            r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          cursorRecv (pl.atomAddr writeZeroErrAtom.id) cursorPtr bufPtr dataPtr s' failed
      | _ => ⌜False⌝)
    (fun rb => by dsimp [fmtWriteStrSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp [fmtWriteStrSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
      dsimp only [cursorRecv]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨rfl, rfl, ha2, hsb⟩ => ?_
      subst ha2; rw [AtomSep.sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_length_le_userVa a1 sdq bs))) ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hva => ?_
      have hbs_lt64 : bs.length < 2 ^ 64 := by
        have : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
        omega
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜written.length ≤ 512 ∧ a0.toNat % 8 = 0 ∧ a0.toNat + 16 ≤ 2 ^ 64 ∧
              cursorPtr.toNat % 8 = 0 ∧ cursorPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + 512 ≤ 2 ^ 64⌝ ∗
            ptsTo a1 sdq bs ∗ ptsToU64 a0 .full cursorPtr ∗ ptsToU64 (a0 + 8#64) .full 0#64 ∗
            ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
            ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 written.length) ∗
            ptsTo bufPtr .full written ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (512 - written.length) ∗ ctx)) ?_
      refine pure_sepConj_elim_left fun ⟨hwlen, _, _, _, _, hbuf_bnd⟩ => ?_
      have hsrc_split : ptsTo a1 sdq bs =
          (ptsTo a1 sdq srcBs ∗ ptsTo (a1 + BitVec.ofNat 64 n) sdq (bs.drop n)) := by
        rw [show ptsTo a1 sdq bs = ptsTo a1 sdq (srcBs ++ bs.drop n) from by rw [List.take_append_drop],
            AtomSep.ptsTo_append (by simp [hsrc_len]; omega), hsrc_len]
      have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (512 - written.length) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) n ∗
            ptsToUninit ((bufPtr + BitVec.ofNat 64 written.length) + BitVec.ofNat 64 n)
              (512 - written.length - n)) := by
        rw [← AtomSep.ptsToUninit_add (by omega)]; congr 1; omega
      rw [hsrc_split, huninit_split]
      have hult512 : (512#64 : BitVec 64).ult (BitVec.ofNat 64 written.length) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : written.length < 2 ^ 64),
          decide_eq_false_iff_not]; omega
      have hrem_eq : (512#64 : BitVec 64) - BitVec.ofNat 64 written.length =
          BitVec.ofNat 64 (512 - written.length) := u32_sub_ofNat (by omega) hwlen
      have hmin_eq :
          (if (BitVec.ofNat 64 (512 - written.length)).ult (BitVec.ofNat 64 bs.length) = true
           then BitVec.ofNat 64 (512 - written.length) else BitVec.ofNat 64 bs.length) = BitVec.ofNat 64 n := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt64,
          Nat.mod_eq_of_lt (by omega : 512 - written.length < 2 ^ 64), decide_eq_true_eq]
        by_cases h : 512 - written.length < bs.length
        · simp only [h, ↓reduceIte]; congr 1; exact (Nat.min_eq_left (by omega)).symm
        · simp only [h, ↓reduceIte]; congr 1; exact (Nat.min_eq_right (by omega)).symm
      have hdst_bnd : (bufPtr + BitVec.ofNat 64 written.length).toNat + n ≤ 2 ^ 64 := by
        by_cases hw512 : written.length = 512
        · have : n = 0 := by omega
          rw [this]; omega
        · have : (bufPtr + BitVec.ofNat 64 written.length).toNat = bufPtr.toNat + written.length := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : written.length < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => ?_
      dsimp only [List.map]
      prog_enter; prog_steps_block
      simp only [hult512, Bool.false_eq_true, ↓reduceIte, hrem_eq, hmin_eq]
      prog_ext_call! => _
      · exact ⟨rfl, hdst_bnd, by omega⟩
      intro rets
      dsimp only [mkV4GprSpec, matchGprList]
      refine matchGprList_one_elim (rets := rets) fun r0 hr => ?_
      subst hr
      dsimp only [List.reverse, List.reverseAux, List.append]
      prog_steps_block
      let allocaR := ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic phAdapterCursor_l2.allocas ab
      let srcPts := ptsTo a1 sdq srcBs ∗ ptsTo (a1 + BitVec.ofNat 64 n) sdq (bs.drop n)
      by_cases hfit : bs.length ≤ 512 - written.length
      · have hn_eq : n = bs.length := Nat.min_eq_right hfit
        have hule_t : (BitVec.ofNat 64 bs.length).ule (BitVec.ofNat 64 (512 - written.length)) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt64,
            Nat.mod_eq_of_lt (by omega : 512 - written.length < 2 ^ 64), decide_eq_true_eq]; exact hfit
        prog_branch_true by exact hule_t
        prog_steps_block
        dsimp only [matchGprList]
        refine Entails.trans (bupd_intro _) (AtomSep.bupd_mono ?_)
        have hpos_add : BitVec.ofNat 64 n + BitVec.ofNat 64 written.length = BitVec.ofNat 64 (written ++ bs).length := by
          simp [List.length_append, hn_eq]; bv_omega
        have hbuf_join :
            (ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full srcBs) =
            ptsTo bufPtr .full (written ++ bs) := by
          rw [show srcBs = bs by simp [srcBs, n, hn_eq], AtomSep.ptsTo_append (by omega)]
        rw [show (bufPtr + BitVec.ofNat 64 written.length) + BitVec.ofNat 64 n =
              bufPtr + BitVec.ofNat 64 (written ++ bs).length by simp [List.length_append, hn_eq],
            show 512 - written.length - n = 512 - (written ++ bs).length by simp [List.length_append, hn_eq, Nat.sub_sub],
            hpos_add]
        refine Entails.trans (by
          dsimp only [srcPts]; rw [← hbuf_join]; sep_perm :
          _ ⊢ (allocaR ∗ srcPts ∗ ptsToU64 a0 .full cursorPtr ∗ ptsToU64 (a0 + 8#64) .full 0#64 ∗
               ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
               ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 (written ++ bs).length) ∗
               ptsTo bufPtr .full (written ++ bs) ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (written ++ bs).length) (512 - (written ++ bs).length))) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ (written ++ bs))
        exact pure_sepConj_intro_left ⟨Or.inl ⟨rfl, rfl⟩, by simp [hule_t]⟩
          (pure_sepConj_intro_left ⟨by simp; omega, by omega, by omega, by omega, by omega, hbuf_bnd⟩ (Entails.refl _))
      · have hn_eq : n = 512 - written.length := Nat.min_eq_left (by omega)
        have hule_f : (BitVec.ofNat 64 bs.length).ule (BitVec.ofNat 64 (512 - written.length)) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt64,
            Nat.mod_eq_of_lt (by omega : 512 - written.length < 2 ^ 64), decide_eq_false_iff_not]; exact hfit
        prog_branch_false by exact hule_f
        prog_steps
        dsimp only [matchGprList]
        have hrec := reclaim_cursor_and_buf cursorPtr bufPtr
          (BitVec.ofNat 64 n + BitVec.ofNat 64 written.length) written srcBs (by omega)
        refine Entails.trans (by dsimp only [srcPts]; sep_perm :
          _ ⊢ ((allocaR ∗ srcPts ∗ ptsToU64 a0 .full cursorPtr ∗
                ptsToU64 (a0 + 8#64) .full (pl.atomAddr writeZeroErrAtom.id)) ∗
               (ptsToU64 cursorPtr .full bufPtr ∗ ptsToU64 (cursorPtr + 8#64) .full 512#64 ∗
                ptsToU64 (cursorPtr + 16#64) .full (BitVec.ofNat 64 n + BitVec.ofNat 64 written.length) ∗
                ptsTo bufPtr .full written ∗ ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full srcBs))) ?_
        refine Entails.trans (AtomSep.bupd_sep_pair (bupd_intro _) hrec) (AtomSep.bupd_mono ?_)
        refine Entails.trans (by sep_perm :
          _ ⊢ (allocaR ∗ srcPts ∗ (ptsToU64 a0 .full cursorPtr ∗
                ptsToU64 (a0 + 8#64) .full (pl.atomAddr writeZeroErrAtom.id) ∗
                ptsToUninit cursorPtr 24 ∗ ptsToUninit bufPtr 512))) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ true)
        refine Entails.trans ?_ (sepExists_intro _ written)
        exact pure_sepConj_intro_left ⟨Or.inr rfl, by simp [hule_f]⟩ (Entails.refl _))

end LibsignalBinary.Proofs.Runtime.PanicHook.Fmt
