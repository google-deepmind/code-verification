/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.UuidDefs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import GeneratedLean.VDec.WireV5UuidFormatSimpleDecomp

/-!
# `uuid::fmt::format_simple` V5 Leaf Proof (`LibsignalBinary.Proofs.Wire.UuidAux`)

Clean-room ProofLib V5 verification of the NEON `uuid::fmt::format_simple` leaf atom.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidAux

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE zipSimdLanes mapSimdLanes)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk ptsTo ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right sepConj_mono_left ptsTo_append
  bupd_intro bupd_mono)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_realizes_bytes)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noCallRelocs)
open AtomSep.Pure (lane8 getD_leBytes128 leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open LibsignalBinary.Generated.Wire (rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom cst16_off30Atom)
open LibsignalBinary.Proofs.Wire.UuidDefs (isAsciiHexByte decodeHexNibble decodeHex32Bytes
  decodeHex32Bytes_length encodeHexNibble uuidFormatSimple
  lane8_orr_and_shift mask8_shift_eq_zeroExtend_lane8 lane8_mapSimdLanes_true8 lane8_mapSimdLanes_false8
  lane8_zipSimdLanes_true8 lane8_evalSimdPermute_zip1 lane8_evalSimdPermute_uzp1 lane8_evalSimdPermute_uzp2
  leBytes128_eq_of_lane8)

section V5Proofs

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.WireV5UuidFormatSimpleDecomp (
  uuidFormatSimple_l2 uuidFormatSimple_hints uuidFormatSimple_ccTable uuidFormatSimple_lowerSound)

private theorem cst16_word_eq :
    word128OfBytesLE cst16_off30Atom.bytes 0 = 0x099f099f099f099f099f099f099f099f#128 := by decide

private theorem lane8_cst099f {i : Nat} (hi : i < 16) :
    lane8 0x099f099f099f099f099f099f099f099f#128 i = if i % 2 = 0 then 0x9f#8 else 0x09#8 := by
  match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide | _ + 16 => omega

private theorem lane8_cst30 {i : Nat} (hi : i < 16) :
    lane8 64053151420411946063694043751862251568#128 i = 0x30#8 := by
  match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide | _ + 16 => omega

private theorem lane8_cstMask {i : Nat} (hi : i < 16) :
    lane8 1324055902416102970674609367438786815#128 i = if i % 2 = 0 then 0xff#8 else 0x00#8 := by
  match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide | _ + 16 => omega

private theorem lane8_bic8h_f0 (vd : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (vd &&& bic8hMask true 240#8) i =
      if i % 2 = 0 then lane8 vd i else lane8 vd i &&& 0x0f#8 := by
  have hdef : bic8hMask true 240#8 = 0x0fff0fff0fff0fff0fff0fff0fff0fff#128 := by decide
  have hm : lane8 0x0fff0fff0fff0fff0fff0fff0fff0fff#128 i = if i % 2 = 0 then 0xff#8 else 0x0f#8 := by
    match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide | _ + 16 => omega
  rw [hdef, AtomSep.Pure.lane8_and, hm]; split <;> first | bv_solve | rfl

private theorem lane8_ushll8h0 (vn : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (ushll8hVal false 0 vn) i = if i % 2 = 0 then lane8 vn (i / 2) else 0#8 := by
  have hfor : ushll8hVal false 0 vn =
      (List.range 8).foldl (fun acc j =>
        acc ||| ((((vn.truncate 64 >>> (j * 8)) &&& 255#64).zeroExtend 128 &&& 0xff#128) <<< ((2 * j) * 8))) 0#128 := by
    unfold ushll8hVal; simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; funext acc j
    have h1 : (((vn.truncate 64 >>> (j * 8)) &&& 0xff#64).zeroExtend 128 <<< 0) =
        ((vn.truncate 64 >>> (j * 8)) &&& 255#64).zeroExtend 128 &&& 0xff#128 := by bv_solve
    rw [h1, show j * 16 = 2 * j * 8 by omega]
  rw [hfor]
  have hfold : ∀ n ≤ 8, lane8 ((List.range n).foldl (fun acc j =>
      acc ||| ((((vn.truncate 64 >>> (j * 8)) &&& 255#64).zeroExtend 128 &&& 0xff#128) <<< ((2 * j) * 8))) 0#128) i =
      if i % 2 = 0 ∧ i / 2 < n then lane8 vn (i / 2) else 0#8 := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        lane8_orr_and_shift _ _ _ hi, ih (by omega)]
      by_cases heq : i = 2 * n
      · subst heq
        simp only [eq_self, ↓reduceIte, show 2 * n % 2 = 0 by omega, true_and,
          show 2 * n / 2 = n by omega, Nat.lt_irrefl, Nat.lt_succ_self, BitVec.zero_or]
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [lane8]; bv_solve
        | _ + 8, hn => omega
      · simp only [heq, ↓reduceIte, show (i % 2 = 0 ∧ i / 2 < n) ↔ (i % 2 = 0 ∧ i / 2 < n + 1) by omega]
  rw [hfold 8 (Nat.le_refl 8)]; simp [show i / 2 < 8 by omega]

private theorem lane8_zeroExtend_u64 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    lane8 (w.zeroExtend 128) i = (leBytes64 w).getD i 0#8 := by
  match i with
  | 0|1|2|3|4|5|6|7 =>
    simp only [lane8, leBytes64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    bv_solve
  | _ + 8 => omega

private theorem hex_encode_hi_nibble (upper : Bool) (b : BitVec 8) :
    ((if (0x9f#8).ult b then 0xff#8 else 0#8) &&& (if upper then 7#8 else 39#8)) + ((b >>> 4) + 0x30#8) =
      encodeHexNibble upper (b >>> 4) := by revert upper b; decide

private theorem hex_encode_lo_nibble (upper : Bool) (b : BitVec 8) :
    ((if (0x09#8).ult (b &&& 0x0f#8) then 0xff#8 else 0#8) &&& (if upper then 7#8 else 39#8)) +
      ((b &&& 0x0f#8) + 0x30#8) = encodeHexNibble upper (b &&& 0x0f#8) := by revert upper b; decide

private def formatSimpleHalfVec (w : BitVec 64) (upper : Bool) : BitVec 128 :=
  let v := w.zeroExtend 128
  let z := AtomSep.evalSimdPermuteVal true 0#2 3#3 v v
  let r := Arm64.mapSimdLanes false 8 v (fun lane => lane >>> 4)
  let hi := ushll8hVal false 0 r
  let lo := z &&& bic8hMask true 240#8
  let mask := 1324055902416102970674609367438786815#128
  let nib := hi ^^^ ((hi ^^^ lo) &&& ~~~mask)
  let sh64 : BitVec 64 := (if upper then 7#32 else 39#32).zeroExtend 64
  let dupSh := Arm64.mapSimdLanes true 8 0#128 (fun _ => sh64.zeroExtend 128 &&& 0xff#128)
  let gt9 := Arm64.zipSimdLanes true 8 lo (word128OfBytesLE cst16_off30Atom.bytes 0)
    (fun a b => if b.ult a then 255#128 else 0#128)
  Arm64.zipSimdLanes true 8 (gt9 &&& dupSh)
    (Arm64.zipSimdLanes true 8 nib 64053151420411946063694043751862251568#128 (fun a b => a + b))
    (fun a b => a + b)

private theorem formatSimpleHalf_eq (w : BitVec 64) (upper : Bool)
    (bs : List (BitVec 8)) (h8 : bs.length = 8) (hw : w = word64OfBytesLE bs 0) :
    leBytes128 (formatSimpleHalfVec w upper) =
      (List.range 16).map fun j =>
        let b := bs.getD (j / 2) 0#8
        if j % 2 = 0 then encodeHexNibble upper (b >>> 4) else encodeHexNibble upper (b &&& 0x0f#8) := by
  dsimp only [formatSimpleHalfVec]
  apply leBytes128_eq_of_lane8 (by simp)
  intro i hi
  have hget : ((List.range 16).map fun j => let b := bs.getD (j / 2) 0#8
      if j % 2 = 0 then encodeHexNibble upper (b >>> 4) else encodeHexNibble upper (b &&& 0x0f#8)).getD i 0#8 =
      let b := bs.getD (i / 2) 0#8
      if i % 2 = 0 then encodeHexNibble upper (b >>> 4) else encodeHexNibble upper (b &&& 0x0f#8) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have hlane_v : ∀ k < 8, lane8 (w.zeroExtend 128) k = bs.getD k 0#8 := fun k hk => by
    rw [lane8_zeroExtend_u64 w hk, hw, leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)]
    simp [List.take_of_length_le (by omega : bs.length ≤ 8)]
  have hsh : (((if upper then 7#32 else 39#32).zeroExtend 64).zeroExtend 128 &&& 0xff#128).setWidth 8 =
      if upper then 7#8 else 39#8 := by cases upper <;> decide
  have hult : ∀ a b : BitVec 8, (b.zeroExtend 128).ult (a.zeroExtend 128) = b.ult a := fun _ _ => by bv_solve
  have hadd : ∀ a b : BitVec 8, (a.zeroExtend 128 + b.zeroExtend 128).setWidth 8 = a + b := fun _ _ => by bv_solve
  have hushr : ∀ a : BitVec 8, (a.zeroExtend 128 >>> 4).setWidth 8 = a >>> 4 := fun _ => by bv_solve
  have hite : ∀ p : Bool, (if p = true then 255#128 else 0#128).setWidth 8 =
      if p then 0xff#8 else 0#8 := fun p => by cases p <;> decide
  have hlane_xor : ∀ (a b : BitVec 128) (k : Nat), lane8 (a ^^^ b) k = lane8 a k ^^^ lane8 b k := fun a b k => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [AtomSep.Pure.getLsbD_lane8 _ _ _ hj]
  rw [hget, lane8_zipSimdLanes_true8 _ _ _ hi, AtomSep.Pure.lane8_and,
    lane8_zipSimdLanes_true8 _ _ _ hi, lane8_mapSimdLanes_true8 _ _ hi,
    lane8_zipSimdLanes_true8 _ _ _ hi, lane8_bic8h_f0 _ hi, cst16_word_eq, lane8_cst099f hi, lane8_cst30 hi, hsh,
    hlane_xor, AtomSep.Pure.lane8_and, hlane_xor, AtomSep.Pure.lane8_not _ hi, lane8_cstMask hi,
    lane8_ushll8h0 _ hi, lane8_mapSimdLanes_false8 _ _ (by omega : i / 2 < 16),
    ite_eq_left (by omega : i / 2 < 8), lane8_bic8h_f0 _ hi,
    lane8_evalSimdPermute_zip1 _ _ hi, hlane_v (i / 2) (by omega)]
  by_cases he : i % 2 = 0
  · simp only [he, ↓reduceIte, hushr, hult, hite, hadd]
    rw [show (bs.getD (i / 2) 0#8 >>> 4) ^^^ (((bs.getD (i / 2) 0#8 >>> 4) ^^^ bs.getD (i / 2) 0#8) &&& ~~~255#8) =
        bs.getD (i / 2) 0#8 >>> 4 by bv_solve]
    exact hex_encode_hi_nibble upper (bs.getD (i / 2) 0#8)
  · simp only [he, ↓reduceIte, hult, hite, hadd]
    rw [show 0#8 ^^^ ((0#8 ^^^ (bs.getD (i / 2) 0#8 &&& 15#8)) &&& ~~~0#8) =
        bs.getD (i / 2) 0#8 &&& 0x0f#8 by bv_solve]
    exact hex_encode_lo_nibble upper (bs.getD (i / 2) 0#8)

private theorem uuidFormatSimple_split (upper : Bool) (uuid : List (BitVec 8)) :
    ((List.range 16).map fun j => let b := (uuid.take 8).getD (j / 2) 0#8
      if j % 2 = 0 then encodeHexNibble upper (b >>> 4) else encodeHexNibble upper (b &&& 0x0f#8)) ++
    ((List.range 16).map fun j => let b := (uuid.drop 8).getD (j / 2) 0#8
      if j % 2 = 0 then encodeHexNibble upper (b >>> 4) else encodeHexNibble upper (b &&& 0x0f#8)) =
    uuidFormatSimple upper uuid := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [uuidFormatSimple, List.getElem_append, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  by_cases h16 : j < 16
  · simp only [h16, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : j / 2 < 8)]
  · simp only [h16, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show 8 + (j - 16) / 2 = j / 2 by omega, show (j - 16) % 2 = j % 2 by omega]

private def formatSimpleProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := uuidFormatSimple_l2, cc := 0 }

private def formatSimpleEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.atomAddr cst16_off30Atom.id
              else pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id)
    uuidFormatSimple_ccTable

private theorem uuid_format_simple_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dstPtr uuidPtr upperX : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8))
    (hlen : uuid.length = 16) :
    (ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes ∗
      ptsToUninit dstPtr 32 ∗ ptsTo uuidPtr dq uuid) ⊢
    wpProgCall arm64V4Arch .erased formatSimpleProg (formatSimpleEnv pl)
      { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
      [.int .w64 dstPtr, .int .w64 uuidPtr, .int .w64 upperX]
      (fun rets => ⌜rets = []⌝ ∗ ptsTo uuidPtr dq uuid ∗
        ptsTo dstPtr .full (uuidFormatSimple (upperX.truncate 32 != 0#32) uuid)) := by
  prog_inline; intro ab _
  have hro_len : cst16_off30Atom.bytes.length = 16 := by decide
  prog_steps
  have hcond : (!(BitVec.truncate 32 upperX == 0#32)) = (upperX.truncate 32 != 0#32) := rfl
  have hlo := formatSimpleHalf_eq (word64OfBytesLE (uuid.take 8) 0) (upperX.truncate 32 != 0#32)
    (uuid.take 8) (by simp [hlen]) rfl
  have hdt : (uuid.drop 8).take 8 = uuid.drop 8 := List.take_of_length_le (by simp [hlen])
  have hhi := formatSimpleHalf_eq (word64OfBytesLE ((uuid.drop 8).take 8) 0) (upperX.truncate 32 != 0#32)
    (uuid.drop 8) (by simp [hlen]) (by rw [hdt])
  rw [← uuidFormatSimple_split (upperX.truncate 32 != 0#32) uuid, ← hlo, ← hhi, hcond]
  have hmerge : ∀ v1 v2 : BitVec 128,
      (ptsTo dstPtr .full (leBytes128 v1) ∗ ptsTo (dstPtr + 16#64) .full (leBytes128 v2)) ⊢
      ptsTo dstPtr .full (leBytes128 v1 ++ leBytes128 v2) := fun _ _ => by
    rw [ptsTo_append (by simp)]; exact Entails.refl _
  refine Entails.trans ?_ (pure_sepConj_intro_left rfl (Entails.refl _))
  refine Entails.trans ?_ (sepConj_mono_right _ (hmerge _ _)); sep_cancel

theorem uuid_format_simple_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (uuidPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id) ctx
      { stackNeed := 0
        pre := fun rb => ⌜rb.x1 = uuidPtr ∧ rb.x2.truncate 32 = 0#32 ∧
            rb.x0.toNat + 32 ≤ 2 ^ 64 ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
          ptsToUninit rb.x0 32 ∗ ptsTo uuidPtr dq uuid
        post := fun rb _ => ptsTo uuidPtr dq uuid ∗ ptsTo rb.x0 .full (uuidFormatSimple false uuid) } := by
  have hLinked : Arm64ProgLinked onExit ctx formatSimpleProg (formatSimpleEnv pl) (fun _ => 0) .sysv :=
    arm64ProgLinked_single (arm64ExtSound_empty _ _ _) rfl fun envCtx hSym _ _ _ =>
      uuidFormatSimple_lowerSound onExit pl ctx envCtx hcode
        (Entails.trans (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _) atomVeneersLoaded_of_noCallRelocs)
        (fun d hd => by
          simp only [uuidFormatSimple_hints, List.mem_singleton] at hd; subst hd; rw [hSym]
          have hid : LibsignalBinary.Generated.Wire.cst16_off30AtomId = cst16_off30Atom.id := rfl
          simp [formatSimpleEnv, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            BitVec.ofInt, hid, BitVec.add_zero])
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_refl 0)
    (fun | [x0, x1, x2] => ⌜x1 = uuidPtr ∧ x2.truncate 32 = 0#32 ∧
            x0.toNat + 32 ≤ 2 ^ 64 ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
            ptsToUninit x0 32 ∗ ptsTo uuidPtr dq uuid
         | _ => ⌜False⌝)
    (fun | [x0, _, _], _ => ptsTo uuidPtr dq uuid ∗ ptsTo x0 .full (uuidFormatSimple false uuid) | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hlen => by
      match xs with
      | [x0, x1, x2] =>
        dsimp only [List.map]
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hro (roDataAtomLoaded_realizes_bytes _ _))) ?_
        rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx1, hx2, _, _, hlenU⟩ => ?_; subst hx1
        have hup : (x2.truncate 32 != 0#32) = false := by rw [hx2]; rfl
        refine Entails.trans (by sep_perm)
          (Entails.trans (uuid_format_simple_wp (onExit := onExit) (pl := pl) x0 x1 x2 dq uuid hlenU) ?_)
        refine wpProgCall_mono arm64V4Arch .erased formatSimpleProg (formatSimpleEnv pl)
          { tlsBase := 0#64 } (fun o _ => onExit o) fun rets => pure_sepConj_elim_left fun hr => by
            subst hr; simp [matchGprList, hup]; exact Entails.refl _
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

end V5Proofs

/-! ## Shared Address/SL Helpers & `decode_hex32` NEON SIMD Algebra -/

theorem add64_assoc_nat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (a + b) = (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem ptsTo_split_len {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (k : Nat)
    (hk : k ≤ bs.length) (hbound : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo addr dq bs = ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k) := by
  have heq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hlen : (bs.take k).length = k := by simp [List.length_take, hk]
  conv => lhs; rw [heq]
  rw [ptsTo_append (by simp; omega), hlen]

theorem bupd_to_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact AtomSep.ptsTo_uninit_of_full addr bs

theorem bupd_sep_join {P Q R S : SepProp} (h1 : P ⊢ |==> R) (h2 : Q ⊢ |==> S) :
    (P ∗ Q) ⊢ |==> (R ∗ S) := AtomSep.bupd_sep_pair h1 h2

theorem ptsTo_uninit_self_bupd (addr : BitVec 64) (n : Nat) :
    ptsToUninit addr n ⊢ |==> ptsToUninit addr n := bupd_intro _

private theorem lane8_word128OfBytesLE (bs : List (BitVec 8)) (hlen : bs.length = 16) (i : Nat) :
    lane8 (word128OfBytesLE bs 0) i = bs.getD i 0#8 := by
  have h : leBytes128 (word128OfBytesLE bs 0) = bs := by
    rw [leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have hget : (leBytes128 (word128OfBytesLE bs 0)).getD i 0#8 = bs.getD i 0#8 := by rw [h]
  rw [← hget, getD_leBytes128]

private theorem lane8_splat (b : BitVec 8) (v : BitVec 128)
    (hv : ∀ i : Fin 16, lane8 v i.val = b) (i : Nat) (hi : i < 16) : lane8 v i = b := hv ⟨i, hi⟩

@[expose] def c20 : BitVec 128 := 42702100946941297375796029167908167712#128
@[expose] def cd0 : BitVec 128 := 277563656155118432942674189591403090128#128
@[expose] def c99 : BitVec 128 := 204169420152563078078024764459060926873#128
@[expose] def c09 : BitVec 128 := 12009965891327239886942633203474172169#128
@[expose] def cfa : BitVec 128 := 333610163647978885748406477874282560250#128
@[expose] def ca9 : BitVec 128 := 225520470626033726765922779043015010729#128

private theorem lane8_c20 (i : Nat) (hi : i < 16) : lane8 c20 i = 0x20#8 := lane8_splat _ _ (by decide) i hi
private theorem lane8_cd0 (i : Nat) (hi : i < 16) : lane8 cd0 i = 0xd0#8 := lane8_splat _ _ (by decide) i hi
private theorem lane8_c99 (i : Nat) (hi : i < 16) : lane8 c99 i = 0x99#8 := lane8_splat _ _ (by decide) i hi
private theorem lane8_c09 (i : Nat) (hi : i < 16) : lane8 c09 i = 0x09#8 := lane8_splat _ _ (by decide) i hi
private theorem lane8_cfa (i : Nat) (hi : i < 16) : lane8 cfa i = 0xfa#8 := lane8_splat _ _ (by decide) i hi
private theorem lane8_ca9 (i : Nat) (hi : i < 16) : lane8 ca9 i = 0xa9#8 := lane8_splat _ _ (by decide) i hi

private theorem hex_inv_byte (c : BitVec 8) :
    ((if BitVec.ult 0x09#8 (c + 0xd0#8) then 0xff#8 else 0#8) &&&
     (if BitVec.ult ((c ||| 0x20#8) + 0x99#8) 0xfa#8 then 0xff#8 else 0#8)) =
    if isAsciiHexByte c then 0#8 else 0xff#8 := by revert c; decide

private theorem hex_nib_byte (c : BitVec 8) (h : isAsciiHexByte c = true) :
    let m : BitVec 8 := if BitVec.ult 0x09#8 (c + 0xd0#8) then 0xff#8 else 0#8
    let vd : BitVec 8 := (c ||| 0x20#8) + 0xa9#8
    let vn : BitVec 8 := c + 0xd0#8
    vd ^^^ ((vd ^^^ vn) &&& ~~~m) = decodeHexNibble c := by revert c h; decide

private theorem lane8_and_xor_not (a b : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (a ||| b) i = lane8 a i ||| lane8 b i ∧ lane8 (a &&& b) i = lane8 a i &&& lane8 b i ∧
    lane8 (a ^^^ b) i = lane8 a i ^^^ lane8 b i ∧ lane8 (~~~a) i = ~~~(lane8 a i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [AtomSep.Pure.getLsbD_lane8 _ _ _ hk, BitVec.getLsbD_not, BitVec.getLsbD_not,
      AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
    simp [hk, show i * 8 + k < 128 by omega]

private theorem bitvec_ult_zext8 (a b : BitVec 8) :
    BitVec.ult (a.zeroExtend 128) (b.zeroExtend 128) = BitVec.ult a b := by bv_solve

private theorem zext8_add_setWidth8 (a b : BitVec 8) :
    BitVec.setWidth 8 (a.zeroExtend 128 + b.zeroExtend 128) = a + b := by bv_solve

private theorem zext8_shl4_setWidth8 (a : BitVec 8) :
    BitVec.setWidth 8 ((a.zeroExtend 128) <<< 4) = a <<< 4 := by bv_solve

private theorem lane8_add16b (a b : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (zipSimdLanes true 8 a b (fun x y => x + y)) i = lane8 a i + lane8 b i := by
  rw [lane8_zipSimdLanes_true8 _ _ _ hi]; exact zext8_add_setWidth8 _ _

private theorem lane8_cmhi16b (a b : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (zipSimdLanes true 8 a b (fun x y => if BitVec.ult y x then 255#128 else 0#128)) i =
    if BitVec.ult (lane8 b i) (lane8 a i) then 0xff#8 else 0#8 := by
  rw [lane8_zipSimdLanes_true8 _ _ _ hi, bitvec_ult_zext8]; split <;> rfl

/-- `UMAXV 16B` loop over `v : BitVec 128` whose lanes are each `0#8` or `0xff#8`. -/
@[expose] def umaxv16bLoop (v : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:16] do
      let lane := (v >>> (i * 8)) &&& 255#128
      if BitVec.ult cur lane then cur := lane
    return cur

private theorem umaxv16bLoop_eq (v : BitVec 128)
    (h01 : ∀ i < 16, lane8 v i = 0#8 ∨ lane8 v i = 0xff#8) :
    (((umaxv16bLoop v).truncate 32).zeroExtend 64 &&& 1#64 == 0#64) = true ↔
      ∀ i < 16, lane8 v i = 0#8 := by
  have hstep : ∀ (xs : List Nat) (cur : BitVec 128),
      (cur = 0#128 ∨ cur = 0xff#128) → (∀ i ∈ xs, i < 16) →
      xs.foldl (fun c i => let l := (v >>> (i * 8)) &&& 255#128; if BitVec.ult c l then l else c) cur =
        if cur = 0#128 ∧ ∀ i ∈ xs, lane8 v i = 0#8 then 0#128 else 0xff#128 := by
    intro xs; induction xs with
    | nil => intro cur hc _; rcases hc with rfl | rfl <;> simp
    | cons j rest ih =>
      intro cur hc hlt
      simp only [List.foldl_cons]
      rw [show (v >>> (j * 8)) &&& 255#128 = (lane8 v j).zeroExtend 128 from mask8_shift_eq_zeroExtend_lane8 v j]
      rcases h01 j (hlt j (by simp)) with h0 | hff
      · rw [h0]; rcases hc with rfl | rfl
        · simp only [show BitVec.ult 0#128 ((0#8).zeroExtend 128) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [ih 0#128 (Or.inl rfl) (fun i hi => hlt i (by simp [hi]))]; simp [h0]
        · simp only [show BitVec.ult 0xff#128 ((0#8).zeroExtend 128) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [ih 0xff#128 (Or.inr rfl) (fun i hi => hlt i (by simp [hi]))]; simp
      · rw [hff]; rcases hc with rfl | rfl
        · simp only [show BitVec.ult 0#128 ((0xff#8).zeroExtend 128) = true by decide, ↓reduceIte]
          rw [show (0xff#8 : BitVec 8).zeroExtend 128 = 0xff#128 from rfl,
            ih 0xff#128 (Or.inr rfl) (fun i hi => hlt i (by simp [hi]))]; simp [hff]
        · simp only [show BitVec.ult 0xff#128 ((0xff#8).zeroExtend 128) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [ih 0xff#128 (Or.inr rfl) (fun i hi => hlt i (by simp [hi]))]; simp
  have hfor : ∀ (xs : List Nat) (init : BitVec 128),
      (forIn (m := Id) xs init fun i c =>
        if c.ult (v >>> (i * 8) &&& 255#128) = true then pure (ForInStep.yield (v >>> (i * 8) &&& 255#128))
        else pure (ForInStep.yield c)).run =
      xs.foldl (fun c i => let l := (v >>> (i * 8)) &&& 255#128; if BitVec.ult c l then l else c) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih => intro init; simp only [List.forIn_cons, List.foldl_cons]; split <;> exact ih _
  have hfold : umaxv16bLoop v =
      (List.range 16).foldl (fun c i => let l := (v >>> (i * 8)) &&& 255#128; if BitVec.ult c l then l else c) 0#128 := by
    unfold umaxv16bLoop; simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrg : List.range' 0 16 1 = List.range 16 := by decide
    simp only [Std.Legacy.Range.size, show (16 - 0 + 1 - 1) / 1 = 16 by decide, hrg]
    exact hfor (List.range 16) 0#128
  rw [hfold, hstep (List.range 16) 0#128 (Or.inl rfl) (fun i hi => List.mem_range.mp hi)]
  by_cases hall : ∀ i < 16, lane8 v i = 0#8
  · rw [ite_eq_left ⟨rfl, fun i hi => hall i (List.mem_range.mp hi)⟩]
    exact ⟨fun _ => hall, fun _ => by decide⟩
  · rw [ite_eq_right (fun h => hall (fun i hi => h.2 i (List.mem_range.mpr hi)))]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hall⟩

/-- Pure vector algebra matching `uuid::parser::decode_hex32` Block 0 + Block 2. -/
@[expose] def decodeHex32InvVec (qLo qHi : BitVec 128) : BitVec 128 :=
  let loLow := qLo ||| c20
  let hiLow := qHi ||| c20
  let loSub0 := zipSimdLanes true 8 qLo cd0 (fun a b => a + b)
  let hiSub0 := zipSimdLanes true 8 qHi cd0 (fun a b => a + b)
  let hiSubA := zipSimdLanes true 8 hiLow c99 (fun a b => a + b)
  let loSubA := zipSimdLanes true 8 loLow c99 (fun a b => a + b)
  let loND := zipSimdLanes true 8 loSub0 c09 (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  let hiND := zipSimdLanes true 8 hiSub0 c09 (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  let hiNA := zipSimdLanes true 8 cfa hiSubA (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  let loNA := zipSimdLanes true 8 cfa loSubA (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  (hiND &&& hiNA) ||| (loND &&& loNA)

@[expose] def decodeHex32OutVec (qLo qHi : BitVec 128) : BitVec 128 :=
  let loLow := qLo ||| c20
  let hiLow := qHi ||| c20
  let loSub0 := zipSimdLanes true 8 qLo cd0 (fun a b => a + b)
  let hiSub0 := zipSimdLanes true 8 qHi cd0 (fun a b => a + b)
  let loND := zipSimdLanes true 8 loSub0 c09 (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  let hiND := zipSimdLanes true 8 hiSub0 c09 (fun a b => if BitVec.ult b a then 255#128 else 0#128)
  let hiAN := zipSimdLanes true 8 hiLow ca9 (fun a b => a + b)
  let loAN := zipSimdLanes true 8 loLow ca9 (fun a b => a + b)
  let hiNib := hiAN ^^^ ((hiAN ^^^ hiSub0) &&& ~~~hiND)
  let loNib := loAN ^^^ ((loAN ^^^ loSub0) &&& ~~~loND)
  let evens := AtomSep.evalSimdPermuteVal true 0#2 0b001#3 loNib hiNib
  let odds := AtomSep.evalSimdPermuteVal true 0#2 0b101#3 loNib hiNib
  mapSimdLanes true 8 evens (fun a => a <<< 4) ||| odds

theorem decodeHex32Inv_valid_iff (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    (((umaxv16bLoop (decodeHex32InvVec (word128OfBytesLE (bs.take 16) 0)
        (word128OfBytesLE (bs.drop 16) 0))).truncate 32).zeroExtend 64 &&& 1#64 == 0#64) =
      bs.all isAsciiHexByte := by
  let qLo := word128OfBytesLE (bs.take 16) 0
  let qHi := word128OfBytesLE (bs.drop 16) 0
  have hlane : ∀ i < 16, lane8 (decodeHex32InvVec qLo qHi) i =
      ((if isAsciiHexByte (bs.getD (i + 16) 0#8) then 0#8 else 0xff#8) |||
       (if isAsciiHexByte (bs.getD i 0#8) then 0#8 else 0xff#8)) := by
    intro i hi; unfold decodeHex32InvVec
    rw [(lane8_and_xor_not _ _ hi).1, (lane8_and_xor_not _ _ hi).2.1, (lane8_and_xor_not _ _ hi).2.1,
      lane8_cmhi16b _ _ hi, lane8_cmhi16b _ _ hi, lane8_cmhi16b _ _ hi, lane8_cmhi16b _ _ hi,
      lane8_add16b _ _ hi, lane8_add16b _ _ hi, lane8_add16b _ _ hi, lane8_add16b _ _ hi,
      (lane8_and_xor_not _ _ hi).1, (lane8_and_xor_not _ _ hi).1,
      lane8_c20 i hi, lane8_cd0 i hi, lane8_c99 i hi, lane8_c09 i hi, lane8_cfa i hi,
      lane8_word128OfBytesLE (bs.take 16) (by simp [hlen]) i,
      lane8_word128OfBytesLE (bs.drop 16) (by simp [hlen]) i, hex_inv_byte, hex_inv_byte]
    simp [List.getD_eq_getElem?_getD, hi, List.getElem?_drop, Nat.add_comm]
  have h01 : ∀ i < 16, lane8 (decodeHex32InvVec qLo qHi) i = 0#8 ∨
      lane8 (decodeHex32InvVec qLo qHi) i = 0xff#8 := fun i hi => by
    rw [hlane i hi]; cases isAsciiHexByte (bs.getD (i + 16) 0#8) <;> cases isAsciiHexByte (bs.getD i 0#8) <;> simp
  apply Bool.eq_iff_iff.mpr; rw [umaxv16bLoop_eq _ h01, List.all_eq_true]
  constructor
  · intro hall x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases h16 : j < 16
    · have h0 := hall j h16; rw [hlane j h16] at h0
      cases hL : isAsciiHexByte (bs.getD (j + 16) 0#8) <;> cases hR : isAsciiHexByte (bs.getD j 0#8) <;>
        simp only [hL, hR, Bool.false_eq_true, ↓reduceIte] at h0
      · cases h0
      · cases h0
      · cases h0
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hR
    · have h0 := hall (j - 16) (by omega); rw [hlane (j - 16) (by omega), show j - 16 + 16 = j by omega] at h0
      cases hL : isAsciiHexByte (bs.getD j 0#8) <;> cases hR : isAsciiHexByte (bs.getD (j - 16) 0#8) <;>
        simp only [hL, hR, Bool.false_eq_true, ↓reduceIte] at h0
      · cases h0
      · cases h0
      · cases h0
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hL
  · intro hall i hi; rw [hlane i hi]
    have h1 : isAsciiHexByte (bs.getD (i + 16) 0#8) = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hall _ (List.getElem_mem _)
    have h2 : isAsciiHexByte (bs.getD i 0#8) = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hall _ (List.getElem_mem _)
    simp only [h1, h2, ↓reduceIte]; rfl

theorem decodeHex32Out_eq (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hall : bs.all isAsciiHexByte = true) :
    leBytes128 (decodeHex32OutVec (word128OfBytesLE (bs.take 16) 0)
        (word128OfBytesLE (bs.drop 16) 0)) = decodeHex32Bytes bs := by
  have hhex : ∀ j < 32, isAsciiHexByte (bs.getD j 0#8) = true := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.all_eq_true.mp hall _ (List.getElem_mem _)
  let qLo := word128OfBytesLE (bs.take 16) 0
  let qHi := word128OfBytesLE (bs.drop 16) 0
  refine leBytes128_eq_of_lane8 (decodeHex32Bytes_length bs) fun i hi => ?_
  unfold decodeHex32OutVec decodeHex32Bytes
  rw [(lane8_and_xor_not _ _ hi).1, lane8_mapSimdLanes_true8 _ _ hi, zext8_shl4_setWidth8,
    lane8_evalSimdPermute_uzp1 _ _ hi, lane8_evalSimdPermute_uzp2 _ _ hi]
  have hNib : ∀ (q : BitVec 128) (half : List (BitVec 8)) (off k : Nat),
      half.length = 16 → (∀ t < 16, half.getD t 0#8 = bs.getD (off + t) 0#8) →
      off + 16 ≤ 32 → q = word128OfBytesLE half 0 → k < 16 →
      let low := q ||| c20
      let sub0 := zipSimdLanes true 8 q cd0 (fun a b => a + b)
      let nd := zipSimdLanes true 8 sub0 c09 (fun a b => if BitVec.ult b a then 255#128 else 0#128)
      let an := zipSimdLanes true 8 low ca9 (fun a b => a + b)
      lane8 (an ^^^ ((an ^^^ sub0) &&& ~~~nd)) k = decodeHexNibble (bs.getD (off + k) 0#8) := by
    intro q half off k hhl hget hoff hq hk; subst hq; dsimp only
    rw [(lane8_and_xor_not _ _ hk).2.2.1, (lane8_and_xor_not _ _ hk).2.1, (lane8_and_xor_not _ _ hk).2.2.1,
      (lane8_and_xor_not _ 0#128 hk).2.2.2, lane8_add16b _ _ hk, lane8_add16b _ _ hk,
      lane8_cmhi16b _ _ hk, lane8_add16b _ _ hk, (lane8_and_xor_not _ _ hk).1,
      lane8_c20 k hk, lane8_cd0 k hk, lane8_c09 k hk, lane8_ca9 k hk,
      lane8_word128OfBytesLE half hhl k, hget k hk]
    exact hex_nib_byte _ (hhex (off + k) (by omega))
  have hloGet : ∀ t < 16, (bs.take 16).getD t 0#8 = bs.getD (0 + t) 0#8 := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left ht, Nat.zero_add]
  have hhiGet : ∀ t < 16, (bs.drop 16).getD t 0#8 = bs.getD (16 + t) 0#8 := fun t _ => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceIte]
    rw [hNib qLo (bs.take 16) 0 (2 * i) (by simp [hlen]) hloGet (by omega) rfl (by omega),
      hNib qLo (bs.take 16) 0 (2 * i + 1) (by simp [hlen]) hloGet (by omega) rfl (by omega),
      Nat.zero_add, Nat.zero_add]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  · simp only [hi8, ↓reduceIte]
    rw [hNib qHi (bs.drop 16) 16 (2 * (i - 8)) (by simp [hlen]) hhiGet (by omega) rfl (by omega),
      hNib qHi (bs.drop 16) 16 (2 * (i - 8) + 1) (by simp [hlen]) hhiGet (by omega) rfl (by omega),
      show 16 + 2 * (i - 8) = 2 * i by omega, show 16 + (2 * (i - 8) + 1) = 2 * i + 1 by omega]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

end LibsignalBinary.Proofs.Wire.UuidAux
