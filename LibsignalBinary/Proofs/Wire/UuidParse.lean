/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.Uuid -- proof-setup: allow-public-import
import ProofLib
import ProofLib.VDec
import GeneratedLean.VDec.WireUuidTryParseDecomp
import GeneratedLean.VDec.WireUuidMethodTryParseDecomp

/-!
# `uuid::parser::try_parse` & `Uuid::try_parse` Verification (`Wire.UuidParse`)

Verifies `_RNvNtCs5kWHGNG4FWL_4uuid6parser9try_parse` (`uuidParserTryParseSym`) and
`_RNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parse` (`uuidTryParseSym`) via `ProofLib.VDec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidParse

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToUninit CodeAtomLoaded emp sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
)
open LibsignalBinary.Proofs.Wire.Uuid (
  uuidParserTryParseSym uuidTryParseSym parseHex32 parseHyphenated36 uuidUrnPrefix uuidTryParse
  UuidDecodeHex32ResultOwn UuidParserResultOwn UuidTryParseResultOwn uuidDecodeHex32Spec uuid_decode_hex32_atom_ok
)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnvOn_1
  calleeEntryOkOn_abi_atom_atOffsets calleeEntryOkOn_abi_sret_atOffsets
  liftFnAtom_abi_sret_sound_alloca_bounds_on liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_on
)
open GeneratedLean.VDec.WireUuidTryParseDecomp (
  wireUuidTryParseMachCFG wireUuidTryParseHints wireUuidTryParseIR wireUuidTryParse_decompiled
)
open GeneratedLean.VDec.WireUuidMethodTryParseDecomp (
  wireUuidMethodTryParseMachCFG wireUuidMethodTryParseHints wireUuidMethodTryParseIR wireUuidMethodTryParse_decompiled
)

/-! ## 1. Public `AbiSpec` Contracts -/

/-- AAPCS64 contract for `uuid::parser::try_parse` (`sret` in `x8`, `&str` in `(x0, x1)`). -/
@[expose] def uuidParserTryParseSpec (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs
  post := fun _ _ => ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (uuidTryParse bs)

/-- AAPCS64 contract for `Uuid::try_parse` (`sret` in `x8`, `&str` in `(x0, x1)`). -/
@[expose] def uuidTryParseSpec (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      outPtr.toNat + 20 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsToUninit outPtr 20 ∗ ptsTo srcPtr dq bs
  post := fun _ _ => ptsTo srcPtr dq bs ∗ UuidTryParseResultOwn outPtr (uuidTryParse bs)

/-! ## 2. Pure Slice, Byte-Packing, & Spatial Helpers -/

private theorem drop_take_one_getD {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    (bs.drop k).take 1 = [bs.getD k 0#8] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  cases hdrop : bs.drop k with
  | nil => have hlen := congrArg List.length hdrop; simp at hlen; omega
  | cons b rest =>
    have h0 : (bs.drop k)[0]? = some b := by simp [hdrop]
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk] at h0; injection h0 with hb; subst hb; rfl

private theorem split_ptsTo_hyp36 (hypPtr : BitVec 64) (dq : Dfrac) (hbs : List (BitVec 8)) (h36 : hbs.length = 36) :
    ptsTo hypPtr dq hbs =
      (ptsTo hypPtr dq (hbs.take 8) ∗ ptsTo (hypPtr + 8#64) dq [hbs.getD 8 0#8] ∗
       ptsTo (hypPtr + 9#64) dq ((hbs.drop 9).take 4) ∗ ptsTo (hypPtr + 13#64) dq [hbs.getD 13 0#8] ∗
       ptsTo (hypPtr + 14#64) dq ((hbs.drop 14).take 4) ∗ ptsTo (hypPtr + 18#64) dq [hbs.getD 18 0#8] ∗
       ptsTo (hypPtr + 19#64) dq ((hbs.drop 19).take 4) ∗ ptsTo (hypPtr + 23#64) dq [hbs.getD 23 0#8] ∗
       ptsTo (hypPtr + 24#64) dq ((hbs.drop 24).take 8) ∗ ptsTo (hypPtr + 32#64) dq ((hbs.drop 32).take 4)) := by
  have hsplit : hbs = hbs.take 8 ++ [hbs.getD 8 0#8] ++ (hbs.drop 9).take 4 ++ [hbs.getD 13 0#8] ++
      (hbs.drop 14).take 4 ++ [hbs.getD 18 0#8] ++ (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8] ++
      (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 := by
    have h := (List.take_of_length_le (l := hbs) (i := 36) (by omega)).symm
    have hs : ∀ a b, hbs.take (a + b) = hbs.take a ++ (hbs.drop a).take b := fun _ _ => List.take_add
    rw [show (36 : Nat) = 32 + 4 from rfl, hs, show (32 : Nat) = 24 + 8 from rfl, hs,
        show (24 : Nat) = 23 + 1 from rfl, hs, drop_take_one_getD (by omega), show (23 : Nat) = 19 + 4 from rfl, hs,
        show (19 : Nat) = 18 + 1 from rfl, hs, drop_take_one_getD (by omega), show (18 : Nat) = 14 + 4 from rfl, hs,
        show (14 : Nat) = 13 + 1 from rfl, hs, drop_take_one_getD (by omega), show (13 : Nat) = 9 + 4 from rfl, hs,
        show (9 : Nat) = 8 + 1 from rfl, hs, drop_take_one_getD (by omega)] at h
    simpa only [List.append_assoc] using h
  conv => lhs; rw [hsplit]
  simp only [List.append_assoc]; iterate 9 (rw [AtomSep.ptsTo_append (by simp [h36])])
  simp only [List.length_take, List.length_drop, List.length_singleton, h36, BitVec.add_assoc]; rfl

private theorem split_ptsTo_urn45 (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h45 : bs.length = 45) :
    bs.take 9 = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
                 bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] ∧
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq [bs.getD 0 0#8] ∗ ptsTo (srcPtr + 1#64) dq [bs.getD 1 0#8] ∗
       ptsTo (srcPtr + 2#64) dq [bs.getD 2 0#8] ∗ ptsTo (srcPtr + 3#64) dq [bs.getD 3 0#8] ∗
       ptsTo (srcPtr + 4#64) dq [bs.getD 4 0#8] ∗ ptsTo (srcPtr + 5#64) dq [bs.getD 5 0#8] ∗
       ptsTo (srcPtr + 6#64) dq [bs.getD 6 0#8] ∗ ptsTo (srcPtr + 7#64) dq [bs.getD 7 0#8] ∗
       ptsTo (srcPtr + 8#64) dq [bs.getD 8 0#8] ∗ ptsTo (srcPtr + 9#64) dq (bs.drop 9)) := by
  have htake9 : bs.take 9 = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
      bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] := by
    apply List.ext_getElem (by simp [h45]); intro i hi1 _; simp only [List.getElem_take]
    have hi9 : i < 9 := by simpa [h45] using hi1
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    | _ + 9 => omega
  refine ⟨htake9, ?_⟩
  have h9 : bs = [bs.getD 0 0#8] ++ ([bs.getD 1 0#8] ++ ([bs.getD 2 0#8] ++ ([bs.getD 3 0#8] ++ ([bs.getD 4 0#8] ++
      ([bs.getD 5 0#8] ++ ([bs.getD 6 0#8] ++ ([bs.getD 7 0#8] ++ ([bs.getD 8 0#8] ++ bs.drop 9)))))))) := by
    rw [← List.take_append_drop 9 bs, htake9]; rfl
  conv => lhs; rw [h9]
  iterate 9 (rw [AtomSep.ptsTo_append (by simp [h45])]; simp only [List.length_singleton])
  simp only [BitVec.add_assoc]; rfl

private theorem leBytes64_or_shl32 (w1 w2 : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 w1 ||| BitVec.zeroExtend 64 w2 <<< 32) = leBytes32 w1 ++ leBytes32 w2 := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem roundtrip_u32 {c : List (BitVec 8)} (hc : c.length = 4) : leBytes32 (word32OfBytesLE c 0) = c := by
  rw [leBytes32_word32OfBytesLE (by omega)]; simp only [List.drop_zero, ← hc, List.take_length]

private theorem roundtrip_u64 {c : List (BitVec 8)} (hc : c.length = 8) : leBytes64 (word64OfBytesLE c 0) = c := by
  rw [leBytes64_word64OfBytesLE (by omega)]; simp only [List.drop_zero, ← hc, List.take_length]

private theorem roundtrip_u128 {c : List (BitVec 8)} (hc : c.length = 16) : leBytes128 (word128OfBytesLE c 0) = c := by
  rw [leBytes128_word128OfBytesLE (by omega)]; simp only [List.drop_zero, ← hc, List.take_length]

private theorem byte_eq_of_sub32_zero {b c : BitVec 8} (h : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 c) : b = c := by
  ext i hi; simpa [hi, show i < 32 by omega] using congrArg (fun x => x.getLsbD i) h

private theorem byte_ne_of_sub32_ne {b c : BitVec 8} (h : (!BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 c) = true) : b ≠ c :=
  fun heq => by subst heq; simp at h

private theorem byte_eq_of_sub32_ne_false {b c : BitVec 8} (h : (!BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 c) = false) : b = c :=
  byte_eq_of_sub32_zero (by simpa using h)

private theorem parseHyphenated36_none_of_ne {hbs : List (BitVec 8)} {k : Nat}
    (hk : k = 8 ∨ k = 13 ∨ k = 18 ∨ k = 23) (hne : hbs.getD k 0#8 ≠ 0x2d#8) : parseHyphenated36 hbs = none := by
  unfold parseHyphenated36; rcases hk with rfl | rfl | rfl | rfl <;> (rw [beq_eq_false_iff_ne.mpr hne]; simp)

private theorem pack_parser_ok (sretPtr : BitVec 64) (uuid : List (BitVec 8)) (huuid16 : uuid.length = 16) :
    (ptsTo sretPtr .full uuid ∗ AtomSep.ptsToU8 (sretPtr + 16#64) .full 0xff#8) ⊢ UuidParserResultOwn sretPtr (some uuid) := by
  dsimp only [UuidParserResultOwn, AtomSep.ptsToU8]
  have happ := AtomSep.ptsTo_append (addr := sretPtr) (dq := .full) (bs1 := uuid) (bs2 := [0xff#8]) (by simp [huuid16])
  rw [huuid16] at happ; exact Entails.trans (Entails.of_eq happ.symm) (pure_sepConj_intro_left huuid16 Entails.rfl)

private theorem pack_parser_err (sretPtr w0 w1 : BitVec 64) (tag : BitVec 8) (htag : tag ≠ 0xff#8) :
    (AtomSep.ptsToU64 sretPtr .full w0 ∗ AtomSep.ptsToU64 (sretPtr + 8#64) .full w1 ∗
      AtomSep.ptsToU8 (sretPtr + 16#64) .full tag) ⊢ UuidParserResultOwn sretPtr none := by
  dsimp only [UuidParserResultOwn, AtomSep.ptsToU64, AtomSep.ptsToU8]
  have hp := (AtomSep.ptsTo_append (addr := sretPtr) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp)).symm
  have happ := AtomSep.ptsTo_append (addr := sretPtr) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := [tag]) (by simp)
  have h8 : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  simp only [List.length_append, h8] at hp happ; rw [← AtomSep.sepConj_assoc, hp, ← happ]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ leBytes64 w1))
  refine Entails.trans ?_ (sepExists_intro _ tag)
  exact pure_sepConj_intro_left ⟨by simp, htag⟩ Entails.rfl

private theorem forget_decode_hex32 (p : BitVec 64) (outRes : Option (List (BitVec 8))) :
    UuidDecodeHex32ResultOwn p outRes ⊢ |==> ptsToUninit p 17 := by
  cases outRes with
  | none =>
    dsimp only [UuidDecodeHex32ResultOwn]
    refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full _ [0#8]) Entails.rfl)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    rw [AtomSep.ptsToUninit_add (addr := p) (m := 1) (n := 16) (by decide)]; exact Entails.rfl
  | some u =>
    dsimp only [UuidDecodeHex32ResultOwn]
    refine AtomSep.pure_sepConj_elim_left fun hu16 => ?_
    rw [show (17 : Nat) = (1#8 :: u).length by simp [hu16]]; exact AtomSep.ptsTo_uninit_of_full _ (1#8 :: u)

private theorem forget_uninit_56_hyp (p : BitVec 64) (hex : List (BitVec 8)) (h32 : hex.length = 32)
    (outRes : Option (List (BitVec 8))) :
    (ptsTo p .full hex ∗ ptsToUninit (p + 32#64) 4 ∗
      UuidDecodeHex32ResultOwn (p + 36#64) outRes ∗ ptsToUninit (p + 53#64) 3) ⊢ |==> ptsToUninit p 56 := by
  have hu32 : ptsTo p .full hex ⊢ |==> ptsToUninit p 32 := by rw [← h32]; exact AtomSep.ptsTo_uninit_of_full p hex
  refine Entails.trans (AtomSep.sepConj_mono hu32 (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (forget_decode_hex32 _ _) Entails.rfl))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_l _ _)) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  rw [AtomSep.ptsToUninit_add (addr := p) (m := 32) (n := 24) (by decide),
      AtomSep.ptsToUninit_add (addr := p + 32#64) (m := 4) (n := 20) (by decide),
      AtomSep.ptsToUninit_add (addr := p + 32#64 + 4#64) (m := 17) (n := 3) (by decide),
      show p + 32#64 + 4#64 = p + 36#64 by bv_solve, show p + 36#64 + 17#64 = p + 53#64 by bv_solve]; exact Entails.rfl

private theorem forget_uninit_56_simple (p : BitVec 64) (outRes : Option (List (BitVec 8))) :
    (UuidDecodeHex32ResultOwn p outRes ∗ ptsToUninit (p + 17#64) 39) ⊢ |==> ptsToUninit p 56 := by
  refine Entails.trans (AtomSep.sepConj_mono (forget_decode_hex32 _ _) Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [AtomSep.ptsToUninit_add (addr := p) (m := 17) (n := 39) (by decide)]; exact Entails.rfl

private theorem forget_uninit_24_parser (p : BitVec 64) (res : Option (List (BitVec 8))) :
    (UuidParserResultOwn p res ∗ ptsToUninit (p + 17#64) 7) ⊢ |==> ptsToUninit p 24 := by
  have hu17 : UuidParserResultOwn p res ⊢ |==> ptsToUninit p 17 := by
    cases res with
    | none =>
      dsimp only [UuidParserResultOwn]
      refine AtomSep.sepExists_elim fun e => AtomSep.sepExists_elim fun t => AtomSep.pure_sepConj_elim_left fun ⟨he, _⟩ => ?_
      rw [show (17 : Nat) = (e ++ [t]).length by simp [he]]; exact AtomSep.ptsTo_uninit_of_full _ (e ++ [t])
    | some u =>
      dsimp only [UuidParserResultOwn]; refine AtomSep.pure_sepConj_elim_left fun hu => ?_
      rw [show (17 : Nat) = (u ++ [0xff#8]).length by simp [hu]]; exact AtomSep.ptsTo_uninit_of_full _ (u ++ [0xff#8])
  refine Entails.trans (AtomSep.sepConj_mono hu17 Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [AtomSep.ptsToUninit_add (addr := p) (m := 17) (n := 7) (by decide)]; exact Entails.rfl

private theorem irFnOkAllocaBounds_sret2 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AbiSpec} {retCount : Nat}
    (h : ∀ ab sret a0 a1, VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      VDec.IR.IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1] (s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ VDec.IR.allocasUninit ab [] 0
          | _ => VDec.Lift.abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    VDec.IR.IRFnOkAllocaBounds fn callees (abiCallSpecSret 2 retCount s) := by
  intro ab args hbd
  cases hp : VDec.Lift.packArgsSret 2 args with
  | none => change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 2 args) ⌜False⌝ _ ∗ _) _; rw [hp]; exact VDec.IR.IRReaches.pure_left False.elim
  | some _ =>
    rcases args with _ | ⟨v8, r1⟩; · simp [VDec.Lift.packArgsSret] at hp
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hp
    rcases r1 with _ | ⟨v0, r2⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r2 with _ | ⟨v1, r3⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r3 with _ | _; · exact h ab _ _ _ hbd
    simp [VDec.Lift.packArgsAux] at hp

/-! ## 3. `uuid::parser::try_parse` (`uuidParserTryParseSym`) -/

set_option maxHeartbeats 400000 in
theorem uuid_parser_try_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id) ctx
      (uuidParserTryParseSpec sretPtr srcPtr dq bs) := by
  let callees := calleeEnvOfList pl wireUuidTryParseMachCFG.symSigs
    [fun s => ∃ outPtr p dq' src, s = abiCallSpec 2 0 (uuidDecodeHex32Spec outPtr p dq' src)]
  refine liftFnAtom_abi_sret_sound_alloca_bounds_on
    rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom wireUuidTryParseMachCFG wireUuidTryParseHints
    wireUuidTryParseIR callees (uuidParserTryParseSpec sretPtr srcPtr dq bs) 2 0
    hcode wireUuidTryParse_decompiled (by decide) rfl (by decide) (by decide) (by rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ ?_
  · refine calleeAbiEnvOn_1 (calleeEntryOkOn_abi_atom_atOffsets [0x94, 0x154] (by rfl)
      (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
      (fun _ ⟨outPtr, p, dq', src, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [uuidDecodeHex32Spec, wireUuidTryParseHints]; omega,
        uuid_decode_hex32_atom_ok outPtr p dq' src hcode_dec⟩) (by decide))
  · refine irFnOkAllocaBounds_sret2 fun ab x8 x0 x1 hbd => ?_
    dsimp only [uuidParserTryParseSpec, wireUuidTryParseIR]
    have hab56 : (ab 0).toNat + 56 ≤ 2 ^ 64 := Nat.le_trans (hbd 0 56 rfl).2 (by unfold Arm64.USER_VA_LIMIT; omega)
    rw [show VDec.IR.allocasUninit ab [56] 0 = ptsToUninit (ab 0) 56 from AtomSep.sepConj_emp _]
    ir_pure_left ⟨hx8, hx0, hx1, hsret17, hsrc_bnd, hlen64⟩; subst x8 x0 x1
    have hsplit_sret : ptsToUninit sretPtr 17 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 1) :=
      AtomSep.ptsToUninit_add (addr := sretPtr) (m := 16) (n := 1) (by decide)
    let tpost := VDec.Lift.abiCallPostSret (uuidParserTryParseSpec sretPtr srcPtr dq bs)
        [.i64 sretPtr, .i64 srcPtr, .i64 (BitVec.ofNat 64 bs.length)] 0
    let retPost := fun rv : List VDec.IR.Val => tpost rv ∗ ptsToUninit (ab 0) 56
    have hB26 : ∀ (lenW : BitVec 64), uuidTryParse bs = none →
        VDec.IR.IRReaches wireUuidTryParseIR callees ab retPost 26 [.i64 sretPtr, .i64 srcPtr, .i64 lenW]
          (ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs ∗ ptsToUninit (ab 0) 56) (tailPost := tpost) := by
      intro lenW hnone; ir_enter; ir_sep_rw [hsplit_sret]; ir_steps
      dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
      rw [hnone]; change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr none) ∗ ptsToUninit (ab 0) 56
      sep_rw [pack_parser_err sretPtr srcPtr lenW 0#8 (by decide)]; sep_perm
    have hB3 : ∀ (hypPtr : BitVec 64) (hbs : List (BitVec 8)) (frameSrc : SepProp),
        hbs.length = 36 → hypPtr.toNat + 36 ≤ 2 ^ 64 → uuidTryParse bs = parseHyphenated36 hbs →
        (ptsTo hypPtr dq hbs ∗ frameSrc ⊢ ptsTo srcPtr dq bs) →
        VDec.IR.IRReaches wireUuidTryParseIR callees ab retPost 3 [.i64 hypPtr, .i64 sretPtr]
          (ptsToUninit sretPtr 17 ∗ ptsTo hypPtr dq hbs ∗ frameSrc ∗ ptsToUninit (ab 0) 56) (tailPost := tpost) := by
      intro hypPtr hbs frameSrc h36 hhyp36 hparse_eq hrepack
      have hB27 : parseHyphenated36 hbs = none →
          VDec.IR.IRReaches wireUuidTryParseIR callees ab retPost 27 [.i64 sretPtr, .i64 hypPtr]
            (ptsToUninit sretPtr 17 ∗ ptsTo hypPtr dq hbs ∗ frameSrc ∗ ptsToUninit (ab 0) 56) (tailPost := tpost) := by
        intro hnone; ir_enter; ir_sep_rw [hsplit_sret]; ir_steps
        dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
        rw [hparse_eq, hnone]; change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr none) ∗ ptsToUninit (ab 0) 56
        sep_rw [pack_parser_err sretPtr hypPtr 36#64 2#8 (by decide)]; sep_rw [hrepack]; sep_perm
      have hpts36 := split_ptsTo_hyp36 hypPtr dq hbs h36
      ir_enter; ir_sep_rw [hpts36]
      ir_steps; ir_branch hbr8; · ir_sep_rw [hpts36.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB27 (parseHyphenated36_none_of_ne (k := 8) (by decide) (byte_ne_of_sub32_ne (c := 0x2d#8) hbr8)))
      have hb8 := byte_eq_of_sub32_ne_false (c := 0x2d#8) hbr8
      ir_enter; ir_steps; ir_branch hbr13; · ir_sep_rw [hpts36.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB27 (parseHyphenated36_none_of_ne (k := 13) (by decide) (byte_ne_of_sub32_ne (c := 0x2d#8) hbr13)))
      have hb13 := byte_eq_of_sub32_ne_false (c := 0x2d#8) hbr13
      ir_enter; ir_steps; ir_branch hbr18; · ir_sep_rw [hpts36.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB27 (parseHyphenated36_none_of_ne (k := 18) (by decide) (byte_ne_of_sub32_ne (c := 0x2d#8) hbr18)))
      have hb18 := byte_eq_of_sub32_ne_false (c := 0x2d#8) hbr18
      ir_enter; ir_steps; ir_branch hbr23; · ir_sep_rw [hpts36.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB27 (parseHyphenated36_none_of_ne (k := 23) (by decide) (byte_ne_of_sub32_ne (c := 0x2d#8) hbr23)))
      have hb23 := byte_eq_of_sub32_ne_false (c := 0x2d#8) hbr23
      ir_enter
      have hab_split : ptsToUninit (ab 0) 56 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToUninit (ab 0 + 20#64) 8 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
          ptsToUninit (ab 0 + 36#64) 17 ∗ ptsToUninit (ab 0 + 53#64) 3) := by
        rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 48) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 40) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64) (m := 4) (n := 36) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64) (m := 8) (n := 28) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 8#64) (m := 4) (n := 24) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 8#64 + 4#64) (m := 4) (n := 20) (by decide),
            AtomSep.ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 8#64 + 4#64 + 4#64) (m := 17) (n := 3) (by decide)]
        simp only [BitVec.add_assoc]; rfl
      ir_sep_rw [hab_split]; ir_steps
      let hex32 := hbs.take 8 ++ (hbs.drop 9).take 4 ++ (hbs.drop 14).take 4 ++ (hbs.drop 19).take 4 ++ (hbs.drop 24).take 12
      have hhex_len : hex32.length = 32 := by simp [hex32, h36]
      have hpack_hex : (AtomSep.ptsToU64 (ab 0) .full (word64OfBytesLE (hbs.take 8) 0) ∗
          AtomSep.ptsToU64 (ab 0 + 8#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE ((hbs.drop 9).take 4) 0) |||
            BitVec.zeroExtend 64 (word32OfBytesLE ((hbs.drop 14).take 4) 0) <<< 32) ∗
          AtomSep.ptsToU32 (ab 0 + 16#64) .full (word32OfBytesLE ((hbs.drop 19).take 4) 0) ∗
          AtomSep.ptsToU64 (ab 0 + 20#64) .full (word64OfBytesLE ((hbs.drop 24).take 8) 0) ∗
          AtomSep.ptsToU32 (ab 0 + 28#64) .full (word32OfBytesLE ((hbs.drop 32).take 4) 0)) = ptsTo (ab 0) .full hex32 := by
        dsimp only [AtomSep.ptsToU64, AtomSep.ptsToU32]
        rw [leBytes64_or_shl32, roundtrip_u64 (by simp [h36]), roundtrip_u32 (by simp [h36]), roundtrip_u32 (by simp [h36]),
            roundtrip_u32 (by simp [h36]), roundtrip_u64 (by simp [h36]), roundtrip_u32 (by simp [h36])]
        have htail12 : (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 = (hbs.drop 24).take 12 := by
          simpa [List.drop_drop] using (List.take_add (l := hbs.drop 24) (i := 8) (j := 4)).symm
        have hc : hex32 = hbs.take 8 ++ (((hbs.drop 9).take 4 ++ (hbs.drop 14).take 4) ++
            ((hbs.drop 19).take 4 ++ ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4))) := by
          dsimp only [hex32]; rw [← htail12]; simp only [List.append_assoc]
        rw [hc, AtomSep.ptsTo_append (bs1 := hbs.take 8) (by simp [h36]),
            AtomSep.ptsTo_append (bs1 := (hbs.drop 9).take 4 ++ (hbs.drop 14).take 4) (by simp [h36]),
            AtomSep.ptsTo_append (bs1 := (hbs.drop 19).take 4) (by simp [h36]),
            AtomSep.ptsTo_append (bs1 := (hbs.drop 24).take 8) (by simp [h36])]
        simp only [List.length_append, List.length_take, List.length_drop, h36, BitVec.add_assoc]; rfl
      ir_sep_rw [hpack_hex]
      have h36_bd : (ab 0 + 36#64).toNat + 17 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (36#64 : BitVec 64).toNat = 36 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      ir_call (uuidDecodeHex32Spec (ab 0 + 36#64) (ab 0) .full hex32)
      · have hparse_hyp : parseHyphenated36 hbs = parseHex32 hex32 := by unfold parseHyphenated36; rw [hb8, hb13, hb18, hb23]; simp [h36, hex32]
        cases hdec_res : parseHex32 hex32 with
        | none =>
          dsimp only [UuidDecodeHex32ResultOwn]; ir_steps; ir_branch hbr_dec; rotate_left; · exfalso; revert hbr_dec; decide
          ir_enter
          ir_sep_rw [show (ptsTo (ab 0 + 36#64) .full [0#8] ∗ ptsToUninit (ab 0 + 36#64 + 1#64) 16) = UuidDecodeHex32ResultOwn (ab 0 + 36#64) none from rfl]
          ir_sep_apply (forget_uninit_56_hyp (ab 0) hex32 hhex_len none)
          ir_sep_rw [hsplit_sret]; ir_steps; ir_sep_rw [hpts36.symm]
          dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
          rw [hparse_eq, hparse_hyp, hdec_res]
          change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr none) ∗ ptsToUninit (ab 0) 56
          sep_rw [pack_parser_err sretPtr hypPtr 36#64 2#8 (by decide)]; sep_rw [hrepack]; sep_perm
        | some u =>
          dsimp only [UuidDecodeHex32ResultOwn]; ir_pure_left hu16
          have h17 : ptsTo (ab 0 + 36#64) .full (1#8 :: u) = (ptsTo (ab 0 + 36#64) .full [1#8] ∗ ptsTo (ab 0 + 37#64) .full u) := by
            rw [show (1#8 :: u) = [1#8] ++ u from rfl, AtomSep.ptsTo_append (by simp [hu16]),
                show ([1#8] : List (BitVec 8)).length = 1 from rfl, show (ab 0 + 36#64) + 1#64 = ab 0 + 37#64 by bv_solve]
          ir_sep_rw [h17]; ir_steps; ir_branch hbr_dec; · exfalso; revert hbr_dec; decide
          ir_enter; ir_sep_rw [hsplit_sret]; repeat ir_step_mem
          simp only [show ab 0 + 56#64 + 0xffffffffffffffed#64 = ab 0 + 37#64 by bv_solve]
          repeat ir_step_mem
          ir_sep_rw [h17.symm]
          have hre_dec : ptsTo (ab 0 + 36#64) .full (1#8 :: u) ⊢ UuidDecodeHex32ResultOwn (ab 0 + 36#64) (some u) := by
            dsimp only [UuidDecodeHex32ResultOwn]; exact pure_sepConj_intro_left hu16 Entails.rfl
          ir_sep_apply (Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono hre_dec Entails.rfl))) (forget_uninit_56_hyp (ab 0) hex32 hhex_len (some u)))
          ir_steps; rw [roundtrip_u128 hu16]; ir_sep_rw [hpts36.symm]
          dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
          rw [hparse_eq, hparse_hyp, hdec_res]
          change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (some u)) ∗ ptsToUninit (ab 0) 56
          sep_rw [pack_parser_ok sretPtr u hu16]; sep_rw [hrepack]; sep_perm
      · exact ⟨ab 0 + 36#64, ab 0, .full, hex32, rfl⟩
      · exact ⟨by bv_solve, rfl, h36_bd, by omega, hhex_len⟩
    ir_enter; ir_steps
    by_cases h32 : bs.length = 32
    · rw [h32]; ir_branch hbr0; · exfalso; revert hbr0; decide
      ir_enter; ir_steps; ir_branch hbr1; rotate_left; · exfalso; revert hbr1; decide
      ir_enter; ir_sep_rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 17) (n := 39) (by decide)]; ir_steps
      ir_call (uuidDecodeHex32Spec (ab 0) srcPtr dq bs)
      · have hparse32 : uuidTryParse bs = parseHex32 bs := by unfold uuidTryParse; rw [h32]; rfl
        cases hdec_res : parseHex32 bs with
        | none =>
          dsimp only [UuidDecodeHex32ResultOwn]; ir_steps; ir_branch hbr_d; rotate_left; · exfalso; revert hbr_d; decide
          ir_enter
          ir_sep_rw [show (ptsTo (ab 0) .full [0#8] ∗ ptsToUninit (ab 0 + 1#64) 16) = UuidDecodeHex32ResultOwn (ab 0) none from rfl]
          ir_sep_apply (forget_uninit_56_simple (ab 0) none); ir_sep_rw [hsplit_sret]; ir_steps
          dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
          rw [hparse32, hdec_res]
          change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr none) ∗ ptsToUninit (ab 0) 56
          sep_rw [pack_parser_err sretPtr srcPtr 32#64 0#8 (by decide)]; sep_perm
        | some u =>
          dsimp only [UuidDecodeHex32ResultOwn]; ir_pure_left hu16
          have h17 : ptsTo (ab 0) .full (1#8 :: u) = (ptsTo (ab 0) .full [1#8] ∗ ptsTo (ab 0 + 1#64) .full u) := by
            rw [show (1#8 :: u) = [1#8] ++ u from rfl, AtomSep.ptsTo_append (by simp [hu16])]; rfl
          ir_sep_rw [h17]; ir_steps; ir_branch hbr_d; · exfalso; revert hbr_d; decide
          ir_enter; ir_sep_rw [hsplit_sret]
          repeat ir_step_mem
          ir_sep_rw [h17.symm]
          have hre_dec : ptsTo (ab 0) .full (1#8 :: u) ⊢ UuidDecodeHex32ResultOwn (ab 0) (some u) := by
            dsimp only [UuidDecodeHex32ResultOwn]; exact pure_sepConj_intro_left hu16 Entails.rfl
          ir_sep_apply (Entails.trans (AtomSep.sepConj_mono hre_dec Entails.rfl) (forget_uninit_56_simple (ab 0) (some u)))
          ir_steps; rw [roundtrip_u128 hu16]
          dsimp only [retPost, tpost, VDec.Lift.abiCallPostSret, uuidParserTryParseSpec]
          rw [hparse32, hdec_res]
          change _ ⊢ (ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (some u)) ∗ ptsToUninit (ab 0) 56
          sep_rw [pack_parser_ok sretPtr u hu16]; sep_perm
      · exact ⟨ab 0, srcPtr, dq, bs, rfl⟩
      · exact ⟨rfl, rfl, by omega, by omega, h32⟩
    · by_cases h36 : bs.length = 36
      · rw [h36]; ir_branch hbr0; · exfalso; revert hbr0; decide
        ir_enter; ir_steps; ir_branch hbr1; · exfalso; revert hbr1; decide
        ir_enter; ir_steps; ir_branch hbr2; · exfalso; revert hbr2; decide
        exact VDec.IR.IRReaches.conseq (by simp only [AtomSep.emp_sepConj]; sep_perm)
          (hB3 srcPtr bs emp h36 (by omega) (by unfold uuidTryParse; rw [h36]; rfl) (by rw [AtomSep.sepConj_emp]; exact Entails.rfl))
      · by_cases h38 : bs.length = 38
        · rw [h38]; ir_branch hbr0; rotate_left; · exfalso; revert hbr0; decide
          ir_enter; ir_steps; ir_branch hbr9; rotate_left; · exfalso; revert hbr9; decide
          have hpts38 : ptsTo srcPtr dq bs = (ptsTo srcPtr dq [bs.getD 0 0#8] ∗ ptsTo (srcPtr + 1#64) dq ((bs.drop 1).take 36) ∗
              ptsTo (srcPtr + 37#64) dq [bs.getD 37 0#8]) := by
            have hd0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using drop_take_one_getD (bs := bs) (k := 0) (by omega)
            have hsp : bs = [bs.getD 0 0#8] ++ ((bs.drop 1).take 36 ++ [bs.getD 37 0#8]) := by
              have h := (List.take_of_length_le (l := bs) (i := 38) (by omega)).symm
              rw [show (38 : Nat) = 37 + 1 from rfl, List.take_add, drop_take_one_getD (by omega),
                  show (37 : Nat) = 1 + 36 from rfl, List.take_add, hd0] at h
              simpa only [List.append_assoc] using h
            conv => lhs; rw [hsp]
            rw [AtomSep.ptsTo_append (by simp [h38]), AtomSep.ptsTo_append (by simp [h38]),
                show ([bs.getD 0 0#8] : List (BitVec 8)).length = 1 from rfl, show ((bs.drop 1).take 36).length = 36 by simp [h38], BitVec.add_assoc]; rfl
          ir_enter; ir_sep_rw [hpts38]; ir_steps; ir_branch hbr_lb
          · ir_sep_rw [hpts38.symm]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 38#64 (by have hne := byte_ne_of_sub32_ne (c := 0x7b#8) hbr_lb; unfold uuidTryParse; rw [h38, beq_eq_false_iff_ne.mpr hne]; simp))
          have hb0 := byte_eq_of_sub32_ne_false (c := 0x7b#8) hbr_lb
          ir_enter; ir_steps; ir_branch hbr_rb
          · ir_sep_rw [hpts38.symm]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 38#64 (by have hne := byte_ne_of_sub32_ne (c := 0x7d#8) hbr_rb; unfold uuidTryParse; rw [h38, beq_eq_false_iff_ne.mpr hne]; simp))
          have hb37 := byte_eq_of_sub32_ne_false (c := 0x7d#8) hbr_rb
          ir_enter; ir_steps
          have hhyp36 : (srcPtr + 1#64).toNat + 36 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm) (hB3 (srcPtr + 1#64) ((bs.drop 1).take 36)
            (ptsTo srcPtr dq [bs.getD 0 0#8] ∗ ptsTo (srcPtr + 37#64) dq [bs.getD 37 0#8])
            (by simp [h38]) hhyp36 (by unfold uuidTryParse; rw [h38, hb0, hb37]; rfl) (by rw [hpts38]; sep_perm))
        · by_cases h45 : bs.length = 45
          · rw [h45]; ir_branch hbr0; rotate_left; · exfalso; revert hbr0; decide
            ir_enter; ir_steps; ir_branch hbr9; · exfalso; revert hbr9; decide
            ir_enter; ir_steps; ir_branch hbr10; · exfalso; revert hbr10; decide
            have ⟨htake9, hpts45⟩ := split_ptsTo_urn45 srcPtr dq bs h45
            ir_enter; ir_sep_rw [hpts45]
            have urn_err : ∀ i, i < 9 → bs.getD i 0#8 ≠ uuidUrnPrefix.getD i 0#8 → uuidTryParse bs = none := by
              intro i hi hne
              have hne_list : (bs.take 9 == uuidUrnPrefix) = false := by
                cases h : (bs.take 9 == uuidUrnPrefix)
                · rfl
                · rw [beq_iff_eq] at h; rw [htake9] at h
                  have hget := congrArg (fun l => l.getD i 0#8) h
                  have hmatch : [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8, bs.getD 4 0#8,
                      bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8].getD i 0#8 = bs.getD i 0#8 := by
                    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl | _ + 9, hi => omega
                  rw [hmatch] at hget; exact absurd hget hne
              unfold uuidTryParse; rw [h45, hne_list]; rfl
            ir_steps; ir_branch hu0; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 0 (by decide) (byte_ne_of_sub32_ne (c := 0x75#8) hu0)))
            have hb0 := byte_eq_of_sub32_ne_false (c := 0x75#8) hu0
            ir_enter; ir_steps; ir_branch hu1; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 1 (by decide) (byte_ne_of_sub32_ne (c := 0x72#8) hu1)))
            have hb1 := byte_eq_of_sub32_ne_false (c := 0x72#8) hu1
            ir_enter; ir_steps; ir_branch hu2; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 2 (by decide) (byte_ne_of_sub32_ne (c := 0x6e#8) hu2)))
            have hb2 := byte_eq_of_sub32_ne_false (c := 0x6e#8) hu2
            ir_enter; ir_steps; ir_branch hu3; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 3 (by decide) (byte_ne_of_sub32_ne (c := 0x3a#8) hu3)))
            have hb3 := byte_eq_of_sub32_ne_false (c := 0x3a#8) hu3
            ir_enter; ir_steps; ir_branch hu4; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 4 (by decide) (byte_ne_of_sub32_ne (c := 0x75#8) hu4)))
            have hb4 := byte_eq_of_sub32_ne_false (c := 0x75#8) hu4
            ir_enter; ir_steps; ir_branch hu5; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 5 (by decide) (byte_ne_of_sub32_ne (c := 0x75#8) hu5)))
            have hb5 := byte_eq_of_sub32_ne_false (c := 0x75#8) hu5
            ir_enter; ir_steps; ir_branch hu6; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 6 (by decide) (byte_ne_of_sub32_ne (c := 0x69#8) hu6)))
            have hb6 := byte_eq_of_sub32_ne_false (c := 0x69#8) hu6
            ir_enter; ir_steps; ir_branch hu7; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 7 (by decide) (byte_ne_of_sub32_ne (c := 0x64#8) hu7)))
            have hb7 := byte_eq_of_sub32_ne_false (c := 0x64#8) hu7
            ir_enter; ir_steps; ir_branch hu8; · ir_sep_rw [hpts45.symm]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 45#64 (urn_err 8 (by decide) (byte_ne_of_sub32_ne (c := 0x3a#8) hu8)))
            have hb8 := byte_eq_of_sub32_ne_false (c := 0x3a#8) hu8
            ir_enter; ir_steps
            have hpfx : bs.take 9 = uuidUrnPrefix := by rw [htake9, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; rfl
            have hhyp36 : (srcPtr + 9#64).toNat + 36 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (9#64 : BitVec 64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hB3 (srcPtr + 9#64) (bs.drop 9)
              (ptsTo srcPtr dq [bs.getD 0 0#8] ∗ ptsTo (srcPtr + 1#64) dq [bs.getD 1 0#8] ∗ ptsTo (srcPtr + 2#64) dq [bs.getD 2 0#8] ∗
               ptsTo (srcPtr + 3#64) dq [bs.getD 3 0#8] ∗ ptsTo (srcPtr + 4#64) dq [bs.getD 4 0#8] ∗ ptsTo (srcPtr + 5#64) dq [bs.getD 5 0#8] ∗
               ptsTo (srcPtr + 6#64) dq [bs.getD 6 0#8] ∗ ptsTo (srcPtr + 7#64) dq [bs.getD 7 0#8] ∗ ptsTo (srcPtr + 8#64) dq [bs.getD 8 0#8])
              (by simp [h45]) hhyp36 (by unfold uuidTryParse; rw [hpfx, h45]; rfl) (by rw [hpts45]; sep_perm))
          · have hnone : uuidTryParse bs = none := by simp [uuidTryParse, h32, h36, h38, h45]
            have hne_bv : ∀ k : Nat, k < 2 ^ 64 → bs.length ≠ k → BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 k := fun k hk hne heq => by
              have htn := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt hk] at htn; exact hne htn
            ir_branch _hgt
            · ir_enter; ir_steps; ir_branch hbr38; · exfalso; exact hne_bv 38 (by decide) h38 (by simpa using hbr38)
              ir_enter; ir_steps; ir_branch hbr45; · exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 (BitVec.ofNat 64 bs.length) hnone)
              · exfalso; exact hne_bv 45 (by decide) h45 (by simpa using hbr45)
            · ir_enter; ir_steps; ir_branch hbr32; · exfalso; exact hne_bv 32 (by decide) h32 (by simpa using hbr32)
              ir_enter; ir_steps; ir_branch hbr36; · exact VDec.IR.IRReaches.conseq (by sep_perm) (hB26 (BitVec.ofNat 64 bs.length) hnone)
              · exfalso; exact hne_bv 36 (by decide) h36 (by simpa using hbr36)

theorem uuid_parser_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidParserTryParseSym = pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx (uuidParserTryParseSpec sretPtr srcPtr dq bs) := by
  rw [hsym]; exact uuid_parser_try_parse_atom_ok sretPtr srcPtr dq bs hcode hcode_dec hven94 hven154

/-! ## 4. `Uuid::try_parse` (`uuidTryParseSym`) -/

theorem uuid_try_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hven18 : pl.veneerAt rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hparser : ∀ tmpPtr : BitVec 64, AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx (uuidParserTryParseSpec tmpPtr srcPtr dq bs)) :
    AbiCallOk onExit (pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id) ctx
      (uuidTryParseSpec outPtr srcPtr dq bs) := by
  let callees := calleeEnvOfList pl wireUuidMethodTryParseMachCFG.symSigs
    [fun s => ∃ tmpPtr, s = abiCallSpecSret 2 0 (uuidParserTryParseSpec tmpPtr srcPtr dq bs)]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_on
    rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom wireUuidMethodTryParseMachCFG
    wireUuidMethodTryParseHints wireUuidMethodTryParseIR callees (uuidTryParseSpec outPtr srcPtr dq bs) 2 0 96
    hcode wireUuidMethodTryParse_decompiled (by decide) rfl (by decide) (by decide)
    (by dsimp [uuidTryParseSpec, wireUuidMethodTryParseHints]) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ ?_
  · refine calleeAbiEnvOn_1 (calleeEntryOkOn_abi_sret_atOffsets [0x18] (by rfl)
      (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hven18)
      (fun _ ⟨tmpPtr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [uuidParserTryParseSpec]; omega, hparser tmpPtr⟩) (by decide))
  · refine irFnOkAllocaBounds_sret2 fun ab x8 x0 x1 hbd => ?_
    dsimp only [uuidTryParseSpec, wireUuidMethodTryParseIR]
    have hab24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := Nat.le_trans (hbd 0 24 rfl).2 (by unfold Arm64.USER_VA_LIMIT; omega)
    rw [show VDec.IR.allocasUninit ab [24] 0 = ptsToUninit (ab 0) 24 from AtomSep.sepConj_emp _]
    ir_pure_left ⟨hx8, hx0, hx1, hout20, hsrc_bnd, hlen64⟩; subst x8 x0 x1
    ir_enter; ir_sep_rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 17) (n := 7) (by decide)]; ir_steps
    have hcall : callees.hasCall 0 (abiCallSpecSret 2 0 (uuidParserTryParseSpec (ab 0) srcPtr dq bs)) := ⟨ab 0, rfl⟩
    ir_call hcall
    · ir_sep_rw [AtomSep.ptsToUninit_add (addr := outPtr) (m := 4) (n := 16) (by decide)]
      cases hres : uuidTryParse bs with
      | none =>
        dsimp only [UuidParserResultOwn]; ir_exists errP; ir_exists tag; ir_pure_left ⟨herr16, htag_ne⟩
        have h17 : ptsTo (ab 0) .full (errP ++ [tag]) = (ptsTo (ab 0) .full errP ∗ ptsTo (ab 0 + 16#64) .full [tag]) := by
          rw [AtomSep.ptsTo_append (by simp [herr16]), herr16]
        ir_sep_rw [h17]; ir_steps; ir_branch hbr_eq
        · exfalso; exact htag_ne (byte_eq_of_sub32_zero (c := 0xff#8) (by simpa using hbr_eq))
        ir_enter; ir_sep_rw [h17.symm]
        have hre : ptsTo (ab 0) .full (errP ++ [tag]) ⊢ UuidParserResultOwn (ab 0) none := by
          dsimp only [UuidParserResultOwn]; refine Entails.trans ?_ (sepExists_intro _ errP)
          refine Entails.trans ?_ (sepExists_intro _ tag)
          exact pure_sepConj_intro_left ⟨herr16, htag_ne⟩ Entails.rfl
        ir_sep_apply (Entails.trans (AtomSep.sepConj_mono hre Entails.rfl) (forget_uninit_24_parser (ab 0) none)); ir_steps
        dsimp [VDec.Lift.abiCallPostSret, uuidTryParseSpec, UuidTryParseResultOwn, VDec.IR.allocasUninit, AtomSep.ptsToU32]; sep_perm
      | some u =>
        dsimp only [UuidParserResultOwn]; ir_pure_left hu16
        have h17 : ptsTo (ab 0) .full (u ++ [0xff#8]) = (ptsTo (ab 0) .full u ∗ ptsTo (ab 0 + 16#64) .full [0xff#8]) := by
          rw [AtomSep.ptsTo_append (by simp [hu16]), hu16]
        ir_sep_rw [h17]; ir_steps; ir_branch hbr_eq; rotate_left; · exfalso; revert hbr_eq; decide
        ir_enter
        repeat ir_step_mem
        ir_sep_rw [h17.symm]
        have hre : ptsTo (ab 0) .full (u ++ [0xff#8]) ⊢ UuidParserResultOwn (ab 0) (some u) := by
          dsimp only [UuidParserResultOwn]; exact pure_sepConj_intro_left hu16 Entails.rfl
        ir_sep_apply (Entails.trans (AtomSep.sepConj_mono hre Entails.rfl) (forget_uninit_24_parser (ab 0) (some u)))
        ir_steps; rw [roundtrip_u128 hu16]
        have hmerge20 : (AtomSep.ptsToU32 outPtr .full 0xffffffff#32 ∗ ptsTo (outPtr + 4#64) .full u) =
            ptsTo outPtr .full (leBytes32 0xffffffff#32 ++ u) :=
          (AtomSep.ptsTo_append (addr := outPtr) (dq := .full) (bs1 := leBytes32 0xffffffff#32) (bs2 := u) (by simp [hu16])).symm
        dsimp [VDec.Lift.abiCallPostSret, uuidTryParseSpec, UuidTryParseResultOwn, VDec.IR.allocasUninit]
        sep_rw [Entails.of_eq hmerge20]
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left hu16 Entails.rfl)))
    · exact ⟨rfl, rfl, rfl, by omega, hsrc_bnd, hlen64⟩

theorem uuid_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidTryParseSym = pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id)
    (hsym_parser : pl.symAddr uuidParserTryParseSym = pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hcode_parser : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven18 : pl.veneerAt rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidTryParseSym) ctx (uuidTryParseSpec outPtr srcPtr dq bs) := by
  rw [hsym]; exact uuid_try_parse_atom_ok outPtr srcPtr dq bs hcode hven18 fun tmpPtr =>
    uuid_parser_try_parse_sym_ok tmpPtr srcPtr dq bs hsym_parser hcode_parser hcode_dec hven94 hven154

end LibsignalBinary.Proofs.Wire.UuidParse
