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
import LibsignalBinary.Proofs.Wire.UuidAux
import GeneratedLean.VDec.WireV5UuidDecodeHex32Decomp
import GeneratedLean.VDec.WireV5UuidParserTryParseDecomp
import GeneratedLean.VDec.WireV5UuidTryParseDecomp

/-!
# RFC 4122 UUID Parsing Proofs (`uuid::parser::decode_hex32`, `try_parse`, `Uuid::try_parse`)

Clean-room ProofLib V5 (`ProofLib.Arm64.V5`) verification of the `uuid` parsing cluster:
- `uuid::parser::decode_hex32` (NEON SIMD validation & nibble packing) and
  `uuid::parser::try_parse` (30-block RFC 4122 parser) linked in one 2-function `MidProg`;
- `Uuid::try_parse` linked over `uuid::parser::try_parse` via V5 `sret` external-call combinators.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Wire.UuidParse

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk ptsTo ptsToUninit CodeAtomLoaded
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_mono ptsTo_append ptsToUninit_add)
open AtomSep.Pure (leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noCallRelocs atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32AtomId
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
)
open LibsignalBinary.Proofs.Wire.UuidDefs (
  uuidParserTryParseSym uuidTryParseSym
  isAsciiHexByte decodeHex32Bytes decodeHex32Bytes_length
  parseHex32 parseHyphenated36 uuidUrnPrefix uuidTryParse
  UuidDecodeHex32ResultOwn UuidParserResultOwn UuidTryParseResultOwn
)
open LibsignalBinary.Proofs.Wire.UuidAux (
  add64_assoc_nat ptsTo_split_len bupd_to_uninit bupd_sep_join ptsTo_uninit_self_bupd
  umaxv16bLoop decodeHex32InvVec decodeHex32OutVec decodeHex32Inv_valid_iff decodeHex32Out_eq
)

public section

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

end

/-! ## 2. Pure SIMD Algebra & Slice Helpers -/

section V5Proofs

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.WireV5UuidDecodeHex32Decomp (
  uuidDecodeHex32_l2 uuidDecodeHex32_hints uuidDecodeHex32_lowerSoundWith)
open GeneratedLean.VDec.WireV5UuidParserTryParseDecomp (
  uuidParserTryParse_l2 uuidParserTryParse_hints uuidParserTryParse_ccTable uuidParserTryParse_lowerSoundWith)
open GeneratedLean.VDec.WireV5UuidTryParseDecomp (
  uuidTryParse_l2 uuidTryParse_hints uuidTryParse_ccTable uuidTryParse_lowerSoundWith)

private theorem val_asInt_self (w : W) (x : BitVec w.bits) : Val.asInt w (.int w x) = x := by
  simp [Val.asInt]

private theorem encode_decode_w128 {xs : List (BitVec 8)} (hx : xs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 ((xs.drop 0).take MemW.w128.bytes)) = xs := by
  simp only [List.drop_zero, MemW.bytes, List.take_of_length_le (by omega : xs.length ≤ 16),
    Val.decodeLE, Val.encodeLE]
  rw [leBytes128_word128OfBytesLE (xs := xs) (off := 0) (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem parseHyphenated36_pack_eq (h : List (BitVec 8)) (hlen : h.length = 36) :
    h.take 8 ++ (h.drop 9).take 4 ++ (h.drop 14).take 4 ++ (h.drop 19).take 4 ++
      (h.drop 24).take 8 ++ (h.drop 32).take 4 =
    h.take 8 ++ (h.drop 9).take 4 ++ (h.drop 14).take 4 ++ (h.drop 19).take 4 ++ (h.drop 24).take 12 := by
  have h12 : (h.drop 24).take 8 ++ (h.drop 32).take 4 = (h.drop 24).take 12 := by
    have h32 : (h.drop 32).take 4 = h.drop 32 := List.take_of_length_le (by simp [hlen])
    have h24 : (h.drop 24).take 12 = h.drop 24 := List.take_of_length_le (by simp [hlen])
    rw [h32, h24, show (32 : Nat) = 24 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  simp only [List.append_assoc, h12]

private theorem slice_load_w8 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : off < bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        rest (.int .w8 (bs.getD off 0#8) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        (.load .w8 addrVar :: rest) env k := by
  have h := @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp
    (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o)
    .w8 addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off
  refine h rfl hAddr (by simp [MemW.bytes]; omega) ?_
  have hdec : Val.decodeLE .w8 ((bs.drop off).take 1) = .int .w8 (bs.getD off 0#8) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLen, Option.getD_some]
    have h1 : (bs.drop off).take 1 = [bs[off]] := by
      cases hd : bs.drop off with
      | nil => have := congrArg List.length hd; simp at this; omega
      | cons x xs =>
        have hx : x = bs[off] := by
          have := congrArg (·[0]?) hd; simpa [List.getElem?_drop, List.getElem?_eq_getElem hLen] using this.symm
        simp [hx]
    simp [h1, Val.decodeLE]
  change _ ⊢ _
  simpa [MemW.bytes, hdec] using hCont

private theorem slice_load_w32 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : off + 4 ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        rest (.int .w32 (word32OfBytesLE ((bs.drop off).take 4) 0) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        (.load .w32 addrVar :: rest) env k :=
  @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp
    (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o)
    .w32 addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off rfl hAddr hLen hCont

private theorem slice_load_w64 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLen : off + 8 ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        rest (.int .w64 (word64OfBytesLE ((bs.drop off).take 8) 0) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp
    (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ext cfg ab (fun o _ => onExit o)
    .w64 addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off rfl hAddr hLen hCont

/-- `V4CallSpec` for `sret`-first `CallConv` (`argLocs = [x8, x0, x1]`, `retLocs = []`). -/
private def mkSretFirstSpec (ccId : CallConvId)
    (preFn postFn : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := ccId
  pre
    | [.int .w64 x8, .int .w64 x0, .int .w64 x1] => preFn x8 x0 x1
    | _ => ⌜False⌝
  post
    | [.int .w64 x8, .int .w64 x0, .int .w64 x1], [] => postFn x8 x0 x1
    | _, _ => ⌜False⌝

private theorem mkSretFirstSpec_wp {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {sym : SymId} {cc : CallConvId} {preFn postFn : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (h : ∀ x8 x0 x1, preFn x8 x0 x1 ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 }
      (fun o _ => onExit o) sym cc [.int .w64 x8, .int .w64 x0, .int .w64 x1]
      (fun rets => ⌜rets = []⌝ ∗ postFn x8 x0 x1)) :
    ∀ args, (mkSretFirstSpec cc preFn postFn).pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) sym cc args
        ((mkSretFirstSpec cc preFn postFn).post args) := by
  intro args
  dsimp only [mkSretFirstSpec]
  split
  · rename_i x8 x0 x1
    refine Entails.trans (h x8 x0 x1) (wpProgCall_mono arm64V4Arch .erased P ext { tlsBase := 0#64 }
      (fun o _ => onExit o) fun rets => pure_sepConj_elim_left fun hr => by subst hr; exact Entails.refl _)
  · exact AtomSep.pure_elim False.elim

/-! ## 3. Linked 2-Function `MidProg`: `decode_hex32` + `parser::try_parse` -/

private def parseProg : MidProg :=
  MidProg.add
    (MidProg.add MidProg.empty 0
      { fn := uuidDecodeHex32_l2, cc := 1,
        abPred := FrameChunksAbLayout uuidDecodeHex32_hints.frameSize uuidDecodeHex32_hints.chunks })
    1
    { fn := uuidParserTryParse_l2, cc := 0,
      abPred := FrameChunksAbLayout uuidParserTryParse_hints.frameSize uuidParserTryParse_hints.chunks }

private def parseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom.id
              else pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    uuidParserTryParse_ccTable

private theorem decode_hex32_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    (ptsToUninit dstPtr 17 ∗ ptsTo srcPtr dq bs) ⊢
      wpProgCall arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 0 1 [.int .w64 dstPtr, .int .w64 srcPtr]
        (fun rets => ⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗
          UuidDecodeHex32ResultOwn dstPtr (parseHex32 bs)) := by
  prog_inline; intro ab _
  have hloLen : (bs.take 16).length = 16 := by simp [hlen]
  have hhiLen : (bs.drop 16).length = 16 := by simp [hlen]
  rw [ptsTo_split_len (bs := bs) 16 (by omega),
    show ptsToUninit dstPtr 17 = ptsToUninit dstPtr (1 + 16) from rfl, ptsToUninit_add (by omega)]
  prog_steps
  have hcond :
      ((((umaxv16bLoop (decodeHex32InvVec (word128OfBytesLE (bs.take 16) 0)
        (word128OfBytesLE (bs.drop 16) 0))).truncate 32).zeroExtend 64 &&& 1#64) == 0#64) =
      bs.all isAsciiHexByte := decodeHex32Inv_valid_iff bs hlen
  have hloTake : ((bs.take 16).drop 0).take MemW.w128.bytes = bs.take 16 := by
    simp [MemW.bytes, List.take_of_length_le (by omega : (bs.take 16).length ≤ 16)]
  have hhiTake : ((bs.drop 16).drop 0).take MemW.w128.bytes = bs.drop 16 := by
    simp [MemW.bytes, List.take_of_length_le (by omega : (bs.drop 16).length ≤ 16)]
  rw [hloTake, hhiTake]
  have hfoldEq :
      (List.foldl (fun cur i =>
        have lane := (decodeHex32InvVec (word128OfBytesLE (bs.take 16) 0)
          (word128OfBytesLE (bs.drop 16) 0) >>> (i * 8)) &&& 255#128
        if BitVec.ult cur lane then lane else cur) 0#128 (List.range' 0 16 1)) =
      umaxv16bLoop (decodeHex32InvVec (word128OfBytesLE (bs.take 16) 0)
        (word128OfBytesLE (bs.drop 16) 0)) := by
    unfold umaxv16bLoop; simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, show (16 - 0 + 1 - 1) / 1 = 16 by decide]
    generalize (List.range' 0 16 1) = xs
    generalize (0#128 : BitVec 128) = init
    induction xs generalizing init with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.forIn_cons, List.foldl_cons]
      split <;> exact ih _
  by_cases hbr : bs.all isAsciiHexByte = true
  · prog_branch_true by
      have h := hcond.trans hbr
      rw [← hfoldEq] at h
      exact h
    prog_steps
    have hout := decodeHex32Out_eq bs hlen hbr
    rw [show parseHex32 bs = some (decodeHex32Bytes bs) by simp [parseHex32, hlen, hbr]]
    dsimp only [UuidDecodeHex32ResultOwn]
    refine Entails.trans ?_ (pure_sepConj_intro_left rfl (Entails.refl _))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left (decodeHex32Bytes_length bs) (Entails.refl _)))
    have hjoinDst : (ptsTo dstPtr .full [1#8] ∗ ptsTo (dstPtr + 1#64) .full (leBytes128
        (decodeHex32OutVec (word128OfBytesLE (bs.take 16) 0) (word128OfBytesLE (bs.drop 16) 0)))) ⊢
        ptsTo dstPtr .full (1#8 :: decodeHex32Bytes bs) := by
      rw [hout, show (1#8 :: decodeHex32Bytes bs) = [1#8] ++ decodeHex32Bytes bs from rfl,
        ptsTo_append (by simp)]; exact Entails.refl _
    refine Entails.trans ?_ (sepConj_mono_right _ hjoinDst)
    dsimp only [Val.encodeLE]; rw [val_asInt_self]
    change (ptsTo (dstPtr + 1#64) .full (leBytes128
      (decodeHex32OutVec (word128OfBytesLE (bs.take 16) 0) (word128OfBytesLE (bs.drop 16) 0))) ∗ _) ⊢ _
    sep_perm
  · have hbad : bs.all isAsciiHexByte = false := Bool.eq_false_iff.mpr hbr
    prog_branch_false by
      have h := hcond.trans hbad
      rw [← hfoldEq] at h
      exact h
    prog_steps
    rw [show parseHex32 bs = none by simp [parseHex32, hlen, hbad]]
    dsimp only [UuidDecodeHex32ResultOwn]
    refine Entails.trans ?_ (pure_sepConj_intro_left rfl (Entails.refl _))
    dsimp only [Val.encodeLE]; rw [val_asInt_self]
    sep_perm

/-- Pack `[w8@16, w64@8, w64@0]` (`tag ≠ 0xff#8`) into `UuidParserResultOwn sretPtr none`. -/
private theorem pack_parser_err {sretPtr p1 p2 : BitVec 64} (tag : BitVec 8) (htag : tag ≠ 0xff#8) :
    (ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w8 (.int .w8 tag)) ∗
      ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 p2)) ∗
      ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 p1))) ⊢ UuidParserResultOwn sretPtr none := by
  dsimp only [UuidParserResultOwn, Val.encodeLE, Val.as64]
  rw [val_asInt_self]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 p1 ++ leBytes64 p2))
  refine Entails.trans ?_ (sepExists_intro _ tag)
  refine pure_sepConj_intro_left ⟨by simp [], htag⟩ ?_
  rw [ptsTo_append (bs1 := leBytes64 p1 ++ leBytes64 p2) (bs2 := [tag]) (by simp),
    ptsTo_append (bs1 := leBytes64 p1) (bs2 := leBytes64 p2) (by simp)]
  simp only [List.length_append, AtomSep.Pure.leBytes64_len]
  sep_perm

private theorem pack_parser_ok {sretPtr : BitVec 64} {uuid : List (BitVec 8)} (hu : uuid.length = 16) :
    (ptsTo sretPtr .full uuid ∗ ptsTo (sretPtr + 16#64) .full [255#8]) ⊢
      UuidParserResultOwn sretPtr (some uuid) := by
  dsimp only [UuidParserResultOwn]
  refine pure_sepConj_intro_left hu ?_
  rw [ptsTo_append (bs1 := uuid) (bs2 := [255#8]) (by simp [hu]), hu]; exact Entails.refl _

private theorem sret17_split (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 17 =
      ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 1 := by
  have h1 : ptsToUninit sretPtr 17 = ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 9 := by
    rw [← ptsToUninit_add (by omega)]
  have h2 : ptsToUninit (sretPtr + 8#64) 9 =
      ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 1 := by
    rw [add64_assoc_nat sretPtr 8 8, ← ptsToUninit_add (by omega)]
  rw [h1, h2]

private theorem sret17_split16 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 17 = ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 1 := by
  rw [← ptsToUninit_add (by omega)]

private theorem wp_err_b26 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr lenVal srcPtr : BitVec 64} {Keep F : SepProp}
    (hRes : F ⊢ |==> ptsToUninit (ab 0) 64) :
    (Keep ∗ ptsToUninit sretPtr 17 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ Keep ∗ UuidParserResultOwn sretPtr none) ∗ |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 26
        [.int .w64 sretPtr, .int .w64 lenVal, .int .w64 srcPtr] := by
  rw [sret17_split]; prog_steps
  refine Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left rfl (sepConj_mono_right _
      (pack_parser_err (p1 := srcPtr) (p2 := lenVal) 0#8 (by decide)))) hRes)

private theorem wp_err_b27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr hypPtr : BitVec 64} {Keep F : SepProp}
    (hRes : F ⊢ |==> ptsToUninit (ab 0) 64) :
    (Keep ∗ ptsToUninit sretPtr 17 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ Keep ∗ UuidParserResultOwn sretPtr none) ∗ |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 27
        [.int .w64 sretPtr, .int .w64 hypPtr] := by
  rw [sret17_split]; prog_steps
  refine Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left rfl (sepConj_mono_right _
      (pack_parser_err (p1 := hypPtr) (p2 := 36#64) 2#8 (by decide)))) hRes)

private theorem wp_err_b28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr srcPtr : BitVec 64} {Keep F : SepProp}
    (hRes : F ⊢ |==> ptsToUninit (ab 0) 64) :
    (Keep ∗ ptsToUninit sretPtr 17 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ Keep ∗ UuidParserResultOwn sretPtr none) ∗ |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 28
        [.int .w64 srcPtr, .int .w64 sretPtr] := by
  rw [sret17_split]; prog_steps
  refine Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left rfl (sepConj_mono_right _
      (pack_parser_err (p1 := srcPtr) (p2 := 32#64) 0#8 (by decide)))) hRes)

private theorem wp_err_b29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr hypPtr : BitVec 64} {Keep F : SepProp}
    (hRes : F ⊢ |==> ptsToUninit (ab 0) 64) :
    (Keep ∗ ptsToUninit sretPtr 17 ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ Keep ∗ UuidParserResultOwn sretPtr none) ∗ |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 29
        [.int .w64 hypPtr, .int .w64 sretPtr] := by
  rw [sret17_split]; prog_steps
  refine Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left rfl (sepConj_mono_right _
      (pack_parser_err (p1 := hypPtr) (p2 := 36#64) 2#8 (by decide)))) hRes)

private theorem byte_ne_check_eq (b : BitVec 8) (c : Nat) (hc : c < 256 := by omega) :
    (b.zeroExtend 32 != BitVec.ofNat 32 c) = (b != BitVec.ofNat 8 c) := by
  have h : BitVec.ofNat 32 c = (BitVec.ofNat 8 c).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc]
  rw [h]; bv_solve

private theorem byte_ne_of_zext_true {b : BitVec 8} {c : Nat}
    (h : (b.zeroExtend 32 != BitVec.ofNat 32 c) = true) (hc : c < 256 := by omega) :
    b ≠ BitVec.ofNat 8 c := by
  rw [byte_ne_check_eq b c hc] at h; simpa using h

private theorem byte_eq_of_zext_not_true {b : BitVec 8} {c : Nat}
    (h : ¬((b.zeroExtend 32 != BitVec.ofNat 32 c) = true)) (hc : c < 256 := by omega) :
    b = BitVec.ofNat 8 c := by
  rw [byte_ne_check_eq b c hc] at h; simpa using h

/-- Shared 36-byte hyphenated parser join point (Blocks 3–8, 27, 29). -/
private theorem wp_hyphenated_b3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr hypPtr : BitVec 64} {dq : Dfrac} {h : List (BitVec 8)}
    {Keep : SepProp} (hlen : h.length = 36) :
    (ptsTo hypPtr dq h ∗ Keep ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ (ptsTo hypPtr dq h ∗ Keep) ∗ UuidParserResultOwn sretPtr (parseHyphenated36 h)) ∗
          |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 3
        [.int .w64 sretPtr, .int .w64 hypPtr, .int .w64 (ab 0 + 64#64)] := by
  have hfailHyp : ∀ (hnone : parseHyphenated36 h = none),
      (ptsTo hypPtr dq h ∗ Keep ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
          (fun rets => (⌜rets = []⌝ ∗ (ptsTo hypPtr dq h ∗ Keep) ∗ UuidParserResultOwn sretPtr (parseHyphenated36 h)) ∗
            |==> ptsToUninit (ab 0) 64)
          (fun _ => ⌜False⌝) (fun o _ => onExit o) 27 [.int .w64 sretPtr, .int .w64 hypPtr] := fun hnone => by
    rw [hnone]
    exact Entails.trans (by sep_perm) (wp_err_b27 (Keep := ptsTo hypPtr dq h ∗ Keep) (ptsTo_uninit_self_bupd (ab 0) 64))
  -- Blocks 3..6: check `h[8], h[13], h[18], h[23] == '-'`
  prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 8) rfl (by omega) ?_; prog_steps; split <;> rename_i h8
  · exact hfailHyp (by simp only [parseHyphenated36, beq_false_of_ne (byte_ne_of_zext_true (c := 45) h8), Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 13) rfl (by omega) ?_; prog_steps; split <;> rename_i h13
  · exact hfailHyp (by simp only [parseHyphenated36, beq_false_of_ne (byte_ne_of_zext_true (c := 45) h13), Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 18) rfl (by omega) ?_; prog_steps; split <;> rename_i h18
  · exact hfailHyp (by simp only [parseHyphenated36, beq_false_of_ne (byte_ne_of_zext_true (c := 45) h18), Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 23) rfl (by omega) ?_; prog_steps; split <;> rename_i h23
  · exact hfailHyp (by simp only [parseHyphenated36, beq_false_of_ne (byte_ne_of_zext_true (c := 45) h23), Bool.and_false, Bool.false_eq_true, ↓reduceIte])
  -- Block 7: all 4 hyphens matched; pack 32 hex bytes into `ab 0 + 8..40`, call `decode_hex32`
  have h8eq : (h.getD 8 0#8 == 0x2d#8) = true := by rw [byte_eq_of_zext_not_true (c := 45) h8]; rfl
  have h13eq : (h.getD 13 0#8 == 0x2d#8) = true := by rw [byte_eq_of_zext_not_true (c := 45) h13]; rfl
  have h18eq : (h.getD 18 0#8 == 0x2d#8) = true := by rw [byte_eq_of_zext_not_true (c := 45) h18]; rfl
  have h23eq : (h.getD 23 0#8 == 0x2d#8) = true := by rw [byte_eq_of_zext_not_true (c := 45) h23]; rfl
  let hex32 := h.take 8 ++ (h.drop 9).take 4 ++ (h.drop 14).take 4 ++
    (h.drop 19).take 4 ++ (h.drop 24).take 12
  have hhexLen : hex32.length = 32 := by simp [hex32, hlen]
  have hparseEq : parseHyphenated36 h = parseHex32 hex32 := by
    simp only [parseHyphenated36, hlen, beq_self_eq_true, h8eq, h13eq, h18eq, h23eq, Bool.and_true, ↓reduceIte, hex32]
  rw [hparseEq]
  have hsplit64 : ptsToUninit (ab 0) 64 =
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToUninit (ab 0 + 20#64) 4 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
      ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 17 ∗
      ptsToUninit (ab 0 + 61#64) 3 := by
    have splitStep : ∀ (p : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
        ptsToUninit p (a + b) = ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b :=
      fun p a b h => ptsToUninit_add h
    rw [show ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (8 + 56) from rfl, splitStep _ 8 56 (by omega),
      show ptsToUninit (ab 0 + 8#64) 56 = ptsToUninit (ab 0 + 8#64) (8 + 48) from rfl, splitStep _ 8 48 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 16#64) 48 = ptsToUninit (ab 0 + 16#64) (4 + 44) from rfl, splitStep _ 4 44 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 20#64) 44 = ptsToUninit (ab 0 + 20#64) (4 + 40) from rfl, splitStep _ 4 40 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 24#64) 40 = ptsToUninit (ab 0 + 24#64) (4 + 36) from rfl, splitStep _ 4 36 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 28#64) 36 = ptsToUninit (ab 0 + 28#64) (8 + 28) from rfl, splitStep _ 8 28 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 36#64) 28 = ptsToUninit (ab 0 + 36#64) (4 + 24) from rfl, splitStep _ 4 24 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 40#64) 24 = ptsToUninit (ab 0 + 40#64) (4 + 20) from rfl, splitStep _ 4 20 (by omega),
      ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 44#64) 20 = ptsToUninit (ab 0 + 44#64) (17 + 3) from rfl, splitStep _ 17 3 (by omega),
      ← add64_assoc_nat]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq hsplit64)))) ?_
  prog_enter; repeat prog_pure
  refine slice_load_w64 (off := 0) (by simp) (by omega) ?_; repeat prog_pure
  refine slice_load_w32 (off := 9) rfl (by omega) ?_; repeat prog_pure
  refine slice_load_w32 (off := 14) rfl (by omega) ?_; repeat prog_pure
  prog_store; repeat prog_pure
  rw [AtomSep.sepConj_comm (ptsTo (ab 0 + 8#64) _ _), AtomSep.sepConj_assoc]
  refine slice_load_w32 (off := 19) rfl (by omega) ?_; repeat prog_pure
  prog_store; repeat prog_pure
  prog_store; repeat prog_pure
  rw [AtomSep.sepConj_comm (ptsTo (ab 0 + 20#64) _ _), AtomSep.sepConj_assoc,
    AtomSep.sepConj_comm (ptsTo (ab 0 + 16#64) _ _), AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
  refine slice_load_w64 (off := 24) rfl (by omega) ?_; repeat prog_pure
  prog_store; repeat prog_pure
  rw [AtomSep.sepConj_comm (ptsTo (ab 0 + 24#64) _ _), AtomSep.sepConj_assoc]
  refine slice_load_w32 (off := 32) rfl (by omega) ?_; repeat prog_pure
  prog_store; repeat prog_pure
  prog_store; repeat prog_pure
  -- Merge the 6 disjoint stores at `ab 0 + {8, 16, 20, 24, 28, 36}` into `ptsTo (ab 0 + 8#64) .full hex32`
  have hpackHex32 :
      (ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((h.drop 0).take 8) 0))) ∗
       ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((h.drop 9).take 4) 0))) ∗
       ptsTo (ab 0 + 20#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((h.drop 14).take 4) 0))) ∗
       ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((h.drop 19).take 4) 0))) ∗
       ptsTo (ab 0 + 28#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((h.drop 24).take 8) 0))) ∗
       ptsTo (ab 0 + 36#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((h.drop 32).take 4) 0)))) ⊢
      ptsTo (ab 0 + 8#64) .full hex32 := by
    have enc64 : ∀ {xs : List (BitVec 8)}, xs.length = 8 →
        Val.encodeLE .w64 (.int .w64 (word64OfBytesLE xs 0)) = xs := fun {xs} hx => by
      simp only [Val.encodeLE]
      rw [leBytes64_word64OfBytesLE (xs := xs) (off := 0) (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    have enc32 : ∀ {xs : List (BitVec 8)}, xs.length = 4 →
        Val.encodeLE .w32 (.int .w32 (word32OfBytesLE xs 0)) = xs := fun {xs} hx => by
      simp only [Val.encodeLE, val_asInt_self]
      rw [leBytes32_word32OfBytesLE (xs := xs) (off := 0) (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
    rw [enc64 (by simp [hlen]), enc32 (by simp [hlen]), enc32 (by simp [hlen]),
      enc32 (by simp [hlen]), enc64 (by simp [hlen]), enc32 (by simp [hlen]), List.drop_zero]
    dsimp only [hex32]; rw [← parseHyphenated36_pack_eq h hlen]
    rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen]),
      ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
    simp only [List.length_append, List.length_take, List.length_drop, hlen, ← add64_assoc_nat]
    sep_perm
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left
      (ptsTo hypPtr dq h ∗ Keep ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 8 ∗
        ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 17 ∗ ptsToUninit (ab 0 + 61#64) 3)
      hpackHex32) ?_)
  prog_call! (decode_hex32_wp (onExit := onExit) (pl := pl) (ab 0 + 44#64) (ab 0 + 8#64) .full hex32 hhexLen)
  intro rets; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hr => ?_; subst hr; simp only [List.reverse_nil, List.nil_append]
  have hjoin64 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 32 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
      ptsToUninit (ab 0 + 44#64) 1 ∗ ptsToUninit (ab 0 + 45#64) 16 ∗ ptsToUninit (ab 0 + 61#64) 3) ⊢
      ptsToUninit (ab 0) 64 := by
    rw [show ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (8 + 56) from rfl, ptsToUninit_add (by omega),
      show ptsToUninit (ab 0 + 8#64) 56 = ptsToUninit (ab 0 + 8#64) (32 + 24) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 40#64) 24 = ptsToUninit (ab 0 + 40#64) (4 + 20) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 44#64) 20 = ptsToUninit (ab 0 + 44#64) (1 + 19) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 45#64) 19 = ptsToUninit (ab 0 + 45#64) (16 + 3) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat]
    exact Entails.refl _
  have hreclaim : ∀ {b1 : BitVec 8} {Q : SepProp}, (Q ⊢ |==> ptsToUninit (ab 0 + 45#64) 16) →
      (ptsTo (ab 0 + 8#64) .full hex32 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
        ptsToUninit (ab 0 + 61#64) 3 ∗ ptsTo (ab 0 + 44#64) .full [b1] ∗ Q) ⊢ |==> ptsToUninit (ab 0) 64 :=
    fun {b1 _} hQ => Entails.trans (bupd_sep_join (bupd_to_uninit (addr := ab 0 + 8#64) hhexLen)
      (bupd_sep_join (ptsTo_uninit_self_bupd _ _) (bupd_sep_join (ptsTo_uninit_self_bupd _ _)
        (bupd_sep_join (ptsTo_uninit_self_bupd _ _) (bupd_sep_join (bupd_to_uninit (bs := [b1]) rfl) hQ)))))
      (bupd_mono (Entails.trans (by sep_perm) hjoin64))
  cases hhex : hex32.all isAsciiHexByte
  · -- Invalid hex -> tag = 0#8 -> Block 29
    rw [show parseHex32 hex32 = none by simp [parseHex32, hhexLen, hhex]]
    dsimp only [UuidDecodeHex32ResultOwn]
    prog_steps; prog_branch_true by decide
    refine Entails.trans (by sep_perm)
      (wp_err_b29 (Keep := ptsTo hypPtr dq h ∗ Keep) (hreclaim (b1 := 0#8) (ptsTo_uninit_self_bupd _ _)))
  · -- Valid hex -> tag = 1#8 -> Block 8
    rw [show parseHex32 hex32 = some (decodeHex32Bytes hex32) by simp [parseHex32, hhexLen, hhex]]
    dsimp only [UuidDecodeHex32ResultOwn]
    refine Entails.trans (show _ ⊢ (⌜(decodeHex32Bytes hex32).length = 16⌝ ∗
        ptsTo (ab 0 + 8#64) .full hex32 ∗ ptsTo (ab 0 + 44#64) .full (1#8 :: decodeHex32Bytes hex32) ∗
        ptsTo hypPtr dq h ∗ Keep ∗ ptsToUninit sretPtr 17 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 61#64) 3) by sep_perm)
      (pure_sepConj_elim_left fun _ => ?_)
    rw [show ptsTo (ab 0 + 44#64) .full (1#8 :: decodeHex32Bytes hex32) =
        ptsTo (ab 0 + 44#64) .full [1#8] ∗ ptsTo (ab 0 + 45#64) .full (decodeHex32Bytes hex32) by
      rw [show (1#8 :: decodeHex32Bytes hex32) = [1#8] ++ decodeHex32Bytes hex32 from rfl,
        ptsTo_append (by simp [decodeHex32Bytes_length])]; simp only [List.length_singleton]; rw [← add64_assoc_nat]]
    prog_steps; prog_branch_false by decide
    rw [sret17_split16]; prog_steps
    rw [encode_decode_w128 (decodeHex32Bytes_length hex32)]; dsimp only [Val.encodeLE]; rw [val_asInt_self]
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (sepConj_mono_right (ptsTo hypPtr dq h ∗ Keep)
        (pack_parser_ok (sretPtr := sretPtr) (decodeHex32Bytes_length hex32)))
        (hreclaim (b1 := 1#8) (bupd_to_uninit (decodeHex32Bytes_length hex32)))) ?_)
    exact sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _))

/-- 32-byte unhyphenated parser path (Blocks 21, 22, 28). -/
private theorem wp_simple_b21 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sretPtr srcPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    (ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun rets => (⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (parseHex32 bs)) ∗
          |==> ptsToUninit (ab 0) 64)
        (fun _ => ⌜False⌝) (fun o _ => onExit o) 21
        [.int .w64 sretPtr, .int .w64 srcPtr] := by
  have hsplit64 : ptsToUninit (ab 0) 64 =
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 17 ∗ ptsToUninit (ab 0 + 25#64) 39 := by
    rw [show ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (8 + 56) from rfl, ptsToUninit_add (by omega),
      show ptsToUninit (ab 0 + 8#64) 56 = ptsToUninit (ab 0 + 8#64) (17 + 39) from rfl,
      ptsToUninit_add (by omega), ← add64_assoc_nat]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq hsplit64))) ?_
  prog_enter; repeat prog_pure
  prog_call! (decode_hex32_wp (onExit := onExit) (pl := pl) (ab 0 + 8#64) srcPtr dq bs hlen)
  intro rets; rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hr => ?_; subst hr; simp only [List.reverse_nil, List.nil_append]
  have hrec : ∀ {b1 : BitVec 8} {Q : SepProp}, (Q ⊢ |==> ptsToUninit (ab 0 + 9#64) 16) →
      (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full [b1] ∗ Q ∗ ptsToUninit (ab 0 + 25#64) 39) ⊢
        |==> ptsToUninit (ab 0) 64 := fun {b1 _} hQ => by
    refine Entails.trans (bupd_sep_join (ptsTo_uninit_self_bupd _ _)
      (bupd_sep_join (bupd_to_uninit (bs := [b1]) rfl) (bupd_sep_join hQ (ptsTo_uninit_self_bupd _ _)))) (bupd_mono ?_)
    rw [show ptsToUninit (ab 0) 64 = ptsToUninit (ab 0) (8 + 56) from rfl, ptsToUninit_add (by omega),
      show ptsToUninit (ab 0 + 8#64) 56 = ptsToUninit (ab 0 + 8#64) (1 + 55) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat,
      show ptsToUninit (ab 0 + 9#64) 55 = ptsToUninit (ab 0 + 9#64) (16 + 39) from rfl, ptsToUninit_add (by omega), ← add64_assoc_nat]
    exact Entails.refl _
  cases hhex : bs.all isAsciiHexByte
  · rw [show parseHex32 bs = none by simp [parseHex32, hlen, hhex]]
    dsimp only [UuidDecodeHex32ResultOwn]
    prog_steps; prog_branch_true by decide
    rw [← add64_assoc_nat (ab 0) 8 1]
    refine Entails.trans (by sep_perm) (wp_err_b28 (Keep := ptsTo srcPtr dq bs) (hrec (b1 := 0#8) (ptsTo_uninit_self_bupd _ _)))
  · rw [show parseHex32 bs = some (decodeHex32Bytes bs) by simp [parseHex32, hlen, hhex]]
    dsimp only [UuidDecodeHex32ResultOwn]
    refine Entails.trans (show _ ⊢ (⌜(decodeHex32Bytes bs).length = 16⌝ ∗
        ptsTo srcPtr dq bs ∗ ptsTo (ab 0 + 8#64) .full (1#8 :: decodeHex32Bytes bs) ∗
        ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 25#64) 39) by sep_perm)
      (pure_sepConj_elim_left fun _ => ?_)
    rw [show ptsTo (ab 0 + 8#64) .full (1#8 :: decodeHex32Bytes bs) =
        ptsTo (ab 0 + 8#64) .full [1#8] ∗ ptsTo (ab 0 + 9#64) .full (decodeHex32Bytes bs) by
      rw [show (1#8 :: decodeHex32Bytes bs) = [1#8] ++ decodeHex32Bytes bs from rfl,
        ptsTo_append (by simp [decodeHex32Bytes_length])]; simp only [List.length_singleton]; rw [← add64_assoc_nat]]
    prog_steps; prog_branch_false by decide
    rw [sret17_split16]; prog_steps
    rw [encode_decode_w128 (decodeHex32Bytes_length bs)]; dsimp only [Val.encodeLE]; rw [val_asInt_self]
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (sepConj_mono_right (ptsTo srcPtr dq bs)
        (pack_parser_ok (sretPtr := sretPtr) (decodeHex32Bytes_length bs)))
        (hrec (b1 := 1#8) (bupd_to_uninit (decodeHex32Bytes_length bs)))) ?_)
    exact sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _))

private theorem urn_prefix_eq_of_bytes (bs : List (BitVec 8)) (hlen : bs.length = 45)
    (h0 : bs.getD 0 0#8 = 117#8) (h1 : bs.getD 1 0#8 = 114#8) (h2 : bs.getD 2 0#8 = 110#8)
    (h3 : bs.getD 3 0#8 = 58#8) (h4 : bs.getD 4 0#8 = 117#8) (h5 : bs.getD 5 0#8 = 117#8)
    (h6 : bs.getD 6 0#8 = 105#8) (h7 : bs.getD 7 0#8 = 100#8) (h8 : bs.getD 8 0#8 = 58#8) :
    (bs.take 9 == uuidUrnPrefix) = true := by
  have heq : bs.take 9 = uuidUrnPrefix := by
    apply List.ext_getElem (by simp [uuidUrnPrefix, hlen])
    intro i hi1 hi2
    have hi9 : i < 9 := by simp [uuidUrnPrefix] at hi2; exact hi2
    have hget : (bs.take 9)[i] = bs.getD i 0#8 := by
      simp [List.getD_eq_getElem?_getD, List.getElem_take, List.getElem?_eq_getElem (by omega : i < bs.length)]
    rw [hget]
    match i, hi9 with
    | 0, _ => rw [h0]; rfl
    | 1, _ => rw [h1]; rfl
    | 2, _ => rw [h2]; rfl
    | 3, _ => rw [h3]; rfl
    | 4, _ => rw [h4]; rfl
    | 5, _ => rw [h5]; rfl
    | 6, _ => rw [h6]; rfl
    | 7, _ => rw [h7]; rfl
    | 8, _ => rw [h8]; rfl
  simp [heq]

private theorem urn_prefix_ne_of_byte (bs : List (BitVec 8))
    (k : Nat) (hk : k < 9) (hne : bs.getD k 0#8 ≠ uuidUrnPrefix.getD k 0#8) :
    (bs.take 9 == uuidUrnPrefix) = false := by
  apply beq_false_of_ne; intro heq
  apply hne
  have := congrArg (fun l => l.getD k 0#8) heq
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hk] using this

private theorem parser_try_parse_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlt : bs.length < 2 ^ 64) :
    (ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs) ⊢
      wpProgCall arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 1 0 [.int .w64 sretPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)]
        (fun rets => ⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (uuidTryParse bs)) := by
  prog_inline; intro ab _
  change ((ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs) ∗
      ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 64 ∗ AtomSep.emp)) ⊢ _
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb => ?_
  rw [AtomSep.sepConj_emp]
  -- Frame out `hAb` and match `|==> (midAllocaRes ... ∗ post)` on return
  refine Entails.trans ?_ (wpFnTerm_mono
    (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
    (post1 := fun rets => (⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (uuidTryParse bs)) ∗
      |==> ptsToUninit (ab 0) 64)
    (tailPost1 := fun _ => ⌜False⌝)
    (fun rets => by
      change _ ⊢ |==> ((⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 64 ∗ AtomSep.emp)) ∗ _)
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
      rw [AtomSep.sepConj_comm]
      exact sepConj_mono_left _ (pure_sepConj_intro_left hAb (by rw [AtomSep.sepConj_emp]; exact Entails.refl _)))
    (fun _ => AtomSep.pure_elim False.elim)
    (fun _ _ h => h) _)
  -- Dispatch on `bs.length ∈ {32, 36, 38, 45}` vs invalid length
  by_cases h32 : bs.length = 32
  · rw [h32, show uuidTryParse bs = parseHex32 bs by simp [uuidTryParse, h32]]
    prog_steps_block; prog_steps_block
    refine Entails.trans (by sep_perm) (wp_simple_b21 h32)
  · by_cases h36 : bs.length = 36
    · rw [h36, show uuidTryParse bs = parseHyphenated36 bs by simp [uuidTryParse, h36]]
      prog_steps_block; prog_steps_block; prog_steps_block
      have hhyp := wp_hyphenated_b3 (onExit := onExit) (pl := pl) (ab := ab) (sretPtr := sretPtr)
        (hypPtr := srcPtr) (dq := dq) (Keep := AtomSep.emp) h36
      refine Entails.trans (show (ptsToUninit (ab 0) 64 ∗ ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs) ⊢
          (ptsTo srcPtr dq bs ∗ AtomSep.emp ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) by
        rw [AtomSep.emp_sepConj]; sep_perm) ?_
      refine Entails.trans hhyp ?_
      exact wpBlockTerm_mono
        (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
        (fun _ => by rw [AtomSep.sepConj_emp]; exact Entails.refl _)
        (fun _ => Entails.refl _) (fun _ _ h => h) _ _
    · by_cases h38 : bs.length = 38
      · rw [h38]
        prog_steps_block; prog_steps_block
        -- Block 23: check `bs[0] == '{'` (`123`)
        prog_enter; repeat prog_pure
        refine Entails.trans (show _ ⊢ (ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) by sep_perm) ?_
        refine slice_load_w8 (off := 0) (by simp) (by omega) ?_
        prog_steps_block; split <;> rename_i hb0
        · have hb0f : (bs.getD 0 0#8 == 0x7b#8) = false := beq_false_of_ne (byte_ne_of_zext_true (c := 123) hb0)
          rw [show uuidTryParse bs = none by simp only [uuidTryParse, h38, hb0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl]
          exact wp_err_b26 (Keep := ptsTo srcPtr dq bs) (ptsTo_uninit_self_bupd (ab 0) 64)
        -- Block 24: check `bs[37] == '}'` (`125`)
        prog_enter; repeat prog_pure
        refine slice_load_w8 (off := 37) rfl (by omega) ?_
        prog_steps_block; split <;> rename_i hb37
        · have hb37f : (bs.getD 37 0#8 == 0x7d#8) = false := beq_false_of_ne (byte_ne_of_zext_true (c := 125) hb37)
          rw [show uuidTryParse bs = none by simp only [uuidTryParse, h38, hb37f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl]
          exact wp_err_b26 (Keep := ptsTo srcPtr dq bs) (ptsTo_uninit_self_bupd (ab 0) 64)
        -- Block 25 -> Block 3 with `srcPtr + 1#64`, `(bs.drop 1).take 36`
        have hb0eq : (bs.getD 0 0#8 == 0x7b#8) = true := by rw [byte_eq_of_zext_not_true (c := 123) hb0]; rfl
        have hb37eq : (bs.getD 37 0#8 == 0x7d#8) = true := by rw [byte_eq_of_zext_not_true (c := 125) hb37]; rfl
        rw [show uuidTryParse bs = parseHyphenated36 ((bs.drop 1).take 36) by
          simp only [uuidTryParse, h38, beq_self_eq_true, hb0eq, hb37eq, Bool.and_true, ↓reduceIte]; rfl]
        prog_steps_block
        have hdropLen : (bs.drop 1).length = 37 := by simp [h38]
        have hsplit38 : ptsTo srcPtr dq bs =
            ptsTo srcPtr dq (bs.take 1) ∗ ptsTo (srcPtr + 1#64) dq ((bs.drop 1).take 36) ∗
            ptsTo (srcPtr + 37#64) dq ((bs.drop 1).drop 36) := by
          rw [ptsTo_split_len (bs := bs) 1 (by omega), ptsTo_split_len (bs := bs.drop 1) 36 (by omega),
            ← add64_assoc_nat]
        refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hsplit38)) ?_
        refine Entails.trans (by sep_perm)
          (Entails.trans (wp_hyphenated_b3 (dq := dq) (h := (bs.drop 1).take 36)
              (Keep := ptsTo srcPtr dq (bs.take 1) ∗ ptsTo (srcPtr + 37#64) dq ((bs.drop 1).drop 36))
              (by simp [h38]))
            (wpBlockTerm_mono
              (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
              (fun _ => by change _ ⊢ _; rw [hsplit38]; sep_perm)
              (fun _ => Entails.refl _) (fun _ _ h => h) _ _))
      · by_cases h45 : bs.length = 45
        · rw [h45]
          prog_steps_block; prog_steps_block; prog_steps_block
          -- Blocks 11..19: check 9-byte `"urn:uuid:"` prefix
          prog_enter; repeat prog_pure
          refine Entails.trans (show _ ⊢ (ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) by sep_perm) ?_
          have hfailUrn : ∀ (k : Nat), k < 9 → bs.getD k 0#8 ≠ uuidUrnPrefix.getD k 0#8 →
              (ptsTo srcPtr dq bs ∗ ptsToUninit sretPtr 17 ∗ ptsToUninit (ab 0) 64) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
                  (fun rets => (⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (uuidTryParse bs)) ∗
                    |==> ptsToUninit (ab 0) 64)
                  (fun _ => ⌜False⌝) (fun o _ => onExit o) 26
                  [.int .w64 sretPtr, .int .w64 45#64, .int .w64 srcPtr] := fun k hk hne => by
            rw [show uuidTryParse bs = none by simp [uuidTryParse, h45, urn_prefix_ne_of_byte bs k hk hne]]
            exact wp_err_b26 (Keep := ptsTo srcPtr dq bs) (ptsTo_uninit_self_bupd (ab 0) 64)
          refine slice_load_w8 (off := 0) (by simp) (by omega) ?_; prog_steps_block; split <;> rename_i hu0
          · exact hfailUrn 0 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 117) hu0)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 1) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu1
          · exact hfailUrn 1 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 114) hu1)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 2) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu2
          · exact hfailUrn 2 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 110) hu2)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 3) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu3
          · exact hfailUrn 3 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 58) hu3)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 4) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu4
          · exact hfailUrn 4 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 117) hu4)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 5) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu5
          · exact hfailUrn 5 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 117) hu5)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 6) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu6
          · exact hfailUrn 6 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 105) hu6)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 7) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu7
          · exact hfailUrn 7 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 100) hu7)
          prog_enter; (repeat prog_pure); refine slice_load_w8 (off := 8) rfl (by omega) ?_; prog_steps_block; split <;> rename_i hu8
          · exact hfailUrn 8 (by omega) (by simpa [uuidUrnPrefix] using byte_ne_of_zext_true (c := 58) hu8)
          -- Block 20 -> Block 3 with `srcPtr + 9#64`, `bs.drop 9`
          have hurn : (bs.take 9 == uuidUrnPrefix) = true := urn_prefix_eq_of_bytes bs h45
            (byte_eq_of_zext_not_true (c := 117) hu0) (byte_eq_of_zext_not_true (c := 114) hu1)
            (byte_eq_of_zext_not_true (c := 110) hu2) (byte_eq_of_zext_not_true (c := 58) hu3)
            (byte_eq_of_zext_not_true (c := 117) hu4) (byte_eq_of_zext_not_true (c := 117) hu5)
            (byte_eq_of_zext_not_true (c := 105) hu6) (byte_eq_of_zext_not_true (c := 100) hu7)
            (byte_eq_of_zext_not_true (c := 58) hu8)
          rw [show uuidTryParse bs = parseHyphenated36 (bs.drop 9) by simp [uuidTryParse, h45, hurn]]
          prog_steps_block
          have hsplit45 := ptsTo_split_len (addr := srcPtr) (dq := dq) (bs := bs) 9 (by omega)
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq hsplit45)) ?_
          refine Entails.trans (by sep_perm)
            (Entails.trans (wp_hyphenated_b3 (dq := dq) (h := bs.drop 9) (Keep := ptsTo srcPtr dq (bs.take 9)) (by simp [h45]))
              (wpBlockTerm_mono
                (progArch arm64V4Arch .erased parseProg (parseEnv pl) { tlsBase := 0#64 } (fun o _ => onExit o))
                .erased (parseEnv pl) { tlsBase := 0#64 } uuidParserTryParse_l2 ab
                (fun _ => by change _ ⊢ _; rw [hsplit45]; sep_perm)
                (fun _ => Entails.refl _) (fun _ _ h => h) _ _))
        · -- Invalid length (not in {32, 36, 38, 45}): both B0 branches reach B26
          rw [show uuidTryParse bs = none by simp [uuidTryParse, h32, h36, h38, h45]]
          have hneNat : ∀ k : Nat, bs.length ≠ k → k < 2 ^ 64 →
              (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 k) = false := fun k hne hk => by
            apply beq_false_of_ne; intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk] at this
            exact hne this
          prog_steps_block; split
          · -- B9 -> B10 -> B26
            prog_steps_block
            prog_branch_false by exact hneNat 38 h38 (by omega)
            prog_steps_block
            prog_branch_true by simp [bne, hneNat 45 h45 (by omega)]
            refine Entails.trans (by sep_perm) (wp_err_b26 (Keep := ptsTo srcPtr dq bs) (ptsTo_uninit_self_bupd (ab 0) 64))
          · -- B1 -> B2 -> B26
            prog_steps_block
            prog_branch_false by exact hneNat 32 h32 (by omega)
            prog_steps_block
            prog_branch_true by simp [bne, hneNat 36 h36 (by omega)]
            refine Entails.trans (by sep_perm) (wp_err_b26 (Keep := ptsTo srcPtr dq bs) (ptsTo_uninit_self_bupd (ab 0) 64))

public theorem uuid_parser_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidParserTryParseSym = pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
      (uuidParserTryParseSpec sretPtr srcPtr dq bs) := by
  rw [hsym]
  let stackOf : SymId → Nat := fun s => if s = 0 then 0 else 96
  have hVenParser : ctx ⊢ AtomVeneersLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl :=
    Entails.trans (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _)
      (atomVeneersLoaded_of_relocs fun r hr _ => by
        have hrel : rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.relocs.all
            (fun r => decide (r.offset = 0x94 ∨ r.offset = 0x154)) = true := by decide
        rcases of_decide_eq_true (List.all_eq_true.mp hrel r hr) with hoff | hoff <;> rw [hoff]
        · exact hven94
        · exact hven154)
  have hLinked : Arm64ProgLinked onExit ctx parseProg (parseEnv pl) stackOf .sysv :=
    arm64ProgLinked_add
      (arm64ProgLinked_add (arm64ProgLinked_empty (arm64ExtSound_empty _ _ _)) rfl
        fun envCtx _ _ _ _ =>
          uuidDecodeHex32_lowerSoundWith onExit pl ctx envCtx hcode_dec
            (Entails.trans (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _)
              atomVeneersLoaded_of_noCallRelocs))
      rfl
      fun envCtx _ _ _ hEnv =>
        uuidParserTryParse_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0) hcode hVenParser
          (fun _ _ => Nat.le_refl 0)
          (fun d calleeCc sig spec hd hLk hSig hCall => by
            simp only [uuidParserTryParse_hints, List.mem_singleton] at hd; subst hd
            refine ⟨rfl, ?_⟩
            have hid : rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32AtomId =
                rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom.id := rfl
            rw [show pl.resolveTarget (.atom rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32AtomId 0) 0 =
                (parseEnv pl).symAddr 0 by
              simp [parseEnv, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                hid, BitVec.ofInt, BitVec.add_zero]]
            exact hEnv 0 1 calleeCc sig spec hLk hSig hCall)
  let spec := mkSretFirstSpec 0
    (fun x8 x0 x1 => ⌜x8 = sretPtr ∧ x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 17 ∗ ptsTo srcPtr dq bs)
    (fun _ _ _ => ptsTo srcPtr dq bs ∗ UuidParserResultOwn sretPtr (uuidTryParse bs))
  exact abiCallOk_of_wpProgCall (sym := 1) (ccId := 0) (sig := CallSig.sret 2 96 .sysv)
    (tp := 0#64) (spec := spec) hLinked rfl rfl (mkSretFirstSpec_wp fun x8 x0 x1 =>
      pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, _, _, hlt⟩ => by
        subst hx8 hx0 hx1; exact parser_try_parse_wp (onExit := onExit) (pl := pl) x8 x0 dq bs hlt)

/-! ## 4. `Uuid::try_parse` Linked Over `parser::try_parse` (`sret`) -/

private def tryParseProg : MidProg :=
  MidProg.add MidProg.empty 1
    { fn := uuidTryParse_l2, cc := 0,
      abPred := FrameChunksAbLayout uuidTryParse_hints.frameSize uuidTryParse_hints.chunks }

private def tryParseEnv (pl : LinkPlacement) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Arm64EnvCtx :=
  ProofLib.Arm64.V4.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty
      (fun s => if s = 0 then pl.symAddr uuidParserTryParseSym
                else pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id)
      uuidTryParse_ccTable)
    0 1
    (mkV4SretSpec 1 2
      (fun tmpPtr xs => match xs with
        | [x0, x1] => ⌜x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
            tmpPtr.toNat + 17 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
          ptsToUninit tmpPtr 17 ∗ ptsTo srcPtr dq bs
        | _ => ⌜False⌝)
      (fun tmpPtr _ => ptsTo srcPtr dq bs ∗ UuidParserResultOwn tmpPtr (uuidTryParse bs)))

private theorem uuid_try_parse_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsrc : srcPtr.toNat + bs.length ≤ 2 ^ 64) (hlt : bs.length < 2 ^ 64) :
    (ptsToUninit outPtr 20 ∗ ptsTo srcPtr dq bs) ⊢
      wpProgCall arm64V4Arch .erased tryParseProg (tryParseEnv pl srcPtr dq bs) { tlsBase := 0#64 }
        (fun o _ => onExit o) 1 0 [.int .w64 outPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)]
        (fun rets => ⌜rets = []⌝ ∗ ptsTo srcPtr dq bs ∗ UuidTryParseResultOwn outPtr (uuidTryParse bs)) := by
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 17, 7]
  prog_steps
  change ((ptsToUninit outPtr 20 ∗ ptsTo srcPtr dq bs) ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 17 ∗ ptsToUninit (ab 0 + 25#64) 7) ∗ AtomSep.emp)) ⊢ _
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb => ?_
  rw [AtomSep.sepConj_emp]
  refine wpProgOps_call_ext_sret (hNone := rfl) (hExt := Or.inl ⟨rfl, rfl, rfl⟩)
    (sretPtr := ab 0 + 8#64) (xs := [srcPtr, BitVec.ofNat 64 bs.length])
    (hArgs := rfl) (hLen := rfl)
    (F := ptsToUninit outPtr 20 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 25#64) 7) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega, hsrc, hlt⟩ (Entails.refl _)))
    sep_perm
  · have hsplit20 : ptsToUninit outPtr 20 = ptsToUninit outPtr 4 ∗ ptsToUninit (outPtr + 4#64) 16 := by
      rw [show ptsToUninit outPtr 20 = ptsToUninit outPtr (4 + 16) from rfl, ptsToUninit_add (by omega)]
    have hrec32 : ∀ {body : List (BitVec 8)} {tag : BitVec 8}, body.length = 16 →
        (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full body ∗
          ptsTo (ab 0 + 24#64) .full [tag] ∗ ptsToUninit (ab 0 + 25#64) 7) ⊢
          |==> (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 32 ∗ AtomSep.emp)) := fun {body tag} hbody => by
      refine Entails.trans (bupd_sep_join (ptsTo_uninit_self_bupd _ _)
        (bupd_sep_join (bupd_to_uninit hbody)
          (bupd_sep_join (bupd_to_uninit (bs := [tag]) rfl) (ptsTo_uninit_self_bupd _ _))))
        (bupd_mono (pure_sepConj_intro_left hAb ?_))
      rw [AtomSep.sepConj_emp, show ptsToUninit (ab 0) 32 = ptsToUninit (ab 0) (8 + 24) from rfl,
        ptsToUninit_add (by omega), show ptsToUninit (ab 0 + 8#64) 24 = ptsToUninit (ab 0 + 8#64) (16 + 8) from rfl,
        ptsToUninit_add (by omega), ← add64_assoc_nat,
        show ptsToUninit (ab 0 + 24#64) 8 = ptsToUninit (ab 0 + 24#64) (1 + 7) from rfl,
        ptsToUninit_add (by omega), ← add64_assoc_nat]
      exact Entails.refl _
    cases hres : uuidTryParse bs with
    | none =>
      dsimp only [UuidParserResultOwn, UuidTryParseResultOwn]
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo srcPtr dq bs),
        AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
      simp only [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun errPayload => sepExists_elim fun tag => ?_
      rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨herrLen, htagNe⟩ => ?_
      rw [ptsTo_append (bs1 := errPayload) (bs2 := [tag]) (by simp [herrLen]), herrLen, ← add64_assoc_nat]
      prog_steps
      have hne : (tag.zeroExtend 32 == 255#32) = false := by
        apply beq_false_of_ne; intro heq; apply htagNe
        simpa using congrArg (BitVec.truncate 8) heq
      prog_branch_false by exact hne
      rw [hsplit20]; prog_steps
      change _ ⊢ |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 32 ∗ AtomSep.emp)) ∗ _)
      dsimp only [Val.encodeLE]; rw [val_asInt_self]
      refine Entails.trans (show _ ⊢ ((ptsTo srcPtr dq bs ∗ ptsTo outPtr .full (leBytes32 6#32) ∗
          ptsToUninit (outPtr + 4#64) 16) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full errPayload ∗
            ptsTo (ab 0 + 24#64) .full [tag] ∗ ptsToUninit (ab 0 + 25#64) 7)) by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (hrec32 herrLen)) (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_))
      refine Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.refl _)
        (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))
    | some uuid =>
      dsimp only [UuidParserResultOwn, UuidTryParseResultOwn]
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo srcPtr dq bs)]
      simp only [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hu => ?_
      rw [ptsTo_append (bs1 := uuid) (bs2 := [0xff#8]) (by simp [hu]), hu, ← add64_assoc_nat]
      prog_steps; prog_branch_true by decide
      rw [hsplit20]; prog_steps
      rw [encode_decode_w128 hu]; dsimp only [Val.encodeLE]; rw [val_asInt_self]
      have hmerge20 : (ptsTo outPtr .full (leBytes32 4294967295#32) ∗ ptsTo (outPtr + 4#64) .full uuid) ⊢
            ptsTo outPtr .full (leBytes32 4294967295#32 ++ uuid) := by
        rw [ptsTo_append (by simp [hu])]; exact Entails.refl _
      change _ ⊢ |==> ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 32 ∗ AtomSep.emp)) ∗ _)
      refine Entails.trans (show _ ⊢ ((ptsTo srcPtr dq bs ∗
            (ptsTo outPtr .full (leBytes32 4294967295#32) ∗ ptsTo (outPtr + 4#64) .full uuid)) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full uuid ∗
            ptsTo (ab 0 + 24#64) .full [0xff#8] ∗ ptsToUninit (ab 0 + 25#64) 7)) by sep_perm) ?_
      refine Entails.trans (sepConj_mono (sepConj_mono_right _ hmerge20) (hrec32 hu))
        (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_))
      refine Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.refl _)
        (sepConj_mono_right _ (pure_sepConj_intro_left rfl
          (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))))

public theorem uuid_try_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hven18 : pl.veneerAt rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hparser : ∀ tmpPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
        (uuidParserTryParseSpec tmpPtr srcPtr dq bs)) :
    AbiCallOk onExit (pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id) ctx
      (uuidTryParseSpec outPtr srcPtr dq bs) := by
  let stackOf : SymId → Nat := fun s => if s = 0 then 96 else 160
  let ext := tryParseEnv pl srcPtr dq bs
  have hParserAny : AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
      { stackNeed := 96
        pre := fun rb => ⌜rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            rb.x8.toNat + 17 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
          ptsToUninit rb.x8 17 ∗ ptsTo srcPtr dq bs
        post := fun rb _ => ptsTo srcPtr dq bs ∗ UuidParserResultOwn rb.x8 (uuidTryParse bs) } := by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
    have h0 := hparser rb.x8; rw [AbiCallOk.def_iff] at h0
    refine AtomSep.Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      (fun _ => Entails.refl _) (h0 rb cap hsp hcap)
    dsimp only [uuidParserTryParseSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
      pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5⟩ (Entails.refl _)
  have hFnParser : ctx ⊢ FnSpecAt onExit (pl.symAddr uuidParserTryParseSym)
      (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 96 .sysv)
        (mkV4SretSpec 1 2
          (fun tmpPtr xs => match xs with
            | [x0, x1] => ⌜x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
                tmpPtr.toNat + 17 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
              ptsToUninit tmpPtr 17 ∗ ptsTo srcPtr dq bs
            | _ => ⌜False⌝)
          (fun tmpPtr _ => ptsTo srcPtr dq bs ∗ UuidParserResultOwn tmpPtr (uuidTryParse bs)))) :=
    abiCallOk_seam_fnSpecAt (callConvToCallSig?_aapcs64Sret 2 96 .sysv (by omega)) (Nat.le_refl 96)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hParserAny
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) rfl rfl hFnParser
  have hVen : ctx ⊢ AtomVeneersLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl :=
    Entails.trans (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _)
      (atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom,
          List.mem_singleton] at hr; subst hr; exact hven18)
  have hLinked : Arm64ProgLinked onExit ctx tryParseProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv =>
      uuidTryParse_lowerSoundWith onExit pl ctx envCtx 96 (fun _ => 96) hcode hVen
        (fun _ _ => Nat.le_refl 96)
        (fun d calleeCc sig spec hd hLk hSig hCall => by
          simp only [uuidTryParse_hints, List.mem_singleton] at hd; subst hd
          refine ⟨rfl, ?_⟩
          rw [show pl.resolveTarget (.sym "_RNvNtCs5kWHGNG4FWL_4uuid6parser9try_parse" false) 0 =
              ext.symAddr 0 by
            simp [ext, tryParseEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase, uuidParserTryParseSym,
              BitVec.ofInt, BitVec.add_zero]]
          exact hEnv 0 1 calleeCc sig spec hLk hSig hCall)
  let spec := mkSretFirstSpec 0
    (fun x8 x0 x1 => ⌜x8 = outPtr ∧ x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
      outPtr.toNat + 20 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
      ptsToUninit outPtr 20 ∗ ptsTo srcPtr dq bs)
    (fun _ _ _ => ptsTo srcPtr dq bs ∗ UuidTryParseResultOwn outPtr (uuidTryParse bs))
  exact abiCallOk_of_wpProgCall (sym := 1) (ccId := 0) (sig := CallSig.sret 2 160 .sysv)
    (tp := 0#64) (spec := spec) hLinked rfl rfl (mkSretFirstSpec_wp fun x8 x0 x1 =>
      pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, _, hsrc, hlt⟩ => by
        subst hx8 hx0 hx1; exact uuid_try_parse_wp (onExit := onExit) (pl := pl) x8 x0 dq bs hsrc hlt)

public theorem uuid_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidTryParseSym =
      pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id)
    (hsym_parser : pl.symAddr uuidParserTryParseSym =
      pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hcode_parser : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven18 : pl.veneerAt rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidTryParseSym) ctx
      (uuidTryParseSpec outPtr srcPtr dq bs) := by
  rw [hsym]
  exact uuid_try_parse_atom_ok outPtr srcPtr dq bs hcode hven18 fun tmpPtr =>
    uuid_parser_try_parse_sym_ok tmpPtr srcPtr dq bs hsym_parser hcode_parser hcode_dec hven94 hven154

end V5Proofs

end LibsignalBinary.Proofs.Wire.UuidParse
