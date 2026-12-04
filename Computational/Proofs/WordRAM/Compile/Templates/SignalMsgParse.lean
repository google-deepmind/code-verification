/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `SignalMessage` `prost` Wire Parser (`SignalMsgParse`, lane L1d), Pure & RAM Core

Untrusted. Tail-recursive byte-cursor + 100-depth group-tag stack state machine `smStep` / `smRun`
equivalent to `SignalMessage.tryFrom protoSignalCodec` (`LibsignalSignalMessage.lean:185–422`),
together with its potential-bounded step budget and macro-free Word-RAM parser block.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.CryptoGames.LibsignalSession (PublicKey djbType ProtoSignalMessage SignalMessage
  SignalMessageProtoCodec currentVersion preKyberVersion macLength)
open _root_.CryptoVerification.LibsignalProtoCodec (WireType decodeVarintAux decodeVarint decodeKey
  skipBytes skipScalar skipField skipGroup recursionLimit mergeBytes mergeUint32 mergeField
  decodeLoop emptyProtoSignalMessage decode protoSignalCodec)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb divmod_of_eq
  unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (fits_two_pow_le fits_lt_add)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length fl_drop encode_eq_fl
  wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl sb_blob_fl cons_lit
  gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_false_det fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs execs_avoidRegs)

/-! ## 1. Fuel-irrelevance and slice lemmas for `LibsignalProtoCodec` -/

section CodecFacts

theorem decodeVarintAux_length_lt :
    ∀ (i : Nat) (acc : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) → rest.length < bs.length
  | _, _, [], _, _, h => by simp [decodeVarintAux] at h
  | i, acc, b :: tl, v, rest, h => by
    simp only [decodeVarintAux] at h
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
    · exact Nat.lt_succ_of_lt (decodeVarintAux_length_lt (i + 1) _ tl v rest h)

theorem decodeVarint_length_lt {bs : List (BitVec 8)} {v : BitVec 64} {rest : List (BitVec 8)}
    (h : decodeVarint bs = some (v, rest)) : rest.length < bs.length :=
  decodeVarintAux_length_lt 0 0 bs v rest h

theorem decodeKey_length_lt {bs : List (BitVec 8)} {kw : Nat × WireType} {rest : List (BitVec 8)}
    (h : decodeKey bs = some (kw, rest)) : rest.length < bs.length := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨key, rest0⟩
  · simp [hdv] at h
  · rw [hdv] at h
    dsimp only at h
    by_cases hk : 2 ^ 32 ≤ key.toNat
    · rw [ite_eq_left hk] at h; cases h
    · rw [ite_eq_right hk] at h
      rcases hwt : WireType.ofNat? (key.toNat % 8) with _ | wt
      · simp [hwt] at h
      · rw [hwt] at h
        dsimp only at h
        split_ifs at h with ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact decodeVarint_length_lt hdv

theorem skipBytes_length_le {n : Nat} {bs rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  subst h; simp

theorem skipScalar_length_le {wt : WireType} {bs rest : List (BitVec 8)}
    (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  cases wt with
  | varint =>
    simp only [skipScalar] at h
    rcases hdv : decodeVarint bs with _ | ⟨v, r⟩ <;> simp [hdv] at h
    subst h; exact Nat.le_of_lt (decodeVarint_length_lt hdv)
  | sixtyFourBit | thirtyTwoBit =>
    simp only [skipScalar] at h
    exact skipBytes_length_le h
  | lengthDelimited =>
    simp only [skipScalar] at h
    rcases hdv : decodeVarint bs with _ | ⟨len, r⟩ <;> simp [hdv] at h
    exact le_trans (skipBytes_length_le h) (Nat.le_of_lt (decodeVarint_length_lt hdv))
  | startGroup | endGroup =>
    simp [skipScalar] at h

theorem skip_fuel_irrel :
    ∀ (n : Nat),
      (∀ (bs : List (BitVec 8)), bs.length ≤ n →
        ∀ (d tag f1 f2 : Nat), 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
          skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧
          (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length)) ∧
      (∀ (bs : List (BitVec 8)), bs.length ≤ n →
        ∀ (d tag : Nat) (wt : WireType) (f1 f2 : Nat),
          2 * bs.length + 2 ≤ f1 → 2 * bs.length + 2 ≤ f2 →
          skipField f1 d tag wt bs = skipField f2 d tag wt bs ∧
          (∀ rest, skipField f1 d tag wt bs = some rest → rest.length ≤ bs.length))
  | 0 => by
    have hg : ∀ (bs : List (BitVec 8)), bs.length ≤ 0 →
        ∀ (d tag f1 f2 : Nat), 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
          skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧
          (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length) := by
      intro bs hbs d tag f1 f2 hf1 hf2
      have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hb0
      obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
      simp [skipGroup, decodeKey, decodeVarint, decodeVarintAux]
    refine ⟨hg, ?_⟩
    intro bs hbs d tag wt f1 f2 hf1 hf2
    have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb0
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    simp only [skipField]
    split_ifs with hd
    · simp
    · cases wt with
      | endGroup => simp
      | startGroup =>
        obtain ⟨heq, hle⟩ := hg [] le_rfl d tag f1' f2' (by omega) (by omega)
        exact ⟨heq, hle⟩
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit =>
        exact ⟨rfl, fun r hr => skipScalar_length_le hr⟩
  | n + 1 => by
    obtain ⟨ihG, ihF⟩ := skip_fuel_irrel n
    have hg : ∀ (bs : List (BitVec 8)), bs.length ≤ n + 1 →
        ∀ (d tag f1 f2 : Nat), 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
          skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧
          (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length) := by
      intro bs hbs d tag f1 f2 hf1 hf2
      obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
      simp only [skipGroup]
      cases hdk : decodeKey bs with
      | none => simp
      | some p =>
        rcases p with ⟨⟨itag, iwt⟩, rest⟩
        have hr_lt : rest.length < bs.length := decodeKey_length_lt hdk
        have hr_n : rest.length ≤ n := by omega
        cases iwt with
        | endGroup =>
          dsimp only
          refine ⟨rfl, fun r hr => ?_⟩
          split_ifs at hr with heq
          simp only [Option.some.injEq] at hr; subst hr; omega
        | varint | sixtyFourBit | lengthDelimited | startGroup | thirtyTwoBit =>
          dsimp only
          obtain ⟨hfeq, hfle⟩ := ihF rest hr_n (d - 1) itag _ f1' f2' (by omega) (by omega)
          rw [← hfeq]
          cases hsf : skipField f1' (d - 1) itag _ rest with
          | none => simp
          | some rest' =>
            dsimp only
            have hr'_le : rest'.length ≤ rest.length := hfle rest' hsf
            obtain ⟨hgeq, hgle⟩ := ihG rest' (by omega) d tag f1' f2' (by omega) (by omega)
            exact ⟨hgeq, fun r hr => le_trans (hgle r hr) (by omega)⟩
    refine ⟨hg, ?_⟩
    intro bs hbs d tag wt f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    simp only [skipField]
    split_ifs with hd
    · simp
    · cases wt with
      | endGroup => simp
      | startGroup => exact hg bs hbs d tag f1' f2' (by omega) (by omega)
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit =>
        exact ⟨rfl, fun r hr => skipScalar_length_le hr⟩

@[expose] def skipFieldC (d tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  skipField (2 * bs.length + 2) d tag wt bs

@[expose] def skipGroupC (d tag : Nat) (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  skipGroup (2 * bs.length + 1) d tag bs

theorem skipField_eq_C {f d tag : Nat} {wt : WireType} {bs : List (BitVec 8)}
    (hf : 2 * bs.length + 2 ≤ f) : skipField f d tag wt bs = skipFieldC d tag wt bs :=
  ((skip_fuel_irrel bs.length).2 bs le_rfl d tag wt f (2 * bs.length + 2) hf le_rfl).1

theorem skipGroup_eq_C {f d tag : Nat} {bs : List (BitVec 8)}
    (hf : 2 * bs.length + 1 ≤ f) : skipGroup f d tag bs = skipGroupC d tag bs :=
  ((skip_fuel_irrel bs.length).1 bs le_rfl d tag f (2 * bs.length + 1) hf le_rfl).1

theorem skipFieldC_length_le {d tag : Nat} {wt : WireType} {bs rest : List (BitVec 8)}
    (h : skipFieldC d tag wt bs = some rest) : rest.length ≤ bs.length :=
  ((skip_fuel_irrel bs.length).2 bs le_rfl d tag wt _ _ le_rfl le_rfl).2 rest h

theorem skipFieldC_eq (d tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    skipFieldC d tag wt bs =
      if d = 0 then none
      else match wt with
        | .endGroup => none
        | .startGroup => skipGroupC d tag bs
        | wt => skipScalar wt bs := by
  unfold skipFieldC skipGroupC
  rw [show 2 * bs.length + 2 = (2 * bs.length + 1) + 1 by omega]
  cases d <;> cases wt <;> rfl

theorem skipGroupC_eq (d tag : Nat) (bs : List (BitVec 8)) :
    skipGroupC d tag bs =
      match decodeKey bs with
      | none => none
      | some ((itag, .endGroup), rest) => if itag = tag then some rest else none
      | some ((itag, iwt), rest) =>
        match skipFieldC (d - 1) itag iwt rest with
        | none => none
        | some rest' => skipGroupC d tag rest' := by
  unfold skipGroupC
  rw [show 2 * bs.length + 1 = (2 * bs.length) + 1 by omega, skipGroup]
  cases hdk : decodeKey bs with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨itag, iwt⟩, rest⟩
    have hr : rest.length < bs.length := decodeKey_length_lt hdk
    cases iwt with
    | endGroup => rfl
    | varint | sixtyFourBit | lengthDelimited | startGroup | thirtyTwoBit =>
      dsimp only
      rw [skipField_eq_C (by omega)]
      cases hsf : skipFieldC (d - 1) itag _ rest with
      | none => rfl
      | some rest' =>
        dsimp only
        have hr' := skipFieldC_length_le hsf
        exact skipGroup_eq_C (by omega)

theorem mergeField_length_le {m m' : ProtoSignalMessage} {tag : Nat} {wt : WireType}
    {bs rest : List (BitVec 8)} (h : mergeField m tag wt bs = some (m', rest)) :
    rest.length ≤ bs.length := by
  have hmb : ∀ r, mergeBytes wt bs = some r → r.2.length ≤ bs.length := by
    intro r hm
    unfold mergeBytes at hm
    split_ifs at hm with hwt
    rcases hdv : decodeVarint bs with _ | ⟨len, rest0⟩ <;> simp [hdv] at hm
    rcases hm with ⟨_, _, rfl⟩
    have := decodeVarint_length_lt hdv
    simp; omega
  have hmu : ∀ r, mergeUint32 wt bs = some r → r.2.length ≤ bs.length := by
    intro r hm
    unfold mergeUint32 at hm
    split_ifs at hm with hwt
    rcases hdv : decodeVarint bs with _ | ⟨v, rest0⟩ <;> simp [hdv] at hm
    rcases hm with ⟨_, rfl⟩
    exact Nat.le_of_lt (decodeVarint_length_lt hdv)
  unfold mergeField at h
  match tag with
  | 1 | 4 | 5 | 6 =>
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> simp [hm] at h
    rcases h with ⟨_, rfl⟩; exact hmb _ hm
  | 2 | 3 =>
    rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩ <;> simp [hm] at h
    rcases h with ⟨_, rfl⟩; exact hmu _ hm
  | 0 | _ + 7 =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, hsf, _, rfl⟩ := h
    exact skipFieldC_length_le hsf

theorem decodeLoop_fuel_irrel :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length ≤ n →
      ∀ (m : ProtoSignalMessage) (f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 →
        decodeLoop f1 m bs = decodeLoop f2 m bs
  | 0, bs, hbs, m, f1, f2, _, _ => by
    have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb0; cases f1 <;> cases f2 <;> rfl
  | n + 1, [], _, m, f1, f2, _, _ => by cases f1 <;> cases f2 <;> rfl
  | n + 1, b :: tl, hbs, m, f1, f2, hf1, hf2 => by
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; omega⟩
    obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; omega⟩
    simp only [decodeLoop]
    cases hdk : decodeKey (b :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩
      dsimp only
      have hr : rest.length < (b :: tl).length := decodeKey_length_lt hdk
      cases hmf : mergeField m tag wt rest with
      | none => rfl
      | some p' =>
        rcases p' with ⟨m', rest'⟩
        dsimp only
        have hr' : rest'.length ≤ rest.length := mergeField_length_le hmf
        exact decodeLoop_fuel_irrel n rest' (by simp at hbs hr; omega) m' f1' f2'
          (by simp at hf1 hr; omega) (by simp at hf2 hr; omega)

@[expose] def decodeLoopC (m : ProtoSignalMessage) (bs : List (BitVec 8)) :
    Option ProtoSignalMessage :=
  decodeLoop bs.length m bs

theorem decodeLoopC_nil (m : ProtoSignalMessage) : decodeLoopC m [] = some m := rfl

theorem decodeLoopC_cons (m : ProtoSignalMessage) (b : BitVec 8) (tl : List (BitVec 8)) :
    decodeLoopC m (b :: tl) =
      match decodeKey (b :: tl) with
      | none => none
      | some ((tag, wt), rest) =>
        match mergeField m tag wt rest with
        | none => none
        | some (m', rest') => decodeLoopC m' rest' := by
  unfold decodeLoopC
  simp only [List.length_cons, decodeLoop]
  cases hdk : decodeKey (b :: tl) with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨tag, wt⟩, rest⟩
    dsimp only
    have hr := decodeKey_length_lt hdk
    cases hmf : mergeField m tag wt rest with
    | none => rfl
    | some p' =>
      rcases p' with ⟨m', rest'⟩
      dsimp only
      have hr' := mergeField_length_le hmf
      exact decodeLoop_fuel_irrel tl.length rest' (by simp at hr; omega) m' tl.length rest'.length
        (by simp at hr; omega) le_rfl

end CodecFacts

/-! ## 2. Tail-recursive byte-cursor state machine `smStep` / `smRun` -/

structure SmState where
  pos     : Nat
  depth   : Nat
  mode    : Nat
  acc     : Nat
  shift   : Nat
  err     : Nat
  stk     : List Nat
  rkOk    : Nat
  rkPos   : Nat
  rkLen   : Nat
  ctOk    : Nat
  ctPos   : Nat
  ctLen   : Nat
  pqPos   : Nat
  pqLen   : Nat
  addrOk  : Nat
  addrPos : Nat
  addrLen : Nat
  ctrOk   : Nat
  ctrVal  : Nat
  prevVal : Nat

@[expose] def smInit : SmState :=
  { pos := 1, depth := 0, mode := 0, acc := 0, shift := 0, err := 0, stk := [],
    rkOk := 0, rkPos := 1, rkLen := 0,
    ctOk := 0, ctPos := 1, ctLen := 0,
    pqPos := 1, pqLen := 0,
    addrOk := 0, addrPos := 1, addrLen := 0,
    ctrOk := 0, ctrVal := 0, prevVal := 0 }

@[expose] def smFail (endPos : Nat) (s : SmState) : SmState :=
  { s with pos := endPos, acc := 0, shift := 0, mode := 0, err := 1 }

@[expose] def smFinishVal (endPos p1 val : Nat) (s : SmState) : SmState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if s.mode < 4 then
    if s.mode = 1 then s0
    else if s.mode = 2 then { s0 with ctrOk := 1, ctrVal := val % 2 ^ 32 }
    else { s0 with prevVal := val % 2 ^ 32 }
  else
    if endPos - p1 < val then smFail endPos s0
    else
      let s1 := { s0 with pos := p1 + val }
      if s.mode = 4 then s1
      else if s.mode = 5 then { s1 with rkOk := 1, rkPos := p1, rkLen := val }
      else if s.mode = 6 then { s1 with ctOk := 1, ctPos := p1, ctLen := val }
      else if s.mode = 7 then { s1 with pqPos := p1, pqLen := val }
      else { s1 with addrOk := 1, addrPos := p1, addrLen := val }

@[expose] def smSkipNonEnd (endPos p1 tag wt : Nat) (s0 : SmState) : SmState :=
  if wt = 0 then { s0 with mode := 1 }
  else if wt = 2 then { s0 with mode := 4 }
  else if wt = 3 then { s0 with depth := s0.depth + 1, stk := tag :: s0.stk }
  else if wt = 5 then
    if endPos - p1 < 4 then smFail endPos s0 else { s0 with pos := p1 + 4 }
  else
    if endPos - p1 < 8 then smFail endPos s0 else { s0 with pos := p1 + 8 }

@[expose] def smFinishKey (endPos p1 key : Nat) (s : SmState) : SmState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if key < 8 then smFail endPos s0
  else if 0 < (key >>> 32) then smFail endPos s0
  else
    let wt := key &&& 7
    let tag := key >>> 3
    if 5 < wt then smFail endPos s0
    else if s0.depth = 0 then
      if 6 < tag then
        if wt = 4 then smFail endPos s0
        else smSkipNonEnd endPos p1 tag wt s0
      else if tag = 2 ∨ tag = 3 then
        if wt = 0 then { s0 with mode := tag } else smFail endPos s0
      else
        if wt = 2 then { s0 with mode := tag + 2 + 2 * (2 - tag) } else smFail endPos s0
    else
      if wt = 4 then
        if tag = s0.stk.headD 0 then { s0 with depth := s0.depth - 1, stk := s0.stk.tail }
        else smFail endPos s0
      else if s0.depth = 100 then smFail endPos s0
      else smSkipNonEnd endPos p1 tag wt s0

@[expose] def smStep (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : SmState :=
  let b := (body.getD s.pos 0#8).toNat
  let p1 := s.pos + 1
  if b < 128 then
    if s.shift = 0 then
      if s.mode = 0 then smFinishKey endPos p1 b s
      else smFinishVal endPos p1 b s
    else
      if s.shift = 63 ∧ 1 < b then smFail endPos s
      else
        let val := s.acc ||| (b <<< s.shift)
        if s.mode = 0 then smFinishKey endPos p1 val s
        else smFinishVal endPos p1 val s
  else
    if s.shift = 63 then smFail endPos s
    else { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 }

private theorem smFinishVal_pos {endPos p1 val : Nat} {s : SmState}
    (h1 : s.pos < p1) (h2 : p1 ≤ endPos) :
    s.pos < (smFinishVal endPos p1 val s).pos ∧ (smFinishVal endPos p1 val s).pos ≤ endPos := by
  unfold smFinishVal smFail
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem smSkipNonEnd_pos {endPos p1 tag wt : Nat} {s0 : SmState}
    (h1 : s0.pos = p1) (h2 : p1 ≤ endPos) :
    p1 ≤ (smSkipNonEnd endPos p1 tag wt s0).pos ∧
      (smSkipNonEnd endPos p1 tag wt s0).pos ≤ endPos := by
  unfold smSkipNonEnd smFail
  split_ifs <;> dsimp only <;> omega

private theorem smFinishKey_pos {endPos p1 key : Nat} {s : SmState}
    (h1 : s.pos < p1) (h2 : p1 ≤ endPos) :
    s.pos < (smFinishKey endPos p1 key s).pos ∧ (smFinishKey endPos p1 key s).pos ≤ endPos := by
  unfold smFinishKey smFail
  dsimp only
  split_ifs
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · have := smSkipNonEnd_pos (endPos := endPos) (p1 := p1) (tag := key >>> 3) (wt := key &&& 7)
      (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) rfl h2
    omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · have := smSkipNonEnd_pos (endPos := endPos) (p1 := p1) (tag := key >>> 3) (wt := key &&& 7)
      (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) rfl h2
    omega

theorem smStep_pos_bounds (body : List (BitVec 8)) {endPos : Nat} {s : SmState}
    (hpos : s.pos < endPos) :
    s.pos < (smStep body endPos s).pos ∧ (smStep body endPos s).pos ≤ endPos := by
  dsimp only [smStep]
  split_ifs
  · exact smFinishKey_pos (by omega) (by omega)
  · exact smFinishVal_pos (by omega) (by omega)
  · dsimp only [smFail]; omega
  · exact smFinishKey_pos (by omega) (by omega)
  · exact smFinishVal_pos (by omega) (by omega)
  · dsimp only [smFail]; omega
  · dsimp only; omega

@[expose] def smRun (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : SmState :=
  if h : s.pos < endPos then
    have _ := (smStep_pos_bounds body h).1
    have _ := (smStep_pos_bounds body h).2
    smRun body endPos (smStep body endPos s)
  else s
termination_by endPos - s.pos
decreasing_by omega

theorem smRun_done (body : List (BitVec 8)) {endPos : Nat} {s : SmState}
    (h : ¬ s.pos < endPos) : smRun body endPos s = s := by
  rw [smRun]; simp [h]

theorem smRun_step (body : List (BitVec 8)) {endPos : Nat} {s : SmState}
    (h : s.pos < endPos) :
    smRun body endPos s = smRun body endPos (smStep body endPos s) := by
  conv_lhs => rw [smRun]
  simp [h]

/-! ## 3. Equivalence between `smRun` and `SignalMessage.tryFrom protoSignalCodec` -/

section Equivalence

/-- Stack continuation semantics: finish open `skipGroup` frames in `stk`, then `decodeLoopC m`. -/
@[expose] def runWithStack : List Nat → ProtoSignalMessage → List (BitVec 8) →
    Option ProtoSignalMessage
  | [], m, bs => decodeLoopC m bs
  | g :: stk, m, bs =>
    match skipGroupC (100 - stk.length) g bs with
    | none => none
    | some rest => runWithStack stk m rest

/-- Dispatch a decoded `(tag, wt)` key at `rest` under open group stack `stk` and message `m`. -/
@[expose] def dispatchKey (stk : List Nat) (m : ProtoSignalMessage) (tag : Nat) (wt : WireType)
    (rest : List (BitVec 8)) : Option ProtoSignalMessage :=
  match stk with
  | [] =>
    match mergeField m tag wt rest with
    | none => none
    | some (m', rest') => decodeLoopC m' rest'
  | g :: stk' =>
    match wt with
    | .endGroup => if tag = g then runWithStack stk' m rest else none
    | _ =>
      match skipFieldC (99 - stk'.length) tag wt rest with
      | none => none
      | some rest' => runWithStack (g :: stk') m rest'

/-- Decode a key starting mid-varint at `(vi, vacc)`. -/
@[expose] def decodeKeyFrom (vi : Nat) (vacc : BitVec 64) (bs : List (BitVec 8)) :
    Option ((Nat × WireType) × List (BitVec 8)) :=
  match decodeVarintAux vi vacc bs with
  | none => none
  | some (key, rest) =>
    if 2 ^ 32 ≤ key.toNat then none
    else match WireType.ofNat? (key.toNat % 8) with
      | none => none
      | some wt =>
        let tag := key.toNat / 8
        if tag < 1 then none else some ((tag, wt), rest)

/-- Dispatch a decoded value/length varint `val` in `mode ∈ [1..8]`. -/
@[expose] def dispatchVal (stk : List Nat) (m : ProtoSignalMessage) (mode : Nat) (val : BitVec 64)
    (rest : List (BitVec 8)) : Option ProtoSignalMessage :=
  match mode with
  | 1 => runWithStack stk m rest
  | 2 => decodeLoopC { m with counter := some (val.setWidth 32) } rest
  | 3 => decodeLoopC { m with previousCounter := some (val.setWidth 32) } rest
  | 4 =>
    match skipBytes val.toNat rest with
    | none => none
    | some rest' => runWithStack stk m rest'
  | 5 =>
    if rest.length < val.toNat then none
    else decodeLoopC { m with ratchetKey := some (rest.take val.toNat) } (rest.drop val.toNat)
  | 6 =>
    if rest.length < val.toNat then none
    else decodeLoopC { m with ciphertext := some (rest.take val.toNat) } (rest.drop val.toNat)
  | 7 =>
    if rest.length < val.toNat then none
    else decodeLoopC { m with pqRatchet := some (rest.take val.toNat) } (rest.drop val.toNat)
  | _ =>
    if rest.length < val.toNat then none
    else decodeLoopC { m with addresses := some (rest.take val.toNat) } (rest.drop val.toNat)

/-- Denotation of a parser state `s` on remaining slice `bs = (body.take endPos).drop s.pos`. -/
@[expose] def evalSmState (m : ProtoSignalMessage) (s : SmState) (bs : List (BitVec 8)) :
    Option ProtoSignalMessage :=
  if s.err ≠ 0 then none
  else if s.mode = 0 then
    if s.shift = 0 then runWithStack s.stk m bs
    else
      match decodeKeyFrom (s.shift / 7) (BitVec.ofNat 64 s.acc) bs with
      | none => none
      | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
  else
    match decodeVarintAux (s.shift / 7) (BitVec.ofNat 64 s.acc) bs with
    | none => none
    | some (val, rest) => dispatchVal s.stk m s.mode val rest

/-- Structural invariants of `SmState` and correspondence with `m : ProtoSignalMessage`. -/
structure SmInv (body : List (BitVec 8)) (endPos : Nat) (m : ProtoSignalMessage)
    (s : SmState) : Prop where
  pos_le   : 1 ≤ s.pos ∧ s.pos ≤ endPos
  depth_le : s.depth ≤ 100 ∧ s.stk.length = s.depth
  mode_le  : s.mode ≤ 8 ∧ (s.mode ≠ 0 → s.mode ≠ 1 → s.mode ≠ 4 → s.depth = 0)
  shift_wf : ∃ vi, vi ≤ 9 ∧ s.shift = 7 * vi ∧ (vi = 0 → s.acc = 0)
  acc_lt   : s.acc < 2 ^ 64
  err_le   : s.err ≤ 1 ∧ (s.err ≠ 0 → s.pos = endPos)
  rk_rel   : m.ratchetKey = (if s.rkOk = 1 then some ((body.drop s.rkPos).take s.rkLen) else none) ∧
             s.rkOk ≤ 1 ∧ 1 ≤ s.rkPos ∧ s.rkPos + s.rkLen ≤ endPos
  ct_rel   : m.ciphertext = (if s.ctOk = 1 then some ((body.drop s.ctPos).take s.ctLen) else none) ∧
             s.ctOk ≤ 1 ∧ 1 ≤ s.ctPos ∧ s.ctPos + s.ctLen ≤ endPos
  pq_rel   : m.pqRatchet.getD [] = (body.drop s.pqPos).take s.pqLen ∧
             1 ≤ s.pqPos ∧ s.pqPos + s.pqLen ≤ endPos
  ad_rel   : m.addresses = (if s.addrOk = 1 then some ((body.drop s.addrPos).take s.addrLen) else none) ∧
             s.addrOk ≤ 1 ∧ 1 ≤ s.addrPos ∧ s.addrPos + s.addrLen ≤ endPos
  ctr_rel  : m.counter = (if s.ctrOk = 1 then some (BitVec.ofNat 32 s.ctrVal) else none) ∧
             s.ctrOk ≤ 1 ∧ s.ctrVal < 2 ^ 32
  prev_rel : m.previousCounter.getD 0 = BitVec.ofNat 32 s.prevVal ∧ s.prevVal < 2 ^ 32

private theorem bv64_or_chunk {acc b vi : Nat} (hacc : acc < 2 ^ 64) (hvi : vi < 9) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& (0x7F : BitVec 8)).zeroExtend 64) <<< (7 * vi))) =
      BitVec.ofNat 64 (acc ||| ((b &&& 127) <<< (7 * vi))) ∧
    acc ||| ((b &&& 127) <<< (7 * vi)) < 2 ^ 64 := by
  have hb7 : (b &&& 127) ≤ 127 := Nat.and_le_right
  have hsh_lt : (b &&& 127) <<< (7 * vi) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (7 * vi) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (b &&& 127) * 2 ^ (7 * vi) ≤ 127 * 2 ^ 56 := Nat.mul_le_mul hb7 hp
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| ((b &&& 127) <<< (7 * vi)) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7F : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmod8 : (b % 2 ^ 8) &&& 127 = b &&& 127 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mod_of_dvd b (show 2 ^ 7 ∣ 2 ^ 8 by decide)]
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< (7 * vi)) % 2 ^ 64) =
    (acc ||| ((b &&& 127) <<< (7 * vi))) % 2 ^ 64
  rw [show (256 : Nat) = 2 ^ 8 from rfl, hmod8,
    Nat.mod_eq_of_lt (by omega : b &&& 127 < 2 ^ 64),
    Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hor_lt]

private theorem bv64_or_tenth {acc b : Nat} (hacc : acc < 2 ^ 64) (hb : b ≤ 1) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& (0x7F : BitVec 8)).zeroExtend 64) <<< 63)) =
      BitVec.ofNat 64 (acc ||| (b <<< 63)) ∧
    acc ||| (b <<< 63) < 2 ^ 64 := by
  have hsh_lt : b <<< 63 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc b * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hb
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| (b <<< 63) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7F : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hbm : (b % 256) &&& 127 = b := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< 63) % 2 ^ 64) =
    (acc ||| (b <<< 63)) % 2 ^ 64
  rw [hbm, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hsh_lt,
    Nat.mod_eq_of_lt hor_lt]

private theorem slice_cons {body : List (BitVec 8)} {endPos pos : Nat}
    (hend : endPos ≤ body.length) (hpos : pos < endPos) :
    (body.take endPos).drop pos =
      body.getD pos 0#8 :: (body.take endPos).drop (pos + 1) := by
  have hlt : pos < (body.take endPos).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlt]
  congr 1
  rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]

private theorem slice_length {body : List (BitVec 8)} {endPos p1 : Nat}
    (hend : endPos ≤ body.length) (_hp1 : p1 ≤ endPos) :
    ((body.take endPos).drop p1).length = endPos - p1 := by
  rw [List.length_drop, List.length_take, Nat.min_eq_left hend]

private theorem slice_take_eq {body : List (BitVec 8)} {endPos p1 len : Nat}
    (_hend : endPos ≤ body.length) (hle : p1 + len ≤ endPos) :
    ((body.take endPos).drop p1).take len = (body.drop p1).take len := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem slice_drop_eq {body : List (BitVec 8)} {endPos p1 len : Nat} :
    ((body.take endPos).drop p1).drop len = (body.take endPos).drop (p1 + len) := by
  rw [List.drop_drop]

private theorem runWithStack_start_eq (m : ProtoSignalMessage) (stk : List Nat)
    (b : BitVec 8) (tl : List (BitVec 8)) (hd : stk.length ≤ 100) :
    runWithStack stk m (b :: tl) =
      match decodeKeyFrom 0 0#64 (b :: tl) with
      | none => none
      | some ((tag, wt), rest) => dispatchKey stk m tag wt rest := by
  have hdk : decodeKeyFrom 0 0#64 (b :: tl) = decodeKey (b :: tl) := rfl
  rw [hdk]
  cases stk with
  | nil =>
    rw [runWithStack, decodeLoopC_cons]
    cases decodeKey (b :: tl) <;> rfl
  | cons g stk' =>
    rw [runWithStack, skipGroupC_eq]
    cases decodeKey (b :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨itag, iwt⟩, rest⟩
      have hlen : stk'.length < 100 := by simp at hd; omega
      have hsub : 100 - stk'.length - 1 = 99 - stk'.length := by omega
      cases iwt with
      | endGroup =>
        dsimp only [dispatchKey]
        split_ifs <;> rfl
      | varint | sixtyFourBit | lengthDelimited | startGroup | thirtyTwoBit =>
        dsimp only [dispatchKey]
        rw [hsub]
        cases skipFieldC (99 - stk'.length) itag _ rest <;> rfl

private theorem decodeKey_tail_eq (k : BitVec 64) (rest : List (BitVec 8))
    (stk : List Nat) (m : ProtoSignalMessage) :
    (match (if 2 ^ 32 ≤ k.toNat then none
            else match WireType.ofNat? (k.toNat % 8) with
              | none => none
              | some wt =>
                let tag := k.toNat / 8
                if tag < 1 then none else some ((tag, wt), rest)) with
     | none => none
     | some ((tag, wt), r) => dispatchKey stk m tag wt r) =
    (if 2 ^ 32 ≤ k.toNat then none
     else match WireType.ofNat? (k.toNat % 8) with
       | none => none
       | some wt =>
         let tag := k.toNat / 8
         if tag < 1 then none else dispatchKey stk m tag wt rest) := by
  split_ifs with h1
  · rfl
  · cases WireType.ofNat? (k.toNat % 8) with
    | none => rfl
    | some wt => dsimp only; split_ifs <;> rfl

private theorem smInv_fail {body : List (BitVec 8)} {endPos : Nat} {m : ProtoSignalMessage}
    {s : SmState} (h1 : 1 ≤ endPos) (hinv : SmInv body endPos m s) :
    SmInv body endPos m (smFail endPos s) ∧
      evalSmState m (smFail endPos s) ((body.take endPos).drop (smFail endPos s).pos) = none :=
  ⟨⟨⟨h1, le_rfl⟩, hinv.depth_le, ⟨by simp [smFail], fun h => absurd rfl h⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩, by simp [smFail], ⟨by simp [smFail], fun _ => rfl⟩,
    hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩,
   by simp [evalSmState, smFail]⟩

private theorem smInv_reset {body : List (BitVec 8)} {endPos p d md : Nat} {stk : List Nat}
    {m : ProtoSignalMessage} {s : SmState} (hinv : SmInv body endPos m s) (herr0 : s.err = 0)
    (hp : 1 ≤ p ∧ p ≤ endPos) (hd : d ≤ 100 ∧ stk.length = d)
    (hmd : md ≤ 8 ∧ (md ≠ 0 → md ≠ 1 → md ≠ 4 → d = 0)) :
    SmInv body endPos m { s with pos := p, depth := d, mode := md, acc := 0, shift := 0, stk := stk } :=
  ⟨hp, hd, hmd, ⟨0, by decide, rfl, fun _ => rfl⟩, by norm_num,
    ⟨by simp [herr0], fun h => absurd herr0 h⟩,
    hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩

private theorem finishKey_step {body : List (BitVec 8)} {endPos p1 key : Nat}
    {m : ProtoSignalMessage} {s : SmState}
    (hend : endPos ≤ body.length) (hp1_pos : 1 ≤ p1) (hp1 : p1 ≤ endPos) (hkey64 : key < 2 ^ 64)
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) :
    let rest := (body.take endPos).drop p1
    let lhs :=
      if 2 ^ 32 ≤ (BitVec.ofNat 64 key).toNat then none
      else match WireType.ofNat? ((BitVec.ofNat 64 key).toNat % 8) with
        | none => none
        | some wt =>
          let tag := (BitVec.ofNat 64 key).toNat / 8
          if tag < 1 then none else dispatchKey s.stk m tag wt rest
    ∃ m', SmInv body endPos m' (smFinishKey endPos p1 key s) ∧
      evalSmState m' (smFinishKey endPos p1 key s)
        ((body.take endPos).drop (smFinishKey endPos p1 key s).pos) = lhs := by
  have hk_nat : (BitVec.ofNat 64 key).toNat = key := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey64]
  dsimp only; rw [hk_nat]
  let s0 : SmState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hinv0 : SmInv body endPos m s0 :=
    smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ hinv.depth_le ⟨by decide, fun h => absurd rfl h⟩
  have hfail : SmInv body endPos m (smFail endPos s0) ∧
      evalSmState m (smFail endPos s0) ((body.take endPos).drop (smFail endPos s0).pos) = none :=
    smInv_fail (by omega) hinv0
  unfold smFinishKey; dsimp only
  have hsh32 : 0 < key >>> 32 ↔ 2 ^ 32 ≤ key := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hwt_mod : key &&& 7 = key % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have htag_div : key >>> 3 = key / 8 := by rw [Nat.shiftRight_eq_div_pow]
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]
    have : key / 8 < 1 := by omega
    split_ifs <;> try rfl
    cases WireType.ofNat? (key % 8) <;> rfl
  · rw [ite_eq_right hk8]
    by_cases hk32 : 0 < key >>> 32
    · rw [ite_eq_left hk32, ite_eq_left (hsh32.mp hk32)]; exact ⟨m, hfail⟩
    · rw [ite_eq_right hk32, ite_eq_right (mt hsh32.mpr hk32)]
      set wtN := key &&& 7; set tag := key >>> 3
      have htag1 : ¬ tag < 1 := by omega
      by_cases hwt5 : 5 < wtN
      · rw [ite_eq_left hwt5]
        have hnone : WireType.ofNat? (key % 8) = none := by
          rw [← hwt_mod]; have : wtN = 6 ∨ wtN = 7 := by rw [hwt_mod] at *; omega
          rcases this with h | h <;> simp [h, WireType.ofNat?]
        rw [hnone]; exact ⟨m, hfail⟩
      · rw [ite_eq_right hwt5]
        have hwt_cases : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 := by omega
        have hskip : ∀ (skipD : Nat), 0 < skipD → skipD = 100 - s.depth → wtN ≠ 4 →
            ∀ wt, WireType.ofNat? wtN = some wt →
              SmInv body endPos m (smSkipNonEnd endPos p1 tag wtN s0) ∧
              evalSmState m (smSkipNonEnd endPos p1 tag wtN s0)
                ((body.take endPos).drop (smSkipNonEnd endPos p1 tag wtN s0).pos) =
              match skipFieldC skipD tag wt ((body.take endPos).drop p1) with
              | none => none
              | some rest' => runWithStack s.stk m rest' := by
          intro skipD hsd_pos hsd_eq hne4 wt hwt_some
          have hsd0 : skipD ≠ 0 := by omega
          rcases hwt_cases with h0 | h1 | h2 | h3 | h4 | h5
          · simp only [h0, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h0, smSkipNonEnd, ↓reduceIte, skipFieldC_eq, hsd0, skipScalar, decodeVarint]
            refine ⟨smInv_reset (s := s0) hinv0 herr0 ⟨hp1_pos, hp1⟩ hinv0.depth_le
              ⟨by decide, fun _ h => absurd rfl h⟩, ?_⟩
            simp only [s0, evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
              show (1 : Nat) ≠ 0 by decide, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal]
            cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with
            | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · simp only [h1, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h1, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide,
              show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 5 by decide, smSkipNonEnd, ↓reduceIte,
              skipFieldC_eq, hsd0, skipScalar, skipBytes, slice_length hend hp1]
            split_ifs with hlt8
            · exact hfail
            · exact ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨by omega, by omega⟩ hinv0.depth_le
                ⟨by decide, fun h => absurd rfl h⟩, by simp [s0, evalSmState, herr0]⟩
          · simp only [h2, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h2, show (2 : Nat) ≠ 0 by decide, smSkipNonEnd, ↓reduceIte,
              skipFieldC_eq, hsd0, skipScalar, decodeVarint]
            refine ⟨smInv_reset (s := s0) hinv0 herr0 ⟨hp1_pos, hp1⟩ hinv0.depth_le
              ⟨by decide, fun _ _ h => absurd rfl h⟩, ?_⟩
            simp only [s0, evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
              show (4 : Nat) ≠ 0 by decide, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal]
            cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with
            | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · simp only [h3, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h3, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 2 by decide,
              smSkipNonEnd, ↓reduceIte, skipFieldC_eq, hsd0]
            refine ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨hp1_pos, hp1⟩
              ⟨by dsimp [s0]; omega, by simp [s0, hinv.depth_le.2]⟩ ⟨by decide, fun h => absurd rfl h⟩, ?_⟩
            simp only [s0, evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte, runWithStack,
              hinv.depth_le.2, ← hsd_eq]
          · exact absurd h4 hne4
          · simp only [h5, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h5, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 2 by decide,
              show (5 : Nat) ≠ 3 by decide, smSkipNonEnd, ↓reduceIte,
              skipFieldC_eq, hsd0, skipScalar, skipBytes, slice_length hend hp1]
            split_ifs with hlt4
            · exact hfail
            · exact ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨by omega, by omega⟩ hinv0.depth_le
                ⟨by decide, fun h => absurd rfl h⟩, by simp [s0, evalSmState, herr0]⟩
        rw [← hwt_mod, ← htag_div]
        by_cases hd0 : s.depth = 0
        · have hstk_nil : s.stk = [] := List.eq_nil_of_length_eq_zero (by rw [hinv.depth_le.2, hd0])
          dsimp only [s0] at hfail hskip
          simp only [hd0, hstk_nil] at hfail hskip
          simp only [hd0, ↓reduceIte, hstk_nil, dispatchKey]
          by_cases htag6 : 6 < tag
          · rw [ite_eq_left htag6]
            have hmf_unk : ∀ wt, mergeField m tag wt ((body.take endPos).drop p1) =
                (skipFieldC 100 tag wt ((body.take endPos).drop p1)).map fun r => (m, r) := fun wt => by
              obtain ⟨k, htk⟩ : ∃ k, tag = k + 7 := ⟨tag - 7, by omega⟩
              rw [htk]; simp [mergeField, recursionLimit, skipFieldC]
            by_cases hwt4 : wtN = 4
            · rw [ite_eq_left hwt4, hwt4]
              simp only [WireType.ofNat?, htag1, ↓reduceIte, hmf_unk, skipFieldC_eq]; exact ⟨m, hfail⟩
            · rw [ite_eq_right hwt4]
              rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals
                obtain ⟨wt, hwt⟩ : ∃ wt, WireType.ofNat? wtN = some wt := by rw [h]; exact ⟨_, rfl⟩
                obtain ⟨hi, he⟩ := hskip 100 (by decide) (by omega) hwt4 wt hwt
                refine ⟨m, hi, ?_⟩; simp only [hwt, htag1, ↓reduceIte, hmf_unk]
                rw [he]; cases skipFieldC 100 tag wt ((body.take endPos).drop p1) <;> rfl
          · rw [ite_eq_right htag6]
            by_cases htag23 : tag = 2 ∨ tag = 3
            · rw [ite_eq_left htag23]
              by_cases hwt0 : wtN = 0
              · rw [ite_eq_left hwt0, hwt0]; simp only [WireType.ofNat?, htag1, ↓reduceIte]
                rcases htag23 with htag | htag <;> rw [htag] <;> (
                  refine ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ ⟨by decide, rfl⟩
                    ⟨by decide, fun _ _ _ => rfl⟩, ?_⟩
                  simp only [evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte,
                    show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
                    Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal, mergeField, mergeUint32, decodeVarint]
                  cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with
                  | none => rfl | some p => rcases p with ⟨_, _⟩; rfl)
              · rw [ite_eq_right hwt0]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]
                rcases hwt_cases with h | h | h | h | h | h
                · exact absurd h hwt0
                all_goals (rcases htag23 with htag | htag <;> (rw [htag]; simp [h, WireType.ofNat?, mergeField, mergeUint32]))
            · rw [ite_eq_right htag23]
              have htag1456 : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by omega
              by_cases hwt2 : wtN = 2
              · rw [ite_eq_left hwt2, hwt2]; simp only [WireType.ofNat?, htag1, ↓reduceIte]
                rcases htag1456 with htag | htag | htag | htag <;> rw [htag] <;> (
                  refine ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ ⟨by decide, rfl⟩
                    ⟨by decide, fun _ _ _ => rfl⟩, ?_⟩
                  dsimp only [s0, evalSmState]
                  simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte,
                    show (5 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide,
                    show (7 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 0 by decide,
                    Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal, mergeField, mergeBytes, decodeVarint]
                  cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with
                  | none => rfl | some p => rcases p with ⟨len, r0⟩; dsimp only; split_ifs <;> rfl)
              · rw [ite_eq_right hwt2]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]
                rcases hwt_cases with h | h | h | h | h | h
                case inr.inr.inl => exact absurd h hwt2
                all_goals (rcases htag1456 with htag | htag | htag | htag <;> (rw [htag]; simp [h, WireType.ofNat?, mergeField, mergeBytes]))
        · rw [ite_eq_right hd0]
          obtain ⟨g, stk', hstk_cons⟩ : ∃ g stk', s.stk = g :: stk' := by
            cases hst : s.stk with
            | nil => have := hinv.depth_le.2; simp [hst] at this; omega
            | cons g stk' => exact ⟨g, stk', rfl⟩
          have hstk_len : stk'.length + 1 = s.depth := by have := hinv.depth_le.2; simp [hstk_cons] at this; omega
          by_cases hwt4 : wtN = 4
          · rw [ite_eq_left hwt4, hwt4]
            simp only [WireType.ofNat?, htag1, ↓reduceIte, hstk_cons, List.headD_cons, List.tail_cons, dispatchKey]
            split_ifs with htag_g
            · exact ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩
                ⟨by have := hinv.depth_le.1; omega, by omega⟩ ⟨by decide, fun h => absurd rfl h⟩,
                by simp [evalSmState, herr0]⟩
            · dsimp only [s0] at hfail; simp only [hstk_cons] at hfail; exact ⟨m, hfail⟩
          · rw [ite_eq_right hwt4]
            by_cases hd100 : s.depth = 100
            · rw [ite_eq_left hd100]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]
              have h99 : 99 - stk'.length = 0 := by omega
              rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals simp [h, WireType.ofNat?, htag1, hstk_cons, dispatchKey, h99, skipFieldC_eq]
            · rw [ite_eq_right hd100]
              have hd_lt100 : s.depth < 100 := by have := hinv.depth_le.1; omega
              have h99 : 99 - stk'.length = 100 - s.depth := by omega
              rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals
                obtain ⟨wt, hwt, hne⟩ : ∃ wt, WireType.ofNat? wtN = some wt ∧ wt ≠ .endGroup := by rw [h]; exact ⟨_, rfl, by decide⟩
                obtain ⟨hi, he⟩ := hskip (100 - s.depth) (by omega) rfl hwt4 wt hwt
                refine ⟨m, hi, ?_⟩; simp only [hwt, htag1, ↓reduceIte, hstk_cons, dispatchKey, h99]
                cases wt with | endGroup => exact absurd rfl hne | _ => rw [← hstk_cons]; exact he

private theorem finishVal_step {body : List (BitVec 8)} {endPos p1 val : Nat}
    {m : ProtoSignalMessage} {s : SmState}
    (hend : endPos ≤ body.length) (hp1_pos : 1 ≤ p1) (hp1 : p1 ≤ endPos) (hval64 : val < 2 ^ 64)
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) (hmode0 : s.mode ≠ 0) :
    ∃ m', SmInv body endPos m' (smFinishVal endPos p1 val s) ∧
      evalSmState m' (smFinishVal endPos p1 val s)
        ((body.take endPos).drop (smFinishVal endPos p1 val s).pos) =
        dispatchVal s.stk m s.mode (BitVec.ofNat 64 val) ((body.take endPos).drop p1) := by
  have hv_nat : (BitVec.ofNat 64 val).toNat = val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval64]
  have hv32 : (BitVec.ofNat 64 val).setWidth 32 = BitVec.ofNat 32 (val % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hv_nat, BitVec.toNat_ofNat, Nat.mod_mod]
  have hmode_cases : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨
      s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 := by have := hinv.mode_le.1; omega
  let s0 : SmState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hinv0 : SmInv body endPos m s0 :=
    smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ hinv.depth_le ⟨by decide, fun h => absurd rfl h⟩
  have hfail0 := smInv_fail (by omega) hinv0
  have hstk0_of : s.mode ≠ 1 → s.mode ≠ 4 → s.stk = [] := fun h1 h4 =>
    List.eq_nil_of_length_eq_zero (by rw [hinv.depth_le.2, hinv.mode_le.2 hmode0 h1 h4])
  have hbase : ∀ p, 1 ≤ p → p ≤ endPos → SmInv body endPos m { s0 with pos := p } := fun p h1 h2 =>
    smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨h1, h2⟩ hinv0.depth_le ⟨by decide, fun h => absurd rfl h⟩
  unfold smFinishVal; dsimp only
  rcases hmode_cases with hm | hm | hm | hm | hm | hm | hm | hm
  · simp only [hm, show (1 : Nat) < 4 by decide, ↓reduceIte]
    exact ⟨m, hbase p1 hp1_pos hp1, by simp [evalSmState, herr0, dispatchVal]⟩
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show (2 : Nat) < 4 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    have hb := hbase p1 hp1_pos hp1
    exact ⟨{ m with counter := some (BitVec.ofNat 32 (val % 2 ^ 32)) },
      ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
        hb.rk_rel, hb.ct_rel, hb.pq_rel, hb.ad_rel, ⟨rfl, le_rfl, Nat.mod_lt _ (by norm_num)⟩, hb.prev_rel⟩,
      by simp [evalSmState, herr0, dispatchVal, hv32, hstk0, runWithStack]⟩
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show (3 : Nat) < 4 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hb := hbase p1 hp1_pos hp1
    exact ⟨{ m with previousCounter := some (BitVec.ofNat 32 (val % 2 ^ 32)) },
      ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
        hb.rk_rel, hb.ct_rel, hb.pq_rel, hb.ad_rel, hb.ctr_rel, ⟨rfl, Nat.mod_lt _ (by norm_num)⟩⟩,
      by simp [evalSmState, herr0, dispatchVal, hv32, hstk0, runWithStack]⟩
  · simp only [hm, show ¬ (4 : Nat) < 4 by decide, ↓reduceIte, dispatchVal, skipBytes, hv_nat, slice_length hend hp1]
    split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · exact ⟨m, hbase (p1 + val) (by omega) (by omega), by simp [evalSmState, herr0]⟩
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show ¬ (5 : Nat) < 4 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte,
      dispatchVal, hv_nat, slice_length hend hp1]
    split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · have hle : p1 + val ≤ endPos := by omega
      have hb := hbase (p1 + val) (by omega) hle
      refine ⟨{ m with ratchetKey := some ((body.drop p1).take val) },
        ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
          ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.ct_rel, hb.pq_rel, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, ?_⟩
      rw [slice_take_eq hend hle, slice_drop_eq]; simp [evalSmState, herr0, hstk0, runWithStack]
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show ¬ (6 : Nat) < 4 by decide, show (6 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 5 by decide, ↓reduceIte, dispatchVal, hv_nat, slice_length hend hp1]
    split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · have hle : p1 + val ≤ endPos := by omega
      have hb := hbase (p1 + val) (by omega) hle
      refine ⟨{ m with ciphertext := some ((body.drop p1).take val) },
        ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
          hb.rk_rel, ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.pq_rel, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, ?_⟩
      rw [slice_take_eq hend hle, slice_drop_eq]; simp [evalSmState, herr0, hstk0, runWithStack]
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show ¬ (7 : Nat) < 4 by decide, show (7 : Nat) ≠ 4 by decide,
      show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, ↓reduceIte,
      dispatchVal, hv_nat, slice_length hend hp1]
    split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · have hle : p1 + val ≤ endPos := by omega
      have hb := hbase (p1 + val) (by omega) hle
      refine ⟨{ m with pqRatchet := some ((body.drop p1).take val) },
        ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
          hb.rk_rel, hb.ct_rel, ⟨rfl, hp1_pos, hle⟩, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, ?_⟩
      rw [slice_take_eq hend hle, slice_drop_eq]; simp [evalSmState, herr0, hstk0, runWithStack]
  · have hstk0 := hstk0_of (by omega) (by omega)
    simp only [hm, show ¬ (8 : Nat) < 4 by decide, show (8 : Nat) ≠ 4 by decide,
      show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide,
      ↓reduceIte, dispatchVal, hv_nat, slice_length hend hp1]
    split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · have hle : p1 + val ≤ endPos := by omega
      have hb := hbase (p1 + val) (by omega) hle
      refine ⟨{ m with addresses := some ((body.drop p1).take val) },
        ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le,
          hb.rk_rel, hb.ct_rel, hb.pq_rel, ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.ctr_rel, hb.prev_rel⟩, ?_⟩
      rw [slice_take_eq hend hle, slice_drop_eq]; simp [evalSmState, herr0, hstk0, runWithStack]

theorem smStep_preserves {body : List (BitVec 8)} {endPos : Nat} {m : ProtoSignalMessage}
    {s : SmState} (hend : endPos ≤ body.length) (hpos : s.pos < endPos)
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) :
    ∃ m', SmInv body endPos m' (smStep body endPos s) ∧
      evalSmState m' (smStep body endPos s)
        ((body.take endPos).drop (smStep body endPos s).pos) =
      evalSmState m s ((body.take endPos).drop s.pos) := by
  obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shift_wf
  have hdiv7 : s.shift / 7 = vi := by rw [hsh_vi]; omega
  rw [slice_cons hend hpos]; dsimp only [smStep]
  set b8 := body.getD s.pos 0#8
  have hb8_eq : BitVec.ofNat 8 b8.toNat = b8 := by simp
  have hp1_pos : 1 ≤ s.pos + 1 := by omega
  have hp1 : s.pos + 1 ≤ endPos := by omega
  have hfail_cur := smInv_fail (by omega) hinv
  have heval_rhs : evalSmState m s (b8 :: (body.take endPos).drop (s.pos + 1)) =
      if s.mode = 0 then
        match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with
        | none => none
        | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
      else
        match decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with
        | none => none
        | some (val, rest) => dispatchVal s.stk m s.mode val rest := by
    unfold evalSmState; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv7]
    split_ifs with hm0 hs0
    · have hv0 : vi = 0 := by omega
      subst hv0; rw [hvi0_acc rfl]
      exact runWithStack_start_eq m s.stk b8 _ (by rw [hinv.depth_le.2]; exact hinv.depth_le.1)
    · rfl
    · rfl
  rw [heval_rhs]
  have hfin_disp : ∀ (val : Nat), val < 2 ^ 64 →
      decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) =
        some (BitVec.ofNat 64 val, (body.take endPos).drop (s.pos + 1)) →
      ∃ m', SmInv body endPos m' (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s) ∧
        evalSmState m' (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s)
          ((body.take endPos).drop (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s).pos) =
        if s.mode = 0 then
          match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with
          | none => none | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
        else
          match decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with
          | none => none | some (val, rest) => dispatchVal s.stk m s.mode val rest := fun val hlt hdv => by
    by_cases hm0 : s.mode = 0
    · simp only [hm0, ↓reduceIte]
      dsimp only [decodeKeyFrom]; rw [hdv]; dsimp only; rw [decodeKey_tail_eq]
      exact finishKey_step hend hp1_pos hp1 hlt hinv herr0
    · simp only [hm0, ↓reduceIte, hdv]
      exact finishVal_step hend hp1_pos hp1 hlt hinv herr0 hm0
  by_cases hb128 : b8.toNat < 128
  · have hb7f : b8.toNat ≤ 0x7F := by omega
    rw [ite_eq_left hb128]
    by_cases hs0 : s.shift = 0
    · rw [ite_eq_left hs0]
      have hvi0 : vi = 0 := by omega
      subst hvi0
      have hacc0 : s.acc = 0 := hvi0_acc rfl
      obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (acc := 0) (b := b8.toNat) (vi := 0) (by norm_num) (by decide)
      rw [hb8_eq] at hbv_eq
      have hval_b : (0 ||| ((b8.toNat &&& 127) <<< 0)) = b8.toNat := by
        rw [Nat.shiftLeft_zero, Nat.zero_or, show (127 : Nat) = 2 ^ 7 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]
      rw [hval_b] at hbv_eq hbv_lt
      exact hfin_disp b8.toNat hbv_lt (by
        dsimp only [decodeVarintAux]; rw [hacc0, ite_eq_left hb7f, ite_eq_right (by simp), hbv_eq])
    · rw [ite_eq_right hs0]
      by_cases hs63b : s.shift = 63 ∧ 1 < b8.toNat
      · rw [ite_eq_left hs63b]
        have hvi9_eq : vi = 9 := by omega
        subst hvi9_eq
        have hb2 : 0x02 ≤ b8.toNat := hs63b.2
        refine ⟨m, hfail_cur.1, ?_⟩; rw [hfail_cur.2]
        split_ifs <;> simp [decodeKeyFrom, decodeVarintAux, hb7f, hb2]
      · rw [ite_eq_right hs63b]
        by_cases hvi9_eq : vi = 9
        · subst hvi9_eq
          obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_tenth (b := b8.toNat) hinv.acc_lt (by omega)
          rw [hb8_eq] at hbv_eq; rw [hsh_vi, show 7 * 9 = 63 by decide]
          exact hfin_disp _ hbv_lt (by
            dsimp only [decodeVarintAux]
            rw [ite_eq_left hb7f, ite_eq_right (show ¬ (9 = 9 ∧ 0x02 ≤ b8.toNat) by omega),
              show 7 * 9 = 63 by decide, hbv_eq])
        · obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (b := b8.toNat) (vi := vi) hinv.acc_lt (by omega)
          rw [hb8_eq] at hbv_eq
          have h7f_eq : b8.toNat &&& 127 = b8.toNat := by
            rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]
          rw [h7f_eq] at hbv_eq hbv_lt; rw [hsh_vi]
          exact hfin_disp _ hbv_lt (by
            dsimp only [decodeVarintAux]
            rw [ite_eq_left hb7f, ite_eq_right (show ¬ (vi = 9 ∧ 0x02 ≤ b8.toNat) by omega), hbv_eq])
  · have hb7f_false : ¬ b8.toNat ≤ 0x7F := by omega
    rw [ite_eq_right hb128]
    by_cases hs63 : s.shift = 63
    · rw [ite_eq_left hs63]
      have hvi9_eq : vi = 9 := by omega
      subst hvi9_eq
      refine ⟨m, hfail_cur.1, ?_⟩; rw [hfail_cur.2]
      split_ifs <;> simp [decodeKeyFrom, decodeVarintAux, hb7f_false]
    · rw [ite_eq_right hs63]
      obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (b := b8.toNat) (vi := vi) hinv.acc_lt (by omega)
      rw [hb8_eq] at hbv_eq
      refine ⟨m, ⟨⟨by dsimp only; omega, hp1⟩, hinv.depth_le, hinv.mode_le,
        ⟨vi + 1, by omega, by dsimp only; omega, fun h => by omega⟩,
        by dsimp only; rwa [hsh_vi], ⟨by dsimp only; simp [herr0], fun h => absurd herr0 h⟩,
        hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩, ?_⟩
      unfold evalSmState
      simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, show s.shift + 7 ≠ 0 by omega,
        show (s.shift + 7) / 7 = vi + 1 by omega]
      rw [hsh_vi]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; dsimp only [decodeKeyFrom, decodeVarintAux]
        rw [ite_eq_right hb7f_false, ite_eq_right (show ¬ vi = 9 by omega), hbv_eq]
      · rw [ite_eq_right hm0, ite_eq_right hm0]; dsimp only [decodeVarintAux]
        rw [ite_eq_right hb7f_false, ite_eq_right (show ¬ vi = 9 by omega), hbv_eq]

theorem smRun_spec {body : List (BitVec 8)} {endPos : Nat} (hend : endPos ≤ body.length) :
    ∀ (s : SmState) (m : ProtoSignalMessage),
      SmInv body endPos m s →
      ∃ m', SmInv body endPos m' (smRun body endPos s) ∧
        evalSmState m' (smRun body endPos s) [] =
          evalSmState m s ((body.take endPos).drop s.pos) := by
  intro s
  induction hrem : endPos - s.pos using Nat.strongRecOn generalizing s with
  | ind rem ih =>
    intro m hinv
    by_cases hpos : s.pos < endPos
    · have herr0 : s.err = 0 :=
        Classical.byContradiction fun hne => absurd (hinv.err_le.2 hne) (by omega)
      rw [smRun_step body hpos]
      obtain ⟨m1, hinv1, heval1⟩ := smStep_preserves hend hpos hinv herr0
      have hbnd := smStep_pos_bounds body hpos
      obtain ⟨m2, hinv2, heval2⟩ := ih (endPos - (smStep body endPos s).pos) (by omega)
        (smStep body endPos s) rfl m1 hinv1
      exact ⟨m2, hinv2, heval2.trans heval1⟩
    · have heq : s.pos = endPos := by have := hinv.pos_le.2; omega
      have hnil : (body.take endPos).drop s.pos = [] := by
        rw [heq, List.drop_eq_nil_iff, List.length_take]; omega
      rw [smRun_done body hpos, hnil]
      exact ⟨m, hinv, rfl⟩

theorem smInit_inv (body : List (BitVec 8)) {endPos : Nat} (h1 : 1 ≤ endPos) :
    SmInv body endPos emptyProtoSignalMessage smInit := by
  refine ⟨⟨le_rfl, h1⟩, ⟨by decide, rfl⟩, ⟨by decide, fun h => absurd rfl h⟩,
    ⟨0, by decide, rfl, fun _ => rfl⟩, by decide, ⟨by decide, fun h => absurd rfl h⟩,
    ⟨rfl, by decide, le_rfl, by simp [smInit]; omega⟩,
    ⟨rfl, by decide, le_rfl, by simp [smInit]; omega⟩,
    ⟨rfl, le_rfl, by simp [smInit]; omega⟩,
    ⟨rfl, by decide, le_rfl, by simp [smInit]; omega⟩,
    ⟨rfl, by decide, by decide⟩,
    ⟨rfl, by decide⟩⟩

theorem evalSmState_nil_eq (m : ProtoSignalMessage) (s : SmState) (hstk : s.stk.length = s.depth) :
    evalSmState m s [] =
      if s.err + s.mode + s.shift + s.depth = 0 then some m else none := by
  unfold evalSmState
  by_cases hz : s.err + s.mode + s.shift + s.depth = 0
  · rw [ite_eq_left hz]
    have he : s.err = 0 := by omega
    have hm : s.mode = 0 := by omega
    have hs : s.shift = 0 := by omega
    have hst : s.stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [he, hm, hs, hst, runWithStack, decodeLoopC_nil]
  · rw [ite_eq_right hz]
    by_cases he : s.err ≠ 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      by_cases hm : s.mode = 0
      · rw [ite_eq_left hm]
        by_cases hs : s.shift = 0
        · rw [ite_eq_left hs]
          have hd : s.depth ≠ 0 := by omega
          cases hst : s.stk with
          | nil => simp [hst] at hstk; exact absurd hstk.symm hd
          | cons g stk' => simp [runWithStack, skipGroupC_eq, decodeKey, decodeVarint, decodeVarintAux]
        · rw [ite_eq_right hs]
          simp [decodeKeyFrom, decodeVarintAux]
      · rw [ite_eq_right hm]
        simp [decodeVarintAux]

/-- Post-parse validity predicate on `(body, smRun body (body.length - 8) smInit)` (assuming
`9 ≤ body.length` and valid version nibble `3 ≤ (body[0] >>> 4) ≤ 4`). -/
@[expose] def smValidAfterLoop (body : List (BitVec 8)) (sf : SmState) : Bool :=
  decide (sf.err + sf.mode + sf.shift + sf.depth = 0) &&
  decide (sf.rkOk = 1) &&
  decide (33 ≤ sf.rkLen) &&
  decide ((body.getD sf.rkPos 0#8).toNat = 5) &&
  decide (sf.ctrOk = 1) &&
  decide (sf.ctOk = 1)

private theorem pk_deser_ok (rest : List (BitVec 8)) (h : 32 ≤ rest.length) :
    PublicKey.deserialize (djbType :: rest) =
      .ok ⟨(⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h]⟩ :
        List.Vector (BitVec 8) 32)⟩ := by
  simp [PublicKey.deserialize, h]

private theorem pk_deser_err_cons (t : BitVec 8) (rest : List (BitVec 8))
    (h : t ≠ djbType ∨ ¬ 32 ≤ rest.length) :
    ∃ e, PublicKey.deserialize (t :: rest) = .error e := by
  by_cases ht : t = djbType
  · subst ht
    rcases h with hne | hlt
    · exact absurd rfl hne
    · exact ⟨.badKeyLength (rest.length + 1), by simp [PublicKey.deserialize, hlt]⟩
  · exact ⟨.badKeyType t, by simp [PublicKey.deserialize, ht]⟩

/-- Exact characterization of `SignalMessage.tryFrom protoSignalCodec body` via `smRun`. -/
theorem tryFrom_eq_smRun (body : List (BitVec 8)) :
    (match SignalMessage.tryFrom protoSignalCodec body with
     | .ok m =>
       some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))),
             (m.ciphertext, (m.pqRatchet, m.addresses)))
     | .error _ => none) =
    if hlen : 9 ≤ body.length then
      let v := (body.headD 0) >>> 4
      if (3 - v.toNat) + (v.toNat - 4) = 0 then
        let sf := smRun body (body.length - 8) smInit
        if hval : smValidAfterLoop body sf = true then
          have hrk32 : ((body.drop (sf.rkPos + 1)).take 32).length = 32 := by
            obtain ⟨m', hinv, _⟩ := smRun_spec (body := body) (endPos := body.length - 8)
              (by omega) smInit emptyProtoSignalMessage (smInit_inv body (by omega))
            dsimp only [sf] at hval ⊢
            simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval
            have := hinv.rk_rel.2.2.2
            rw [List.length_take, List.length_drop]; omega
          let pk : PublicKey := ⟨(⟨(body.drop (sf.rkPos + 1)).take 32, hrk32⟩ : List.Vector (BitVec 8) 32)⟩
          some ((v, (pk, (BitVec.ofNat 32 sf.ctrVal, BitVec.ofNat 32 sf.prevVal))),
                ((body.drop sf.ctPos).take sf.ctLen,
                 ((body.drop sf.pqPos).take sf.pqLen,
                  if sf.addrOk = 1 then some ((body.drop sf.addrPos).take sf.addrLen) else none)))
        else none
      else none
    else none := by
  unfold SignalMessage.tryFrom
  by_cases hlen : 9 ≤ body.length
  · have hlt9 : ¬ body.length < macLength + 1 := by simp [macLength]; omega
    rw [dite_eq_left hlen, ite_eq_right hlt9]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    set v := (body.headD 0) >>> 4
    have hv_lt16 : v.toNat < 16 := by
      have hb0 : (body.headD 0).toNat < 256 := (body.headD 0).isLt
      change ((body.headD 0).toNat >>> 4) < 16
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hv_cond : ((3 - v.toNat) + (v.toNat - 4) = 0) ↔
        (¬ v < preKyberVersion ∧ ¬ currentVersion < v) := by
      simp only [preKyberVersion, currentVersion, BitVec.lt_def]
      change ((3 - v.toNat) + (v.toNat - 4) = 0) ↔ (¬ v.toNat < 3 ∧ ¬ 4 < v.toNat)
      omega
    by_cases hv_ok : (3 - v.toNat) + (v.toNat - 4) = 0
    · rw [ite_eq_left hv_ok]
      obtain ⟨hv1, hv2⟩ := hv_cond.mp hv_ok
      rw [ite_eq_right hv1, ite_eq_right hv2]
      dsimp only [macLength]
      obtain ⟨m', hinv, heval⟩ := smRun_spec (body := body) (endPos := body.length - 8)
        (by omega) smInit emptyProtoSignalMessage (smInit_inv body (by omega))
      set sf := smRun body (body.length - 8) smInit
      have hrk_le : sf.rkPos + sf.rkLen ≤ body.length - 8 := hinv.rk_rel.2.2.2
      have hpos1 : smInit.pos = 1 := rfl
      rw [hpos1] at heval
      have hdec_eq : protoSignalCodec.decode ((body.take (body.length - 8)).drop 1) =
          evalSmState emptyProtoSignalMessage smInit ((body.take (body.length - 8)).drop 1) := by
        simp [protoSignalCodec, decode, decodeLoopC, evalSmState, smInit, runWithStack]
      rw [hdec_eq, ← heval, evalSmState_nil_eq m' sf hinv.depth_le.2]
      by_cases hval : smValidAfterLoop body sf = true
      · rw [dite_eq_left hval]
        simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨⟨⟨⟨hz, hrk1⟩, hrk33⟩, hrk5⟩, hctr1⟩, hct1⟩ := hval
        rw [ite_eq_left hz]; dsimp only
        have hrk_some : m'.ratchetKey = some ((body.drop sf.rkPos).take sf.rkLen) := by
          rw [hinv.rk_rel.1, ite_eq_left hrk1]
        have hctr_some : m'.counter = some (BitVec.ofNat 32 sf.ctrVal) := by
          rw [hinv.ctr_rel.1, ite_eq_left hctr1]
        have hct_some : m'.ciphertext = some ((body.drop sf.ctPos).take sf.ctLen) := by
          rw [hinv.ct_rel.1, ite_eq_left hct1]
        have hrk_pos_lt : sf.rkPos < body.length := by omega
        obtain ⟨klen, hklen⟩ : ∃ k, sf.rkLen = k + 1 := ⟨sf.rkLen - 1, by omega⟩
        have hdrop_rk : body.drop sf.rkPos = body[sf.rkPos] :: body.drop (sf.rkPos + 1) :=
          List.drop_eq_getElem_cons hrk_pos_lt
        have hb_rk : body[sf.rkPos] = djbType := by
          apply BitVec.eq_of_toNat_eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrk_pos_lt, Option.getD_some] at hrk5
          exact hrk5
        have hrk_cons : (body.drop sf.rkPos).take sf.rkLen =
            djbType :: (body.drop (sf.rkPos + 1)).take klen := by
          rw [hdrop_rk, hklen, List.take_succ_cons, hb_rk]
        have hklen_ge32 : 32 ≤ ((body.drop (sf.rkPos + 1)).take klen).length := by
          rw [List.length_take, List.length_drop]; omega
        have h32_sub : 32 ≤ (body.drop (sf.rkPos + 1)).length := by
          rw [List.length_drop]; omega
        have hdeser : PublicKey.deserialize ((body.drop sf.rkPos).take sf.rkLen) =
            .ok ⟨(⟨(body.drop (sf.rkPos + 1)).take 32, by
              rw [List.length_take, List.length_drop]; omega⟩ :
                List.Vector (BitVec 8) 32)⟩ := by
          rw [hrk_cons, pk_deser_ok _ hklen_ge32]
          congr 2
          apply Subtype.ext
          dsimp only
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hrk_some]; dsimp only
        rw [hdeser]; dsimp only
        rw [hctr_some]; dsimp only
        rw [hct_some]; dsimp only
        rw [hinv.prev_rel.1, hinv.pq_rel.1, hinv.ad_rel.1]
      · rw [dite_eq_right hval]
        by_cases hz : sf.err + sf.mode + sf.shift + sf.depth = 0
        · rw [ite_eq_left hz]; dsimp only
          by_cases hrk1 : sf.rkOk = 1
          · have hrk_some : m'.ratchetKey = some ((body.drop sf.rkPos).take sf.rkLen) := by
              rw [hinv.rk_rel.1, ite_eq_left hrk1]
            rw [hrk_some]; dsimp only
            by_cases hrk_valid : 33 ≤ sf.rkLen ∧ (body.getD sf.rkPos 0#8).toNat = 5
            · obtain ⟨hrk33, hrk5⟩ := hrk_valid
              have hrk_pos_lt : sf.rkPos < body.length := by omega
              obtain ⟨klen, hklen⟩ : ∃ k, sf.rkLen = k + 1 := ⟨sf.rkLen - 1, by omega⟩
              have hb_rk : body[sf.rkPos] = djbType := by
                apply BitVec.eq_of_toNat_eq
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrk_pos_lt,
                  Option.getD_some] at hrk5
                exact hrk5
              have h32 : 32 ≤ ((body.drop (sf.rkPos + 1)).take klen).length := by
                rw [List.length_take, List.length_drop]; omega
              obtain ⟨pk, hds⟩ : ∃ pk, PublicKey.deserialize ((body.drop sf.rkPos).take sf.rkLen) =
                  .ok pk := ⟨_, by
                rw [List.drop_eq_getElem_cons hrk_pos_lt, hklen, List.take_succ_cons, hb_rk]
                exact pk_deser_ok _ h32⟩
              rw [hds]; dsimp only
              by_cases hctr1 : sf.ctrOk = 1
              · have hct0 : sf.ctOk ≠ 1 := by
                  intro hct1
                  apply hval
                  simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨⟨hz, hrk1⟩, hrk33⟩, hrk5⟩, hctr1⟩, hct1⟩
                have hct_none : m'.ciphertext = none := by rw [hinv.ct_rel.1, ite_eq_right hct0]
                have hctr_some : m'.counter = some (BitVec.ofNat 32 sf.ctrVal) := by
                  rw [hinv.ctr_rel.1, ite_eq_left hctr1]
                rw [hctr_some]; dsimp only; rw [hct_none]; rfl
              · have hctr_none : m'.counter = none := by rw [hinv.ctr_rel.1, ite_eq_right hctr1]
                rw [hctr_none]; rfl
            · have hdeser_err : ∃ e, PublicKey.deserialize ((body.drop sf.rkPos).take sf.rkLen) = .error e := by
                cases hls : (body.drop sf.rkPos).take sf.rkLen with
                | nil => exact ⟨_, rfl⟩
                | cons t restRk =>
                  apply pk_deser_err_cons
                  by_cases ht : t = djbType
                  · subst ht
                    refine Or.inr fun hge32 => ?_
                    have hlen_rk : ((body.drop sf.rkPos).take sf.rkLen).length = restRk.length + 1 := by
                      rw [hls]; simp
                    have hrk33 : 33 ≤ sf.rkLen := by
                      rw [List.length_take] at hlen_rk; omega
                    have hrk_pos_lt : sf.rkPos < body.length := by
                      rw [List.length_take, List.length_drop] at hlen_rk; omega
                    have hb_eq : body.getD sf.rkPos 0#8 = djbType := by
                      have hcons := List.drop_eq_getElem_cons hrk_pos_lt
                      obtain ⟨k, hk⟩ : ∃ k, sf.rkLen = k + 1 := ⟨sf.rkLen - 1, by omega⟩
                      rw [hcons, hk, List.take_succ_cons] at hls
                      injection hls with hhd _
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrk_pos_lt,
                        Option.getD_some, hhd]
                    exact hrk_valid ⟨hrk33, by rw [hb_eq]; rfl⟩
                  · exact Or.inl ht
              obtain ⟨e, he⟩ := hdeser_err
              rw [he]
          · have hrk_none : m'.ratchetKey = none := by rw [hinv.rk_rel.1, ite_eq_right hrk1]
            rw [hrk_none]; rfl
        · rw [ite_eq_right hz]; rfl
    · rw [ite_eq_right hv_ok]
      by_cases hv1 : v < preKyberVersion
      · rw [ite_eq_left hv1]; rfl
      · rw [ite_eq_right hv1]
        have hv2 : currentVersion < v :=
          Classical.byContradiction fun h2 => hv_ok (hv_cond.mpr ⟨hv1, h2⟩)
        rw [ite_eq_left hv2]; rfl
  · rw [dite_eq_right hlen]
    have hlt9 : body.length < macLength + 1 := by simp [macLength]; omega
    rw [ite_eq_left hlt9]; rfl

theorem tryFrom_subslice_bounds {body : List (BitVec 8)} {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length ≤ body.length ∧
    m.pqRatchet.length ≤ body.length ∧
    (∀ ad, m.addresses = some ad → ad.length ≤ body.length) := by
  have heq := tryFrom_eq_smRun body
  rw [h] at heq
  by_cases hlen : 9 ≤ body.length; swap
  · rw [dite_eq_right hlen] at heq; cases heq
  rw [dite_eq_left hlen] at heq
  by_cases hv : (3 - ((body.headD 0) >>> 4).toNat) + (((body.headD 0) >>> 4).toNat - 4) = 0; swap
  · rw [ite_eq_right hv] at heq; cases heq
  rw [ite_eq_left hv] at heq
  by_cases hval : smValidAfterLoop body (smRun body (body.length - 8) smInit) = true; swap
  · rw [dite_eq_right hval] at heq; cases heq
  rw [dite_eq_left hval] at heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨_, hct, hpq, had⟩ := heq
  refine ⟨by rw [hct, List.length_take, List.length_drop]; omega,
    by rw [hpq, List.length_take, List.length_drop]; omega, ?_⟩
  intro ad had_some
  rw [had_some] at had
  split_ifs at had with had1
  simp only [Option.some.injEq] at had
  rw [had, List.length_take, List.length_drop]; omega

end Equivalence

/-! ## 4. Potential function, iteration indexing, and Word-RAM parser code -/

section RamParser

/-- Potential function bounding `smLoop` runtime within `43 * body.length + 400`. -/
@[expose] def smPot (w endPos : Nat) (s : SmState) : Nat :=
  41 * (endPos - s.pos) +
  10 * ((9 * endPos) / w - (9 * s.pos) / w) +
  15 * (if s.shift = 0 then 0 else 1) +
  4 * (if s.mode = 0 then 1 else 0) +
  3 * (100 - s.depth) +
  80 * (1 - s.err)

theorem smPot_init_le {w : Nat} (hw : 64 ≤ w) (body : List (BitVec 8)) :
    smPot w (body.length - 8) smInit ≤ 43 * body.length + 385 := by
  unfold smPot smInit
  simp only [↓reduceIte]
  set m := body.length - 8
  have hq : (9 * m) / w ≤ (9 * m) / 64 := Nat.div_le_div_left hw (by decide)
  have hc : (9 * m) / w - (9 * 1) / w ≤ (9 * m) / 64 := le_trans (Nat.sub_le _ _) hq
  have hq64 : 64 * ((9 * m) / 64) ≤ 9 * m := Nat.mul_div_le (9 * m) 64
  omega

/-- Number of remaining `smStep` iterations until `s.pos ≥ endPos`. -/
@[expose] def smRemSteps (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : Nat :=
  if h : s.pos < endPos then
    have _ := (smStep_pos_bounds body h).1
    have _ := (smStep_pos_bounds body h).2
    smRemSteps body endPos (smStep body endPos s) + 1
  else 0
termination_by endPos - s.pos
decreasing_by omega

theorem smRemSteps_done (body : List (BitVec 8)) {endPos : Nat} {s : SmState}
    (h : ¬ s.pos < endPos) : smRemSteps body endPos s = 0 := by
  rw [smRemSteps]; simp [h]

theorem smRemSteps_step (body : List (BitVec 8)) {endPos : Nat} {s : SmState}
    (h : s.pos < endPos) :
    smRemSteps body endPos s = smRemSteps body endPos (smStep body endPos s) + 1 := by
  conv_lhs => rw [smRemSteps]
  simp [h]

/-- `n`-step iterate of `smStep`. -/
@[expose] def smIter (body : List (BitVec 8)) (endPos : Nat) : Nat → SmState → SmState
  | 0, s => s
  | n + 1, s => smIter body endPos n (smStep body endPos s)

theorem smIter_succ_right (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (n : Nat) (s : SmState),
      smIter body endPos (n + 1) s = smStep body endPos (smIter body endPos n s)
  | 0, _ => rfl
  | n + 1, s => smIter_succ_right body endPos n (smStep body endPos s)

theorem smIter_lt_of_lt_rem (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (n : Nat) (s : SmState), n < smRemSteps body endPos s →
      (smIter body endPos n s).pos < endPos ∧
      smRemSteps body endPos (smIter body endPos n s) = smRemSteps body endPos s - n
  | 0, s, hn => by
    by_cases hp : s.pos < endPos
    · exact ⟨hp, by simp [smIter]⟩
    · rw [smRemSteps_done body hp] at hn; omega
  | n + 1, s, hn => by
    by_cases hp : s.pos < endPos
    · rw [smRemSteps_step body hp] at hn
      obtain ⟨hlt, hrem⟩ := smIter_lt_of_lt_rem body endPos n (smStep body endPos s) (by omega)
      exact ⟨hlt, by rw [smIter, hrem, smRemSteps_step body hp]; omega⟩
    · rw [smRemSteps_done body hp] at hn; omega

theorem smIter_rem_eq_run (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (k : Nat) (s : SmState), smRemSteps body endPos s = k →
      smIter body endPos k s = smRun body endPos s
  | 0, s, hk => by
    by_cases hp : s.pos < endPos
    · rw [smRemSteps_step body hp] at hk; omega
    · rw [smIter, smRun_done body hp]
  | k + 1, s, hk => by
    by_cases hp : s.pos < endPos
    · rw [smRemSteps_step body hp] at hk
      rw [smIter, smRun_step body hp]
      exact smIter_rem_eq_run body endPos k (smStep body endPos s) (by omega)
    · rw [smRemSteps_done body hp] at hk; omega

theorem loopT_telescope (P : Nat → Nat) (K : Nat)
    (hstep : ∀ d, d < K → P (d + 1) + 2 ≤ P d) :
    ∀ n, n ≤ K →
      loopT (fun k => P (K - (k + 1)) - P (K - k) - 2) n = P (K - n) - P K + 1
  | 0, _ => by simp [loopT_zero]
  | n + 1, hn => by
    have ih := loopT_telescope P K hstep n (by omega)
    have hd := hstep (K - (n + 1)) (by omega)
    have hmono : ∀ a b, a ≤ b → b ≤ K → P b ≤ P a := by
      intro a b hab hbK
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ihj => exact le_trans (by have := hstep j (by omega); omega) (ihj (by omega))
    have hPK : P K ≤ P (K - n) := hmono (K - n) K (by omega) le_rfl
    rw [loopT_succ, ih]
    have heq : K - n = K - (n + 1) + 1 := by omega
    rw [heq] at hPK ⊢
    omega

/-- Scratch-offset encoding of `s.mode ∈ [0..8]` in register `rMode`. -/
@[expose] def encMode : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 102
  | 3 => 104
  | 4 => 114
  | 5 => 108
  | 6 => 117
  | 7 => 120
  | _ => 123

/-- Left inverse of `encMode` on `0..8`. -/
@[expose] def decMode : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 102 => 2
  | 104 => 3
  | 114 => 4
  | 108 => 5
  | 117 => 6
  | 120 => 7
  | _ => 8

theorem decMode_encMode {m : Nat} (hm : m ≤ 8) : decMode (encMode m) = m := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem encMode_eq_zero_iff {m : Nat} (hm : m ≤ 8) : encMode m = 0 ↔ m = 0 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Registers and macro-free parser code blocks (all `.const` operands `≤ 63`, `W = 0`) -/

abbrev rW     : Fin numRegs := ⟨2, by decide⟩
abbrev rMask  : Fin numRegs := ⟨3, by decide⟩
abbrev rPtr   : Fin numRegs := ⟨4, by decide⟩
abbrev rBuf   : Fin numRegs := ⟨5, by decide⟩
abbrev rRem   : Fin numRegs := ⟨6, by decide⟩
abbrev rEnd   : Fin numRegs := ⟨7, by decide⟩
abbrev rPos   : Fin numRegs := ⟨8, by decide⟩
abbrev rDepth : Fin numRegs := ⟨9, by decide⟩
abbrev rMode  : Fin numRegs := ⟨10, by decide⟩
abbrev rAcc   : Fin numRegs := ⟨11, by decide⟩
abbrev rShift : Fin numRegs := ⟨12, by decide⟩
abbrev t1     : Fin numRegs := ⟨13, by decide⟩
abbrev t2     : Fin numRegs := ⟨14, by decide⟩
abbrev t3     : Fin numRegs := ⟨15, by decide⟩

/-- Set `err := 1` at `mem[hp + 0]`, `rPos := rEnd`, and clear `rAcc, rShift, rMode` (6 instrs). -/
@[expose] def smFailCode : List (RAMInstr numRegs) :=
  [.const t2 1,
   .store regHp t2,
   .copy rPos rEnd,
   .const rAcc 0,
   .const rShift 0,
   .const rMode 0]

/-- Synchronize `(rPtr, rBuf, rRem)` to bit offset `9 * rPos` from `srcData = mem[hp + 126]`
(15 instrs). -/
@[expose] def smSyncCode : List (RAMInstr numRegs) :=
  [.const t1 9,
   .bin .mul t1 t1 rPos,
   .bin .div t2 t1 rW,
   .bin .mod t1 t1 rW,
   .bin .sub rRem rW t1,
   .const t3 63,
   .bin .add rPtr t3 t3,
   .bin .add rPtr regHp rPtr,
   .load rPtr rPtr,
   .bin .add rPtr rPtr t2,
   .load rBuf rPtr,
   .bin .and rBuf rBuf rMask,
   .bin .shiftRight rBuf rBuf t1,
   .const t3 1,
   .bin .add rPtr rPtr t3]

/-- Fast buffered byte read when `9 < rRem` (`t2 = 9, t3 = 1` on entry; 6 instrs, `t1 := b`). -/
@[expose] def fastReadCode : List (RAMInstr numRegs) :=
  [.bin .shiftRight t1 rBuf t3,
   .bin .shiftRight rBuf rBuf t2,
   .const t3 8,
   .bin .shiftLeft t3 rBuf t3,
   .bin .sub t1 t1 t3,
   .bin .sub rRem rRem t2]

/-- Word-crossing byte read when `rRem ≤ 9` (`t2 = 9, t3 = 1` on entry; 15 instrs, `t1 := b`). -/
@[expose] def slowReadCode : List (RAMInstr numRegs) :=
  [.load t1 rPtr,
   .bin .and t1 t1 rMask,
   .bin .add rPtr rPtr t3,
   .bin .sub t3 t2 rRem,
   .bin .shiftRight t2 t1 t3,
   .bin .shiftLeft t3 t2 t3,
   .bin .sub t1 t1 t3,
   .bin .shiftLeft t1 t1 rRem,
   .bin .or t1 rBuf t1,
   .copy rBuf t2,
   .const t2 9,
   .bin .add rRem rW rRem,
   .bin .sub rRem rRem t2,
   .const t3 1,
   .bin .shiftRight t1 t1 t3]

/-- Advance `rPos += 1` and read `b = body[pos]` into `t1` (26 instrs). -/
@[expose] def readByteBlock (o : Nat) : List (RAMInstr numRegs) :=
  [.const t3 1, .bin .add rPos rPos t3, .const t2 9] ++
    iteCode (.lt t2 rRem) slowReadCode fastReadCode (o + 3)

/-- Continuation-byte accumulation when `128 ≤ b` and `rShift < 63` (7 instrs). -/
@[expose] def contOkCode : List (RAMInstr numRegs) :=
  [.const t2 1,
   .const t3 7,
   .bin .shiftLeft t2 t2 t3,
   .bin .sub t1 t1 t2,
   .bin .shiftLeft t1 t1 rShift,
   .bin .or rAcc rAcc t1,
   .bin .add rShift rShift t3]

/-- Continuation-byte arm when `128 ≤ b` (16 instrs). -/
@[expose] def contArm (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 63 :: iteCode (.lt rShift t2) smFailCode contOkCode (o + 1)

/-- Overflow pre-test in multi-byte terminal varint (`rShift > 0, b < 128`, 7 instrs):
sets `t2 = (1 - (63 - rShift)) * (b - 1)` (`> 0` iff `rShift = 63 ∧ 1 < b`) and `t3 = 0`. -/
@[expose] def mergeOvfPre : List (RAMInstr numRegs) :=
  [.const t2 63,
   .bin .sub t2 t2 rShift,
   .const t3 1,
   .bin .sub t2 t3 t2,
   .bin .sub t3 t1 t3,
   .bin .mul t2 t2 t3,
   .const t3 0]

/-- Force downstream `dispBlock` into `key = 0 < 8 → smFailCode` on 10th-byte overflow (4 instrs). -/
@[expose] def mergeOvfFail : List (RAMInstr numRegs) :=
  [.const t1 0, .const rMode 0, .const rAcc 0, .const rShift 0]

/-- Valid multi-byte varint finalization (`val := rAcc ||| (b <<< rShift)`, 4 instrs; `t3 = 0`). -/
@[expose] def mergeOkCode : List (RAMInstr numRegs) :=
  [.bin .shiftLeft t1 t1 rShift,
   .bin .or t1 rAcc t1,
   .const rAcc 0,
   .const rShift 0]

/-- Multi-byte terminal normalization block (17 instrs; leaves `t3 = 0, rAcc = 0, rShift = 0`). -/
@[expose] def mergeShiftBlock (o : Nat) : List (RAMInstr numRegs) :=
  mergeOvfPre ++ iteCode (.eq t2 t3) mergeOvfFail mergeOkCode (o + 7)

/-- Push `tag` (`t1`) onto group stack `mem[hp + 1 .. hp + 100]` (4 instrs). -/
@[expose] def pushGroupCode : List (RAMInstr numRegs) :=
  [.const t2 1,
   .bin .add rDepth rDepth t2,
   .bin .add t2 regHp rDepth,
   .store t2 t1]

/-- Advance `rPos` by `k` (`4` or `8` in `t2`) if `k ≤ rEnd - rPos`, else `smFailCode` (25 instrs). -/
@[expose] def skipFixedBy (o : Nat) : List (RAMInstr numRegs) :=
  .bin .sub t3 rEnd rPos ::
    iteCode (.lt t3 t2) ([.bin .add rPos rPos t2] ++ smSyncCode) smFailCode (o + 1)

/-- Fixed-width skip (`wt = 5 → +4`, `wt = 1 → +8`; 55 instrs). -/
@[expose] def skipFixedDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 5] ++
    iteCode (.eq t3 t2) ([.const t2 8] ++ skipFixedBy (o + 3))
      ([.const t2 4] ++ skipFixedBy (o + 30)) (o + 1)

/-- Non-group scalar skip (`wt ∈ {0, 1, 2, 5}`, `rAcc = 0`; 63 instrs). -/
@[expose] def skipScalarDisp (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t3 rAcc)
    ([.const t2 2] ++
      iteCode (.eq t3 t2) (skipFixedDisp (o + 3)) [.const t2 57, .bin .add rMode t2 t2] (o + 2))
    [.const rMode 1] o

/-- `smSkipNonEnd` (`wt ∈ {0, 1, 2, 3, 5}`, `t1 = tag, t3 = wt, rAcc = 0`; 70 instrs). -/
@[expose] def skipNonEndDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 3 :: iteCode (.eq t3 t2) (skipScalarDisp (o + 2)) pushGroupCode (o + 1)

/-- `endGroup` check & pop when `0 < rDepth` and `wt = 4` (12 instrs). -/
@[expose] def endGroupArm (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .add t2 regHp rDepth, .load t2 t2] ++
    iteCode (.eq t1 t2) smFailCode [.const t2 1, .bin .sub rDepth rDepth t2] (o + 2)

/-- Inner-group key dispatch (`0 < rDepth`, `t1 = tag, t3 = wt, rAcc = 0`; 95 instrs). -/
@[expose] def innerKeyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 4 ::
    iteCode (.eq t3 t2)
      ([.const t2 50, .bin .add t2 t2 t2] ++
        iteCode (.lt rDepth t2) smFailCode (skipNonEndDisp (o + 12)) (o + 4))
      (endGroupArm (o + 83)) (o + 1)

/-- Known `uint32` key (`tag ∈ {2, 3}`, `rAcc = 0`; sets `rMode := 2 * (tag + 49)` if `wt = 0`, 12 instrs). -/
@[expose] def knownUint32Arm (o : Nat) : List (RAMInstr numRegs) :=
  .copy rShift rAcc ::
    iteCode (.eq t3 rAcc) smFailCode
      [.const t2 49, .bin .add rMode t1 t2, .bin .add rMode rMode rMode] (o + 1)

/-- Known `bytes` key (`tag ∈ {1, 4, 5, 6}`, `rAcc = 0`; sets `rMode := 3 * (tag + 35)` if `wt = 2`, 14 instrs). -/
@[expose] def knownBytesArm (o : Nat) : List (RAMInstr numRegs) :=
  [.copy rShift rAcc, .const t2 2] ++
    iteCode (.eq t3 t2) smFailCode
      [.const t2 35, .bin .add t3 t1 t2, .const t2 3, .bin .mul rMode t3 t2] (o + 2)

/-- Known top-level tag `1..6` dispatch (30 instrs). -/
@[expose] def knownTagDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 1, .bin .shiftRight rShift t1 t2] ++
    iteCode (.eq rShift t2) (knownBytesArm (o + 3)) (knownUint32Arm (o + 18)) (o + 2)

/-- Top-level key dispatch (`rDepth = 0`; 112 instrs). -/
@[expose] def topKeyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 6 ::
    iteCode (.lt t2 t1) (knownTagDisp (o + 2))
      ([.const t2 4] ++ iteCode (.eq t3 t2) (skipNonEndDisp (o + 35)) smFailCode (o + 34)) (o + 1)

/-- Full key dispatch (`rMode = 0`, `t1 = key < 2^64, t3 = 0, rAcc = 0, rShift = 0`; 241 instrs). -/
@[expose] def keyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 7 ::
    iteCode (.lt t2 t1) smFailCode
      ([.const t2 32, .bin .shiftRight t2 t1 t2] ++
        iteCode (.eq t2 t3) smFailCode
          ([.const t2 7, .bin .and t3 t1 t2, .const t2 3, .bin .shiftRight t1 t1 t2, .const t2 6] ++
            iteCode (.lt t3 t2) smFailCode
              (iteCode (.lt rAcc rDepth) (topKeyDisp (o + 33)) (innerKeyDisp (o + 146)) (o + 32))
              (o + 24))
          (o + 11))
      (o + 1)

/-- `u32` value store for `mode ∈ {2, 3}` (`encMode ∈ {102, 104}`, `t2 = 1` on entry; 9 instrs). -/
@[expose] def valU32Code : List (RAMInstr numRegs) :=
  [.const t3 32,
   .bin .shiftLeft t3 t2 t3,
   .bin .sub t3 t3 t2,
   .bin .and t1 t1 t3,
   .bin .add t3 regHp rMode,
   .store t3 t2,
   .bin .add t3 t3 t2,
   .store t3 t1,
   .const rMode 0]

/-- Scalar varint value dispatch (`mode ∈ {1, 2, 3}`, `encMode ∈ {1, 102, 104}`; 13 instrs). -/
@[expose] def valScalarDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 1 :: iteCode (.eq rMode t2) valU32Code [.const rMode 0] (o + 1)

/-- Slice metadata store for `mode ∈ {4..8}` (`encMode ∈ {114, 108, 117, 120, 123}`, where
`hp + 114..116` is dummy scratch for `mode = 4`; 8 instrs). -/
@[expose] def valStoreSlice : List (RAMInstr numRegs) :=
  [.bin .add t3 regHp rMode,
   .const t2 1,
   .store t3 t2,
   .bin .add t3 t3 t2,
   .store t3 rPos,
   .bin .add t3 t3 t2,
   .store t3 t1,
   .const rMode 0]

/-- Length-delimited value dispatch (`mode ∈ {4..8}`, `encMode > 104`; 35 instrs). -/
@[expose] def valLenDisp (o : Nat) : List (RAMInstr numRegs) :=
  .bin .sub t3 rEnd rPos ::
    iteCode (.lt t3 t1)
      (valStoreSlice ++
        iteCode (.eq t1 rMode) ([.bin .add rPos rPos t1] ++ smSyncCode) [] (o + 10))
      smFailCode (o + 1)

/-- Full value dispatch (`rMode ≠ 0`, `t1 = val < 2^64`; 52 instrs). -/
@[expose] def valDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 52, .bin .add t2 t2 t2] ++
    iteCode (.lt t2 rMode) (valScalarDisp (o + 3)) (valLenDisp (o + 17)) (o + 2)

/-- Key-vs-value dispatch (`t1 = val < 2^64, t3 = 0, rAcc = 0, rShift = 0`; 295 instrs). -/
@[expose] def dispBlock (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rMode t3) (valDisp (o + 1)) (keyDisp (o + 54)) o

/-- Terminal varint arm (`b < 128`, `t3 = 0`; 314 instrs). -/
@[expose] def termArm (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq rShift t3) (mergeShiftBlock (o + 1)) [] o ++ dispBlock (o + 19)

/-- One iteration body of `smLoop` (361 instrs). -/
@[expose] def smBody (oB : Nat) : List (RAMInstr numRegs) :=
  readByteBlock oB ++
    ([.const t2 7, .bin .shiftRight t2 t1 t2, .const t3 0] ++
      iteCode (.eq t2 t3) (contArm (oB + 30)) (termArm (oB + 47)) (oB + 29))

/-- Relocatable `SignalMessage` protobuf wire loop (363 instrs). -/
@[expose] def smLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq rPos rEnd) (oL + 361 + 2) :: (smBody (oL + 1) ++ [.jump oL])

/-- Prologue setup when `9 ≤ body.length` and `3 ≤ v ≤ 4` (`t1 = x + 1`, `rEnd = Lx`, `t3 = v`;
67 instrs, ending with `smSyncCode` at `rPos = 1`). Initializes every `SmState` field in
`mem[hp .. hp + 126]` unconditionally to `smInit`. -/
@[expose] def smValidInit : List (RAMInstr numRegs) :=
  [.const rPos 0,
   .store regHp rPos,
   .const rDepth 1,
   .const t2 50, .bin .add t2 t2 t2, .bin .add t2 t2 rDepth, .bin .add t2 regHp t2,
   .store t2 t3,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 2, .bin .add t2 t2 t3, .store t2 rPos,
   .const t3 3, .bin .add t2 t2 t3, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 7, .bin .add t2 t2 t3, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 2, .bin .add t2 t2 t3, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 t1,
   .bin .sub rEnd rEnd rDepth, .const t3 9, .bin .div rEnd rEnd t3,
   .const t3 8, .bin .sub rEnd rEnd t3,
   .const rPos 1, .const rDepth 0, .const rMode 0, .const rAcc 0, .const rShift 0] ++
  smSyncCode

/-- Post-loop validity check (`smValidAfterLoop body sf`): sets `rAcc := 1` iff valid, else `0`
(78 instrs). -/
@[expose] def smPostCheck (oP : Nat) : List (RAMInstr numRegs) :=
  [.load t1 regHp,
   .bin .add t1 t1 rMode,
   .bin .add t1 t1 rShift,
   .bin .add t1 t1 rDepth,
   .const t2 54, .bin .add t2 t2 t2, .bin .add t2 regHp t2,
   .load t3 t2, .const rShift 1, .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .bin .add t2 t2 rShift, .load rPos t2,
   .bin .add t2 t2 rShift, .load t3 t2, .const t2 33, .bin .sub t2 t2 t3, .bin .add t1 t1 t2,
   .const t2 51, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2,
   .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .const t3 15, .bin .add t2 t2 t3, .load t3 t2,
   .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .const t3 0] ++
  iteCode (.eq t1 t3) [.const rAcc 0]
    (smSyncCode ++ readByteBlock (oP + 48) ++
      [.const t2 5, .bin .xor t1 t1 t2, .const t2 1, .bin .sub rAcc t2 t1]) (oP + 30)

/-- Full parser block from `FramePre` (`mem[fp + dst + 1] = x`): sets `rAcc := 1` iff
`SignalMessage.tryFrom protoSignalCodec body = .ok _`, else `rAcc := 0`, with parsed fields in
`[hp .. hp + 127)` (535 instrs, 0 wide bits). -/
@[expose] def smParseBlock (w dst o : Nat) : List (RAMInstr numRegs) :=
  [.const t1 1,
   .const t2 dst,
   .bin .add t2 regFp t2,
   .bin .add t2 t2 t1,
   .load t1 t2,
   .load rEnd t1,
   .const t2 1,
   .bin .add t1 t1 t2,
   .const rW w,
   .bin .sub rMask rW t2,
   .bin .shiftLeft t3 t2 rMask,
   .bin .sub rMask t3 t2,
   .bin .add rMask t3 rMask,
   .const t2 41,
   .bin .add t2 t2 t2,
   .bin .sub t2 t2 rEnd,
   .const t3 0] ++
  iteCode (.eq t2 t3) [.const rAcc 0]
    ([.load t3 t1,
      .bin .and t3 t3 rMask,
      .const t2 5,
      .bin .shiftRight t3 t3 t2,
      .const t2 15,
      .bin .and t3 t3 t2,
      .const t2 3,
      .bin .sub rPos t2 t3,
      .const t2 4,
      .bin .sub t2 t3 t2,
      .bin .add rPos rPos t2,
      .const t2 0] ++
      iteCode (.eq rPos t2) [.const rAcc 0]
        (smValidInit ++ smLoop (o + 102) ++ smPostCheck (o + 465)) (o + 32)) (o + 17)

@[simp] theorem smFailCode_length : smFailCode.length = 6 := rfl
@[simp] theorem smSyncCode_length : smSyncCode.length = 15 := rfl
@[simp] theorem fastReadCode_length : fastReadCode.length = 6 := rfl
@[simp] theorem slowReadCode_length : slowReadCode.length = 15 := rfl
@[simp] theorem readByteBlock_length (o : Nat) : (readByteBlock o).length = 26 := by
  simp [readByteBlock]
@[simp] theorem contOkCode_length : contOkCode.length = 7 := rfl
@[simp] theorem contArm_length (o : Nat) : (contArm o).length = 16 := by simp [contArm]
@[simp] theorem mergeOvfPre_length : mergeOvfPre.length = 7 := rfl
@[simp] theorem mergeOvfFail_length : mergeOvfFail.length = 4 := rfl
@[simp] theorem mergeOkCode_length : mergeOkCode.length = 4 := rfl
@[simp] theorem mergeShiftBlock_length (o : Nat) : (mergeShiftBlock o).length = 17 := by
  simp [mergeShiftBlock]
@[simp] theorem pushGroupCode_length : pushGroupCode.length = 4 := rfl
@[simp] theorem skipFixedBy_length (o : Nat) : (skipFixedBy o).length = 25 := by simp [skipFixedBy]
@[simp] theorem skipFixedDisp_length (o : Nat) : (skipFixedDisp o).length = 55 := by
  simp [skipFixedDisp]
@[simp] theorem skipScalarDisp_length (o : Nat) : (skipScalarDisp o).length = 63 := by
  simp [skipScalarDisp]
@[simp] theorem skipNonEndDisp_length (o : Nat) : (skipNonEndDisp o).length = 70 := by
  simp [skipNonEndDisp]
@[simp] theorem endGroupArm_length (o : Nat) : (endGroupArm o).length = 12 := by simp [endGroupArm]
@[simp] theorem innerKeyDisp_length (o : Nat) : (innerKeyDisp o).length = 95 := by
  simp [innerKeyDisp]
@[simp] theorem knownUint32Arm_length (o : Nat) : (knownUint32Arm o).length = 12 := by
  simp [knownUint32Arm]
@[simp] theorem knownBytesArm_length (o : Nat) : (knownBytesArm o).length = 14 := by
  simp [knownBytesArm]
@[simp] theorem knownTagDisp_length (o : Nat) : (knownTagDisp o).length = 30 := by
  simp [knownTagDisp]
@[simp] theorem topKeyDisp_length (o : Nat) : (topKeyDisp o).length = 112 := by simp [topKeyDisp]
@[simp] theorem keyDisp_length (o : Nat) : (keyDisp o).length = 241 := by simp [keyDisp]
@[simp] theorem valU32Code_length : valU32Code.length = 9 := rfl
@[simp] theorem valScalarDisp_length (o : Nat) : (valScalarDisp o).length = 13 := by
  simp [valScalarDisp]
@[simp] theorem valStoreSlice_length : valStoreSlice.length = 8 := rfl
@[simp] theorem valLenDisp_length (o : Nat) : (valLenDisp o).length = 35 := by simp [valLenDisp]
@[simp] theorem valDisp_length (o : Nat) : (valDisp o).length = 52 := by simp [valDisp]
@[simp] theorem dispBlock_length (o : Nat) : (dispBlock o).length = 295 := by simp [dispBlock]
@[simp] theorem termArm_length (o : Nat) : (termArm o).length = 314 := by simp [termArm]
@[simp] theorem smBody_length (oB : Nat) : (smBody oB).length = 361 := by simp [smBody]
@[simp] theorem smLoop_length (oL : Nat) : (smLoop oL).length = 363 := by simp [smLoop]
@[simp] theorem smValidInit_length : smValidInit.length = 67 := by simp [smValidInit]
@[simp] theorem smPostCheck_length (oP : Nat) : (smPostCheck oP).length = 78 := by simp [smPostCheck]
@[simp] theorem smParseBlock_length (w dst o : Nat) : (smParseBlock w dst o).length = 543 := by
  simp [smParseBlock]

/-! ### Zero wide bits (`SmallP N`) for `smParseBlock` -/

theorem smallP_iteCode {N : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) := by
  simp only [iteCode, smallP_append, SmallP, SmallF]
  exact ⟨by omega, he, by omega, ht⟩

theorem sp_smBody {N oB : Nat} (hN : 64 ≤ N) (ho : oB + 361 ≤ N) : SmallP N (smBody oB) := by
  smallP_auto

theorem sp_smParseBlock {N w dst o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 543 ≤ N) : SmallP N (smParseBlock w dst o) := by
  have hBody : SmallP N (smBody (o + 103)) := sp_smBody hN (by omega)
  smallP_auto [hBody]

theorem wideSum_smParseBlock {N w dst o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 543 ≤ N) : wideSum N (smParseBlock w dst o) = 0 :=
  wideSum_of_smallP (by omega) (sp_smParseBlock hN hwN hd ho)

/-! ### `DetB` combinator `ite_true_det1`, state invariants, and byte-reader proofs -/

section RamProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Consequence rule with explicit block-length rewrite (avoids `whnf` on large code lists). -/
theorem det_mono_len {o n1 n2 t t' : Nat} {Pre Pre' : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q Q' : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetB (spec := spec) w M p o n1 Pre g Q t) (hn : n1 = n2)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (ht : t ≤ t') :
    DetB (spec := spec) w M p o n2 Pre' g Q' t' :=
  hn ▸ h.mono' hPre hQ ht

/-- Tight 1-step `then`-arm `iteCode` rule (`.branch` jumps straight to `t` with no `.jump`). -/
theorem ite_true_det1 (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) (Pre : RAMCfg numRegs → Prop)
    {PreT Post : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {ot lt tT : Nat}
    (hT : DetB (spec := spec) w M p ot lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c ot))
    (hot : o + e.length + 2 = ot := by simp; try omega)
    (hlt : t.length = lt := by simp; try omega) :
    ∃ g, DetB (spec := spec) w M p o (e.length + 2 + lt) Pre g (fun _ c' => Post c')
      (tT + 1) := by
  subst hot; subst hlt
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have hbr : p[o]? = some (.branch cnd (o + e.length + 2)) := hb'.left.singleton
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + e.length + 2) hbr
    (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
    (fun _ _ _ h => h) le_rfl
  have hTw : CodeSpec w M p o (o + (e.length + 2 + t.length))
      (fun c => c.pc = o + e.length + 2 ∧ PreT c)
      (fun _ c' => c'.pc = o + e.length + 2 + t.length ∧ Post c') tT
      (fun c => pure (some (gT c))) :=
    CodeSpec.widen (lo := o) (hi := o + (e.length + 2 + t.length))
      (a := o + e.length + 2) (b := o + e.length + 2 + t.length) ⟨by omega, by omega⟩
      (hT.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl)
      (fun _ c' _ ⟨h1, _⟩ => by simp only [InR] at h1 ⊢; omega)
  have hSeq := CodeSpec.seq' (lo := o) (hi := o + (e.length + 2 + t.length)) ⟨le_rfl, by omega⟩
    hA hTw (fun c c' ⟨hpc, hP⟩ heq => by
      subst heq; rw [hc c hpc hP]; exact ⟨by simp, hPT c hpc hP⟩)
  have hSeq' : CodeSpec w M p o (o + (e.length + 2 + t.length))
      (fun c => c.pc = o ∧ Pre c)
      (fun _ c' => c'.pc = o + (e.length + 2 + t.length) ∧ Post c')
      (tT + 1) (fun c => pure (some (gT (goto c (o + e.length + 2))))) :=
    (hSeq.congr_f (fun c ⟨hpc, hP⟩ => by
      rw [hc c hpc hP]; simp only [ite_true, obind_pure_some])).mono
      (fun _ h => h)
      (fun _ _ _ ⟨_, _, h2⟩ => ⟨by omega, h2.2⟩) (by omega)
  exact ⟨fun c => gT (goto c (o + e.length + 2)), det_of hSeq'⟩

/-- `ite_false_det` with explicit `Pre` and `le` to prevent `goto` synthesis and `whnf` on `e`. -/
theorem ite_false_detP (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) (Pre : RAMCfg numRegs → Prop)
    {PreE Post : RAMCfg numRegs → Prop} {gE : RAMCfg numRegs → RAMCfg numRegs} {le tE : Nat}
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hle : e.length = le := by simp; try omega) :
    ∃ g, DetB (spec := spec) w M p o (le + 2 + t.length) Pre g (fun _ c' => Post c')
      (tE + 2) := by
  subst hle
  exact ite_false_det cnd e t o hb (Pre := Pre) hPost hE hc hPE

/-- Core register and scratch-memory invariant matching `s : SmState`. -/
@[expose] def SmCoreInv (w fp hp x endPos ver q0 : Nat) (m0 : Nat → Nat) (s : SmState)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  c.data.regs regHp = hp ∧ c.data.regs regFp = fp ∧
  c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧ c.data.regs rEnd = endPos ∧
  c.data.regs rPos = s.pos ∧ c.data.regs rDepth = s.depth ∧ c.data.regs rMode = encMode s.mode ∧
  c.data.regs rAcc = s.acc ∧ c.data.regs rShift = s.shift ∧
  (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
  c.data.mem hp = s.err ∧ c.data.mem (hp + 101) = ver ∧ c.data.mem (hp + 126) = x + 1 ∧
  c.data.mem (hp + 102) = s.ctrOk ∧ c.data.mem (hp + 103) = s.ctrVal ∧
  c.data.mem (hp + 105) = s.prevVal ∧
  c.data.mem (hp + 108) = s.rkOk ∧ c.data.mem (hp + 109) = s.rkPos ∧
  c.data.mem (hp + 110) = s.rkLen ∧
  c.data.mem (hp + 117) = s.ctOk ∧ c.data.mem (hp + 118) = s.ctPos ∧
  c.data.mem (hp + 119) = s.ctLen ∧
  c.data.mem (hp + 121) = s.pqPos ∧ c.data.mem (hp + 122) = s.pqLen ∧
  c.data.mem (hp + 123) = s.addrOk ∧ c.data.mem (hp + 124) = s.addrPos ∧
  c.data.mem (hp + 125) = s.addrLen ∧
  (∀ j, 1 ≤ j → j ≤ s.depth → c.data.mem (hp + j) = s.stk.getD (s.depth - j) 0)

/-- Word-buffer reader invariant at byte index `pos`. -/
@[expose] def SmBufSync (w x : Nat) (m0 : Nat → Nat) (pos : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rPtr = x + 1 + (9 * pos) / w + 1 ∧
  c.data.regs rBuf = (m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w) ∧
  c.data.regs rRem = w - (9 * pos) % w

/-- Full loop-head invariant for `s : SmState`. -/
@[expose] def SmStateInv (w fp hp x endPos ver q0 : Nat) (m0 : Nat → Nat) (s : SmState)
    (c : RAMCfg numRegs) : Prop :=
  SmCoreInv w fp hp x endPos ver q0 m0 s c ∧
  (s.pos < endPos → SmBufSync w x m0 s.pos c)

theorem smStateInv_goto {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    (c : RAMCfg numRegs) (pc' : Nat) (h : SmStateInv w fp hp x endPos ver q0 m0 s c) :
    SmStateInv w fp hp x endPos ver q0 m0 s (goto c pc') := h

/-- Read the full `SmState` back from a configuration `c` at heap base `hp` (for `det_loopK`). -/
@[expose] def readSmState (hp : Nat) (c : RAMCfg numRegs) : SmState :=
  let d := c.data.regs rDepth
  { pos     := c.data.regs rPos
    depth   := d
    mode    := decMode (c.data.regs rMode)
    acc     := c.data.regs rAcc
    shift   := c.data.regs rShift
    err     := c.data.mem hp
    stk     := List.ofFn (fun (i : Fin d) => c.data.mem (hp + (d - i.val)))
    rkOk    := c.data.mem (hp + 108)
    rkPos   := c.data.mem (hp + 109)
    rkLen   := c.data.mem (hp + 110)
    ctOk    := c.data.mem (hp + 117)
    ctPos   := c.data.mem (hp + 118)
    ctLen   := c.data.mem (hp + 119)
    pqPos   := c.data.mem (hp + 121)
    pqLen   := c.data.mem (hp + 122)
    addrOk  := c.data.mem (hp + 123)
    addrPos := c.data.mem (hp + 124)
    addrLen := c.data.mem (hp + 125)
    ctrOk   := c.data.mem (hp + 102)
    ctrVal  := c.data.mem (hp + 103)
    prevVal := c.data.mem (hp + 105) }

theorem readSmState_eq {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    {c : RAMCfg numRegs} (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c)
    (hm : s.mode ≤ 8) (hstk : s.stk.length = s.depth) :
    readSmState hp c = s := by
  rcases s with ⟨pos, depth, mode, acc, shift, err, stk,
    rkOk, rkPos, rkLen, ctOk, ctPos, ctLen, pqPos, pqLen,
    addrOk, addrPos, addrLen, ctrOk, ctrVal, prevVal⟩
  dsimp only [SmCoreInv] at hc hm hstk
  obtain ⟨_, _, _, _, _, _, hpos, hd, hmode, hacc, hsh, _, herr, _, _,
    hcok, hcval, hpval, hrkok, hrkpos, hrklen, hctok, hctpos, hctlen,
    hpqpos, hpqlen, hadok, hadpos, hadlen, hstkm⟩ := hc
  have hstk_eq : List.ofFn (fun (i : Fin (c.data.regs rDepth)) =>
      c.data.mem (hp + (c.data.regs rDepth - i.val))) = stk := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hd, hstk]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      have hmem := hstkm (depth - i) (by omega) (by omega)
      simp only [hd]
      rw [hmem, show depth - (depth - i) = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  unfold readSmState
  dsimp only
  rw [hstk_eq]
  simp only [hpos, hd, hmode, decMode_encMode hm, hacc, hsh, herr,
    hrkok, hrkpos, hrklen, hctok, hctpos, hctlen, hpqpos, hpqlen, hadok, hadpos, hadlen,
    hcok, hcval, hpval]

/-- Non-buffer, non-scratch registers preserved by `smSyncCode` and `readByteBlock`. -/
@[expose] def SmRegKeep (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp ∧
  c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs rW = c.data.regs rW ∧
  c'.data.regs rMask = c.data.regs rMask ∧
  c'.data.regs rEnd = c.data.regs rEnd ∧
  c'.data.regs rDepth = c.data.regs rDepth ∧
  c'.data.regs rMode = c.data.regs rMode ∧
  c'.data.regs rAcc = c.data.regs rAcc ∧
  c'.data.regs rShift = c.data.regs rShift

private theorem smCore_avoid {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c)
    (hav : AvoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc, rShift] code = true)
    (hmem : (execs code c).data.mem = c.data.mem := by rfl) :
    SmCoreInv w fp hp x endPos ver q0 m0 s (execs code c) := by
  have hr := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc, rShift] code c hav
  obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hrest⟩ := hc
  exact ⟨by rw [execs_queries, hq0], (hr regHp (by decide)).trans hH, (hr regFp (by decide)).trans hF,
    (hr rW (by decide)).trans hW, (hr rMask (by decide)).trans hM, (hr rEnd (by decide)).trans hE,
    (hr rPos (by decide)).trans hP, (hr rDepth (by decide)).trans hD, (hr rMode (by decide)).trans hMode,
    (hr rAcc (by decide)).trans hAcc, (hr rShift (by decide)).trans hSh, hmem ▸ hrest⟩

private theorem smBuf_avoid {w x pos : Nat} {m0 : Nat → Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} (hB : SmBufSync w x m0 pos c)
    (hav : AvoidRegs [rPtr, rBuf, rRem] code = true) : SmBufSync w x m0 pos (execs code c) :=
  let hr := execs_avoidRegs [rPtr, rBuf, rRem] code c hav
  ⟨(hr rPtr (by decide)).trans hB.1, (hr rBuf (by decide)).trans hB.2.1, (hr rRem (by decide)).trans hB.2.2⟩

private theorem smCore_setMode {w fp hp x endPos ver q0 m' : Nat} {m0 : Nat → Nat} {s : SmState}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c)
    (hav : AvoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] code = true)
    (hmem : (execs code c).data.mem = c.data.mem) (hm : (execs code c).data.regs rMode = encMode m') :
    SmCoreInv w fp hp x endPos ver q0 m0 { s with mode := m' } (execs code c) := by
  have hr := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] code c hav
  obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, _, hAcc, hSh, hrest⟩ := hc
  exact ⟨by rw [execs_queries, hq0], (hr regHp (by decide)).trans hH, (hr regFp (by decide)).trans hF,
    (hr rW (by decide)).trans hW, (hr rMask (by decide)).trans hM, (hr rEnd (by decide)).trans hE,
    (hr rPos (by decide)).trans hP, (hr rDepth (by decide)).trans hD, hm,
    (hr rAcc (by decide)).trans hAcc, (hr rShift (by decide)).trans hSh, hmem ▸ hrest⟩

theorem smSync_det (o : Nat) (hb : BlockAt p o smSyncCode) (hp x pos : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 126)) (hfp : Fits w (9 * pos))
    (hfptr : Fits w (x + 1 + (9 * pos) / w + 1))
    (hsrc : x + 1 + (9 * pos) / w < hp) :
    DetB (spec := spec) w M p o 15
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rPos = pos ∧ c.data.mem (hp + 126) = x + 1 ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (execs smSyncCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs rPos = pos ∧ SmRegKeep c c' ∧ SmBufSync w x m0 pos c')
      15 := by
  have hw0 : 0 < w := by omega
  have hmod_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) smSyncCode o hb).mono'
    (fun c ⟨hH, hW, hM, hP, hm126, _⟩ => by
      have hmw : (c.data.mem (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) < 2 ^ w := by
        rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      det_simp [smSyncCode, hH, hW, hM, hP, hm126]
      exact ⟨fits_64 hw (by decide), hfp, fits_mono hfp (Nat.div_le_self _ _),
        fits_mono Nat.lt_two_pow_self (le_of_lt hmod_lt), fits_mono Nat.lt_two_pow_self (Nat.sub_le _ _),
        fits_64 hw (by decide), fits_64 hw (by decide), hfh, fits_mono hfptr (by omega), hmw,
        fits_mono hmw (Nat.shiftRight_le _ _), fits_64 hw (by decide), hfptr⟩)
    (fun c _ ⟨hH, hW, hM, hP, hm126, hm⟩ _ => by
      have hmem_src : c.data.mem (x + 1 + (9 * pos) / w) = m0 (x + 1 + (9 * pos) / w) := hm _ hsrc
      have hr := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc, rShift] smSyncCode c (by rfl)
      exact ⟨execs_queries _ _, rfl, (hr rPos (by decide)).trans hP,
        ⟨hr regHp (by decide), hr regFp (by decide), hr rW (by decide), hr rMask (by decide),
         hr rEnd (by decide), hr rDepth (by decide), hr rMode (by decide), hr rAcc (by decide), hr rShift (by decide)⟩,
        by det_simp [SmBufSync, smSyncCode, hH, hW, hM, hP, hm126, hmem_src]⟩) le_rfl

/-- `SmCoreInv` weakened to ignore `(rPos, rMode, rAcc, rShift, mem[hp])` (which `smFailCode` overwrites). -/
@[expose] def SmFailPre (w fp hp x endPos ver q0 : Nat) (m0 : Nat → Nat) (s : SmState)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  c.data.regs regHp = hp ∧ c.data.regs regFp = fp ∧
  c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧ c.data.regs rEnd = endPos ∧
  c.data.regs rDepth = s.depth ∧
  (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
  c.data.mem (hp + 101) = ver ∧ c.data.mem (hp + 126) = x + 1 ∧
  c.data.mem (hp + 102) = s.ctrOk ∧ c.data.mem (hp + 103) = s.ctrVal ∧
  c.data.mem (hp + 105) = s.prevVal ∧
  c.data.mem (hp + 108) = s.rkOk ∧ c.data.mem (hp + 109) = s.rkPos ∧
  c.data.mem (hp + 110) = s.rkLen ∧
  c.data.mem (hp + 117) = s.ctOk ∧ c.data.mem (hp + 118) = s.ctPos ∧
  c.data.mem (hp + 119) = s.ctLen ∧
  c.data.mem (hp + 121) = s.pqPos ∧ c.data.mem (hp + 122) = s.pqLen ∧
  c.data.mem (hp + 123) = s.addrOk ∧ c.data.mem (hp + 124) = s.addrPos ∧
  c.data.mem (hp + 125) = s.addrLen ∧
  (∀ j, 1 ≤ j → j ≤ s.depth → c.data.mem (hp + j) = s.stk.getD (s.depth - j) 0)

theorem smFailPre_of_core {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    {c : RAMCfg numRegs} (h : SmCoreInv w fp hp x endPos ver q0 m0 s c) :
    SmFailPre w fp hp x endPos ver q0 m0 s c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem seqEx {o n1 n2 t1 t2 : Nat} {P M1 Q : RAMCfg numRegs → Prop}
    (h1 : ∃ g1, DetB (spec := spec) w M p o n1 P g1 (fun _ c' => M1 c') t1)
    (h2 : ∃ g2, DetB (spec := spec) w M p (o + n1) n2 M1 g2 (fun _ c' => Q c') t2) :
    ∃ g, DetB (spec := spec) w M p o (n1 + n2) P g (fun _ c' => Q c') (t1 + t2) := by
  obtain ⟨g1, hg1⟩ := h1; obtain ⟨g2, hg2⟩ := h2
  exact ⟨_, (det_seq hg1 hg2 (fun _ _ _ h => h)).mono' (fun _ h => h) (fun _ _ _ h => h.2) le_rfl⟩

private theorem detExMono {o n1 n2 t1 t2 : Nat} {P P' Q Q' : RAMCfg numRegs → Prop}
    (h : ∃ g, DetB (spec := spec) w M p o n1 P g (fun _ c' => Q c') t1)
    (hn : n1 = n2 := by simp; try omega)
    (hP : ∀ c, P' c → P c)
    (hQ : ∀ c', Q c' → Q' c')
    (ht : t1 ≤ t2 := by omega) :
    ∃ g, DetB (spec := spec) w M p o n2 P' g (fun _ c' => Q' c') t2 := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, det_mono_len hg hn hP (fun _ _ _ hq => hQ _ hq) ht⟩

theorem ite_else_block {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (iteCode cnd e t o)) : BlockAt p (o + 1) e := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  exact hb'.right.left

theorem ite_then_block {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (iteCode cnd e t o)) : BlockAt p (o + e.length + 2) t := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have h := hb'.right.right.right
  rwa [show o + [RAMInstr.branch cnd (o + e.length + 2)].length + e.length +
      [RAMInstr.jump (o + (e.length + 2 + t.length))].length = o + e.length + 2 by
    simp; omega] at h

private theorem ite1Branch (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o tE tT : Nat}
    {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o → Pre c → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o → Pre c → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o + 1) e.length PreE g (fun _ c' => Post c') tE)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o (e.length + 2 + t.length) Pre g (fun _ c' => Post c')
      (if P then tT + 1 else tE + 2) := by
  by_cases hP : P
  · rw [ite_eq_left hP]; obtain ⟨gT, hgT⟩ := hT hP
    exact ite_true_det1 cnd e t o hb Pre hgT (hcT hP) (fun c hpc h => hPTg _ _ (hPT hP c hpc h)) rfl rfl
  · rw [ite_eq_right hP]; obtain ⟨gE, hgE⟩ := hE hP
    exact ite_false_detP cnd e t o hb Pre hPost hgE (hcF hP) (fun c hpc h => hPEg _ _ (hPE hP c hpc h)) rfl

private theorem ite1 (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o nTot tE tT : Nat}
    {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o → Pre c → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o → Pre c → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o + 1) e.length PreE g (fun _ c' => Post c') tE)
    (hn : e.length + 2 + t.length = nTot := by simp; try omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre g (fun _ c' => Post c')
      (if P then tT + 1 else tE + 2) :=
  detExMono (ite1Branch P hb hPost hcT hcF hPT hPE hT hE hPTg hPEg) hn (fun _ h => h) (fun _ h => h) le_rfl

private theorem ite1Le (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o nTot tE tT tTot : Nat}
    {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o → Pre c → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o → Pre c → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o + 1) e.length PreE g (fun _ c' => Post c') tE)
    (hn : e.length + 2 + t.length = nTot := by simp; try omega)
    (ht : (if P then tT + 1 else tE + 2) ≤ tTot := by simp; split_ifs <;> omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre g (fun _ c' => Post c') tTot :=
  detExMono (ite1Branch P hb hPost hcT hcF hPT hPE hT hE hPTg hPEg) hn (fun _ h => h) (fun _ h => h) ht

private theorem seqIte1 (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o n1 o2 nTot t1 tE tT : Nat}
    {Pre0 Mid PreE PreT Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g, DetB (spec := spec) w M p o n1 Pre0 g (fun _ c' => Mid c') t1)
    (hb : BlockAt p o2 (iteCode cnd e t o2))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o2 → Mid c → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o2 → Mid c → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o2 → Mid c → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o2 → Mid c → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o2 + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o2 + 1) e.length PreE g (fun _ c' => Post c') tE)
    (ho2 : o + n1 = o2 := by simp; try omega)
    (hn : n1 + (e.length + 2 + t.length) = nTot := by simp; try omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre0 g (fun _ c' => Post c')
      (t1 + if P then tT + 1 else tE + 2) := by
  subst ho2
  exact detExMono (seqEx h1 (ite1Branch P hb hPost hcT hcF hPT hPE hT hE hPTg hPEg))
    hn (fun _ h => h) (fun _ h => h) le_rfl

private theorem seqIte1Le (P : Prop) [Decidable P]
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o n1 o2 nTot t1 tE tT tTot : Nat}
    {Pre0 Mid PreE PreT Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g, DetB (spec := spec) w M p o n1 Pre0 g (fun _ c' => Mid c') t1)
    (hb : BlockAt p o2 (iteCode cnd e t o2))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o2 → Mid c → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o2 → Mid c → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o2 → Mid c → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o2 → Mid c → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o2 + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o2 + 1) e.length PreE g (fun _ c' => Post c') tE)
    (ho2 : o + n1 = o2 := by simp; try omega)
    (hn : n1 + (e.length + 2 + t.length) = nTot := by simp; try omega)
    (ht : t1 + (if P then tT + 1 else tE + 2) ≤ tTot := by simp; split_ifs <;> omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre0 g (fun _ c' => Post c') tTot := by
  subst ho2
  exact detExMono (seqEx h1 (ite1Branch P hb hPost hcT hcF hPT hPE hT hE hPTg hPEg))
    hn (fun _ h => h) (fun _ h => h) ht

theorem smFail_det (o : Nat) (hb : BlockAt p o smFailCode)
    (fp hp x endPos ver q0 : Nat) (m0 : Nat → Nat) (s : SmState) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 6
      (SmFailPre w fp hp x endPos ver q0 m0 s)
      (execs smFailCode)
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 (smFail endPos s) c')
      6 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) smFailCode o hb).mono'
    (fun _ _ => by det_simp [smFailCode]; and_intros <;> exact fits_64 hw (by decide))
    (fun c _ hc _ => ?_) le_rfl
  obtain ⟨hq, hH, hF, hW, hM, hE, hD, hlow, h101, h126, h102, h103, h105,
    h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, hstk⟩ := hc
  refine ⟨?_, fun hlt => by simp [smFail] at hlt⟩
  det_simp [SmCoreInv, smFail, encMode, smFailCode, execs_queries, hq, hH, hF, hW, hM, hE, hD]
  repeat' apply And.intro
  all_goals first
    | (intro a ha; rw [ite_eq_right (by omega)]; exact hlow a ha)
    | (intro j hj1 hj2; rw [ite_eq_right (by omega)]; exact hstk j hj1 hj2)
    | (rwa [ite_eq_right (by omega)])

private theorem smFail_arm {o : Nat} (hb : BlockAt p o smFailCode)
    {fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s sRes : SmState} (hw : 64 ≤ w)
    (heq : smFail endPos s = sRes) :
    ∃ g, DetB (spec := spec) w M p o 6 (SmFailPre w fp hp x endPos ver q0 m0 s) g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 sRes c') 6 :=
  ⟨_, (smFail_det o hb fp hp x endPos ver q0 m0 s hw).mono' (fun _ h => h) (fun _ _ _ h => heq ▸ h) le_rfl⟩

private theorem sm_double_t2 {o k : Nat} (hb : BlockAt p o [.const t2 k, .bin .add t2 t2 t2])
    (hw : 64 ≤ w) (hk : k + k < 2 ^ 64) {P : RAMCfg numRegs → Prop}
    (hP : ∀ c, P c → P (execs [.const t2 k, .bin .add t2 t2 t2] c)) :
    ∃ g, DetB (spec := spec) w M p o 2 P g (fun _ c' => P c' ∧ c'.data.regs t2 = k + k) 2 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ _ => by det_simp []; exact ⟨fits_64 hw (by omega), fits_64 hw hk⟩)
    (fun c _ h _ => ⟨hP c h, by det_simp []⟩) le_rfl⟩

private theorem sb_byte_at {w hb hp x pos : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw0 : 0 < w) (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) {t : Nat} (ht : t < 9) :
    sb w m0 (x + 1) (9 * pos + t) = (1 + 2 * (body.getD pos 0#8).toNat).testBit t := by
  have hgd : body.getD pos 0#8 = body[pos] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  rw [sb_blob_fl hw0 hBlob _ (by omega), ← gD_drop, ← fl_drop,
    List.drop_eq_getElem_cons hpos,
    ← enc_gD_fl (body[pos] :: body.drop (pos + 1)) (by simp; omega),
    hgd, ← cons_lit (body[pos]) (body.drop (pos + 1)) t ht]

private theorem fast_extract_byte {w : Nat} (hw : 64 ≤ w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {body : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hfast : 9 < w - (9 * pos) % w) :
    let buf := (m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w)
    (buf >>> 1) - ((buf >>> 9) <<< 8) = (body.getD pos 0#8).toNat ∧
    ((buf >>> 9) <<< 8) ≤ (buf >>> 1) := by
  have hw0 : 0 < w := by omega
  set q := (9 * pos) / w
  set r := (9 * pos) % w
  set buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r
  have hsh : buf >>> 9 = (buf >>> 1) >>> 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]
  have hle : ((buf >>> 9) <<< 8) ≤ (buf >>> 1) := by
    rw [hsh, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have hsub : (buf >>> 1) - ((buf >>> 9) <<< 8) = (buf >>> 1) % 2 ^ 8 := by
    rw [hsh, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  refine ⟨?_, hle⟩
  rw [hsub]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk8 : k < 8
  · simp only [hk8, decide_true, Bool.true_and]
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one]
    have hrk : r + (1 + k) < w := by omega
    simp only [hrk, decide_true, Bool.and_true]
    have hdiv : q * w + r = 9 * pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
    obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + (1 + k)) (q := q) (r := r + (1 + k))
      hw0 hrk (by omega)
    have hsb : (m0 (x + 1 + q)).testBit (r + (1 + k)) = sb w m0 (x + 1) (9 * pos + (1 + k)) := by
      unfold sb; rw [hd1, hd2]
    rw [hsb, sb_byte_at hw0 hBlob hpos (by omega), show 1 + k = k + 1 by omega,
      Nat.testBit_succ, show (1 + 2 * (body.getD pos 0#8).toNat) / 2 = (body.getD pos 0#8).toNat by omega]
  · simp only [hk8, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (body.getD pos 0#8).isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem slow_extract_byte {w : Nat} (hw : 64 ≤ w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {body : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hslow : w - (9 * pos) % w ≤ 9) :
    let q := (9 * pos) / w
    let r := (9 * pos) % w
    let rem := w - r
    let k := 9 - rem
    let buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r
    let m1 := m0 (x + 1 + q + 1) &&& (2 ^ w - 1)
    let lo := m1 - ((m1 >>> k) <<< k)
    let field := buf ||| (lo <<< rem)
    (field >>> 1) = (body.getD pos 0#8).toNat ∧
    field < 512 ∧ lo <<< rem < 512 ∧ ((m1 >>> k) <<< k) ≤ m1 := by
  have hw0 : 0 < w := by omega
  have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  set q := (9 * pos) / w
  set r := (9 * pos) % w
  set rem := w - r
  set k := 9 - rem
  set buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r
  set m1 := m0 (x + 1 + q + 1) &&& (2 ^ w - 1)
  set lo := m1 - ((m1 >>> k) <<< k)
  set field := buf ||| (lo <<< rem)
  have hle_m1 : ((m1 >>> k) <<< k) ≤ m1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have hlo_eq : lo = m1 % 2 ^ k := by
    dsimp only [lo]
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  have hlo_lt : lo < 2 ^ k := by rw [hlo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlo_sh : lo <<< rem < 512 := by
    rw [Nat.shiftLeft_eq]
    calc lo * 2 ^ rem < 2 ^ k * 2 ^ rem := Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.two_pow_pos _)
      _ = 2 ^ 9 := by rw [← Nat.pow_add]; congr 1; omega
      _ = 512 := by norm_num
  have hbuf_lt : buf < 2 ^ rem := by
    dsimp only [buf]
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show r + rem = w by omega, and_two_pow_sub_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hbuf_512 : buf < 512 :=
    lt_of_lt_of_le hbuf_lt (by
      calc 2 ^ rem ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 512 := by norm_num)
  have hfield_lt : field < 512 := Nat.or_lt_two_pow (n := 9) hbuf_512 hlo_sh
  have hfield_eq : field = 1 + 2 * (body.getD pos 0#8).toNat := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht9 : t < 9
    · rw [← sb_byte_at hw0 hBlob hpos ht9]
      dsimp only [field]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hdiv : q * w + r = 9 * pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
      by_cases htr : t < rem
      · have hn : ¬ (t ≥ rem) := by omega
        simp only [hn, decide_false, Bool.false_and, Bool.or_false]
        dsimp only [buf]
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        have hrt : r + t < w := by omega
        simp only [hrt, decide_true, Bool.and_true]
        obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + t) (q := q) (r := r + t)
          hw0 hrt (by omega)
        unfold sb; rw [hd1, hd2]
      · have hge : t ≥ rem := by omega
        have hbuf_f : buf.testBit t = false := testBit_false_of_lt_pow hbuf_lt hge
        rw [hbuf_f, Bool.false_or]
        simp only [hge, decide_true, Bool.true_and]
        rw [hlo_eq, Nat.testBit_mod_two_pow]
        have htk : t - rem < k := by omega
        simp only [htk, decide_true, Bool.true_and]
        dsimp only [m1]
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        have htkw : t - rem < w := by omega
        simp only [htkw, decide_true, Bool.and_true]
        obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + t) (q := q + 1) (r := t - rem)
          hw0 htkw (by rw [Nat.add_mul]; omega)
        unfold sb; rw [hd1, hd2, ← Nat.add_assoc]
    · have hb_lt : 1 + 2 * (body.getD pos 0#8).toNat < 512 := by
        have := (body.getD pos 0#8).isLt; omega
      have hpow : 512 ≤ 2 ^ t := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hfield_lt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb_lt hpow)]
  refine ⟨?_, hfield_lt, hlo_sh, hle_m1⟩
  change field >>> 1 = (body.getD pos 0#8).toNat
  rw [hfield_eq, Nat.shiftRight_eq_div_pow]; omega

private theorem w_add_9_fits {w : Nat} (hw : 64 ≤ w) {rem : Nat} (hrem : rem ≤ 9) :
    Fits w (w + rem) := by
  unfold Fits
  have h1 : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
  have h2 : 10 < 2 ^ (w - 1) :=
    lt_of_lt_of_le (by decide : 10 < 2 ^ 63) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
    omega
  omega

private theorem shiftRight_add_eq (a m n : Nat) : (a >>> m) >>> n = a >>> (m + n) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem readByte_det (o : Nat) (hb : BlockAt p o (readByteBlock o))
    {hb0 hp x pos : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hfit : Fits w (hp + 9 * body.length + 200)) :
    ∃ g, DetB (spec := spec) w M p o 26
      (fun c => c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rPos = pos ∧ SmBufSync w x m0 pos c ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      g
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs rPos = pos + 1 ∧
        c'.data.regs t1 = (body.getD pos 0#8).toNat ∧
        SmRegKeep c c' ∧ SmBufSync w x m0 (pos + 1) c')
      (if 9 < w - (9 * pos) % w then 10 else 20) := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  have hdiv_pos := Nat.div_add_mod (9 * pos) w
  have hPre3 : BlockAt p o [.const t3 1, .bin .add rPos rPos t3, .const t2 9] := hb.left
  have hIteB : BlockAt p (o + 3) (iteCode (.lt t2 rRem) slowReadCode fastReadCode (o + 3)) := hb.right
  refine det_param _
    (fun c => (c.queries, c.data.mem, c.data.regs))
    (fun ⟨q0, m, rs⟩ c =>
      c.queries = q0 ∧ c.data.mem = m ∧ c.data.regs = rs ∧
      rs rW = w ∧ rs rMask = 2 ^ w - 1 ∧ rs rPos = pos ∧
      SmBufSync w x m0 pos c ∧ (∀ addr, addr < hp → m addr = m0 addr))
    _ (fun c ⟨hW, hM, hP, hB, hm⟩ => ⟨rfl, rfl, rfl, hW, hM, hP, hB, hm⟩) (fun ⟨q0, m, rs⟩ => ?_)
  let KeepRS (c : RAMCfg numRegs) : Prop :=
    c.data.regs regHp = rs regHp ∧ c.data.regs regFp = rs regFp ∧ c.data.regs rW = rs rW ∧
    c.data.regs rMask = rs rMask ∧ c.data.regs rEnd = rs rEnd ∧ c.data.regs rDepth = rs rDepth ∧
    c.data.regs rMode = rs rMode ∧ c.data.regs rAcc = rs rAcc ∧ c.data.regs rShift = rs rShift
  have keep_av : ∀ {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}, KeepRS c →
      AvoidRegs [regHp, regFp, rW, rMask, rEnd, rDepth, rMode, rAcc, rShift] code = true → KeepRS (execs code c) :=
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hav =>
      let hr := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rDepth, rMode, rAcc, rShift] _ _ hav
      ⟨(hr regHp (by decide)).trans h1, (hr regFp (by decide)).trans h2, (hr rW (by decide)).trans h3,
       (hr rMask (by decide)).trans h4, (hr rEnd (by decide)).trans h5, (hr rDepth (by decide)).trans h6,
       (hr rMode (by decide)).trans h7, (hr rAcc (by decide)).trans h8, (hr rShift (by decide)).trans h9⟩
  let Mid (c1 : RAMCfg numRegs) : Prop :=
    c1.queries = q0 ∧ c1.data.mem = m ∧ c1.data.regs rW = w ∧ c1.data.regs rMask = 2 ^ w - 1 ∧
    c1.data.regs rPos = pos + 1 ∧ c1.data.regs t2 = 9 ∧ c1.data.regs t3 = 1 ∧
    KeepRS c1 ∧ SmBufSync w x m0 pos c1 ∧ (∀ addr, addr < hp → m addr = m0 addr)
  let Post1 (c' : RAMCfg numRegs) : Prop :=
    c'.queries = q0 ∧ c'.data.mem = m ∧ c'.data.regs rPos = pos + 1 ∧
    c'.data.regs t1 = (body.getD pos 0#8).toNat ∧ KeepRS c' ∧ SmBufSync w x m0 (pos + 1) c'
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.mem = m ∧ c.data.regs = rs ∧
    rs rW = w ∧ rs rMask = 2 ^ w - 1 ∧ rs rPos = pos ∧
    SmBufSync w x m0 pos c ∧ (∀ addr, addr < hp → m addr = m0 addr)
  have hPreDet : DetB (spec := spec) w M p o 3 Pre0 (execs [.const t3 1, .bin .add rPos rPos t3, .const t2 9])
      (fun _ c1 => Mid c1) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hPre3).mono'
      (fun _ ⟨_, _, hrs, _, _, hP, _, _⟩ => by
        det_simp [hrs, hP]; exact ⟨fits_64 hw (by decide), fits_mono hfit (by omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hq, hm, hrs, hW, hM, hP, hB, hlow⟩ _ => by
        have hK : KeepRS _ := ⟨congrFun hrs _, congrFun hrs _, congrFun hrs _, congrFun hrs _,
          congrFun hrs _, congrFun hrs _, congrFun hrs _, congrFun hrs _, congrFun hrs _⟩
        have hK' := keep_av (code := [.const t3 1, .bin .add rPos rPos t3, .const t2 9]) hK (by rfl)
        exact ⟨by simp [hq], hm, hK'.2.2.1.trans hW, hK'.2.2.2.1.trans hM,
          by det_simp [hrs, hP], rfl, rfl, hK', smBuf_avoid hB (by rfl), hlow⟩) le_rfl
  have hIte : ∃ g, DetB (spec := spec) w M p (o + 3) (15 + 2 + 6) Mid g (fun _ c' => Post1 c')
      (if 9 < w - (9 * pos) % w then 6 + 1 else 15 + 2) :=
    ite1Branch (spec := spec) (M := M) (PreT := Mid) (PreE := Mid) (9 < w - (9 * pos) % w) hIteB (fun _ _ h => h)
      (fun hf _ _ ⟨_, _, _, _, _, ht2, _, _, ⟨_, _, hRem⟩, _⟩ => by simp [condHolds, ht2, hRem, hf])
      (fun hf _ _ ⟨_, _, _, _, _, ht2, _, _, ⟨_, _, hRem⟩, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hRem]; exact hf)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun hfast => by
        obtain ⟨hb_eq, hsub_le⟩ := fast_extract_byte hw hBlob hpos hfast
        obtain ⟨hdq, hdr⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w)
          (r := (9 * pos) % w + 9) hw0 (by omega) (by rw [Nat.mul_comm] at hdiv_pos ⊢; omega)
        refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) fastReadCode
          (o + 3 + 15 + 2) (ite_then_block hIteB)).mono'
          (fun _ ⟨_, _, _, _, _, ht2, ht3, _, ⟨_, hBuf, hRem⟩, _⟩ => by
            have hbuf_lt : ((m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w)) < 2 ^ w := by
              rw [Nat.shiftRight_eq_div_pow]; refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
              rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
            det_simp [fastReadCode, ht2, ht3, hBuf, hRem]
            exact ⟨fits_mono hbuf_lt (Nat.shiftRight_le _ _), fits_mono hbuf_lt (Nat.shiftRight_le _ _),
              fits_64 hw (by decide), fits_mono hbuf_lt (le_trans hsub_le (Nat.shiftRight_le _ _)),
              fits_mono hbuf_lt (le_trans (Nat.sub_le _ _) (Nat.shiftRight_le _ _)),
              fits_mono Nat.lt_two_pow_self (by omega)⟩)
          (fun _ _ ⟨hq, hm, _, _, hP, ht2, ht3, hkeep, ⟨hPtr, hBuf, hRem⟩, _⟩ _ =>
            ⟨by simp [fastReadCode, hq], hm,
             (execs_avoidRegs [rPos] fastReadCode _ (by rfl) rPos (by decide)).trans hP,
             by det_simp [fastReadCode, ht2, ht3, hBuf]; exact hb_eq,
             keep_av hkeep (by rfl),
             ⟨by rw [hdq]; exact (execs_avoidRegs [rPtr] fastReadCode _ (by rfl) rPtr (by decide)).trans hPtr,
              by det_simp [fastReadCode, ht2, hBuf]; rw [hdq, hdr, shiftRight_add_eq],
              by det_simp [fastReadCode, ht2, hRem]; rw [hdr]; omega⟩⟩) le_rfl⟩)
      (fun hfast => by
        have hslow : w - (9 * pos) % w ≤ 9 := by omega
        obtain ⟨hb_eq, hfield_lt, hlo_sh, hle_m1⟩ := slow_extract_byte hw hBlob hpos hslow
        have hdiv_comm : (9 * pos) / w * w + (9 * pos) % w = 9 * pos := by rw [Nat.mul_comm]; exact hdiv_pos
        obtain ⟨hdq, hdr⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w + 1)
          (r := 9 - (w - (9 * pos) % w)) hw0 (by omega) (by rw [Nat.add_mul]; omega)
        have hptr_hp : x + 1 + (9 * pos) / w + 1 < hp := by
          have : (9 * (pos + 1)) / w ≤ (9 * body.length) / w := Nat.div_le_div_right (by omega); omega
        refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) slowReadCode
          (o + 3 + 1) (ite_else_block hIteB)).mono'
          (fun c1 ⟨_, hm, hW, hM, _, ht2, ht3, _, ⟨hPtr, hBuf, hRem⟩, hlow⟩ => by
            have hm1_eq : c1.data.mem (x + 1 + (9 * pos) / w + 1) = m0 (x + 1 + (9 * pos) / w + 1) := by
              rw [hm]; exact hlow _ hptr_hp
            have hm1_lt : (m0 (x + 1 + (9 * pos) / w + 1) &&& (2 ^ w - 1)) < 2 ^ w := by
              rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
            have h512 : (512 : Nat) < 2 ^ 64 := by decide
            have hf_field := fits_64 hw (lt_trans hfield_lt h512)
            det_simp [slowReadCode, hW, hM, ht2, ht3, hPtr, hBuf, hRem, hm1_eq]
            exact ⟨hm1_lt, fits_mono hfit (by omega), fits_64 hw (by omega),
              fits_mono hm1_lt (Nat.shiftRight_le _ _), fits_mono hm1_lt hle_m1,
              fits_mono hm1_lt (Nat.sub_le _ _), fits_64 hw (lt_trans hlo_sh h512), hf_field,
              fits_64 hw (by decide), w_add_9_fits hw hslow, fits_mono Nat.lt_two_pow_self (by omega),
              fits_64 hw (by decide), fits_mono hf_field (Nat.shiftRight_le _ _)⟩)
          (fun c1 _ ⟨hq, hm, hW, hM, hP, ht2, ht3, hkeep, ⟨hPtr, hBuf, hRem⟩, hlow⟩ _ => by
            have hm1_eq : c1.data.mem (x + 1 + (9 * pos) / w + 1) = m0 (x + 1 + (9 * pos) / w + 1) := by
              rw [hm]; exact hlow _ hptr_hp
            exact ⟨by simp [slowReadCode, hq], hm,
              (execs_avoidRegs [rPos] slowReadCode _ (by rfl) rPos (by decide)).trans hP,
              by det_simp [slowReadCode, hM, ht2, ht3, hPtr, hBuf, hRem, hm1_eq]; exact hb_eq,
              keep_av hkeep (by rfl),
              ⟨by det_simp [slowReadCode, ht3, hPtr]; rw [hdq]; omega,
               by det_simp [slowReadCode, hM, ht2, hPtr, hRem, hm1_eq]; rw [hdq, hdr, ← Nat.add_assoc],
               by det_simp [slowReadCode, hW, hRem]; rw [hdr]; omega⟩⟩) le_rfl⟩)
  obtain ⟨gIte, hIteDet⟩ := hIte
  exact ⟨_, (det_seq hPreDet hIteDet (fun _ _ _ h => h)).mono' (fun _ h => h)
    (fun _ _ ⟨hq, hm, hrs, _⟩ ⟨_, hq', hm', hP', ht1', hk, hB'⟩ _ =>
      ⟨hq'.trans hq.symm, hm'.trans hm.symm, hP', ht1', by simp only [SmRegKeep, hrs]; exact hk, hB'⟩)
    (by split_ifs <;> omega)⟩

/-! ### `iteCode` block projections, `smSync_state_det`, `skipNonEnd_det`, and `valDisp_det` -/

theorem cons_head {i : RAMInstr numRegs} {is : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (i :: is)) : BlockAt p o [i] := by
  have hb' : BlockAt p o ([i] ++ is) := hb
  exact hb'.left

theorem cons_tail {i : RAMInstr numRegs} {is : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (i :: is)) : BlockAt p (o + 1) is := by
  have hb' : BlockAt p o ([i] ++ is) := hb
  exact hb'.right

theorem block_reoff {o1 o2 : Nat} {l : List (RAMInstr numRegs)} (heq : o1 = o2)
    (hb : BlockAt p o1 l) : BlockAt p o2 l :=
  heq ▸ hb

theorem smCore_of_keep {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    {c c' : RAMCfg numRegs} {pos' : Nat}
    (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hpos : c'.data.regs rPos = pos') (hk : SmRegKeep c c') :
    SmCoreInv w fp hp x endPos ver q0 m0 { s with pos := pos' } c' := by
  obtain ⟨hq0, hH, hF, hW, hM, hE, _, hD, hMode, hAcc, hSh, hrest⟩ := hc
  obtain ⟨kH, kF, kW, kM, kE, kD, kMode, kAcc, kSh⟩ := hk
  refine ⟨by rw [hq, hq0], by rw [kH, hH], by rw [kF, hF], by rw [kW, hW], by rw [kM, hM],
    by rw [kE, hE], hpos, by rw [kD, hD], by rw [kMode, hMode], by rw [kAcc, hAcc],
    by rw [kSh, hSh], ?_⟩
  rw [hm]; exact hrest

theorem smCore_of_keep_id {w fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {s : SmState}
    {c c' : RAMCfg numRegs}
    (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hpos : c'.data.regs rPos = c.data.regs rPos) (hk : SmRegKeep c c') :
    SmCoreInv w fp hp x endPos ver q0 m0 s c' := by
  obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hrest⟩ := hc
  obtain ⟨kH, kF, kW, kM, kE, kD, kMode, kAcc, kSh⟩ := hk
  refine ⟨by rw [hq, hq0], by rw [kH, hH], by rw [kF, hF], by rw [kW, hW], by rw [kM, hM],
    by rw [kE, hE], by rw [hpos, hP], by rw [kD, hD], by rw [kMode, hMode], by rw [kAcc, hAcc],
    by rw [kSh, hSh], ?_⟩
  rw [hm]; exact hrest

theorem smBufSync_of_eq {w x pos : Nat} {m0 : Nat → Nat} {c c' : RAMCfg numRegs}
    (hb : SmBufSync w x m0 pos c)
    (h1 : c'.data.regs rPtr = c.data.regs rPtr)
    (h2 : c'.data.regs rBuf = c.data.regs rBuf)
    (h3 : c'.data.regs rRem = c.data.regs rRem) :
    SmBufSync w x m0 pos c' :=
  ⟨by rw [h1]; exact hb.1, by rw [h2]; exact hb.2.1, by rw [h3]; exact hb.2.2⟩

theorem smSync_state_det (o : Nat) (hb : BlockAt p o smSyncCode)
    {hb0 fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)} (s : SmState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200)) (hpos : s.pos < body.length) :
    DetB (spec := spec) w M p o 15
      (SmCoreInv w fp hp x endPos ver q0 m0 s)
      (execs smSyncCode)
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 s c')
      15 := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hle_div : (9 * s.pos) / w ≤ (9 * body.length) / w := Nat.div_le_div_right (by omega)
  have hsrc : x + 1 + (9 * s.pos) / w < hp := by omega
  have hS := smSync_det (spec := spec) (M := M) o hb hp x s.pos m0 hw
    (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) hsrc
  refine hS.mono'
    (fun c hc => ⟨hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun c c' hc ⟨hq, hm, hP, hk, hB⟩ => ⟨smCore_of_keep hc hq hm hP hk, fun _ => hB⟩) le_rfl

private theorem sm_sub_rem {o : Nat} (hb : BlockAt p o [.bin .sub t3 rEnd rPos])
    {fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)} (s : SmState)
    (hfit : Fits w (hp + 9 * body.length + 200)) (hend : endPos < body.length)
    {Extra : RAMCfg numRegs → Prop} (hEx : ∀ c, Extra c → Extra (execs [.bin .sub t3 rEnd rPos] c)) :
    ∃ g, DetB (spec := spec) w M p o 1 (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s c ∧ Extra c) g
      (fun _ c' => SmCoreInv w fp hp x endPos ver q0 m0 s c' ∧ Extra c' ∧ c'.data.regs t3 = endPos - s.pos) 1 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ ⟨hc, _⟩ => by det_simp [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]; exact fits_mono hfit (by omega))
    (fun _ _ ⟨hc, hE⟩ _ => ⟨smCore_avoid hc (by rfl), hEx _ hE, by det_simp [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]⟩) le_rfl⟩

private theorem sm_add_pos_sync {o : Nat} (r : Fin numRegs)
    (hb : BlockAt p o ([.bin .add rPos rPos r] ++ smSyncCode))
    {hb0 fp hp x endPos ver q0 k : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)} (s : SmState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200)) (hk : s.pos + k < body.length) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s c ∧ c.data.regs r = k) g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 { s with pos := s.pos + k } c') 16 := by
  have hAdd : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s c ∧ c.data.regs r = k) g
      (fun _ c' => SmCoreInv w fp hp x endPos ver q0 m0 { s with pos := s.pos + k } c') 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ ⟨hc, hr⟩ => by det_simp [hc.2.2.2.2.2.2.1, hr]; exact fits_mono hfit (by omega))
      (fun _ _ ⟨hc, hr⟩ _ =>
        let hv := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rDepth, rMode, rAcc, rShift] [.bin .add rPos rPos r] _ (by rfl)
        smCore_of_keep hc (execs_queries _ _) rfl (by det_simp [hc.2.2.2.2.2.2.1, hr])
          ⟨hv regHp (by decide), hv regFp (by decide), hv rW (by decide), hv rMask (by decide),
           hv rEnd (by decide), hv rDepth (by decide), hv rMode (by decide), hv rAcc (by decide), hv rShift (by decide)⟩) le_rfl⟩
  exact seqEx hAdd ⟨_, smSync_state_det (spec := spec) (M := M) (o + 1) hb.right
    (fp := fp) (endPos := endPos) (ver := ver) (q0 := q0) { s with pos := s.pos + k } hw hBlob hfit hk⟩

theorem skipFixedBy_det (o : Nat) (hb : BlockAt p o (skipFixedBy o))
    {hb0 fp hp x endPos ver q0 k : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)} (s0 : SmState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hs0 : s0.pos ≤ endPos) (hk8 : k ≤ 8) :
    ∃ g, DetB (spec := spec) w M p o 25
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ c.data.regs t2 = k)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0
        (if endPos - s0.pos < k then smFail endPos s0 else { s0 with pos := s0.pos + k }) c')
      (if endPos - s0.pos < k then 8 else 19) := by
  have _ := hk8
  have hb' : BlockAt p o ([.bin .sub t3 rEnd rPos] ++
      iteCode (.lt t3 t2) ([.bin .add rPos rPos t2] ++ smSyncCode) smFailCode (o + 1)) := hb
  have hSubDet := sm_sub_rem (spec := spec) (M := M) (fp := fp) (x := x) (ver := ver) (q0 := q0) (m0 := m0)
    hb'.left s0 hfit hend (Extra := fun c => c.data.regs t2 = k) (fun _ h => by det_simp [h])
  exact seqIte1Le (spec := spec) (M := M) (endPos - s0.pos < k) hSubDet hb'.right
    (fun c pc' h => smStateInv_goto c pc' h)
    (fun hlt _ _ ⟨_, ht2, ht3⟩ => by simp [condHolds, ht3, ht2, hlt])
    (fun hlt _ _ ⟨_, ht2, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact hlt)
    (fun _ _ _ ⟨hc, _, _⟩ => smFailPre_of_core hc) (fun _ _ _ ⟨hc, ht2, _⟩ => And.intro hc ht2)
    (fun hlt => smFail_arm (spec := spec) (M := M) (ite_then_block hb'.right) hw (by rw [ite_eq_left hlt]))
    (fun hlt => detExMono (sm_add_pos_sync (spec := spec) (M := M) t2 (ite_else_block hb'.right) s0 hw hBlob hfit (by omega))
      (by simp) (fun _ h => h) (fun _ h => by rwa [ite_eq_right hlt]) le_rfl)

/-- Step bound of `skipNonEndDisp` on `wt ∈ {0, 1, 2, 3, 5}`. -/
@[expose] def skipNonEndTime (endPos p1 wt : Nat) : Nat :=
  if wt = 0 then 5
  else if wt = 2 then 9
  else if wt = 3 then 6
  else if wt = 5 then (if endPos - p1 < 4 then 19 else 30)
  else (if endPos - p1 < 8 then 20 else 31)

private theorem const_t2_det (o v : Nat) (hb : BlockAt p o [.const t2 v])
    (hw : 64 ≤ w) (hv : v < 64) {P : RAMCfg numRegs → Prop}
    (hpres : ∀ c, P c → P (exec (.const t2 v) c)) :
    DetB (spec := spec) w M p o 1 P (execs [.const t2 v])
      (fun _ c' => P c' ∧ c'.data.regs t2 = v) 1 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const t2 v] o hb).mono'
    (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (lt_trans hv (by decide)))
    (fun c _ hc _ => ⟨hpres c hc, by
      simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true]⟩)
    le_rfl

private theorem constIte1Branch (P : Prop) [Decidable P] (v : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o nTot tE tT : Nat}
    {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (.const t2 v :: iteCode cnd e t (o + 1)))
    (hw : 64 ≤ w) (hv : v < 64)
    (hpres : ∀ c, Pre c → Pre (exec (.const t2 v) c))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o + 1 + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o + 2) e.length PreE g (fun _ c' => Post c') tE)
    (hn : 1 + (e.length + 2 + t.length) = nTot := by simp; try omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre g (fun _ c' => Post c')
      (1 + if P then tT + 1 else tE + 2) := by
  have hC := const_t2_det (spec := spec) (M := M) o v (cons_head hb) hw hv hpres
  exact seqIte1 (spec := spec) (M := M) P ⟨_, hC⟩ (cons_tail hb) hPost
    (fun hP c hpc ⟨hPr, ht2⟩ => hcT hP c hpc hPr ht2)
    (fun hP c hpc ⟨hPr, ht2⟩ => hcF hP c hpc hPr ht2)
    (fun hP c hpc ⟨hPr, ht2⟩ => hPT hP c hpc hPr ht2)
    (fun hP c hpc ⟨hPr, ht2⟩ => hPE hP c hpc hPr ht2) hT hE rfl hn hPTg hPEg

private theorem constIte1Le (P : Prop) [Decidable P] (v : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o nTot tE tT tTot : Nat}
    {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (.const t2 v :: iteCode cnd e t (o + 1)))
    (hw : 64 ≤ w) (hv : v < 64)
    (hpres : ∀ c, Pre c → Pre (exec (.const t2 v) c))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hcT : P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → condHolds c cnd = true)
    (hcF : ¬P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → condHolds c cnd = false)
    (hPT : P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → PreT c)
    (hPE : ¬P → ∀ c, c.pc = o + 1 → Pre c → c.data.regs t2 = v → PreE c)
    (hT : P → ∃ g, DetB (spec := spec) w M p (o + 1 + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬P → ∃ g, DetB (spec := spec) w M p (o + 2) e.length PreE g (fun _ c' => Post c') tE)
    (hn : 1 + (e.length + 2 + t.length) = nTot := by simp; try omega)
    (ht : (1 + if P then tT + 1 else tE + 2) ≤ tTot := by simp; split_ifs <;> omega)
    (hPTg : ∀ c pc', PreT c → PreT (goto c pc') := by intro _ _ h; exact h)
    (hPEg : ∀ c pc', PreE c → PreE (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o nTot Pre g (fun _ c' => Post c') tTot :=
  detExMono (constIte1Branch P v hb hw hv hpres hPost hcT hcF hPT hPE hT hE hn hPTg hPEg)
    rfl (fun _ h => h) (fun _ h => h) ht

private theorem smCore_exec_const_t2 {w fp hp x endPos ver q0 v : Nat} {m0 : Nat → Nat}
    {s : SmState} {c : RAMCfg numRegs} (hc : SmCoreInv w fp hp x endPos ver q0 m0 s c) :
    SmCoreInv w fp hp x endPos ver q0 m0 s (exec (.const t2 v) c) :=
  smCore_of_keep hc rfl rfl hc.2.2.2.2.2.2.1
    (by simp +decide only [SmRegKeep, exec, set_regs, Function.update_apply, ite_false, and_self])

private theorem smBuf_exec_const_t2 {w x pos v : Nat} {m0 : Nat → Nat} {c : RAMCfg numRegs}
    (hb : SmBufSync w x m0 pos c) : SmBufSync w x m0 pos (exec (.const t2 v) c) :=
  smBufSync_of_eq hb rfl rfl rfl

theorem skipNonEnd_det (o : Nat) (hb : BlockAt p o (skipNonEndDisp o))
    {hb0 fp hp x endPos ver q0 tag wt : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s0 : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hs0_pos : s0.pos ≤ endPos)
    (_hs0_mode : s0.mode = 0) (hs0_acc : s0.acc = 0)
    (hs0_depth : s0.depth < 100) (hs0_stk : s0.stk.length = s0.depth)
    (hwt : wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5) :
    ∃ g, DetB (spec := spec) w M p o 70
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
        c.data.regs t1 = tag ∧ c.data.regs t3 = wt)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0
        (smSkipNonEnd endPos s0.pos tag wt s0) c')
      (skipNonEndTime endPos s0.pos wt) := by
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
    c.data.regs t1 = tag ∧ c.data.regs t3 = wt
  let Post (c' : RAMCfg numRegs) : Prop :=
    SmStateInv w fp hp x endPos ver q0 m0 (smSkipNonEnd endPos s0.pos tag wt s0) c'
  have hpres : ∀ v c, Pre0 c → Pre0 (exec (.const t2 v) c) := fun _ _ ⟨hc, hB, ht1, ht3⟩ =>
    ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1, ht3⟩
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  exact constIte1Le (spec := spec) (M := M) (wt = 3) 3 hb hw (by decide) (hpres 3) hPost
    (fun h3 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp [condHolds, ht3, ht2, h3])
    (fun h3 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h3)
    (fun _ _ _ h _ => h) (fun _ _ _ h _ => h)
    (fun h3 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pushGroupCode
        (o + 1 + 63 + 2) (ite_then_block (cons_tail hb))).mono'
      (fun _ ⟨hc, _, _, _⟩ => by
        det_simp [pushGroupCode, hc.2.1, hc.2.2.2.2.2.2.2.1]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by omega), fits_mono hfit (by omega)⟩)
      (fun _ _ ⟨hc, hB, ht1, _⟩ _ => by
        subst h3
        obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hlow, herr, h101, h126,
          h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, hstk⟩ := hc
        refine ⟨?_, fun _ => smBuf_avoid hB (by rfl)⟩
        det_simp [SmCoreInv, smSkipNonEnd, pushGroupCode, execs_queries,
          hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, ht1]
        repeat' apply And.intro
        all_goals first
          | (intro a ha; rw [ite_eq_right (by omega)]; exact hlow a ha)
          | (intro j hj1 hj2; by_cases hjeq : j = s0.depth + 1
             · subst hjeq; simp
             · rw [ite_eq_right (by omega), hstk j hj1 (by omega),
                 show s0.depth + 1 - j = (s0.depth - j) + 1 by omega, List.getD_cons_succ])
          | (rwa [ite_eq_right (by omega)])) le_rfl⟩)
    (fun h3 => by
      have hScalB : BlockAt p (o + 2) (skipScalarDisp (o + 2)) := ite_else_block (cons_tail hb)
      exact ite1 (spec := spec) (M := M) (wt = 0) hScalB hPost
        (fun h0 _ _ ⟨hc, _, _, ht3⟩ => by simp [condHolds, ht3, hc.2.2.2.2.2.2.2.2.2.1, hs0_acc, h0])
        (fun h0 _ _ ⟨hc, _, _, ht3⟩ => by
          simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hc.2.2.2.2.2.2.2.2.2.1, hs0_acc]; exact h0)
        (fun _ _ _ h => h) (fun _ _ _ h => h)
        (fun h0 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rMode 1]
            (o + 2 + 60 + 2) (ite_then_block hScalB)).mono'
          (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
          (fun _ _ ⟨hc, hB, _, _⟩ _ => by
            subst h0; exact ⟨smCore_setMode hc (by rfl) rfl rfl, fun _ => smBuf_avoid hB (by rfl)⟩) le_rfl⟩)
        (fun h0 => by
          have hElse0B : BlockAt p (o + 3) (.const t2 2 :: iteCode (.eq t3 t2) (skipFixedDisp (o + 5))
              [.const t2 57, .bin .add rMode t2 t2] (o + 4)) := ite_else_block hScalB
          exact constIte1Branch (spec := spec) (M := M) (wt = 2) 2 hElse0B hw (by decide) (hpres 2) hPost
            (fun h2 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp [condHolds, ht3, ht2, h2])
            (fun h2 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h2)
            (fun _ _ _ h _ => h) (fun _ _ _ h _ => h)
            (fun h2 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
                [.const t2 57, .bin .add rMode t2 t2] (o + 4 + 55 + 2) (ite_then_block (cons_tail hElse0B))).mono'
              (fun _ _ => by det_simp []; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide)⟩)
              (fun _ _ ⟨hc, hB, _, _⟩ _ => by
                subst h2; exact ⟨smCore_setMode hc (by rfl) rfl (by det_simp [encMode]), fun _ => smBuf_avoid hB (by rfl)⟩) le_rfl⟩)
            (fun h2 => by
              have hFixB : BlockAt p (o + 5) (skipFixedDisp (o + 5)) := ite_else_block (cons_tail hElse0B)
              have mkSkip : ∀ {oA k} (hk8 : k ≤ 8) (hA : BlockAt p oA ([.const t2 k] ++ skipFixedBy (oA + 1)))
                  (heq : smSkipNonEnd endPos s0.pos tag wt s0 = if endPos - s0.pos < k then smFail endPos s0 else { s0 with pos := s0.pos + k }),
                  ∃ g, DetB (spec := spec) w M p oA 26 (SmCoreInv w fp hp x endPos ver q0 m0 s0) g (fun _ c' => Post c')
                    (1 + if endPos - s0.pos < k then 8 else 19) := fun hk8 hA heq =>
                detExMono (seqEx ⟨_, const_t2_det _ _ hA.left hw (by omega) (fun _ hc => smCore_exec_const_t2 hc)⟩
                  (skipFixedBy_det _ hA.right s0 hw hBlob hfit hend hs0_pos hk8))
                  (by simp) (fun _ h => h) (fun _ h => by simpa [Post, heq] using h) le_rfl
              exact constIte1Branch (spec := spec) (M := M) (wt = 5) 5 hFixB hw (by decide) (hpres 5) hPost
                (fun h5 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp [condHolds, ht3, ht2, h5])
                (fun h5 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h5)
                (fun _ _ _ ⟨hc, _, _, _⟩ _ => hc) (fun _ _ _ ⟨hc, _, _, _⟩ _ => hc)
                (fun h5 => mkSkip (by decide) (block_reoff (by simp) (ite_then_block (cons_tail hFixB))) (by subst h5; rfl))
                (fun h5 => mkSkip (by decide) (ite_else_block (cons_tail hFixB)) (by have h1 : wt = 1 := (by omega); subst h1; rfl)))))
    (ht := by
      rcases hwt with rfl | rfl | rfl | rfl | rfl <;>
        simp only [skipNonEndTime, pushGroupCode, List.length_cons, List.length_nil,
          Nat.reduceEqDiff, ↓reduceIte] <;> (try split_ifs) <;> omega)

/-- Step bound of `valDisp` on `1 ≤ mode ≤ 8`. -/
@[expose] def valDispTime (endPos p1 val mode : Nat) : Nat :=
  if mode < 4 then (if mode = 1 then 7 else 16)
  else if endPos - p1 < val then 11
  else if val = 0 then 15 else 32

theorem valDisp_det (o : Nat) (hb : BlockAt p o (valDisp o))
    {hb0 fp hp x endPos ver q0 p1 val : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hp1 : p1 ≤ endPos) (hdepth : s.depth ≤ 100)
    (hval : val < 2 ^ 64) (hmode1 : 1 ≤ s.mode) (hmode8 : s.mode ≤ 8) :
    let s1 := { s with pos := p1, acc := 0, shift := 0 }
    ∃ g, DetB (spec := spec) w M p o 52
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s1 c ∧ SmBufSync w x m0 p1 c ∧
        c.data.regs t1 = val)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 (smFinishVal endPos p1 val s) c')
      (valDispTime endPos p1 val s.mode) := by
  intro s1
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 s1 c ∧ SmBufSync w x m0 p1 c ∧ c.data.regs t1 = val
  let Post (c' : RAMCfg numRegs) : Prop :=
    SmStateInv w fp hp x endPos ver q0 m0 (smFinishVal endPos p1 val s) c'
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  have h104Det := sm_double_t2 (spec := spec) (M := M) hb.left hw (by decide) (P := Pre0)
    (fun _ ⟨hc, hB, ht1⟩ => ⟨smCore_avoid hc (by rfl), smBuf_avoid hB (by rfl), by det_simp [ht1]⟩)
  have hIteB := hb.right
  exact seqIte1Le (spec := spec) (M := M) (¬ s.mode < 4) h104Det hIteB hPost
    (fun hm4 _ _ ⟨⟨hc, _, _⟩, ht2⟩ => by
      have hm48 : s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 := by omega
      have hgt : 104 < encMode s.mode := by rcases hm48 with h | h | h | h | h <;> simp [h, encMode]
      simp [condHolds, ht2, hc.2.2.2.2.2.2.2.2.1, s1, hgt])
    (fun hm4 _ _ ⟨⟨hc, _, _⟩, ht2⟩ => by
      have hm123 : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 := by omega
      have hle : ¬ 104 < encMode s.mode := by rcases hm123 with h | h | h <;> simp [h, encMode]
      simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, hc.2.2.2.2.2.2.2.2.1]; exact hle)
    (fun _ _ _ ⟨h, _⟩ => h) (fun _ _ _ ⟨h, _⟩ => h)
    (fun hm4 => by
      have hm48 : s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 := by omega
      have henc_gt : 104 < encMode s.mode := by rcases hm48 with h | h | h | h | h <;> simp [h, encMode]
      have henc_le123 : encMode s.mode ≤ 123 := by rcases hm48 with h | h | h | h | h <;> simp [h, encMode]
      have hLenB : BlockAt p (o + 17) (valLenDisp (o + 17)) := block_reoff (by simp) (ite_then_block hIteB)
      have hSubDet : ∃ g, DetB (spec := spec) w M p (o + 17) 1 Pre0 g
          (fun _ c' => Pre0 c' ∧ c'.data.regs t3 = endPos - p1) 1 :=
        detExMono (sm_sub_rem (spec := spec) (M := M) (fp := fp) (x := x) (ver := ver) (q0 := q0) (m0 := m0)
          (cons_head hLenB) s1 hfit hend
          (Extra := fun c => SmBufSync w x m0 p1 c ∧ c.data.regs t1 = val)
          (fun _ ⟨hB, ht1⟩ => ⟨smBuf_avoid hB (by rfl), by det_simp [ht1]⟩))
          rfl (fun _ h => h) (fun _ ⟨hc, ⟨hB, ht1⟩, ht3⟩ => ⟨⟨hc, hB, ht1⟩, ht3⟩) le_rfl
      have hIteL := cons_tail hLenB
      exact seqIte1 (spec := spec) (M := M) (endPos - p1 < val) hSubDet hIteL hPost
        (fun hlt _ _ ⟨⟨_, _, ht1⟩, ht3⟩ => by simp [condHolds, ht3, ht1, hlt])
        (fun hlt _ _ ⟨⟨_, _, ht1⟩, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht1]; exact hlt)
        (fun _ _ _ ⟨⟨hc, _, _⟩, _⟩ => smFailPre_of_core hc) (fun _ _ _ ⟨h, _⟩ => h)
        (fun hlt => smFail_arm (spec := spec) (M := M) (ite_then_block hIteL) hw (by
          unfold smFinishVal; dsimp only; rw [ite_eq_right hm4, ite_eq_left hlt]; rfl))
        (fun hlt => by
          have hStoreIteB : BlockAt p (o + 19)
              (valStoreSlice ++ iteCode (.eq t1 rMode) ([.bin .add rPos rPos t1] ++ smSyncCode) [] (o + 27)) :=
            ite_else_block hIteL
          let sStored : SmState :=
            let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
            if s.mode = 4 then s0
            else if s.mode = 5 then { s0 with rkOk := 1, rkPos := p1, rkLen := val }
            else if s.mode = 6 then { s0 with ctOk := 1, ctPos := p1, ctLen := val }
            else if s.mode = 7 then { s0 with pqPos := p1, pqLen := val }
            else { s0 with addrOk := 1, addrPos := p1, addrLen := val }
          have hFinEq : smFinishVal endPos p1 val s = { sStored with pos := p1 + val } := by
            rcases hm48 with hm | hm | hm | hm | hm <;> simp [smFinishVal, sStored, hm, hlt]
          have hS_pos : sStored.pos = p1 := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          have hS_mode : sStored.mode = 0 := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          have hS_depth : sStored.depth = s.depth := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          have hS_acc : sStored.acc = 0 := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          have hS_sh : sStored.shift = 0 := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          let StoredMid (c2 : RAMCfg numRegs) : Prop :=
            SmCoreInv w fp hp x endPos ver q0 m0 sStored c2 ∧ SmBufSync w x m0 p1 c2 ∧ c2.data.regs t1 = val
          have hStoreDet : ∃ g, DetB (spec := spec) w M p (o + 19) 8 Pre0 g (fun _ c2 => StoredMid c2) 8 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) valStoreSlice (o + 19) hStoreIteB.left).mono'
              (fun _ ⟨hc, _, _⟩ => by
                det_simp [valStoreSlice, hc.2.1, hc.2.2.2.2.2.2.2.2.1, s1]
                exact ⟨fits_mono hfit (by omega), fits_64 hw (by decide),
                  fits_mono hfit (by omega), fits_mono hfit (by omega), fits_64 hw (by decide)⟩)
              (fun c _ ⟨hc, hB, ht1⟩ _ => by
                dsimp only [SmCoreInv, s1] at hc
                obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hlow, herr, h101, h126,
                  h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, hstk⟩ := hc
                have hav := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift, t1] valStoreSlice c (by rfl)
                refine ⟨?_, smBuf_avoid hB (by rfl), (hav t1 (by decide)).trans ht1⟩
                set m' := Function.update (Function.update (Function.update c.data.mem
                  (hp + encMode s.mode) 1) (hp + encMode s.mode + 1) p1) (hp + encMode s.mode + 2) val
                have hm_eq : (execs valStoreSlice c).data.mem = m' := by
                  det_simp [valStoreSlice, hH, hMode, hP, ht1, m', Nat.add_assoc]
                have hne : ∀ a, a ≠ hp + encMode s.mode → a ≠ hp + encMode s.mode + 1 →
                    a ≠ hp + encMode s.mode + 2 → m' a = c.data.mem a :=
                  fun a h0 h1 h2 => by dsimp only [m']; simp only [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
                have hne' : ∀ k, k ≠ encMode s.mode → k ≠ encMode s.mode + 1 →
                    k ≠ encMode s.mode + 2 → m' (hp + k) = c.data.mem (hp + k) :=
                  fun k h0 h1 h2 => hne (hp + k) (by omega) (by omega) (by omega)
                have hm0 : m' (hp + encMode s.mode) = 1 := by dsimp only [m']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
                have hm1 : m' (hp + (encMode s.mode + 1)) = p1 := by dsimp only [m']; rw [← Nat.add_assoc]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
                have hm2 : m' (hp + (encMode s.mode + 2)) = val := by dsimp only [m']; rw [← Nat.add_assoc]; exact Function.update_self ..
                have henc108 : 108 ≤ encMode s.mode := by rcases hm48 with h | h | h | h | h <;> simp [h, encMode]
                have hS_err : sStored.err = s.err := by rcases hm48 with h | h | h | h | h <;> simp [sStored, h]
                have hS_ctrOk : sStored.ctrOk = s.ctrOk := by rcases hm48 with h | h | h | h | h <;> simp [sStored, h]
                have hS_ctrVal : sStored.ctrVal = s.ctrVal := by rcases hm48 with h | h | h | h | h <;> simp [sStored, h]
                have hS_prevVal : sStored.prevVal = s.prevVal := by rcases hm48 with h | h | h | h | h <;> simp [sStored, h]
                have hS_stk : sStored.stk = s.stk := by rcases hm48 with h | h | h | h | h <;> simp [sStored, h]
                refine ⟨by simp [valStoreSlice, hq0], (hav regHp (by decide)).trans hH,
                  (hav regFp (by decide)).trans hF, (hav rW (by decide)).trans hW,
                  (hav rMask (by decide)).trans hM, (hav rEnd (by decide)).trans hE,
                  by rw [hS_pos]; exact (hav rPos (by decide)).trans hP,
                  by rw [hS_depth]; exact (hav rDepth (by decide)).trans hD,
                  by rw [hS_mode]; det_simp [valStoreSlice, encMode],
                  by rw [hS_acc]; exact (hav rAcc (by decide)).trans hAcc,
                  by rw [hS_sh]; exact (hav rShift (by decide)).trans hSh, ?_⟩
                rw [hm_eq]
                refine ⟨fun a ha => (hne a (by omega) (by omega) (by omega)).trans (hlow a ha),
                  by rw [hS_err, hne hp (by omega) (by omega) (by omega)]; exact herr,
                  by rw [hne' 101 (by omega) (by omega) (by omega)]; exact h101,
                  by rw [hne' 126 (by omega) (by omega) (by omega)]; exact h126,
                  by rw [hS_ctrOk, hne' 102 (by omega) (by omega) (by omega)]; exact h102,
                  by rw [hS_ctrVal, hne' 103 (by omega) (by omega) (by omega)]; exact h103,
                  by rw [hS_prevVal, hne' 105 (by omega) (by omega) (by omega)]; exact h105, ?_⟩
                have hstk' : ∀ j, 1 ≤ j → j ≤ s.depth → m' (hp + j) = s.stk.getD (s.depth - j) 0 :=
                  fun j hj1 hj2 => (hne' j (by omega) (by omega) (by omega)).trans (hstk j hj1 hj2)
                rcases hm48 with hm | hm | hm | hm | hm <;>
                · simp only [sStored, hm, encMode, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hm0 hm1 hm2 hne' ⊢
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstk'⟩ <;>
                    first | exact hm0 | exact hm1 | exact hm2 |
                      exact (hne' _ (by decide) (by decide) (by decide)).trans (by assumption)) le_rfl⟩
          exact seqIte1 (spec := spec) (M := M) (val = 0) hStoreDet hStoreIteB.right hPost
            (fun hv0 _ _ ⟨hc, _, ht1⟩ => by simp [condHolds, ht1, hc.2.2.2.2.2.2.2.2.1, hS_mode, encMode, hv0])
            (fun hv0 _ _ ⟨hc, _, ht1⟩ => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [ht1, hc.2.2.2.2.2.2.2.2.1, hS_mode, encMode]; exact hv0)
            (fun _ _ _ h => h) (fun _ _ _ ⟨hc, _, ht1⟩ => And.intro hc ht1)
            (fun hv0 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) []
                (o + 27 + 16 + 2) (ite_then_block hStoreIteB.right)).mono'
              (fun _ _ => trivial)
              (fun _ _ ⟨hc, hB, _⟩ _ => by
                subst hv0; rw [hFinEq, Nat.add_zero]
                have hs_id : { sStored with pos := p1 } = sStored := by
                  rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
                rw [hs_id]; exact ⟨hc, fun _ => by rw [hS_pos]; exact hB⟩) le_rfl⟩)
            (fun _ => detExMono (sm_add_pos_sync (spec := spec) (M := M) t1 (ite_else_block hStoreIteB.right) sStored hw hBlob hfit (by omega))
              (by simp) (fun _ h => h) (fun _ h => by rwa [hFinEq, ← hS_pos]) le_rfl)))
    (fun hm4 => by
      have hm123 : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 := by omega
      have hScalB : BlockAt p (o + 3) (valScalarDisp (o + 3)) := ite_else_block hIteB
      exact constIte1Branch (spec := spec) (M := M) (s.mode = 1) 1 hScalB hw (by decide)
        (fun _ ⟨hc, hB, ht1⟩ => ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1⟩) hPost
        (fun hm1 _ _ ⟨hc, _, _⟩ ht2 => by simp [condHolds, hc.2.2.2.2.2.2.2.2.1, ht2, s1, hm1, encMode])
        (fun hm1 _ _ ⟨hc, _, _⟩ ht2 => by
          have hm23 : s.mode = 2 ∨ s.mode = 3 := by omega
          rcases hm23 with h | h <;> simp [condHolds, hc.2.2.2.2.2.2.2.2.1, ht2, s1, h, encMode])
        (fun _ _ _ h _ => h) (fun _ _ _ h ht2 => And.intro h ht2)
        (fun hm1 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rMode 0]
            (o + 4 + 9 + 2) (ite_then_block (cons_tail hScalB))).mono'
          (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
          (fun _ _ ⟨hc, hB, _⟩ _ => by
            have hf : smFinishVal endPos p1 val s = { s1 with mode := 0 } := by simp [smFinishVal, hm1, s1]
            rw [hf]; exact ⟨smCore_setMode hc (by rfl) rfl rfl, fun _ => smBuf_avoid hB (by rfl)⟩) le_rfl⟩)
        (fun hm1 => by
          have hm23 : s.mode = 2 ∨ s.mode = 3 := by omega
          have hsh32 : (1 : Nat) <<< 32 = 2 ^ 32 := Nat.one_shiftLeft 32
          have hand_mod : val &&& (2 ^ 32 - 1) = val % 2 ^ 32 := and_two_pow_sub_one val 32
          have hrm_le : encMode s.mode ≤ 104 := by rcases hm23 with h | h <;> simp [h, encMode]
          refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) valU32Code
              (o + 5) (ite_else_block (cons_tail hScalB))).mono'
            (fun _ ⟨⟨hc, _, ht1⟩, ht2⟩ => by
              have hand_le : val &&& (2 ^ 32 - 1) < 2 ^ 64 := by
                rw [hand_mod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
              det_simp [valU32Code, hc.2.1, hc.2.2.2.2.2.2.2.2.1, ht1, ht2, s1]
              rw [hsh32]
              exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
                fits_64 hw hand_le, fits_mono hfit (by omega), fits_mono hfit (by omega), fits_64 hw (by decide)⟩)
            (fun c _ ⟨⟨hc, hB, ht1⟩, ht2⟩ _ => by
              dsimp only [SmCoreInv, s1] at hc
              obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hlow, herr, h101, h126,
                h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, hstk⟩ := hc
              have hav := execs_avoidRegs [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift] valU32Code c (by rfl)
              set m' := Function.update (Function.update c.data.mem (hp + encMode s.mode) 1)
                (hp + encMode s.mode + 1) (val % 2 ^ 32)
              have hm_eq : (execs valU32Code c).data.mem = m' := by
                det_simp [valU32Code, hH, hMode, ht1, ht2, hsh32, hand_mod, m', Nat.add_assoc]
              have hpos_out : (smFinishVal endPos p1 val s).pos = p1 := by rcases hm23 with h | h <;> simp [smFinishVal, h]
              have hd_out : (smFinishVal endPos p1 val s).depth = s.depth := by rcases hm23 with h | h <;> simp [smFinishVal, h]
              have hmode_out : (smFinishVal endPos p1 val s).mode = 0 := by rcases hm23 with h | h <;> simp [smFinishVal, h]
              have hacc_out : (smFinishVal endPos p1 val s).acc = 0 := by rcases hm23 with h | h <;> simp [smFinishVal, h]
              have hsh_out : (smFinishVal endPos p1 val s).shift = 0 := by rcases hm23 with h | h <;> simp [smFinishVal, h]
              refine ⟨⟨by simp [valU32Code, hq0], (hav regHp (by decide)).trans hH,
                (hav regFp (by decide)).trans hF, (hav rW (by decide)).trans hW,
                (hav rMask (by decide)).trans hM, (hav rEnd (by decide)).trans hE,
                by rw [hpos_out]; exact (hav rPos (by decide)).trans hP,
                by rw [hd_out]; exact (hav rDepth (by decide)).trans hD,
                by rw [hmode_out]; det_simp [valU32Code, encMode],
                by rw [hacc_out]; exact (hav rAcc (by decide)).trans hAcc,
                by rw [hsh_out]; exact (hav rShift (by decide)).trans hSh, ?_⟩,
                fun _ => by rw [hpos_out]; exact smBuf_avoid hB (by rfl)⟩
              rw [hm_eq]
              have hne : ∀ a, a ≠ hp + encMode s.mode → a ≠ hp + encMode s.mode + 1 → m' a = c.data.mem a :=
                fun a h0 h1 => by dsimp only [m']; rw [Function.update_of_ne h1, Function.update_of_ne h0]
              have hne' : ∀ k, k ≠ encMode s.mode → k ≠ encMode s.mode + 1 → m' (hp + k) = c.data.mem (hp + k) :=
                fun k h0 h1 => hne (hp + k) (by omega) (by omega)
              have hm0 : m' (hp + encMode s.mode) = 1 := by dsimp only [m']; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]
              have hm1 : m' (hp + (encMode s.mode + 1)) = val % 2 ^ 32 := by dsimp only [m']; rw [← Nat.add_assoc]; exact Function.update_self ..
              have henc102 : 102 ≤ encMode s.mode := by rcases hm23 with h | h <;> simp [h, encMode]
              have htail : ∀ k, 108 ≤ k → m' (hp + k) = c.data.mem (hp + k) := fun k hk => hne' k (by omega) (by omega)
              rcases hm23 with hm | hm <;>
              · simp only [smFinishVal, hm, encMode, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
                  Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at hm0 hm1 hne' ⊢
                refine ⟨fun a ha => (hne a (by omega) (by omega)).trans (hlow a ha),
                  (hne hp (by omega) (by omega)).trans herr,
                  (hne' 101 (by decide) (by decide)).trans h101, (htail 126 (by decide)).trans h126,
                  ?_, ?_, ?_, (htail 108 (by decide)).trans h108, (htail 109 (by decide)).trans h109,
                  (htail 110 (by decide)).trans h110, (htail 117 (by decide)).trans h117,
                  (htail 118 (by decide)).trans h118, (htail 119 (by decide)).trans h119,
                  (htail 121 (by decide)).trans h121, (htail 122 (by decide)).trans h122,
                  (htail 123 (by decide)).trans h123, (htail 124 (by decide)).trans h124,
                  (htail 125 (by decide)).trans h125,
                  fun j hj1 hj2 => (hne' j (by omega) (by omega)).trans (hstk j hj1 hj2)⟩ <;>
                  first | exact hm0 | exact hm1 | exact (hne' _ (by decide) (by decide)).trans (by assumption)) le_rfl⟩))
    (ht := by simp only [valDispTime, List.length_cons, List.length_nil, valU32Code]; split_ifs <;> omega)

/-! ### `topKeyDisp_det`, `innerKeyDisp_det`, and `keyDisp_det` -/

/-- Step bound of `keyDisp` on any `key < 2^64`. -/
@[expose] def keyDispTime (endPos p1 key : Nat) (s0 : SmState) : Nat :=
  if key < 8 then 9
  else if 0 < (key >>> 32) then 12
  else
    let wt := key &&& 7
    let tag := key >>> 3
    if 5 < wt then 18
    else if s0.depth = 0 then
      if 6 < tag then
        if wt = 4 then 23 else 18 + skipNonEndTime endPos p1 wt
      else if tag = 2 ∨ tag = 3 then
        if wt = 0 then 24 else 28
      else
        if wt = 2 then 27 else 30
    else
      if wt = 4 then
        if tag = s0.stk.headD 0 then 19 else 24
      else if s0.depth = 100 then 25
      else 18 + skipNonEndTime endPos p1 wt

private theorem wt_non4 {wt : Nat} (h6 : wt < 6) (h4 : wt ≠ 4) :
    wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5 := by
  interval_cases wt <;> simp_all

theorem topKeyDisp_det (o : Nat) (hb : BlockAt p o (topKeyDisp o))
    {hb0 fp hp x endPos ver q0 tag wt : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s0 : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hs0_pos : s0.pos ≤ endPos)
    (hs0_mode : s0.mode = 0) (hs0_acc : s0.acc = 0) (hs0_sh : s0.shift = 0)
    (hs0_depth : s0.depth = 0) (hs0_stk : s0.stk.length = s0.depth)
    (htag1 : 1 ≤ tag) (htag_lt : tag < 2 ^ 32) (hwt6 : wt < 6) :
    ∃ g, DetB (spec := spec) w M p o 112
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
        c.data.regs t1 = tag ∧ c.data.regs t3 = wt)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0
        (if 6 < tag then
          if wt = 4 then smFail endPos s0 else smSkipNonEnd endPos s0.pos tag wt s0
        else if tag = 2 ∨ tag = 3 then
          if wt = 0 then { s0 with mode := tag } else smFail endPos s0
        else
          if wt = 2 then { s0 with mode := tag + 2 + 2 * (2 - tag) } else smFail endPos s0) c')
      (if 6 < tag then
        if wt = 4 then 10 else 5 + skipNonEndTime endPos s0.pos wt
      else if tag = 2 ∨ tag = 3 then
        if wt = 0 then 11 else 15
      else
        if wt = 2 then 14 else 17) := by
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
    c.data.regs t1 = tag ∧ c.data.regs t3 = wt
  let sRes :=
    if 6 < tag then if wt = 4 then smFail endPos s0 else smSkipNonEnd endPos s0.pos tag wt s0
    else if tag = 2 ∨ tag = 3 then if wt = 0 then { s0 with mode := tag } else smFail endPos s0
    else if wt = 2 then { s0 with mode := tag + 2 + 2 * (2 - tag) } else smFail endPos s0
  let Post (c' : RAMCfg numRegs) : Prop := SmStateInv w fp hp x endPos ver q0 m0 sRes c'
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  have hpres : ∀ v c, Pre0 c → Pre0 (exec (.const t2 v) c) := fun _ _ ⟨hc, hB, ht1, ht3⟩ =>
    ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1, ht3⟩
  have hs0_id : { s0 with shift := s0.acc } = s0 := by
    cases s0; dsimp only at hs0_acc hs0_sh ⊢; rw [hs0_acc, hs0_sh]
  exact constIte1Le (spec := spec) (M := M) (6 < tag) 6 hb hw (by decide) (hpres 6) hPost
    (fun h6 _ _ ⟨_, _, ht1, _⟩ ht2 => by simp [condHolds, ht2, ht1, h6])
    (fun h6 _ _ ⟨_, _, ht1, _⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht1]; exact h6)
    (fun _ _ _ h _ => h) (fun _ _ _ h _ => h)
    (fun hgt6 => by
      have hUnkB : BlockAt p (o + 33) (.const t2 4 :: iteCode (.eq t3 t2) (skipNonEndDisp (o + 35)) smFailCode (o + 34)) :=
        block_reoff (by simp) (ite_then_block (cons_tail hb))
      exact constIte1Branch (spec := spec) (M := M) (wt = 4) 4 hUnkB hw (by decide) (hpres 4) hPost
        (fun h4 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp [condHolds, ht3, ht2, h4])
        (fun h4 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h4)
        (fun _ _ _ ⟨hc, _, _, _⟩ _ => smFailPre_of_core hc) (fun _ _ _ h _ => h)
        (fun h4 => smFail_arm (spec := spec) (M := M) (ite_then_block (cons_tail hUnkB)) hw (by simp only [hgt6, h4, ↓reduceIte]))
        (fun h4 => detExMono (skipNonEnd_det (spec := spec) (M := M) (o + 35) (ite_else_block (cons_tail hUnkB))
            s0 hw hBlob hfit hend hs0_pos hs0_mode hs0_acc (by omega) hs0_stk (wt_non4 hwt6 h4))
          rfl (fun _ h => h) (fun _ h => by simpa only [Post, sRes, hgt6, h4, ↓reduceIte] using h) le_rfl))
    (fun hgt6 => by
      have hKTB : BlockAt p (o + 2) (knownTagDisp (o + 2)) := ite_else_block (cons_tail hb)
      let MidKT (c1 : RAMCfg numRegs) : Prop :=
        SmCoreInv w fp hp x endPos ver q0 m0 { s0 with shift := tag >>> 1 } c1 ∧
        SmBufSync w x m0 s0.pos c1 ∧ c1.data.regs t1 = tag ∧ c1.data.regs t3 = wt ∧ c1.data.regs t2 = 1
      have hKTPre : ∃ g, DetB (spec := spec) w M p (o + 2) 2 Pre0 g (fun _ c1 => MidKT c1) 2 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [.const t2 1, .bin .shiftRight rShift t1 t2] (o + 2) hKTB.left).mono'
          (fun _ ⟨_, _, ht1, _⟩ => by
            det_simp [ht1]; exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))⟩)
          (fun _ _ ⟨hc, hB, ht1, ht3⟩ _ => by
            obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, _, hrest⟩ := hc
            exact ⟨⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, by det_simp [ht1], hrest⟩,
              smBuf_avoid hB (by rfl), by det_simp [ht1], by det_simp [ht3], rfl⟩) le_rfl⟩
      exact seqIte1 (spec := spec) (M := M) (tag = 2 ∨ tag = 3) hKTPre hKTB.right hPost
        (fun ht23 _ _ ⟨hc, _, _, _, ht2⟩ => by
          have hsh1 : tag >>> 1 = 1 := by rcases ht23 with rfl | rfl <;> decide
          simp [condHolds, hc.2.2.2.2.2.2.2.2.2.2.1, ht2, hsh1])
        (fun ht23 _ _ ⟨hc, _, _, _, ht2⟩ => by
          have htag1456 : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by omega
          have hsh_ne1 : tag >>> 1 ≠ 1 := by rcases htag1456 with rfl | rfl | rfl | rfl <;> decide
          simp only [condHolds, decide_eq_false_iff_not]; rw [hc.2.2.2.2.2.2.2.2.2.2.1, ht2]; exact hsh_ne1)
        (fun _ _ _ h => h) (fun _ _ _ h => h)
        (fun ht23 => by
          have hKU32B : BlockAt p (o + 20) (knownUint32Arm (o + 20)) := block_reoff (by simp) (ite_then_block hKTB.right)
          have hCopy : ∃ g, DetB (spec := spec) w M p (o + 20) 1 MidKT g (fun _ c2 => Pre0 c2) 1 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rShift rAcc] (o + 20) (cons_head hKU32B)).mono'
              (fun _ _ => ⟨trivial, trivial⟩)
              (fun _ _ ⟨hc, hB, ht1, ht3, _⟩ _ => by
                obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, _, hrest⟩ := hc
                refine ⟨?_, smBuf_avoid hB (by rfl), ht1, ht3⟩
                rw [← hs0_id]; exact ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, by det_simp [hAcc], hrest⟩) le_rfl⟩
          have hIteU := cons_tail hKU32B
          exact seqIte1 (spec := spec) (M := M) (wt = 0) hCopy hIteU hPost
            (fun h0 _ _ ⟨hc, _, _, ht3⟩ => by simp [condHolds, ht3, hc.2.2.2.2.2.2.2.2.2.1, hs0_acc, h0])
            (fun h0 _ _ ⟨hc, _, _, ht3⟩ => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, hc.2.2.2.2.2.2.2.2.2.1, hs0_acc]; exact h0)
            (fun _ _ _ h => h) (fun _ _ _ ⟨hc, _, _, _⟩ => smFailPre_of_core hc)
            (fun h0 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
                [.const t2 49, .bin .add rMode t1 t2, .bin .add rMode rMode rMode]
                (o + 21 + 6 + 2) (ite_then_block hIteU)).mono'
              (fun _ ⟨_, _, ht1, _⟩ => by
                det_simp [ht1]; rcases ht23 with rfl | rfl <;> exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide)⟩)
              (fun _ _ ⟨hc, hB, ht1, _⟩ _ => by
                simp only [hgt6, ht23, h0, ↓reduceIte]
                exact ⟨smCore_setMode hc (by rfl) rfl (by det_simp [ht1]; rcases ht23 with rfl | rfl <;> decide),
                  fun _ => smBuf_avoid hB (by rfl)⟩) le_rfl⟩)
            (fun h0 => smFail_arm (spec := spec) (M := M) (ite_else_block hIteU) hw (by simp only [hgt6, ht23, h0, ↓reduceIte])))
        (fun ht23 => by
          have htag1456 : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by omega
          have hKBB : BlockAt p (o + 5) (knownBytesArm (o + 5)) := ite_else_block hKTB.right
          have hCopy2 : ∃ g, DetB (spec := spec) w M p (o + 5) 2 MidKT g (fun _ c2 => Pre0 c2 ∧ c2.data.regs t2 = 2) 2 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rShift rAcc, .const t2 2] (o + 5) hKBB.left).mono'
              (fun _ _ => by det_simp []; exact fits_64 hw (by decide))
              (fun _ _ ⟨hc, hB, ht1, ht3, _⟩ _ => by
                obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, _, hrest⟩ := hc
                refine ⟨⟨?_, smBuf_avoid hB (by rfl), by det_simp [ht1], by det_simp [ht3]⟩, rfl⟩
                rw [← hs0_id]; exact ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, by det_simp [hAcc], hrest⟩) le_rfl⟩
          have hIteB2 := hKBB.right
          exact seqIte1 (spec := spec) (M := M) (wt = 2) hCopy2 hIteB2 hPost
            (fun h2 _ _ ⟨⟨_, _, _, ht3⟩, ht2⟩ => by simp [condHolds, ht3, ht2, h2])
            (fun h2 _ _ ⟨⟨_, _, _, ht3⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h2)
            (fun _ _ _ ⟨h, _⟩ => h) (fun _ _ _ ⟨⟨hc, _, _, _⟩, _⟩ => smFailPre_of_core hc)
            (fun h2 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
                [.const t2 35, .bin .add t3 t1 t2, .const t2 3, .bin .mul rMode t3 t2]
                (o + 7 + 6 + 2) (ite_then_block hIteB2)).mono'
              (fun _ ⟨_, _, ht1, _⟩ => by
                det_simp [ht1]; rcases htag1456 with rfl | rfl | rfl | rfl <;> and_intros <;> exact fits_64 hw (by decide))
              (fun _ _ ⟨hc, hB, ht1, _⟩ _ => by
                simp only [hgt6, ht23, h2, ↓reduceIte]
                exact ⟨smCore_setMode hc (by rfl) rfl (by det_simp [ht1]; rcases htag1456 with rfl | rfl | rfl | rfl <;> decide),
                  fun _ => smBuf_avoid hB (by rfl)⟩) le_rfl⟩)
            (fun h2 => smFail_arm (spec := spec) (M := M) (ite_else_block hIteB2) hw (by simp only [hgt6, ht23, h2, ↓reduceIte]))))

theorem innerKeyDisp_det (o : Nat) (hb : BlockAt p o (innerKeyDisp o))
    {hb0 fp hp x endPos ver q0 tag wt : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s0 : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hs0_pos : s0.pos ≤ endPos)
    (hs0_mode : s0.mode = 0) (hs0_acc : s0.acc = 0)
    (hs0_dpos : 0 < s0.depth) (hs0_dle : s0.depth ≤ 100) (hs0_stk : s0.stk.length = s0.depth)
    (hwt6 : wt < 6) :
    ∃ g, DetB (spec := spec) w M p o 95
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
        c.data.regs t1 = tag ∧ c.data.regs t3 = wt)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0
        (if wt = 4 then
          if tag = s0.stk.headD 0 then { s0 with depth := s0.depth - 1, stk := s0.stk.tail }
          else smFail endPos s0
        else if s0.depth = 100 then smFail endPos s0
        else smSkipNonEnd endPos s0.pos tag wt s0) c')
      (if wt = 4 then
        if tag = s0.stk.headD 0 then 7 else 12
      else if s0.depth = 100 then 13
      else 6 + skipNonEndTime endPos s0.pos wt) := by
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 s0.pos c ∧
    c.data.regs t1 = tag ∧ c.data.regs t3 = wt
  let sRes :=
    if wt = 4 then if tag = s0.stk.headD 0 then { s0 with depth := s0.depth - 1, stk := s0.stk.tail } else smFail endPos s0
    else if s0.depth = 100 then smFail endPos s0 else smSkipNonEnd endPos s0.pos tag wt s0
  let Post (c' : RAMCfg numRegs) : Prop := SmStateInv w fp hp x endPos ver q0 m0 sRes c'
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  exact constIte1Le (spec := spec) (M := M) (wt = 4) 4 hb hw (by decide)
    (fun _ ⟨hc, hB, ht1, ht3⟩ => ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1, ht3⟩) hPost
    (fun h4 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp [condHolds, ht3, ht2, h4])
    (fun h4 _ _ ⟨_, _, _, ht3⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; exact h4)
    (fun _ _ _ h _ => h) (fun _ _ _ h _ => h)
    (fun hwt4 => by
      have hEndB : BlockAt p (o + 83) (endGroupArm (o + 83)) := block_reoff (by simp) (ite_then_block (cons_tail hb))
      let MidEG (c1 : RAMCfg numRegs) : Prop := Pre0 c1 ∧ c1.data.regs t2 = s0.stk.headD 0
      have hLoadDet : ∃ g, DetB (spec := spec) w M p (o + 83) 2 Pre0 g (fun _ c1 => MidEG c1) 2 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add t2 regHp rDepth, .load t2 t2] (o + 83) hEndB.left).mono'
          (fun _ ⟨hc, _, _, _⟩ => by det_simp [hc.2.1, hc.2.2.2.2.2.2.2.1]; exact fits_mono hfit (by omega))
          (fun c _ ⟨hc, hB, ht1, ht3⟩ _ => by
            have hstkm := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have htop : c.data.mem (hp + s0.depth) = s0.stk.headD 0 := by
              rw [hstkm s0.depth hs0_dpos le_rfl, Nat.sub_self]
              rcases hstk_cases : s0.stk with _ | ⟨g, tl⟩
              · rw [hstk_cases] at hs0_stk; simp at hs0_stk; omega
              · rfl
            exact ⟨⟨smCore_avoid hc (by rfl), smBuf_avoid hB (by rfl), by det_simp [ht1], by det_simp [ht3]⟩,
              by det_simp [hc.2.1, hc.2.2.2.2.2.2.2.1, htop]⟩) le_rfl⟩
      have hIteEG := hEndB.right
      exact seqIte1 (spec := spec) (M := M) (tag = s0.stk.headD 0) hLoadDet hIteEG hPost
        (fun hm _ _ ⟨⟨_, _, ht1, _⟩, ht2⟩ => by simp [condHolds, ht1, ht2, hm])
        (fun hm _ _ ⟨⟨_, _, ht1, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht1, ht2]; exact hm)
        (fun _ _ _ h => h) (fun _ _ _ ⟨⟨hc, _, _, _⟩, _⟩ => smFailPre_of_core hc)
        (fun hm => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [.const t2 1, .bin .sub rDepth rDepth t2] (o + 85 + 6 + 2) (ite_then_block hIteEG)).mono'
          (fun _ ⟨⟨hc, _, _, _⟩, _⟩ => by
            det_simp [hc.2.2.2.2.2.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩)
          (fun c _ ⟨⟨hc, hB, _, _⟩, _⟩ _ => by
            obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hlow, herr, h101, h126,
              h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, hstk⟩ := hc
            simp only [hwt4, hm, ↓reduceIte]
            refine ⟨⟨hq0, hH, hF, hW, hM, hE, hP, by det_simp [hD],
              hMode, hAcc, hSh, hlow, herr, h101, h126, h102, h103, h105, h108, h109, h110,
              h117, h118, h119, h121, h122, h123, h124, h125, fun j hj1 hj2 => ?_⟩,
              fun _ => smBuf_avoid hB (by rfl)⟩
            dsimp only at hj2 ⊢
            show c.data.mem (hp + j) = _
            rw [hstk j hj1 (by omega)]
            rcases hstk_cases : s0.stk with _ | ⟨g, tl⟩
            · rw [hstk_cases] at hs0_stk; simp at hs0_stk; omega
            · simp only [List.tail_cons, show s0.depth - j = (s0.depth - 1 - j) + 1 by omega, List.getD_cons_succ]) le_rfl⟩)
        (fun hm => smFail_arm (spec := spec) (M := M) (ite_else_block hIteEG) hw (by simp only [hwt4, hm, ↓reduceIte])))
    (fun hwt4 => by
      have hNon4B : BlockAt p (o + 2)
          ([.const t2 50, .bin .add t2 t2 t2] ++
            iteCode (.lt rDepth t2) smFailCode (skipNonEndDisp (o + 12)) (o + 4)) :=
        ite_else_block (cons_tail hb)
      have h100Det := sm_double_t2 (spec := spec) (M := M) hNon4B.left hw (by decide) (P := Pre0)
        (fun _ ⟨hc, hB, ht1, ht3⟩ => ⟨smCore_avoid hc (by rfl), smBuf_avoid hB (by rfl), by det_simp [ht1], by det_simp [ht3]⟩)
      have hIte100 := hNon4B.right
      exact seqIte1 (spec := spec) (M := M) (s0.depth ≠ 100) h100Det hIte100 hPost
        (fun hd _ _ ⟨⟨hc, _, _, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [hc.2.2.2.2.2.2.2.1, ht2]; omega)
        (fun hd _ _ ⟨⟨hc, _, _, _⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.2.2.2.2.2.2.2.1, ht2]; omega)
        (fun _ _ _ ⟨h, _⟩ => h) (fun _ _ _ ⟨⟨hc, _, _, _⟩, _⟩ => smFailPre_of_core hc)
        (fun hd => detExMono (skipNonEnd_det (spec := spec) (M := M) (o + 12)
            (block_reoff (by simp) (ite_then_block hIte100)) s0 hw hBlob hfit hend hs0_pos hs0_mode
            hs0_acc (by omega) hs0_stk (wt_non4 hwt6 hwt4))
          rfl (fun _ h => h) (fun _ h => by
            have hd' : ¬ s0.depth = 100 := hd
            simpa only [Post, sRes, hwt4, hd', ↓reduceIte] using h) le_rfl)
        (fun hd => smFail_arm (ite_else_block hIte100) hw (by
          have hd' : s0.depth = 100 := by omega
          simp [hwt4, hd'])))

theorem keyDisp_det (o : Nat) (hb : BlockAt p o (keyDisp o))
    {hb0 fp hp x endPos ver q0 p1 key : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hp1 : p1 ≤ endPos)
    (hdepth : s.depth ≤ 100) (hstk : s.stk.length = s.depth) (hkey : key < 2 ^ 64) :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    ∃ g, DetB (spec := spec) w M p o 241
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 p1 c ∧
        c.data.regs t1 = key ∧ c.data.regs t3 = 0)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 (smFinishKey endPos p1 key s) c')
      (keyDispTime endPos p1 key s0) := by
  intro s0
  let Pre0 (c : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 s0 c ∧ SmBufSync w x m0 p1 c ∧
    c.data.regs t1 = key ∧ c.data.regs t3 = 0
  let Post (c' : RAMCfg numRegs) : Prop := SmStateInv w fp hp x endPos ver q0 m0 (smFinishKey endPos p1 key s) c'
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  exact constIte1Le (spec := spec) (M := M) (¬ key < 8) 7 hb hw (by decide)
    (fun _ ⟨hc, hB, ht1, ht3⟩ => ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1, ht3⟩) hPost
    (fun hk8 _ _ ⟨_, _, ht1, _⟩ ht2 => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, ht1]; omega)
    (fun hk8 _ _ ⟨_, _, ht1, _⟩ ht2 => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht1]; omega)
    (fun _ _ _ h _ => h) (fun _ _ _ ⟨hc, _, _, _⟩ _ => smFailPre_of_core hc)
    (fun hk8 => by
      have hSh32B := block_reoff (o2 := o + 9) (by simp) (ite_then_block (cons_tail hb))
      have hSh32Det : ∃ g, DetB (spec := spec) w M p (o + 9) 2 Pre0 g (fun _ c1 => Pre0 c1 ∧ c1.data.regs t2 = key >>> 32) 2 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const t2 32, .bin .shiftRight t2 t1 t2] (o + 9) hSh32B.left).mono'
          (fun _ ⟨_, _, ht1, _⟩ => by
            det_simp [ht1]; exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hkey)⟩)
          (fun _ _ ⟨hc, hB, ht1, ht3⟩ _ => ⟨⟨smCore_avoid hc (by rfl), smBuf_avoid hB (by rfl), by det_simp [ht1], by det_simp [ht3]⟩,
            by det_simp [ht1]⟩) le_rfl⟩
      have hIte32 := hSh32B.right
      exact seqIte1 (spec := spec) (M := M) (¬ 0 < key >>> 32) hSh32Det hIte32 hPost
        (fun hk32 _ _ ⟨⟨_, _, _, ht3⟩, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht2, ht3]; omega)
        (fun hk32 _ _ ⟨⟨_, _, _, ht3⟩, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht3]; omega)
        (fun _ _ _ ⟨h, _⟩ => h) (fun _ _ _ ⟨⟨hc, _, _, _⟩, _⟩ => smFailPre_of_core hc)
        (fun hk32 => by
          have hk_lt32 : key < 2 ^ 32 := Nat.lt_of_div_eq_zero (by decide) (by rw [← Nat.shiftRight_eq_div_pow]; omega)
          have htag1 : 1 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
          have htag_lt : key >>> 3 < 2 ^ 32 := lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt32
          have hSplitB := block_reoff (o2 := o + 19) (by simp) (ite_then_block hIte32)
          let MidWT (c2 : RAMCfg numRegs) : Prop :=
            SmCoreInv w fp hp x endPos ver q0 m0 s0 c2 ∧ SmBufSync w x m0 p1 c2 ∧
            c2.data.regs t1 = key >>> 3 ∧ c2.data.regs t3 = key &&& 7 ∧ c2.data.regs t2 = 6
          have hSplitDet : ∃ g, DetB (spec := spec) w M p (o + 19) 5 Pre0 g (fun _ c2 => MidWT c2) 5 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 19) hSplitB.left).mono'
              (fun _ ⟨_, _, ht1, _⟩ => by
                have hand7 : key &&& 7 < 8 := by
                  rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, and_two_pow_sub_one]; exact Nat.mod_lt _ (by decide)
                det_simp [ht1]
                exact ⟨fits_64 hw (by decide), fits_64 hw (lt_trans hand7 (by decide)),
                  fits_64 hw (by decide), fits_64 hw (lt_trans htag_lt (by decide)), fits_64 hw (by decide)⟩)
              (fun _ _ ⟨hc, hB, ht1, _⟩ _ => ⟨smCore_avoid hc (by rfl), smBuf_avoid hB (by rfl),
                by det_simp [ht1], by det_simp [ht1], rfl⟩) le_rfl⟩
          have hIteWT := hSplitB.right
          exact seqIte1 (spec := spec) (M := M) (¬ 5 < key &&& 7) hSplitDet hIteWT hPost
            (fun hwt5 _ _ ⟨_, _, _, ht3, ht2⟩ => by simp only [condHolds, decide_eq_true_eq]; rw [ht3, ht2]; omega)
            (fun hwt5 _ _ ⟨_, _, _, ht3, ht2⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht3, ht2]; omega)
            (fun _ _ _ h => h) (fun _ _ _ ⟨hc, _, _, _, _⟩ => smFailPre_of_core hc)
            (fun hwt5 => by
              have hIteD : BlockAt p (o + 32)
                  (iteCode (.lt rAcc rDepth) (topKeyDisp (o + 33)) (innerKeyDisp (o + 146)) (o + 32)) :=
                block_reoff (by simp) (ite_then_block hIteWT)
              exact ite1 (spec := spec) (M := M) (s0.depth ≠ 0) hIteD hPost
                (fun hd0 _ _ ⟨hc, _, _, _, _⟩ => by
                  simp only [condHolds, decide_eq_true_eq]
                  rw [hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]; dsimp only [s0] at hd0 ⊢; omega)
                (fun hd0 _ _ ⟨hc, _, _, _, _⟩ => by
                  simp only [condHolds, decide_eq_false_iff_not]
                  rw [hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]; dsimp only [s0] at hd0 ⊢; omega)
                (fun _ _ _ ⟨hc, hB, ht1, ht3, _⟩ => And.intro hc (And.intro hB (And.intro ht1 ht3)))
                (fun _ _ _ ⟨hc, hB, ht1, ht3, _⟩ => And.intro hc (And.intro hB (And.intro ht1 ht3)))
                (fun hd0 => detExMono (innerKeyDisp_det (spec := spec) (M := M) (o + 146)
                    (block_reoff (by simp) (ite_then_block hIteD)) (tag := key >>> 3) (wt := key &&& 7)
                    s0 hw hBlob hfit hend hp1 rfl rfl (by omega) hdepth hstk (by omega))
                  rfl (fun _ h => h) (fun _ h => by
                    dsimp only [Post, smFinishKey, s0] at h hd0 ⊢
                    rw [ite_eq_right hk8, ite_eq_right hk32, ite_eq_right hwt5, ite_eq_right hd0]; exact h) le_rfl)
                (fun hd0 => detExMono (topKeyDisp_det (spec := spec) (M := M) (o + 33) (ite_else_block hIteD)
                    (tag := key >>> 3) (wt := key &&& 7) s0 hw hBlob hfit hend hp1 rfl rfl rfl
                    (by omega) hstk htag1 htag_lt (by omega))
                  rfl (fun _ h => h) (fun _ h => by
                    have hd0' : s.depth = 0 := by dsimp only [s0] at hd0; omega
                    dsimp only [Post, smFinishKey, s0] at h ⊢
                    rw [ite_eq_right hk8, ite_eq_right hk32, ite_eq_right hwt5, ite_eq_left hd0']; exact h) le_rfl))
            (fun hwt5 => smFail_arm (ite_else_block hIteWT) hw (by
              have h5 : 5 < key &&& 7 := by omega
              simp [smFinishKey, s0, hk8, hk32, h5])))
        (fun hk32 => smFail_arm (ite_else_block hIte32) hw (by
          have h32 : 0 < key >>> 32 := by omega
          simp [smFinishKey, s0, hk8, h32])))
    (fun hk8 => smFail_arm (ite_else_block (cons_tail hb)) hw (by
      have h8 : key < 8 := by omega
      simp [smFinishKey, s0, h8]))
    (ht := by simp only [keyDispTime, s0]; split_ifs <;> omega)

/-! ### `dispBlock_det`, potential step inequality, `smBody_det`, and `smLoop_det` -/

set_option linter.unusedSimpArgs false in
theorem dispBlock_det (o : Nat) (hb : BlockAt p o (dispBlock o))
    {hb0 fp hp x endPos ver q0 p1 val : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hp1 : p1 ≤ endPos)
    (hdepth : s.depth ≤ 100) (hstk : s.stk.length = s.depth)
    (hmode8 : s.mode ≤ 8) (hval : val < 2 ^ 64) :
    let s1 := { s with pos := p1, acc := 0, shift := 0 }
    ∃ g, DetB (spec := spec) w M p o 295
      (fun c => SmCoreInv w fp hp x endPos ver q0 m0 s1 c ∧ SmBufSync w x m0 p1 c ∧
        c.data.regs t1 = val ∧ c.data.regs t3 = 0)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0
        (if s.mode = 0 then smFinishKey endPos p1 val s else smFinishVal endPos p1 val s) c')
      (if s.mode = 0 then 1 + keyDispTime endPos p1 val { s1 with mode := 0 }
       else 2 + valDispTime endPos p1 val s.mode) := by
  intro s1
  exact ite1Le (spec := spec) (M := M) (s.mode = 0) hb (fun c pc' h => smStateInv_goto c pc' h)
    (fun hm0 c _ ⟨hc, _, _, ht3⟩ => by simp [condHolds, hc.2.2.2.2.2.2.2.2.1, ht3, s1, hm0, encMode])
    (fun hm0 c _ ⟨hc, _, _, ht3⟩ => by
      simp only [condHolds, decide_eq_false_iff_not]; rw [hc.2.2.2.2.2.2.2.2.1, ht3]
      exact mt (encMode_eq_zero_iff hmode8).mp hm0)
    (fun hm0 _ _ ⟨hc, hB, ht1, ht3⟩ => by
      have hs1_eq : { s with pos := p1, acc := 0, shift := 0, mode := 0 } = s1 := by
        cases s; dsimp only [s1] at hm0 ⊢; subst hm0; rfl
      exact And.intro (by rw [hs1_eq]; exact hc) (And.intro hB (And.intro ht1 ht3)))
    (fun _ _ _ ⟨hc, hB, ht1, _⟩ => And.intro hc (And.intro hB ht1))
    (fun hm0 => detExMono (keyDisp_det (spec := spec) (M := M) (o + 54) (block_reoff (by simp) (ite_then_block hb))
        (p1 := p1) (key := val) s hw hBlob hfit hend hp1 hdepth hstk hval)
      rfl (fun _ h => h) (fun _ h => by simpa only [hm0, ↓reduceIte] using h) le_rfl)
    (fun hm0 => detExMono (valDisp_det (spec := spec) (M := M) (o + 1) (ite_else_block hb)
        (p1 := p1) (val := val) s hw hBlob hfit hend hp1 hdepth hval (by omega) hmode8)
      rfl (fun _ h => h) (fun _ h => by simpa only [hm0, ↓reduceIte] using h) le_rfl)
    (ht := by dsimp only [s1]; split_ifs <;> omega)

/-- Exact worst-case step count of one `smBody` iteration at state `s`. -/
@[expose] def smRawBodyTime (w endPos : Nat) (body : List (BitVec 8)) (s : SmState) : Nat :=
  let b := (body.getD s.pos 0#8).toNat
  let p1 := s.pos + 1
  let tRead := if 9 < w - (9 * s.pos) % w then 10 else 20
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if b < 128 then
    if s.shift = 0 then
      if s.mode = 0 then tRead + 6 + keyDispTime endPos p1 b s0
      else tRead + 7 + valDispTime endPos p1 b s.mode
    else if s.shift = 63 ∧ 1 < b then tRead + 29
    else
      let val := s.acc ||| (b <<< s.shift)
      if s.mode = 0 then tRead + 19 + keyDispTime endPos p1 val s0
      else tRead + 20 + valDispTime endPos p1 val s.mode
  else tRead + 14

private theorem read_word_pot {w pos p' endPos : Nat} (hw : 64 ≤ w)
    (hp1 : pos + 1 ≤ p') (hp' : p' ≤ endPos) :
    (if 9 < w - (9 * pos) % w then 10 else 20) ≤
      10 + 10 * (((9 * endPos) / w - (9 * pos) / w) - ((9 * endPos) / w - (9 * p') / w)) := by
  have hw0 : 0 < w := by omega
  have hle1 : (9 * pos) / w ≤ (9 * (pos + 1)) / w := Nat.div_le_div_right (by omega)
  have hle2 : (9 * (pos + 1)) / w ≤ (9 * p') / w := Nat.div_le_div_right (by omega)
  have hle3 : (9 * p') / w ≤ (9 * endPos) / w := Nat.div_le_div_right (by omega)
  by_cases hfast : 9 < w - (9 * pos) % w
  · rw [ite_eq_left hfast]; omega
  · rw [ite_eq_right hfast]
    have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
    have hdiv : (9 * pos) / w * w + (9 * pos) % w = 9 * pos := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
    obtain ⟨hdq, _⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w + 1)
      (r := 9 - (w - (9 * pos) % w)) hw0 (by omega) (by rw [Nat.add_mul]; omega)
    omega

private def smPotTail (endPos : Nat) (s : SmState) : Nat :=
  41 * (endPos - s.pos) +
  4 * (if s.mode = 0 then 1 else 0) +
  3 * (100 - s.depth) +
  80 * (1 - s.err)

private theorem smPot_eq_tail (w endPos : Nat) (s : SmState) :
    smPot w endPos s =
      10 * ((9 * endPos) / w - (9 * s.pos) / w) +
      15 * (if s.shift = 0 then 0 else 1) +
      smPotTail endPos s := by
  unfold smPot smPotTail; omega

private theorem smFinishVal_shift (endPos p1 val : Nat) (s : SmState) :
    (smFinishVal endPos p1 val s).shift = 0 := by
  unfold smFinishVal smFail; dsimp only; split_ifs <;> rfl

private theorem finishVal_pot {endPos p1 val : Nat} {s : SmState} (tBase : Nat)
    (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos) (herr : s.err = 0)
    (hmode1 : 1 ≤ s.mode) (hmode8 : s.mode ≤ 8) (htBase : tBase ≤ 17) :
    tBase + valDispTime endPos p1 val s.mode + 2 +
      smPotTail endPos (smFinishVal endPos p1 val s) ≤ smPotTail endPos s := by
  unfold smPotTail valDispTime smFinishVal smFail
  dsimp only
  split_ifs <;> dsimp only at * <;> omega

private theorem smSkipNonEnd_shift (endPos p1 tag wt : Nat) (s : SmState) (hs : s.shift = 0) :
    (smSkipNonEnd endPos p1 tag wt s).shift = 0 := by
  unfold smSkipNonEnd smFail; split_ifs <;> first | rfl | exact hs

private theorem smFinishKey_shift (endPos p1 key : Nat) (s : SmState) :
    (smFinishKey endPos p1 key s).shift = 0 := by
  unfold smFinishKey
  dsimp only
  split_ifs <;> first | rfl | exact smSkipNonEnd_shift _ _ _ _ _ rfl

private theorem skipNonEnd_pot {endPos p1 tag wt : Nat} {s : SmState} (tPre : Nat)
    (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos) (herr : s.err = 0)
    (hmode0 : s.mode = 0) (hdepth : s.depth < 100) (htPre : tPre ≤ 34)
    (hwt : wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5) :
    tPre + skipNonEndTime endPos p1 wt + 2 +
      smPotTail endPos
        (smSkipNonEnd endPos p1 tag wt { s with pos := p1, acc := 0, shift := 0, mode := 0 }) ≤
      smPotTail endPos s := by
  rcases hwt with rfl | rfl | rfl | rfl | rfl
  · simp +decide only [smPotTail, skipNonEndTime, smSkipNonEnd, hmode0, herr, ite_true, ite_false]
    omega
  · unfold smPotTail skipNonEndTime smSkipNonEnd smFail
    simp only [hmode0, herr, ↓reduceIte]; split_ifs <;> dsimp only at * <;> omega
  · simp +decide only [smPotTail, skipNonEndTime, smSkipNonEnd, hmode0, herr, ite_true, ite_false]
    omega
  · simp +decide only [smPotTail, skipNonEndTime, smSkipNonEnd, hmode0, herr, ite_true, ite_false]
    omega
  · unfold smPotTail skipNonEndTime smSkipNonEnd smFail
    simp only [hmode0, herr, ↓reduceIte]; split_ifs <;> dsimp only at * <;> omega

private theorem finishKey_pot {endPos p1 key : Nat} {s : SmState} (tBase : Nat)
    (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos) (herr : s.err = 0)
    (hmode0 : s.mode = 0) (hdepth : s.depth ≤ 100) (htBase : tBase ≤ 16) :
    tBase + keyDispTime endPos p1 key { s with pos := p1, acc := 0, shift := 0, mode := 0 } + 2 +
      smPotTail endPos (smFinishKey endPos p1 key s) ≤ smPotTail endPos s := by
  unfold keyDispTime smFinishKey
  dsimp only
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8, ite_eq_left hk8]
    unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
  · rw [ite_eq_right hk8, ite_eq_right hk8]
    by_cases hk32 : 0 < key >>> 32
    · rw [ite_eq_left hk32, ite_eq_left hk32]
      unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
    · rw [ite_eq_right hk32, ite_eq_right hk32]
      have htag1 : 1 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; omega
      by_cases hwt5 : 5 < key &&& 7
      · rw [ite_eq_left hwt5, ite_eq_left hwt5]
        unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
      · rw [ite_eq_right hwt5, ite_eq_right hwt5]
        by_cases hd0 : s.depth = 0
        · rw [ite_eq_left hd0, ite_eq_left hd0]
          by_cases hgt6 : 6 < key >>> 3
          · rw [ite_eq_left hgt6, ite_eq_left hgt6]
            by_cases hwt4 : key &&& 7 = 4
            · rw [ite_eq_left hwt4, ite_eq_left hwt4]
              unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
            · rw [ite_eq_right hwt4, ite_eq_right hwt4]
              have hd_lt : s.depth < 100 := by omega
              have h := skipNonEnd_pot (endPos := endPos) (p1 := p1) (tag := key >>> 3)
                (wt := key &&& 7) (s := s) (tBase + 18) hp1 hle herr hmode0 hd_lt
                (by omega) (wt_non4 (by omega) hwt4)
              omega
          · rw [ite_eq_right hgt6, ite_eq_right hgt6]
            unfold smPotTail smFail; dsimp only
            generalize key >>> 3 = tag at htag1 hgt6 ⊢
            split_ifs <;> dsimp only at * <;> omega
        · rw [ite_eq_right hd0, ite_eq_right hd0]
          by_cases hwt4 : key &&& 7 = 4
          · rw [ite_eq_left hwt4, ite_eq_left hwt4]
            unfold smPotTail smFail; dsimp only
            split_ifs <;> dsimp only at * <;> omega
          · rw [ite_eq_right hwt4, ite_eq_right hwt4]
            by_cases hd100 : s.depth = 100
            · rw [ite_eq_left hd100, ite_eq_left hd100]
              unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
            · rw [ite_eq_right hd100, ite_eq_right hd100]
              have h := skipNonEnd_pot (endPos := endPos) (p1 := p1) (tag := key >>> 3)
                (wt := key &&& 7) (s := s) (tBase + 18) hp1 hle herr hmode0
                (by omega) (by omega) (wt_non4 (by omega) hwt4)
              omega

theorem smRawBodyTime_le_pot {w endPos : Nat} (hw : 64 ≤ w) (body : List (BitVec 8))
    {s : SmState} (hpos : s.pos < endPos) (herr : s.err = 0)
    (hdepth : s.depth ≤ 100) (hmode : s.mode ≤ 8) :
    smRawBodyTime w endPos body s + 2 ≤
      smPot w endPos s - smPot w endPos (smStep body endPos s) ∧
    smPot w endPos (smStep body endPos s) + 2 ≤ smPot w endPos s := by
  set s' := smStep body endPos s with hs'_def
  have hbnd : s.pos < s'.pos ∧ s'.pos ≤ endPos := smStep_pos_bounds body hpos
  set tRead := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hread : tRead ≤
      10 + 10 * (((9 * endPos) / w - (9 * s.pos) / w) - ((9 * endPos) / w - (9 * s'.pos) / w)) :=
    read_word_pot hw (by omega) hbnd.2
  have hq1 : (9 * s.pos) / w ≤ (9 * s'.pos) / w := Nat.div_le_div_right (by omega)
  have hq2 : (9 * s'.pos) / w ≤ (9 * endPos) / w := Nat.div_le_div_right (by omega)
  have hword : tRead + 10 * ((9 * endPos) / w - (9 * s'.pos) / w) ≤
      10 + 10 * ((9 * endPos) / w - (9 * s.pos) / w) := by
    generalize (9 * s.pos) / w = qp at hread hq1 ⊢
    generalize (9 * s'.pos) / w = qp' at hread hq1 hq2 ⊢
    generalize (9 * endPos) / w = qe at hread hq2 ⊢
    omega
  suffices h : smRawBodyTime w endPos body s + 2 + smPot w endPos s' ≤ smPot w endPos s by omega
  rw [smPot_eq_tail w endPos s', smPot_eq_tail w endPos s]
  suffices htail : ∀ q' q, tRead + q' ≤ 10 + q →
      smRawBodyTime w endPos body s + 2 +
        (q' + 15 * (if s'.shift = 0 then 0 else 1) + smPotTail endPos s') ≤
        q + 15 * (if s.shift = 0 then 0 else 1) + smPotTail endPos s from
    htail _ _ hword
  intro q' q hqq
  dsimp only [smRawBodyTime]
  change (let b := (body.getD s.pos 0#8).toNat
    let p1 := s.pos + 1
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    if b < 128 then
      if s.shift = 0 then
        if s.mode = 0 then tRead + 6 + keyDispTime endPos p1 b s0
        else tRead + 7 + valDispTime endPos p1 b s.mode
      else if s.shift = 63 ∧ 1 < b then tRead + 29
      else
        let val := s.acc ||| (b <<< s.shift)
        if s.mode = 0 then tRead + 19 + keyDispTime endPos p1 val s0
        else tRead + 20 + valDispTime endPos p1 val s.mode
    else tRead + 14) + 2 +
      (q' + 15 * (if s'.shift = 0 then 0 else 1) + smPotTail endPos s') ≤
      q + 15 * (if s.shift = 0 then 0 else 1) + smPotTail endPos s
  set b := (body.getD s.pos 0#8).toNat
  set p1 := s.pos + 1
  have hs'_eq : s' =
      (if b < 128 then
        if s.shift = 0 then
          if s.mode = 0 then smFinishKey endPos p1 b s
          else smFinishVal endPos p1 b s
        else if s.shift = 63 ∧ 1 < b then smFail endPos s
        else
          let val := s.acc ||| (b <<< s.shift)
          if s.mode = 0 then smFinishKey endPos p1 val s
          else smFinishVal endPos p1 val s
      else
        if s.shift = 63 then smFail endPos s
        else { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 }) :=
    hs'_def
  rw [hs'_eq]
  by_cases hb128 : b < 128
  · rw [ite_eq_left hb128, ite_eq_left hb128]
    by_cases hsh0 : s.shift = 0
    · rw [ite_eq_left hsh0, ite_eq_left hsh0, ite_eq_left hsh0]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0, smFinishKey_shift, ite_eq_left rfl]
        have hfk := finishKey_pot (endPos := endPos) (p1 := p1) (key := b) (s := s) 16
          rfl (by omega) herr hm0 hdepth le_rfl
        omega
      · rw [ite_eq_right hm0, ite_eq_right hm0, smFinishVal_shift, ite_eq_left rfl]
        have hfv := finishVal_pot (endPos := endPos) (p1 := p1) (val := b) (s := s) 17
          rfl (by omega) herr (by omega) hmode le_rfl
        omega
    · rw [ite_eq_right hsh0, ite_eq_right hsh0, ite_eq_right hsh0]
      by_cases hovf : s.shift = 63 ∧ 1 < b
      · rw [ite_eq_left hovf, ite_eq_left hovf]
        unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
      · rw [ite_eq_right hovf, ite_eq_right hovf]
        dsimp only
        set val := s.acc ||| (b <<< s.shift)
        by_cases hm0 : s.mode = 0
        · rw [ite_eq_left hm0, ite_eq_left hm0, smFinishKey_shift, ite_eq_left rfl]
          have hfk := finishKey_pot (endPos := endPos) (p1 := p1) (key := val) (s := s) 14
            rfl (by omega) herr hm0 hdepth (by decide)
          omega
        · rw [ite_eq_right hm0, ite_eq_right hm0, smFinishVal_shift, ite_eq_left rfl]
          have hfv := finishVal_pot (endPos := endPos) (p1 := p1) (val := val) (s := s) 15
            rfl (by omega) herr (by omega) hmode (by decide)
          omega
  · rw [ite_eq_right hb128, ite_eq_right hb128]
    by_cases hsh63 : s.shift = 63
    · rw [ite_eq_left hsh63, ite_eq_right (show s.shift ≠ 0 by omega)]
      unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> omega
    · rw [ite_eq_right hsh63]
      unfold smPotTail
      split_ifs <;> dsimp only at * <;> omega

private theorem sub_128_eq_and_127 {b : Nat} (h1 : 128 ≤ b) (h2 : b < 256) :
    b - 128 = b &&& 127 := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, and_two_pow_sub_one]; omega

theorem smBody_det (oB : Nat) (hb : BlockAt p oB (smBody oB))
    {hb0 fp hp x endPos ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (s : SmState) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hend : endPos < body.length) (hpos : s.pos < endPos)
    (hinv_ex : ∃ m', SmInv body endPos m' s) :
    ∃ g, DetB (spec := spec) w M p oB 361
      (SmStateInv w fp hp x endPos ver q0 m0 s)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 (smStep body endPos s) c')
      (smPot w endPos s - smPot w endPos (smStep body endPos s) - 2) := by
  obtain ⟨_, hinv⟩ := hinv_ex
  obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shift_wf
  have herr0 : s.err = 0 := by have := hinv.err_le; omega
  have hdepth : s.depth ≤ 100 := hinv.depth_le.1
  have hstk : s.stk.length = s.depth := hinv.depth_le.2
  have hmode8 : s.mode ≤ 8 := hinv.mode_le.1
  have hacc64 : s.acc < 2 ^ 64 := hinv.acc_lt
  set b := (body.getD s.pos 0#8).toNat
  set p1 := s.pos + 1
  have hb256 : b < 256 := (body.getD s.pos 0#8).isLt
  have hTailB := hb.right
  have hIteMain : BlockAt p (oB + 29)
      (iteCode (.eq t2 t3) (contArm (oB + 30)) (termArm (oB + 47)) (oB + 29)) :=
    block_reoff (by simp) hTailB.right
  let MidR (c1 : RAMCfg numRegs) : Prop :=
    SmCoreInv w fp hp x endPos ver q0 m0 { s with pos := p1 } c1 ∧
    SmBufSync w x m0 p1 c1 ∧ c1.data.regs t1 = b
  let Mid7 (c2 : RAMCfg numRegs) : Prop :=
    MidR c2 ∧ c2.data.regs t2 = b >>> 7 ∧ c2.data.regs t3 = 0
  let Post (c' : RAMCfg numRegs) : Prop :=
    SmStateInv w fp hp x endPos ver q0 m0 (smStep body endPos s) c'
  have hPost : ∀ c pc', Post c → Post (goto c pc') := fun c pc' h => smStateInv_goto c pc' h
  obtain ⟨gR, hR⟩ := readByte_det (spec := spec) (M := M) oB hb.left (pos := s.pos) hw hBlob (by omega) hfit
  have hR' : ∃ g, DetB (spec := spec) w M p oB 26
      (SmStateInv w fp hp x endPos ver q0 m0 s) g (fun _ c1 => MidR c1)
      (if 9 < w - (9 * s.pos) % w then 10 else 20) :=
    ⟨gR, hR.mono'
      (fun c ⟨hc, hB⟩ => ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hB hpos, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun _ _ ⟨hc, _⟩ ⟨hq, hm, hP, ht1, hk, hB'⟩ => ⟨smCore_of_keep hc hq hm hP hk, hB', ht1⟩) le_rfl⟩
  have hSh7Det : ∃ g, DetB (spec := spec) w M p (oB + 26) 3 MidR g (fun _ c2 => Mid7 c2) 3 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 26) hTailB.left).mono'
      (fun c1 ⟨_, _, ht1⟩ => by
        det_simp [ht1]
        exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)), fits_64 hw (by decide)⟩)
      (fun c1 _ ⟨hc, hB, ht1⟩ _ => ⟨⟨smCore_avoid hc (by decide), smBuf_avoid hB (by decide), ht1⟩,
        by det_simp [ht1], rfl⟩) le_rfl⟩
  have hPreSeq := seqEx hR' hSh7Det
  have ⟨hpot1, _⟩ := smRawBodyTime_le_pot hw body hpos herr0 hdepth hmode8
  refine seqIte1Le (spec := spec) (M := M) (b < 128) hPreSeq hIteMain hPost
    (fun hb128 c2 _ ⟨_, ht2, ht3⟩ => by
      have : b >>> 7 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp [condHolds, ht2, ht3, this])
    (fun hb128 c2 _ ⟨_, ht2, ht3⟩ => by
      have : b >>> 7 = 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp [condHolds, ht2, ht3, this])
    (fun _ _ _ h => h) (fun _ _ _ ⟨h, _, _⟩ => h)
    (fun hb128 => by
      have hTermB : BlockAt p (oB + 47) (termArm (oB + 47)) := block_reoff (by simp) (ite_then_block hIteMain)
      have hIteSh : BlockAt p (oB + 47) (iteCode (.eq rShift t3) (mergeShiftBlock (oB + 48)) [] (oB + 47)) := hTermB.left
      have hDispB : BlockAt p (oB + 66) (dispBlock (oB + 66)) := block_reoff (by simp) hTermB.right
      set sOut : SmState :=
        if s.shift = 0 then { s with pos := p1, acc := 0, shift := 0 }
        else if s.shift = 63 ∧ 1 < b then { s with pos := p1, acc := 0, shift := 0, mode := 0 }
        else { s with pos := p1, acc := 0, shift := 0 }
      set vOut : Nat :=
        if s.shift = 0 then b
        else if s.shift = 63 ∧ 1 < b then 0
        else s.acc ||| (b <<< s.shift)
      let DispPre (c3 : RAMCfg numRegs) : Prop :=
        SmCoreInv w fp hp x endPos ver q0 m0 { sOut with pos := p1, acc := 0, shift := 0 } c3 ∧
        SmBufSync w x m0 p1 c3 ∧ c3.data.regs t1 = vOut ∧ c3.data.regs t3 = 0
      have hsh_lt_of : ¬ (s.shift = 63 ∧ 1 < b) → b <<< s.shift < 2 ^ 64 := fun hovf => by
        rw [Nat.shiftLeft_eq]
        by_cases hvi9' : vi = 9
        · have hsh63 : s.shift = 63 := by omega
          rw [hsh63]; calc b * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 64 := by norm_num
        · have hp : 2 ^ s.shift ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
          calc b * 2 ^ s.shift ≤ 127 * 2 ^ 56 := Nat.mul_le_mul (by omega) hp
            _ < 2 ^ 64 := by norm_num
      have hvOut_lt : vOut < 2 ^ 64 := by
        dsimp only [vOut]; split_ifs with h0 hovf
        · omega
        · decide
        · exact Nat.or_lt_two_pow hacc64 (hsh_lt_of hovf)
      have hShDet := ite1Branch (spec := spec) (M := M) (Pre := Mid7) (Post := DispPre) (s.shift = 0) hIteSh (fun _ _ h => h)
        (fun h0 c2 _ ⟨⟨hc, _, _⟩, _, ht3⟩ => by simp [condHolds, hc.2.2.2.2.2.2.2.2.2.2.1, ht3, h0])
        (fun h0 c2 _ ⟨⟨hc, _, _⟩, _, ht3⟩ => by
          have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hSh
          simp only [condHolds, decide_eq_false_iff_not]; rw [hSh, ht3]; exact h0)
        (fun _ _ _ h => h) (fun _ _ _ ⟨h, _, _⟩ => h)
        (fun hsh0 => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) []
            (oB + 47 + 17 + 2) (ite_then_block hIteSh)).mono' (fun _ _ => trivial)
          (fun c2 _ ⟨⟨hc, hB, ht1⟩, _, ht3⟩ _ => by
            have hacc0 : s.acc = 0 := hvi0_acc (by omega)
            have hs_eq : { sOut with pos := p1, acc := 0, shift := 0 } = { s with pos := p1 } := by
              dsimp only [sOut]; rw [ite_eq_left hsh0]; cases s; dsimp only at hacc0 hsh0 ⊢; subst hacc0 hsh0; rfl
            exact ⟨by rw [hs_eq]; exact hc, hB, by dsimp only [vOut]; rw [ite_eq_left hsh0]; exact ht1, ht3⟩) le_rfl⟩)
        (fun hsh0 => by
          have hMSB : BlockAt p (oB + 48) (mergeShiftBlock (oB + 48)) := ite_else_block hIteSh
          let MidOvf (c3 : RAMCfg numRegs) : Prop :=
            MidR c3 ∧ c3.data.regs t2 = (1 - (63 - s.shift)) * (b - 1) ∧ c3.data.regs t3 = 0
          have hOvfPre : ∃ g, DetB (spec := spec) w M p (oB + 48) 7 MidR g (fun _ c3 => MidOvf c3) 7 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) mergeOvfPre (oB + 48) hMSB.left).mono'
              (fun c2 ⟨hc, _, ht1⟩ => by
                have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hSh
                det_simp [mergeOvfPre, hSh, ht1]
                have hmul := Nat.mul_le_mul (show 1 - (63 - s.shift) ≤ 1 by omega) (show b - 1 ≤ 127 by omega)
                and_intros <;> exact fits_64 hw (by omega))
              (fun c2 _ ⟨hc, hB, ht1⟩ _ => by
                have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hSh
                exact ⟨⟨smCore_avoid hc (by decide), smBuf_avoid hB (by decide), ht1⟩,
                  by det_simp [mergeOvfPre, hSh, ht1], rfl⟩) le_rfl⟩
          have hIteOvf := hMSB.right
          exact seqIte1 (spec := spec) (M := M) (¬ (s.shift = 63 ∧ 1 < b)) hOvfPre hIteOvf (fun _ _ h => h)
            (fun hovf c3 _ ⟨_, ht2, ht3⟩ => by
              have hz : (1 - (63 - s.shift)) * (b - 1) = 0 := by
                by_cases h63 : s.shift = 63
                · rw [show b - 1 = 0 by omega, Nat.mul_zero]
                · rw [show 1 - (63 - s.shift) = 0 by omega, Nat.zero_mul]
              simp [condHolds, ht2, ht3, hz])
            (fun hovf c3 _ ⟨_, ht2, ht3⟩ => by
              have hnz : (1 - (63 - s.shift)) * (b - 1) ≠ 0 := by
                have h63 : s.shift = 63 := by by_contra hc; exact hovf (fun h => hc h.1)
                have hb1 : 1 < b := by by_contra hc; exact hovf (fun h => hc h.2)
                rw [h63]; omega
              simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht3]; exact hnz)
            (fun _ _ _ h => h) (fun _ _ _ h => h)
            (fun hovf => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) mergeOkCode
                (oB + 55 + 4 + 2) (ite_then_block hIteOvf)).mono'
              (fun c3 ⟨⟨hc, _, ht1⟩, _, _⟩ => by
                have hAcc := hc.2.2.2.2.2.2.2.2.2.1; have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hAcc hSh
                have hv_lt : s.acc ||| (b <<< s.shift) < 2 ^ 64 := by
                  dsimp only [vOut] at hvOut_lt; rwa [ite_eq_right hsh0, ite_eq_right hovf] at hvOut_lt
                det_simp [mergeOkCode, hAcc, hSh, ht1]
                exact ⟨fits_64 hw (hsh_lt_of hovf), fits_64 hw hv_lt, fits_64 hw (by decide), fits_64 hw (by decide)⟩)
              (fun c3 _ ⟨⟨hc, hB, ht1⟩, _, ht3⟩ _ => by
                obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hrest⟩ := hc; dsimp only at hAcc hSh
                simp only [DispPre, sOut, vOut, hsh0, hovf, ↓reduceIte]
                exact ⟨⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, rfl, rfl, hrest⟩, smBuf_avoid hB (by decide),
                  by det_simp [mergeOkCode, hAcc, hSh, ht1], ht3⟩) le_rfl⟩)
            (fun hovf => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) mergeOvfFail
                (oB + 56) (ite_else_block hIteOvf)).mono'
              (fun _ _ => by det_simp [mergeOvfFail]; and_intros <;> exact fits_64 hw (by decide))
              (fun c3 _ ⟨⟨hc, hB, _⟩, _, ht3⟩ _ => by
                have hovf' : s.shift = 63 ∧ 1 < b := Classical.byContradiction hovf
                obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, _, _, _, hrest⟩ := hc
                simp only [DispPre, sOut, vOut, hovf']
                exact ⟨⟨hq0, hH, hF, hW, hM, hE, hP, hD, rfl, rfl, rfl, hrest⟩, smBuf_avoid hB (by decide), rfl, ht3⟩) le_rfl⟩))
      have hDisp := dispBlock_det (spec := spec) (M := M) (oB + 66) hDispB (fp := fp) (ver := ver) (q0 := q0) (p1 := p1) (val := vOut)
        sOut hw hBlob hfit hend (by omega)
        (by dsimp only [sOut]; split_ifs <;> exact hdepth)
        (by dsimp only [sOut]; split_ifs <;> exact hstk)
        (by dsimp only [sOut]; split_ifs <;> first | exact hmode8 | exact Nat.zero_le _) hvOut_lt
      exact detExMono (seqEx (detExMono hShDet (n2 := 19) (by simp) (fun _ h => h) (fun _ h => h) le_rfl) hDisp)
        (by simp) (fun _ h => h) (fun _ h => by
          dsimp only [Post, smStep]; rw [ite_eq_left hb128]
          have hFk (v : Nat) : smFinishKey endPos p1 v { s with pos := p1, acc := 0, shift := 0 } = smFinishKey endPos p1 v s := by cases s; rfl
          have hFv (v : Nat) : smFinishVal endPos p1 v { s with pos := p1, acc := 0, shift := 0 } = smFinishVal endPos p1 v s := by cases s; rfl
          have hFf : smFinishKey endPos p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } = smFail endPos s := by cases s; rfl
          dsimp only [sOut, vOut] at h
          by_cases hsh0 : s.shift = 0
          · simp only [ite_eq_left hsh0] at h ⊢; rwa [hFk, hFv] at h
          · simp only [ite_eq_right hsh0] at h ⊢
            by_cases hovf : s.shift = 63 ∧ 1 < b
            · dsimp only [b, p1] at hovf h ⊢
              simp only [ite_eq_left hovf] at h ⊢; simp only [↓reduceIte] at h; rwa [hFf] at h
            · dsimp only [b, p1] at hovf h ⊢
              simp only [ite_eq_right hovf] at h ⊢; rwa [hFk, hFv] at h) le_rfl)
    (fun hb128 => by
      have hContB : BlockAt p (oB + 30) (contArm (oB + 30)) := ite_else_block hIteMain
      exact constIte1Branch (spec := spec) (M := M) (s.shift ≠ 63) 63 hContB hw (by decide)
        (fun _ ⟨hc, hB, ht1⟩ => ⟨smCore_exec_const_t2 hc, smBuf_exec_const_t2 hB, ht1⟩) hPost
        (fun h63 _ _ ⟨hc, _, _⟩ ht2 => by
          have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hSh
          simp only [condHolds, decide_eq_true_eq]; rw [hSh, ht2]; omega)
        (fun h63 _ _ ⟨hc, _, _⟩ ht2 => by
          have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hSh
          simp only [condHolds, decide_eq_false_iff_not]; rw [hSh, ht2]; omega)
        (fun _ _ _ h _ => h) (fun _ _ _ ⟨hc, _, _⟩ _ => smFailPre_of_core hc)
        (fun hsh63 => by
          have hvi_lt9 : vi < 9 := by omega
          have hsub128 : b - 128 = b &&& 127 := sub_128_eq_and_127 (by omega) hb256
          have hor64 := (bv64_or_chunk (b := b) hacc64 hvi_lt9).2
          have hsh_lt64 : (b &&& 127) <<< s.shift < 2 ^ 64 := by
            rw [hsh_vi, Nat.shiftLeft_eq]
            have hp : 2 ^ (7 * vi) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
            calc (b &&& 127) * 2 ^ (7 * vi) ≤ 127 * 2 ^ 56 := Nat.mul_le_mul Nat.and_le_right hp
              _ < 2 ^ 64 := by norm_num
          exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) contOkCode
              (oB + 31 + 6 + 2) (ite_then_block (cons_tail hContB))).mono'
            (fun c3 ⟨hc, _, ht1⟩ => by
              have hAcc := hc.2.2.2.2.2.2.2.2.2.1; have hSh := hc.2.2.2.2.2.2.2.2.2.2.1; dsimp only at hAcc hSh
              have h128 : (1 : Nat) <<< 7 = 128 := rfl
              det_simp [contOkCode, hAcc, hSh, ht1]; rw [h128, hsub128]
              exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
                fits_64 hw (by have : b &&& 127 ≤ 127 := Nat.and_le_right; omega),
                fits_64 hw hsh_lt64, fits_64 hw (by rwa [← hsh_vi] at hor64), fits_64 hw (by omega)⟩)
            (fun c3 _ ⟨hc, hB, ht1⟩ _ => by
              obtain ⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, hAcc, hSh, hrest⟩ := hc; dsimp only at hAcc hSh
              have h128 : (1 : Nat) <<< 7 = 128 := rfl
              dsimp only [Post, smStep]; rw [ite_eq_right hb128, ite_eq_right hsh63]
              refine ⟨⟨hq0, hH, hF, hW, hM, hE, hP, hD, hMode, ?_, ?_, hrest⟩, fun _ => smBuf_avoid hB (by decide)⟩
              · det_simp [contOkCode, hAcc, hSh, ht1]; rw [h128, hsub128]
              · det_simp [contOkCode, hSh]) le_rfl⟩)
        (fun hsh63 => smFail_arm (ite_else_block (cons_tail hContB)) hw
          (by have h63 : s.shift = 63 := by omega
              dsimp only [smStep]; rw [ite_eq_right hb128, ite_eq_left h63]; cases s; rfl)))
    (ht := ?_)
  dsimp only [smRawBodyTime] at hpot1
  have hk0 (st : SmState) : keyDispTime endPos (s.pos + 1) 0 st = 9 := rfl
  by_cases hb128 : b < 128
  · rw [ite_eq_left hb128] at hpot1 ⊢
    by_cases hsh0 : s.shift = 0
    · rw [ite_eq_left hsh0] at hpot1 ⊢; dsimp only [b, p1] at hpot1 ⊢; simp only [List.length_nil] at hpot1 ⊢
      split_ifs at hpot1 ⊢ <;> dsimp only at hpot1 ⊢ <;> omega
    · simp only [ite_eq_right hsh0] at hpot1 ⊢
      by_cases hovf : s.shift = 63 ∧ 1 < b
      · dsimp only [b, p1] at hovf hpot1 ⊢
        simp only [ite_not, ite_eq_left hovf, ↓reduceIte, mergeOvfFail, List.length_cons, List.length_nil, hk0] at hpot1 ⊢
        split_ifs at hpot1 ⊢ <;> omega
      · dsimp only [b, p1] at hovf hpot1 ⊢
        simp only [ite_not, ite_eq_right hovf, mergeOkCode, List.length_cons, List.length_nil] at hpot1 ⊢
        split_ifs at hpot1 ⊢ <;> omega
  · rw [ite_eq_right hb128] at hpot1 ⊢
    simp only [contOkCode, List.length_cons, List.length_nil]
    split_ifs at hpot1 ⊢ <;> omega

private theorem smIter_inv (body : List (BitVec 8)) (hlen : 9 ≤ body.length) :
    ∀ n, n ≤ smRemSteps body (body.length - 8) smInit →
      ∃ m', SmInv body (body.length - 8) m' (smIter body (body.length - 8) n smInit)
  | 0, _ => ⟨emptyProtoSignalMessage, smInit_inv body (by omega)⟩
  | n + 1, hn => by
    obtain ⟨m', hm'⟩ := smIter_inv body hlen n (by omega)
    obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem body (body.length - 8) n smInit (by omega)
    have herr0 : (smIter body (body.length - 8) n smInit).err = 0 := by
      have := hm'.err_le; omega
    obtain ⟨m'', hm'', _⟩ := smStep_preserves (body := body) (endPos := body.length - 8)
      (by omega) hlt hm' herr0
    rw [smIter_succ_right]
    exact ⟨m'', hm''⟩

private theorem smRun_pos_not_lt (body : List (BitVec 8)) (endPos : Nat) :
    ∀ s : SmState, ¬ (smRun body endPos s).pos < endPos := by
  intro s
  induction hrem : endPos - s.pos using Nat.strongRecOn generalizing s with
  | ind rem ih =>
    by_cases hp : s.pos < endPos
    · have hbnd := smStep_pos_bounds body hp
      rw [smRun_step body hp]
      exact ih (endPos - (smStep body endPos s).pos) (by omega) (smStep body endPos s) rfl
    · rw [smRun_done body hp]; exact hp

set_option linter.unusedSimpArgs false in
theorem smLoop_det (oL : Nat) (hb : BlockAt p oL (smLoop oL))
    {hb0 fp hp x ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200)) (hlen : 9 ≤ body.length) :
    let endPos := body.length - 8
    ∃ g, DetB (spec := spec) w M p oL 363
      (SmStateInv w fp hp x endPos ver q0 m0 smInit)
      g
      (fun _ c' => SmStateInv w fp hp x endPos ver q0 m0 (smRun body endPos smInit) c')
      (43 * body.length + 386) := by
  intro endPos
  have hb' : BlockAt p oL
      ([RAMInstr.branch (.eq rPos rEnd) (oL + 361 + 2)] ++ (smBody (oL + 1) ++ [RAMInstr.jump oL])) :=
    hb
  have hbr : p[oL]? = some (.branch (.eq rPos rEnd) (oL + 361 + 2)) := hb'.left.singleton
  have hBodyB : BlockAt p (oL + 1) (smBody (oL + 1)) := hb'.right.left
  have hjmp : p[oL + 1 + 361]? = some (.jump oL) :=
    (block_reoff (o2 := oL + 1 + 361) (by simp) hb'.right.right).singleton
  let K := smRemSteps body endPos smInit
  let P (d : Nat) : Nat := smPot w endPos (smIter body endPos d smInit)
  let tB (k : Nat) : Nat := P (K - (k + 1)) - P (K - k) - 2
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ SmStateInv w fp hp x endPos ver q0 m0 (smIter body endPos (K - k) smInit) c
  have hP_step : ∀ d, d < K → P (d + 1) + 2 ≤ P d := fun d hd => by
    obtain ⟨m', hm'⟩ := smIter_inv body hlen d (by dsimp only [K, endPos] at hd; omega)
    obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem body endPos d smInit hd
    have herr0 : (smIter body endPos d smInit).err = 0 := by
      have he := hm'.err_le; dsimp only [endPos] at hlt he ⊢; omega
    have ⟨_, hp2⟩ := smRawBodyTime_le_pot hw body hlt herr0 hm'.depth_le.1 hm'.mode_le.1
    dsimp only [P]
    rwa [smIter_succ_right]
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := oL) (lb := 361)
    tB (.eq rPos rEnd) Inv (fun c => smRemSteps body endPos (readSmState hp c))
    hbr hjmp
    (fun k c pc' ⟨hk, hI⟩ => ⟨hk, smStateInv_goto c pc' hI⟩)
    (fun c _ ⟨_, hc, _⟩ => by
      have hrun := smIter_rem_eq_run body endPos K smInit rfl
      obtain ⟨m', hm', _⟩ := smRun_spec (body := body) (endPos := endPos)
        (by dsimp only [endPos]; omega) smInit emptyProtoSignalMessage (smInit_inv body (by omega))
      have hge := smRun_pos_not_lt body endPos smInit
      have hle := hm'.pos_le.2
      have hpeq : (smIter body endPos (K - 0) smInit).pos = endPos := by
        rw [Nat.sub_zero, hrun]; omega
      have hP := hc.2.2.2.2.2.2.1; have hE := hc.2.2.2.2.2.1
      simp only [condHolds, decide_eq_true_eq]; rw [hP, hE, hpeq])
    (fun k c _ ⟨hk, hc, _⟩ => by
      obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem body endPos (K - (k + 1)) smInit (by omega)
      have hP := hc.2.2.2.2.2.2.1; have hE := hc.2.2.2.2.2.1
      simp only [condHolds, decide_eq_false_iff_not]; rw [hP, hE]; omega)
    (fun k c ⟨hk, hc, _⟩ => by
      obtain ⟨m', hm'⟩ := smIter_inv body hlen (K - (k + 1)) (by dsimp only [K, endPos]; omega)
      have hrs := readSmState_eq hc hm'.mode_le.1 hm'.depth_le.2
      obtain ⟨_, hrem⟩ := smIter_lt_of_lt_rem body endPos (K - (k + 1)) smInit (by omega)
      rw [hrs, hrem]; dsimp only [K]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ K
      · set d := K - (k + 1)
        obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem body endPos d smInit (by omega)
        have hex := smIter_inv body hlen d (by dsimp only [d, K, endPos]; omega)
        obtain ⟨gB, hBDet⟩ := smBody_det (spec := spec) (M := M) (oL + 1) hBodyB
          (smIter body endPos d smInit) hw hBlob hfit (by dsimp only [endPos]; omega) hlt hex
        have hd1 : K - k = d + 1 := by omega
        refine ⟨gB, hBDet.mono' (fun _ h => h.2)
          (fun _ _ _ h => ⟨by omega, by rwa [hd1, smIter_succ_right]⟩) ?_⟩
        dsimp only [tB, P, d]
        rw [hd1, smIter_succ_right]
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 361 (tB k) id
          (fun _ c' => Inv k c')).mono' (fun _ ⟨hk', _⟩ => hk hk')
          (fun _ _ ⟨hk', _⟩ _ => (hk hk').elim) le_rfl⟩)
    K
  have htel := loopT_telescope P K hP_step K le_rfl
  have hpot0 := smPot_init_le hw body
  refine ⟨gL, hL.mono'
    (fun _ h => ⟨le_rfl, by rw [Nat.sub_self]; exact h⟩)
    (fun _ _ _ ⟨_, h⟩ => by
      rwa [Nat.sub_zero, smIter_rem_eq_run body endPos K smInit rfl] at h)
    ?_⟩
  rw [htel, Nat.sub_self]
  dsimp only [P, smIter, endPos] at hpot0 ⊢
  omega

/-! ### `smValidInit_det`, `smPostCheck_det`, `SmParsePost`, and `smParseBlock_det` -/

private def smInitPre1 : List (RAMInstr numRegs) :=
  [.const rPos 0,
   .store regHp rPos,
   .const rDepth 1,
   .const t2 50, .bin .add t2 t2 t2, .bin .add t2 t2 rDepth, .bin .add t2 regHp t2,
   .store t2 t3,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 2, .bin .add t2 t2 t3, .store t2 rPos,
   .const t3 3, .bin .add t2 t2 t3, .store t2 rPos]

private def smInitPre2 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 7, .bin .add t2 t2 t3, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 2, .bin .add t2 t2 t3, .store t2 rDepth]

private def smInitPre3 : List (RAMInstr numRegs) :=
  [.bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth,
   .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 t1,
   .bin .sub rEnd rEnd rDepth, .const t3 9, .bin .div rEnd rEnd t3,
   .const t3 8, .bin .sub rEnd rEnd t3,
   .const rPos 1, .const rDepth 0, .const rMode 0, .const rAcc 0, .const rShift 0]

private theorem smValidInit_eq :
    smValidInit = smInitPre1 ++ (smInitPre2 ++ (smInitPre3 ++ smSyncCode)) := rfl

theorem smValidInit_det (o : Nat) (hb : BlockAt p o smValidInit)
    {hb0 fp hp x ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hlen : 9 ≤ body.length) (_hver : ver < 16) :
    ∃ g, DetB (spec := spec) w M p o 67
      (fun c => c.queries = q0 ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rEnd = 9 * body.length + 1 ∧
        c.data.regs t1 = x + 1 ∧ c.data.regs t3 = ver ∧
        ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      g
      (fun _ c' => SmStateInv w fp hp x (body.length - 8) ver q0 m0 smInit c')
      67 := by
  have hb' : BlockAt p o (smInitPre1 ++ (smInitPre2 ++ (smInitPre3 ++ smSyncCode))) := smValidInit_eq ▸ hb
  let Mid1 (c1 : RAMCfg numRegs) : Prop :=
    c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
    c1.data.regs rW = w ∧ c1.data.regs rMask = 2 ^ w - 1 ∧ c1.data.regs rEnd = 9 * body.length + 1 ∧
    c1.data.regs rPos = 0 ∧ c1.data.regs rDepth = 1 ∧ c1.data.regs t1 = x + 1 ∧ c1.data.regs t2 = hp + 108 ∧
    (∀ addr, addr < hp → c1.data.mem addr = m0 addr) ∧ c1.data.mem hp = 0 ∧ c1.data.mem (hp + 101) = ver ∧
    c1.data.mem (hp + 102) = 0 ∧ c1.data.mem (hp + 103) = 0 ∧ c1.data.mem (hp + 105) = 0 ∧ c1.data.mem (hp + 108) = 0
  let Mid2 (c2 : RAMCfg numRegs) : Prop :=
    c2.queries = q0 ∧ c2.data.regs regFp = fp ∧ c2.data.regs regHp = hp ∧
    c2.data.regs rW = w ∧ c2.data.regs rMask = 2 ^ w - 1 ∧ c2.data.regs rEnd = 9 * body.length + 1 ∧
    c2.data.regs rPos = 0 ∧ c2.data.regs rDepth = 1 ∧ c2.data.regs t1 = x + 1 ∧ c2.data.regs t2 = hp + 121 ∧
    (∀ addr, addr < hp → c2.data.mem addr = m0 addr) ∧ c2.data.mem hp = 0 ∧ c2.data.mem (hp + 101) = ver ∧
    c2.data.mem (hp + 102) = 0 ∧ c2.data.mem (hp + 103) = 0 ∧ c2.data.mem (hp + 105) = 0 ∧ c2.data.mem (hp + 108) = 0 ∧
    c2.data.mem (hp + 109) = 1 ∧ c2.data.mem (hp + 110) = 0 ∧ c2.data.mem (hp + 117) = 0 ∧
    c2.data.mem (hp + 118) = 1 ∧ c2.data.mem (hp + 119) = 0 ∧ c2.data.mem (hp + 121) = 1
  have hDet1 : ∃ g, DetB (spec := spec) w M p o 18
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧ c.data.regs rEnd = 9 * body.length + 1 ∧
        c.data.regs t1 = x + 1 ∧ c.data.regs t3 = ver ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      g (fun _ c1 => Mid1 c1) 18 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) smInitPre1 o hb'.left).mono'
      (fun c ⟨_, _, hH, _, _, _, _, _, _⟩ => by
        det_simp [smInitPre1, hH]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfit (by omega))
      (fun c _ ⟨hq0, hF, hH, hW, hM, hE, ht1, ht3, hlow⟩ _ => by
        set m1 := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update c.data.mem hp 0) (hp + 101) ver)
            (hp + 102) 0) (hp + 103) 0) (hp + 105) 0) (hp + 108) 0
        have hm1 : (execs smInitPre1 c).data.mem = m1 := by det_simp [smInitPre1, hH, ht3, m1, Nat.add_assoc]
        refine ⟨by simp [smInitPre1, hq0], hF, hH, hW, hM, hE, rfl, rfl, ht1,
          by det_simp [smInitPre1, hH, Nat.add_assoc], ?_⟩
        rw [hm1]; dsimp only [m1]; and_intros
        all_goals first
          | (intro a ha; simp (discharger := omega) only [Function.update_of_ne]; exact hlow a ha)
          | (simp (discharger := omega) only [Function.update_of_ne, Function.update_self])) le_rfl⟩
  have hDet2 : ∃ g, DetB (spec := spec) w M p (o + 18) 14 Mid1 g (fun _ c2 => Mid2 c2) 14 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) smInitPre2 (o + 18) hb'.right.left).mono'
      (fun c1 ⟨_, _, _, _, _, _, _, hD, _, ht2, _⟩ => by
        det_simp [smInitPre2, hD, ht2, Nat.add_assoc]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfit (by omega))
      (fun c1 _ ⟨hq0, hF, hH, hW, hM, hE, hP, hD, ht1, ht2, hlow, herr, h101, h102, h103, h105, h108⟩ _ => by
        set m2 := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update c1.data.mem (hp + 109) 1) (hp + 110) 0)
            (hp + 117) 0) (hp + 118) 1) (hp + 119) 0) (hp + 121) 1
        have hm2 : (execs smInitPre2 c1).data.mem = m2 := by det_simp [smInitPre2, hP, hD, ht2, m2, Nat.add_assoc]
        refine ⟨by simp [smInitPre2, hq0], hF, hH, hW, hM, hE, hP, hD, ht1,
          by det_simp [smInitPre2, hD, ht2, Nat.add_assoc], ?_⟩
        rw [hm2]; dsimp only [m2]; and_intros
        all_goals first
          | (intro a ha; simp (discharger := omega) only [Function.update_of_ne]; exact hlow a ha)
          | (simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption)) le_rfl⟩
  have hDet3 : ∃ g, DetB (spec := spec) w M p (o + 32) 20 Mid2 g
      (fun _ c3 => SmCoreInv w fp hp x (body.length - 8) ver q0 m0 smInit c3) 20 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) smInitPre3 (o + 32)
        (block_reoff (by simp [smInitPre1, smInitPre2]) hb'.right.right.left)).mono'
      (fun c2 ⟨_, _, _, _, _, hE, _, hD, _, ht2, _⟩ => by
        det_simp [smInitPre3, hE, hD, ht2, Nat.add_assoc]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfit (by omega))
      (fun c2 _ ⟨hq0, hF, hH, hW, hM, hE, hP, hD, ht1, ht2, hlow,
        herr, h101, h102, h103, h105, h108, h109, h110, h117, h118, h119, h121⟩ _ => by
        set m3 := Function.update (Function.update (Function.update (Function.update
          (Function.update c2.data.mem (hp + 122) 0) (hp + 123) 0)
            (hp + 124) 1) (hp + 125) 0) (hp + 126) (x + 1)
        have hm3 : (execs smInitPre3 c2).data.mem = m3 := by det_simp [smInitPre3, hP, hD, ht1, ht2, m3, Nat.add_assoc]
        refine ⟨by simp [smInitPre3, hq0], hH, hF, hW, hM,
          by det_simp [smInitPre3, hE, hD]; omega, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [hm3]; dsimp only [smInit, m3]; and_intros
        all_goals first
          | (intro a ha; simp (discharger := omega) only [Function.update_of_ne]; exact hlow a ha)
          | (intro j hj1 hj2; omega)
          | (simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption)) le_rfl⟩
  have hSync : ∃ g, DetB (spec := spec) w M p (o + 52) 15
      (SmCoreInv w fp hp x (body.length - 8) ver q0 m0 smInit) g
      (fun _ c' => SmStateInv w fp hp x (body.length - 8) ver q0 m0 smInit c') 15 :=
    ⟨_, smSync_state_det (spec := spec) (M := M) (o + 52)
      (block_reoff (by simp [smInitPre1, smInitPre2, smInitPre3]) hb'.right.right.right)
      (fp := fp) (endPos := body.length - 8) (ver := ver) (q0 := q0) smInit hw hBlob hfit (by simp [smInit]; omega)⟩
  exact detExMono (seqEx (seqEx (seqEx hDet1 hDet2) hDet3) hSync)
    (by omega) (fun _ h => h) (fun _ h => h) (by omega)

private def smPostPreCode : List (RAMInstr numRegs) :=
  [.load t1 regHp,
   .bin .add t1 t1 rMode,
   .bin .add t1 t1 rShift,
   .bin .add t1 t1 rDepth,
   .const t2 54, .bin .add t2 t2 t2, .bin .add t2 regHp t2,
   .load t3 t2, .const rShift 1, .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .bin .add t2 t2 rShift, .load rPos t2,
   .bin .add t2 t2 rShift, .load t3 t2, .const t2 33, .bin .sub t2 t2 t3, .bin .add t1 t1 t2,
   .const t2 51, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2,
   .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .const t3 15, .bin .add t2 t2 t3, .load t3 t2,
   .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .const t3 0]

@[simp] private theorem smPostPreCode_length : smPostPreCode.length = 30 := rfl

private theorem one_sub_xor_five {b : Nat} (hb : b < 256) :
    b ^^^ 5 < 256 ∧ (1 - (b ^^^ 5) = if b = 5 then 1 else 0) := by
  have hlt : b ^^^ 5 < 256 := Nat.xor_lt_two_pow (n := 8) hb (by decide)
  refine ⟨hlt, ?_⟩
  by_cases h5 : b = 5
  · subst h5; decide
  · rw [ite_eq_right h5]
    have hne : b ^^^ 5 ≠ 0 := by
      intro hz
      apply h5
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (b ^^^ 5).testBit i = false := by rw [hz, Nat.zero_testBit]
      rw [Nat.testBit_xor] at hi
      cases hbi : b.testBit i <;> cases h5i : (5 : Nat).testBit i <;> simp_all
    omega

/-- Scratch-memory layout invariant preserved from `SmCoreInv` through `smPostCheck`. -/
@[expose] def SmScratchPost (w fp hp x ver q0 : Nat) (m0 : Nat → Nat) (sf : SmState)
    (valid : Bool) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧
  c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
  c'.data.regs rW = w ∧ c'.data.regs rMask = 2 ^ w - 1 ∧
  c'.data.regs rAcc = (if valid then 1 else 0) ∧
  (∀ addr, addr < hp → c'.data.mem addr = m0 addr) ∧
  c'.data.mem (hp + 101) = ver ∧ c'.data.mem (hp + 126) = x + 1 ∧
  c'.data.mem (hp + 102) = sf.ctrOk ∧ c'.data.mem (hp + 103) = sf.ctrVal ∧
  c'.data.mem (hp + 105) = sf.prevVal ∧
  c'.data.mem (hp + 108) = sf.rkOk ∧ c'.data.mem (hp + 109) = sf.rkPos ∧
  c'.data.mem (hp + 110) = sf.rkLen ∧
  c'.data.mem (hp + 117) = sf.ctOk ∧ c'.data.mem (hp + 118) = sf.ctPos ∧
  c'.data.mem (hp + 119) = sf.ctLen ∧
  c'.data.mem (hp + 121) = sf.pqPos ∧ c'.data.mem (hp + 122) = sf.pqLen ∧
  c'.data.mem (hp + 123) = sf.addrOk ∧ c'.data.mem (hp + 124) = sf.addrPos ∧
  c'.data.mem (hp + 125) = sf.addrLen

theorem smPostCheck_det (oP : Nat) (hb : BlockAt p oP (smPostCheck oP))
    {hb0 fp hp x ver q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    {m' : ProtoSignalMessage} (sf : SmState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200))
    (hlen : 9 ≤ body.length) (hinv : SmInv body (body.length - 8) m' sf) :
    ∃ g, DetB (spec := spec) w M p oP 78
      (SmStateInv w fp hp x (body.length - 8) ver q0 m0 sf)
      g
      (fun _ c' => SmScratchPost w fp hp x ver q0 m0 sf (smValidAfterLoop body sf) c')
      70 := by
  have hb' : BlockAt p oP (smPostPreCode ++
      iteCode (.eq t1 t3) [.const rAcc 0]
        (smSyncCode ++ readByteBlock (oP + 48) ++
          [.const t2 5, .bin .xor t1 t1 t2, .const t2 1, .bin .sub rAcc t2 t1]) (oP + 30)) := hb
  have herr_le : sf.err ≤ 1 := hinv.err_le.1
  have hm8 : sf.mode ≤ 8 := hinv.mode_le.1
  have henc_le : encMode sf.mode ≤ 123 := by
    rcases (show sf.mode = 0 ∨ sf.mode = 1 ∨ sf.mode = 2 ∨ sf.mode = 3 ∨ sf.mode = 4 ∨
        sf.mode = 5 ∨ sf.mode = 6 ∨ sf.mode = 7 ∨ sf.mode = 8 by omega)
      with h | h | h | h | h | h | h | h | h <;> simp [h, encMode]
  obtain ⟨vi, hvi9, hsh_vi, _⟩ := hinv.shift_wf
  have hd_le : sf.depth ≤ 100 := hinv.depth_le.1
  have hrkOk_le : sf.rkOk ≤ 1 := hinv.rk_rel.2.1
  have hctrOk_le : sf.ctrOk ≤ 1 := hinv.ctr_rel.2.1
  have hctOk_le : sf.ctOk ≤ 1 := hinv.ct_rel.2.1
  let flag := sf.err + encMode sf.mode + sf.shift + sf.depth +
    (1 - sf.rkOk) + (33 - sf.rkLen) + (1 - sf.ctrOk) + (1 - sf.ctOk)
  let MidBase (c1 : RAMCfg numRegs) : Prop :=
    c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
    c1.data.regs rW = w ∧ c1.data.regs rMask = 2 ^ w - 1 ∧
    (∀ addr, addr < hp → c1.data.mem addr = m0 addr) ∧
    c1.data.mem (hp + 101) = ver ∧ c1.data.mem (hp + 126) = x + 1 ∧
    c1.data.mem (hp + 102) = sf.ctrOk ∧ c1.data.mem (hp + 103) = sf.ctrVal ∧ c1.data.mem (hp + 105) = sf.prevVal ∧
    c1.data.mem (hp + 108) = sf.rkOk ∧ c1.data.mem (hp + 109) = sf.rkPos ∧ c1.data.mem (hp + 110) = sf.rkLen ∧
    c1.data.mem (hp + 117) = sf.ctOk ∧ c1.data.mem (hp + 118) = sf.ctPos ∧ c1.data.mem (hp + 119) = sf.ctLen ∧
    c1.data.mem (hp + 121) = sf.pqPos ∧ c1.data.mem (hp + 122) = sf.pqLen ∧
    c1.data.mem (hp + 123) = sf.addrOk ∧ c1.data.mem (hp + 124) = sf.addrPos ∧ c1.data.mem (hp + 125) = sf.addrLen
  let MidP (c1 : RAMCfg numRegs) : Prop :=
    MidBase c1 ∧ c1.data.regs rPos = sf.rkPos ∧ c1.data.regs t1 = flag ∧ c1.data.regs t3 = 0
  have hPreDet : ∃ g, DetB (spec := spec) w M p oP 30
      (SmStateInv w fp hp x (body.length - 8) ver q0 m0 sf) g (fun _ c1 => MidP c1) 30 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) smPostPreCode oP hb'.left).mono'
      (fun c ⟨hc, _⟩ => by
        obtain ⟨_, hH, _, _, _, _, _, hD, hMode, _, hSh, _, herr, _, _,
          h102, _, _, h108, h109, h110, h117, _⟩ := hc
        det_simp [smPostPreCode, hH, hD, hMode, hSh, herr, h102, h108, h109, h110, h117, Nat.add_assoc]
        and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
      (fun c _ ⟨hc, _⟩ _ => by
        obtain ⟨hq0, hH, hF, hW, hM, _, _, hD, hMode, _, hSh, hlow, herr, h101, h126,
          h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125, _⟩ := hc
        exact ⟨⟨by simp [smPostPreCode, hq0], hF, hH, hW, hM,
          hlow, h101, h126, h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125⟩,
          by det_simp [smPostPreCode, hH, h109, Nat.add_assoc],
          by det_simp [smPostPreCode, hH, hD, hMode, hSh, herr, h102, h108, h110, h117, flag, Nat.add_assoc], rfl⟩) le_rfl⟩
  exact seqIte1Le (spec := spec) (M := M) (flag = 0) hPreDet hb'.right (fun _ _ h => h)
    (fun hf0 c1 _ ⟨_, _, ht1, ht3⟩ => by simp [condHolds, ht1, ht3, hf0])
    (fun hf0 c1 _ ⟨_, _, ht1, ht3⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [ht1, ht3]; exact hf0)
    (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun hf0 => by
      have hmode0 : sf.mode = 0 := (encMode_eq_zero_iff hm8).mp (by dsimp only [flag] at hf0; omega)
      have hz : sf.err + sf.mode + sf.shift + sf.depth = 0 := by dsimp only [flag] at hf0; omega
      have hrk1 : sf.rkOk = 1 := by dsimp only [flag] at hf0; omega
      have hrk33 : 33 ≤ sf.rkLen := by dsimp only [flag] at hf0; omega
      have hctr1 : sf.ctrOk = 1 := by dsimp only [flag] at hf0; omega
      have hct1 : sf.ctOk = 1 := by dsimp only [flag] at hf0; omega
      have hrk_pos_lt : sf.rkPos < body.length := by have := hinv.rk_rel.2.2.2; omega
      have hval_iff : smValidAfterLoop body sf = decide ((body.getD sf.rkPos 0#8).toNat = 5) := by
        simp [smValidAfterLoop, hz, hrk1, hrk33, hctr1, hct1]
      have hThenB : BlockAt p (oP + 33) ((smSyncCode ++ readByteBlock (oP + 48)) ++
          [.const t2 5, .bin .xor t1 t1 t2, .const t2 1, .bin .sub rAcc t2 t1]) :=
        block_reoff (by simp) (ite_then_block hb'.right)
      obtain ⟨_, _, hxh⟩ := blob_facts (by omega) hBlob
      have hdiv_le : (9 * sf.rkPos) / w ≤ (9 * body.length) / w := Nat.div_le_div_right (by omega)
      let MidSync (c2 : RAMCfg numRegs) : Prop := MidBase c2 ∧ c2.data.regs rPos = sf.rkPos ∧ SmBufSync w x m0 sf.rkPos c2
      let b0 := (body.getD sf.rkPos 0#8).toNat
      let MidByte (c3 : RAMCfg numRegs) : Prop := MidBase c3 ∧ c3.data.regs t1 = b0
      have hSync' : ∃ g, DetB (spec := spec) w M p (oP + 33) 15 MidP g (fun _ c2 => MidSync c2) 15 :=
        ⟨_, (smSync_det (spec := spec) (M := M) (oP + 33) hThenB.left.left hp x sf.rkPos m0 hw
            (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) (fits_mono hfit (by omega)) (by omega)).mono'
          (fun _ ⟨⟨_, _, hH, hW, hM, hlow, _, h126, _⟩, hP, _, _⟩ => ⟨hH, hW, hM, hP, h126, hlow⟩)
          (fun _ _ ⟨⟨hq0, hF, hH, hW, hM, hmem_rest⟩, _, _, _⟩ ⟨hq, hm, hP', hk, hB⟩ =>
            ⟨⟨by rw [hq, hq0], by rw [hk.2.1, hF], by rw [hk.1, hH], by rw [hk.2.2.1, hW],
              by rw [hk.2.2.2.1, hM], by rw [hm]; exact hmem_rest⟩, hP', hB⟩) le_rfl⟩
      obtain ⟨gR, hR⟩ := readByte_det (spec := spec) (M := M) (oP + 48) hThenB.left.right (pos := sf.rkPos) hw hBlob hrk_pos_lt hfit
      have hR' : ∃ g, DetB (spec := spec) w M p (oP + 48) 26 MidSync g (fun _ c3 => MidByte c3) 20 :=
        ⟨gR, hR.mono' (fun _ ⟨⟨_, _, _, hW, hM, hlow, _⟩, hP, hB⟩ => ⟨hW, hM, hP, hB, hlow⟩)
          (fun _ _ ⟨⟨hq0, hF, hH, hW, hM, hmem_rest⟩, _, _⟩ ⟨hq, hm, _, ht1, hk, _⟩ =>
            ⟨⟨by rw [hq, hq0], by rw [hk.2.1, hF], by rw [hk.1, hH], by rw [hk.2.2.1, hW],
              by rw [hk.2.2.2.1, hM], by rw [hm]; exact hmem_rest⟩, ht1⟩) (by split_ifs <;> omega)⟩
      obtain ⟨hxor_lt, hxor_sub⟩ := one_sub_xor_five (body.getD sf.rkPos 0#8).isLt
      have hXorDet : ∃ g, DetB (spec := spec) w M p (oP + 74) 4 MidByte g
          (fun _ c4 => SmScratchPost w fp hp x ver q0 m0 sf (smValidAfterLoop body sf) c4) 4 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 74) (block_reoff (by simp) hThenB.right)).mono'
          (fun c3 ⟨_, ht1⟩ => by
            det_simp [ht1]
            exact ⟨fits_64 hw (by decide), fits_64 hw (lt_trans hxor_lt (by decide)), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
          (fun c3 _ ⟨⟨hq0, hF, hH, hW, hM, hmem_rest⟩, ht1⟩ _ => by
            refine ⟨by simp [hq0], hF, hH, hW, hM, ?_, hmem_rest⟩
            det_simp [ht1]; dsimp only [b0] at hxor_sub ⊢; rw [hxor_sub, hval_iff]
            by_cases hb5 : (body.getD sf.rkPos 0#8).toNat = 5
            · rw [ite_eq_left hb5, decide_eq_true hb5, ite_eq_left rfl]
            · rw [ite_eq_right hb5, decide_eq_false hb5]; rfl) le_rfl⟩
      exact detExMono (seqEx (seqEx hSync' hR') hXorDet)
        (by simp) (fun _ h => h) (fun _ h => h) le_rfl)
    (fun hf0 => by
      have hval_f : smValidAfterLoop body sf = false := Bool.eq_false_iff.mpr fun hv => by
        simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩ := hv
        have henc0 : encMode sf.mode = 0 := by rw [show sf.mode = 0 by omega]; rfl
        exact hf0 (by dsimp only [flag]; omega)
      exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rAcc 0]
          (oP + 31) (ite_else_block hb'.right)).mono'
        (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
        (fun c1 _ ⟨⟨hq0, hF, hH, hW, hM, hmem_rest⟩, _, _, _⟩ _ =>
          ⟨by simp [hq0], hF, hH, hW, hM, by rw [hval_f]; rfl, hmem_rest⟩) le_rfl⟩)

private theorem word0_ver_eq {w hb0 hp x : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hlen : 9 ≤ body.length) :
    (((m0 (x + 1) &&& (2 ^ w - 1)) >>> 5) &&& 15) = ((body.headD 0) >>> 4).toNat := by
  have hw0 : 0 < w := by omega
  have hpos0 : 0 < body.length := by omega
  have hhd : body.getD 0 0#8 = body.headD 0 := by
    cases body with
    | nil => simp at hlen
    | cons _ _ => rfl
  have hv_eq : ((body.headD 0) >>> 4).toNat = (body.getD 0 0#8).toNat >>> 4 := by
    rw [hhd]; exact BitVec.toNat_ushiftRight (body.headD 0) 4
  rw [hv_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases hk4 : k < 4
  · simp only [hk4, decide_true, Bool.and_true]
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    have hkw : 5 + k < w := by omega
    simp only [hkw, decide_true, Bool.and_true]
    obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * 0 + (5 + k)) (q := 0) (r := 5 + k)
      hw0 hkw (by omega)
    have hsb : (m0 (x + 1)).testBit (5 + k) = sb w m0 (x + 1) (9 * 0 + (5 + k)) := by
      unfold sb; rw [hd1, hd2, Nat.add_zero]
    rw [hsb, sb_byte_at hw0 hBlob hpos0 (by omega),
      show 5 + k = (4 + k) + 1 by omega, Nat.testBit_succ,
      show (1 + 2 * (body.getD 0 0#8).toNat) / 2 = (body.getD 0 0#8).toNat by omega,
      Nat.testBit_shiftRight]
  · simp only [hk4, decide_false, Bool.and_false]
    symm
    apply Nat.testBit_lt_two_pow
    have hb256 : (body.getD 0 0#8).toNat < 256 := (body.getD 0 0#8).isLt
    have hsh16 : (body.getD 0 0#8).toNat >>> 4 < 16 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    exact lt_of_lt_of_le hsh16
      (calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Postcondition of `smParseBlock`: leaves `regFp = fp`, `regHp = hp`, `rW = w`,
`rMask = 2^w - 1`, preserves all memory `< hp`, sets `rAcc = 1` iff
`SignalMessage.tryFrom protoSignalCodec body` succeeds (`0` otherwise), and on `.ok m` populates
the parsed `SignalMessage` metadata and slice descriptors in `mem[hp + 101 .. hp + 126]`. -/
@[expose] def SmParsePost (w fp hp x q0 : Nat) (m0 : Nat → Nat) (body : List (BitVec 8))
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧
  c'.data.regs regFp = fp ∧
  c'.data.regs regHp = hp ∧
  c'.data.regs rW = w ∧
  c'.data.regs rMask = 2 ^ w - 1 ∧
  (∀ addr, addr < hp → c'.data.mem addr = m0 addr) ∧
  match SignalMessage.tryFrom protoSignalCodec body with
  | .error _ => c'.data.regs rAcc = 0
  | .ok m =>
    9 ≤ body.length ∧
    c'.data.regs rAcc = 1 ∧
    c'.data.mem (hp + 101) = m.messageVersion.toNat ∧
    c'.data.mem (hp + 102) = 1 ∧
    c'.data.mem (hp + 103) = m.counter.toNat ∧
    c'.data.mem (hp + 105) = m.previousCounter.toNat ∧
    c'.data.mem (hp + 108) = 1 ∧
    (∃ rkPos rkLen,
      c'.data.mem (hp + 109) = rkPos ∧
      c'.data.mem (hp + 110) = rkLen ∧
      33 ≤ rkLen ∧
      rkPos + rkLen ≤ body.length - 8 ∧
      rkPos + 33 ≤ body.length ∧
      ∃ hrk : ((body.drop (rkPos + 1)).take 32).length = 32,
        m.senderRatchetKey = ⟨(⟨(body.drop (rkPos + 1)).take 32, hrk⟩ : List.Vector (BitVec 8) 32)⟩) ∧
    c'.data.mem (hp + 117) = 1 ∧
    (∃ ctPos ctLen,
      c'.data.mem (hp + 118) = ctPos ∧
      c'.data.mem (hp + 119) = ctLen ∧
      ctPos + ctLen ≤ body.length - 8 ∧
      ctPos + ctLen ≤ body.length ∧
      m.ciphertext = (body.drop ctPos).take ctLen) ∧
    (∃ pqPos pqLen,
      c'.data.mem (hp + 121) = pqPos ∧
      c'.data.mem (hp + 122) = pqLen ∧
      pqPos + pqLen ≤ body.length - 8 ∧
      pqPos + pqLen ≤ body.length ∧
      m.pqRatchet = (body.drop pqPos).take pqLen) ∧
    (∃ addrOk addrPos addrLen,
      c'.data.mem (hp + 123) = addrOk ∧
      c'.data.mem (hp + 124) = addrPos ∧
      c'.data.mem (hp + 125) = addrLen ∧
      addrOk ≤ 1 ∧
      addrPos + addrLen ≤ body.length - 8 ∧
      addrPos + addrLen ≤ body.length ∧
      m.addresses = (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none)) ∧
    c'.data.mem (hp + 126) = x + 1

private def smHdrCode (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const t1 1,
   .const t2 dst,
   .bin .add t2 regFp t2,
   .bin .add t2 t2 t1,
   .load t1 t2,
   .load rEnd t1,
   .const t2 1,
   .bin .add t1 t1 t2,
   .const rW w,
   .bin .sub rMask rW t2,
   .bin .shiftLeft t3 t2 rMask,
   .bin .sub rMask t3 t2,
   .bin .add rMask t3 rMask,
   .const t2 41,
   .bin .add t2 t2 t2,
   .bin .sub t2 t2 rEnd,
   .const t3 0]

@[simp] private theorem smHdrCode_length (w dst : Nat) : (smHdrCode w dst).length = 17 := rfl

private def smVerCode : List (RAMInstr numRegs) :=
  [.load t3 t1,
   .bin .and t3 t3 rMask,
   .const t2 5,
   .bin .shiftRight t3 t3 t2,
   .const t2 15,
   .bin .and t3 t3 t2,
   .const t2 3,
   .bin .sub rPos t2 t3,
   .const t2 4,
   .bin .sub t2 t3 t2,
   .bin .add rPos rPos t2,
   .const t2 0]

@[simp] private theorem smVerCode_length : smVerCode.length = 12 := rfl

theorem smParseBlock_det (dst o : Nat) (hb : BlockAt p o (smParseBlock w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200)) :
    ∃ g, DetB (spec := spec) w M p o 543
      (fun c => c.queries = q0 ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧
        ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      g
      (fun _ c' => SmParsePost w fp hp x q0 m0 body c')
      (43 * body.length + 600) := by
  have hw0 : 0 < w := by omega
  have hw1 : 1 ≤ w := by omega
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts hw0 hBlob
  have hx1_lt_hp : x + 1 < hp := by generalize (9 * body.length) / w = qd at hxh; omega
  have hx_lt_hp : x < hp := by omega
  have hb' : BlockAt p o (smHdrCode w dst ++
      iteCode (.eq t2 t3) [.const rAcc 0]
        (smVerCode ++
          iteCode (.eq rPos t2) [.const rAcc 0]
            (smValidInit ++ smLoop (o + 102) ++ smPostCheck (o + 465)) (o + 32)) (o + 17)) := hb
  let MidHdr (c1 : RAMCfg numRegs) : Prop :=
    c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
    c1.data.regs rW = w ∧ c1.data.regs rMask = 2 ^ w - 1 ∧ c1.data.regs rEnd = 9 * body.length + 1 ∧
    c1.data.regs t1 = x + 1 ∧ c1.data.regs t2 = 82 - (9 * body.length + 1) ∧ c1.data.regs t3 = 0 ∧
    ∀ addr, addr < hp → c1.data.mem addr = m0 addr
  have hHdrDet : ∃ g, DetB (spec := spec) w M p o 17
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      g (fun _ c1 => MidHdr c1) 17 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (smHdrCode w dst) o hb'.left).mono'
      (fun c ⟨_, hF, _, hm_arg, hlow⟩ => by
        have hmx_eq : c.data.mem x = 9 * body.length + 1 := by rw [hlow x hx_lt_hp, hmx_len]
        have hsh_lt : 1 <<< (w - 1) < 2 ^ w := shift_one_lt (by omega)
        det_simp [smHdrCode, hF, hm_arg, hmx_eq]
        exact ⟨fits_64 hw (by decide), fits_mono hfit (by omega), fits_mono hfit (by omega),
          fits_mono hfit (by omega), fits_64 hw (by decide), fits_mono hfit (by omega),
          Nat.lt_two_pow_self, lt_of_le_of_lt (Nat.sub_le w 1) Nat.lt_two_pow_self, hsh_lt,
          lt_of_le_of_lt (Nat.sub_le _ 1) hsh_lt, shift_mask_full_lt hw1, fits_64 hw (by decide),
          fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by decide)⟩)
      (fun c _ ⟨hq0, hF, hH, hm_arg, hlow⟩ _ => by
        have hmx_eq : c.data.mem x = 9 * body.length + 1 := by rw [hlow x hx_lt_hp, hmx_len]
        refine ⟨by simp [smHdrCode, hq0], hF, hH, rfl, ?_, ?_, ?_, ?_, rfl, hlow⟩
        · det_simp [smHdrCode]; exact shift_mask_full hw1
        · det_simp [smHdrCode, hF, hm_arg, hmx_eq]
        · det_simp [smHdrCode, hF, hm_arg]
        · det_simp [smHdrCode, hF, hm_arg, hmx_eq]) le_rfl⟩
  have hErrAcc0 : ∀ (o0 : Nat) (hB : BlockAt p o0 [.const rAcc 0]),
      (match SignalMessage.tryFrom protoSignalCodec body with
       | .ok m => some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))), (m.ciphertext, (m.pqRatchet, m.addresses)))
       | .error _ => none) = none →
      ∃ g, DetB (spec := spec) w M p o0 1
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
        g (fun _ c' => SmParsePost w fp hp x q0 m0 body c') 1 := fun o0 hB hnone =>
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const rAcc 0] o0 hB).mono'
      (fun _ _ => by simp [SafeAll, Safe]; exact fits_64 hw (by decide))
      (fun _ _ ⟨hq0, hF, hH, hW, hM, hlow⟩ _ => by
        refine ⟨by simp [hq0], hF, hH, hW, hM, hlow, ?_⟩
        rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m
        · rfl
        · rw [htry] at hnone; cases hnone) le_rfl⟩
  exact seqIte1Le (spec := spec) (M := M) (9 ≤ body.length) hHdrDet hb'.right (fun _ _ h => h)
    (fun hlen c1 _ ⟨_, _, _, _, _, _, _, ht2, ht3, _⟩ => by
      have : 82 - (9 * body.length + 1) = 0 := by omega
      simp [condHolds, ht2, ht3, this])
    (fun hlen c1 _ ⟨_, _, _, _, _, _, _, ht2, ht3, _⟩ => by
      simp only [condHolds, decide_eq_false_iff_not]; rw [ht2, ht3]; omega)
    (fun _ _ _ h => h) (fun _ _ _ ⟨hq0, hF, hH, hW, hM, _, _, _, _, hlow⟩ => ⟨hq0, hF, hH, hW, hM, hlow⟩)
    (fun hlen => by
      have hVerOuterB : BlockAt p (o + 20) (smVerCode ++
          iteCode (.eq rPos t2) [.const rAcc 0] (smValidInit ++ smLoop (o + 102) ++ smPostCheck (o + 465)) (o + 32)) :=
        block_reoff (by simp) (ite_then_block hb'.right)
      set v := (body.headD 0) >>> 4
      have hv_lt16 : v.toNat < 16 := by
        have hb0 : (body.headD 0).toNat < 256 := (body.headD 0).isLt
        change ((body.headD 0).toNat >>> 4) < 16; rw [Nat.shiftRight_eq_div_pow]; omega
      have hw0_ver := word0_ver_eq hw hBlob hlen
      let MidVer (c2 : RAMCfg numRegs) : Prop :=
        c2.queries = q0 ∧ c2.data.regs regFp = fp ∧ c2.data.regs regHp = hp ∧
        c2.data.regs rW = w ∧ c2.data.regs rMask = 2 ^ w - 1 ∧ c2.data.regs rEnd = 9 * body.length + 1 ∧
        c2.data.regs t1 = x + 1 ∧ c2.data.regs t3 = v.toNat ∧
        c2.data.regs rPos = (3 - v.toNat) + (v.toNat - 4) ∧ c2.data.regs t2 = 0 ∧
        ∀ addr, addr < hp → c2.data.mem addr = m0 addr
      have hVerDet : ∃ g, DetB (spec := spec) w M p (o + 20) 12 MidHdr g (fun _ c2 => MidVer c2) 12 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) smVerCode (o + 20) hVerOuterB.left).mono'
          (fun c1 ⟨_, _, _, _, hM, _, ht1, _, _, hlow⟩ => by
            have hm1 : c1.data.mem (x + 1) = m0 (x + 1) := hlow _ hx1_lt_hp
            have hmw : m0 (x + 1) &&& (2 ^ w - 1) < 2 ^ w := by rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
            det_simp [smVerCode, hM, ht1, hm1]; rw [hw0_ver]
            and_intros <;> first | exact hmw | exact fits_mono hmw (Nat.shiftRight_le _ _) | exact fits_64 hw (by omega))
          (fun c1 _ ⟨hq0, hF, hH, hW, hM, hE, ht1, _, _, hlow⟩ _ => by
            have hm1 : c1.data.mem (x + 1) = m0 (x + 1) := hlow _ hx1_lt_hp
            refine ⟨by simp [smVerCode, hq0], hF, hH, hW, hM, hE, ht1, ?_, ?_, rfl, hlow⟩
            · det_simp [smVerCode, hM, ht1, hm1]; exact hw0_ver
            · det_simp [smVerCode, hM, ht1, hm1]; rw [hw0_ver]) le_rfl⟩
      have hVerIte := hVerOuterB.right
      exact seqIte1 (spec := spec) (M := M) ((3 - v.toNat) + (v.toNat - 4) = 0) hVerDet hVerIte (fun _ _ h => h)
        (fun hv c2 _ ⟨_, _, _, _, _, _, _, _, hP, ht2, _⟩ => by simp [condHolds, hP, ht2, hv])
        (fun hv c2 _ ⟨_, _, _, _, _, _, _, _, hP, ht2, _⟩ => by simp only [condHolds, decide_eq_false_iff_not]; rw [hP, ht2]; exact hv)
        (fun _ _ _ h => h) (fun _ _ _ ⟨hq0, hF, hH, hW, hM, _, _, _, _, _, hlow⟩ => ⟨hq0, hF, hH, hW, hM, hlow⟩)
        (fun hv_ok => by
          have hCoreB : BlockAt p (o + 35) ((smValidInit ++ smLoop (o + 102)) ++ smPostCheck (o + 465)) :=
            block_reoff (by simp) (ite_then_block hVerIte)
          have hInitDet := smValidInit_det (spec := spec) (M := M) (o + 35) hCoreB.left.left
            (fp := fp) (ver := v.toNat) (q0 := q0) hw hBlob hfit hlen hv_lt16
          have hLoopDet := smLoop_det (spec := spec) (M := M) (o + 102) (block_reoff (by simp) hCoreB.left.right)
            (fp := fp) (ver := v.toNat) (q0 := q0) hw hBlob hfit hlen
          set sf := smRun body (body.length - 8) smInit
          obtain ⟨m_proto, hinv_f, _⟩ := smRun_spec (body := body) (endPos := body.length - 8)
            (by omega) smInit emptyProtoSignalMessage (smInit_inv body (by omega))
          change SmInv body (body.length - 8) m_proto sf at hinv_f
          have hPostDet := smPostCheck_det (spec := spec) (M := M) (o + 465) (block_reoff (by simp) hCoreB.right)
            (fp := fp) (ver := v.toNat) (q0 := q0) sf hw hBlob hfit hlen hinv_f
          have hIL := seqEx (detExMono (P' := MidVer) hInitDet rfl
            (fun _ ⟨hq0, hF, hH, hW, hM, hE, ht1, ht3, _, _, hlow⟩ => ⟨hq0, hF, hH, hW, hM, hE, ht1, ht3, hlow⟩)
            (fun _ h => h) le_rfl) hLoopDet
          refine detExMono (seqEx hIL hPostDet)
            (by simp) (fun _ h => h) (fun _ hSP => ?_) le_rfl
          obtain ⟨hq0, hF, hH, hW, hM, hAcc, hlow, h101, h126,
            h102, h103, h105, h108, h109, h110, h117, h118, h119, h121, h122, h123, h124, h125⟩ := hSP
          have heq := tryFrom_eq_smRun body
          rw [dite_eq_left hlen] at heq; dsimp only at heq; rw [ite_eq_left hv_ok] at heq
          refine ⟨hq0, hF, hH, hW, hM, hlow, ?_⟩
          by_cases hval : smValidAfterLoop body sf = true
          · rw [dite_eq_left hval] at heq
            rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m
            · rw [htry] at heq; cases heq
            · rw [htry] at heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
              obtain ⟨⟨hm_ver, hm_pk, hm_ctr, hm_prev⟩, hm_ct, hm_pq, hm_ad⟩ := heq
              simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨⟨⟨⟨⟨_, hrk1⟩, hrk33⟩, _⟩, hctr1⟩, hct1⟩ := hval
              refine ⟨hlen, by rw [hAcc, ite_eq_left hval], by rw [hm_ver]; exact h101,
                by rw [h102, hctr1],
                by rw [h103, hm_ctr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinv_f.ctr_rel.2.2],
                by rw [h105, hm_prev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinv_f.prev_rel.2],
                by rw [h108, hrk1],
                ⟨sf.rkPos, sf.rkLen, h109, h110, hrk33, hinv_f.rk_rel.2.2.2,
                  by have := hinv_f.rk_rel.2.2.2; omega,
                  by have := hinv_f.rk_rel.2.2.2; rw [List.length_take, List.length_drop]; omega, hm_pk⟩,
                by rw [h117, hct1],
                ⟨sf.ctPos, sf.ctLen, h118, h119, hinv_f.ct_rel.2.2.2, by have := hinv_f.ct_rel.2.2.2; omega, hm_ct⟩,
                ⟨sf.pqPos, sf.pqLen, h121, h122, hinv_f.pq_rel.2.2, by have := hinv_f.pq_rel.2.2; omega, hm_pq⟩,
                ⟨sf.addrOk, sf.addrPos, sf.addrLen, h123, h124, h125, hinv_f.ad_rel.2.1,
                  hinv_f.ad_rel.2.2.2, by have := hinv_f.ad_rel.2.2.2; omega, hm_ad⟩, h126⟩
          · rw [dite_eq_right hval] at heq
            rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m
            · rw [hAcc, ite_eq_right hval]
            · rw [htry] at heq; cases heq)
        (fun hv_ok => hErrAcc0 (o + 33) (ite_else_block hVerIte) (by
          have heq := tryFrom_eq_smRun body; rw [dite_eq_left hlen] at heq; dsimp only at heq; rwa [ite_eq_right hv_ok] at heq)))
    (fun hlen => hErrAcc0 (o + 18) (ite_else_block hb'.right) (by
      have heq := tryFrom_eq_smRun body; rwa [dite_eq_right hlen] at heq))

end RamProofs

end RamParser

end Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse

