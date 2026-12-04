/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# In-place `PreKeySignalMessage` parser template (`PreKeyParse`, lane L1b)

Untrusted. Shared pure characterization and macro-free Word-RAM parser template (`64 ≤ w`) for
`e2eDecodePreKeyMsg` (`wireInnerBytes`, `parsePreKeyWire`, `partneredInnerBytes`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits natToBits natFieldBits)
open _root_.ReductionDsl (e2eReadProstVarint e2eParseOptPreKeyId e2eParseUint32Field
  e2eParseDjbKeyField e2eParseInnerMsgField e2eParseKyberCtField e2eDecodePreKeyRaw
  e2eDecodePreKeyMsg)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey djbKey kyberKey)
open CryptoGames.LibsignalSession (versionByte currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.DescBits (InstrFieldsLe natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_cons
  wideSum_append wideBits_eq_zero)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP fin_le
  instrFieldsLe_of_smallF)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode rd_det rdCode_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_drop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl sb_blob_fl
  cons_lit gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_true_det ite_false_det loopT_const)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (execs_regOnly
  execs_avoidRegs execs_noStore)

/-! ## 1. `Prost.varint` round-trip and `e2eDecodePreKeyMsg` on `wirePrekey :: m.bytes` -/

theorem prost_varint_lt {n : Nat} (h : n < 128) : varint n = [BitVec.ofNat 8 n] := by
  rw [varint]; simp [h]

theorem prost_varint_ge {n : Nat} (h : 128 ≤ n) :
    varint n = BitVec.ofNat 8 (n % 128 + 128) :: varint (n / 128) := by
  rw [varint]
  have hlt : ¬ n < 128 := by omega
  simp [hlt]

theorem e2eReadProstVarint_varint (n : Nat) (rest : List (BitVec 8)) :
    e2eReadProstVarint (varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · rw [prost_varint_lt h, List.singleton_append, e2eReadProstVarint]
      have htn : (BitVec.ofNat 8 n).toNat = n := Nat.mod_eq_of_lt (by omega)
      simp [htn, h]
    · have hge : 128 ≤ n := by omega
      rw [prost_varint_ge hge, List.cons_append, e2eReadProstVarint]
      have htn : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 :=
        Nat.mod_eq_of_lt (by omega)
      have hlt : ¬ (n % 128 + 128 < 128) := by omega
      simp only [htn, hlt, ↓reduceIte]
      rw [ih (n / 128) (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

theorem u32_ofNat_toBitVec (v : BitVec 32) : (UInt32.ofNat v.toNat).toBitVec = v := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat % 2 ^ 32 = v.toNat
  exact Nat.mod_eq_of_lt v.isLt

theorem m_bytes_expand (m : PreKeyMessageFields) :
    wirePrekey :: m.bytes =
      3#8 :: 0x44#8 ::
        (uint32Field 1 m.opkId ++
         (0x12#8 :: 0x21#8 :: 0x05#8 :: m.baseKey.toList) ++
         (0x1a#8 :: 0x21#8 :: 0x05#8 :: m.idPub.toList) ++
         (0x22#8 :: (varint m.inner.length ++ m.inner)) ++
         (0x28#8 :: varint m.regId.toNat) ++
         (0x30#8 :: varint m.spkId.toNat) ++
         (0x38#8 :: varint m.kpkId.toNat) ++
         (0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList)) := by
  have hwp : wirePrekey = 3#8 := rfl
  have hvb : versionByte currentVersion = 0x44#8 := by decide
  have hk2 : key 2 2 = [0x12#8] := by rw [key, prost_varint_lt (by decide)]
  have hv33 : varint 33 = [0x21#8] := by rw [prost_varint_lt (by decide)]
  have hk3 : key 3 2 = [0x1a#8] := by rw [key, prost_varint_lt (by decide)]
  have hk4 : key 4 2 = [0x22#8] := by rw [key, prost_varint_lt (by decide)]
  have hk5 : key 5 0 = [0x28#8] := by rw [key, prost_varint_lt (by decide)]
  have hk6 : key 6 0 = [0x30#8] := by rw [key, prost_varint_lt (by decide)]
  have hk7 : key 7 0 = [0x38#8] := by rw [key, prost_varint_lt (by decide)]
  have hk8 : key 8 2 = [0x42#8] := by rw [key, prost_varint_lt (by decide)]
  have hv1569 : varint 1569 = [0xa1#8, 0x0c#8] := by
    rw [prost_varint_ge (by decide), prost_varint_lt (by decide)]
  have hbk_len : (djbKey m.baseKey).length = 33 := by simp [djbKey]
  have hik_len : (djbKey m.idPub).length = 33 := by simp [djbKey]
  have hct_len : (kyberKey m.kyberCt).length = 1569 := by simp [kyberKey]
  rw [hwp, PreKeyMessageFields.bytes, hvb, ProtoPreKeySignalMessage.encode]
  simp only [bytesField, uint32Field, hbk_len, hik_len, hct_len, hk2, hv33, hk3, hk4, hk5, hk6,
    hk7, hk8, hv1569]
  simp only [djbKey, kyberKey, List.cons_append, List.nil_append, List.append_assoc]

theorem e2eDecodePreKeyRaw_bytes (m : PreKeyMessageFields) :
    e2eDecodePreKeyRaw (wirePrekey :: m.bytes) = some m := by
  rw [m_bytes_expand]; simp only [List.cons_append, List.append_assoc]; unfold e2eDecodePreKeyRaw; dsimp only
  rw [show (3#8 == wirePrekey && 0x44#8 == versionByte currentVersion) = true by decide, ite_eq_left rfl]
  let t8 := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList
  let t7 := 0x38#8 :: (varint m.kpkId.toNat ++ t8)
  let t6 := 0x30#8 :: (varint m.spkId.toNat ++ t7)
  let t5 := 0x28#8 :: (varint m.regId.toNat ++ t6)
  let t4 := 0x22#8 :: (varint m.inner.length ++ (m.inner ++ t5))
  let t3 := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (m.idPub.toList ++ t4)
  let t2 := 0x12#8 :: 0x21#8 :: 0x05#8 :: (m.baseKey.toList ++ t3)
  have hopt : e2eParseOptPreKeyId (uint32Field 1 m.opkId ++ t2) = some (m.opkId.map CryptoVerification.E2E.u32, t2) := by
    cases ho : m.opkId with
    | none => simp [uint32Field, e2eParseOptPreKeyId, t2]
    | some v =>
      have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
      simp only [uint32Field, hk1, List.nil_append, List.cons_append, e2eParseOptPreKeyId,
        beq_self_eq_true, ↓reduceIte, e2eReadProstVarint_varint, Option.map_some]
      exact congrArg some (Prod.ext (congrArg some (UInt32.eq_of_toBitVec_eq (u32_ofNat_toBitVec v))) rfl)
  have hbk_len : m.baseKey.toList.length = 32 := m.baseKey.2
  have hid_len : m.idPub.toList.length = 32 := m.idPub.2
  have hct_len : m.kyberCt.toList.length = 1568 := m.kyberCt.2
  have hdjb (tag : BitVec 8) (k rest : List (BitVec 8)) (hk : k.length = 32) :
      e2eParseDjbKeyField tag (tag :: 0x21#8 :: 0x05#8 :: (k ++ rest)) = some (k, rest) := by
    unfold e2eParseDjbKeyField
    simp only [beq_self_eq_true, Bool.true_and, List.length_append, hk, Nat.le_add_right, decide_true, ↓reduceIte]
    rw [List.take_left' hk, List.drop_left' hk]
  have hf4 : e2eParseInnerMsgField t4 = some (m.inner, t5) := by
    unfold e2eParseInnerMsgField
    simp only [t4, e2eReadProstVarint_varint, Option.bind_some, List.length_append, Nat.le_add_right,
      decide_true, ↓reduceIte, List.take_left, List.drop_left]
  rw [hopt]; simp only [Option.bind_some]
  rw [hdjb _ _ _ hbk_len, Option.bind_some, hdjb _ _ _ hid_len, Option.bind_some, hf4, Option.bind_some]
  simp only [t5, t6, t7, t8, e2eParseUint32Field, beq_self_eq_true, ↓reduceIte, e2eReadProstVarint_varint,
    Option.map_some, Option.bind_some, e2eParseKyberCtField, hct_len, le_refl, decide_true,
    List.take_of_length_le (show m.kyberCt.toList.length ≤ 1568 by omega), hbk_len, hid_len, ↓reduceDIte, Option.some.injEq]
  cases m; simp only [u32_ofNat_toBitVec]; cases ‹Option (BitVec 32)› <;> rfl

theorem e2eDecodePreKeyMsg_bytes (m : PreKeyMessageFields) :
    e2eDecodePreKeyMsg (wirePrekey :: m.bytes) = some m := by
  unfold e2eDecodePreKeyMsg
  rw [e2eDecodePreKeyRaw_bytes m]
  simp

theorem eq_bytes_of_e2eDecodePreKeyMsg {bs : List (BitVec 8)} {m : PreKeyMessageFields}
    (h : e2eDecodePreKeyMsg bs = some m) : bs = wirePrekey :: m.bytes := by
  unfold e2eDecodePreKeyMsg at h
  cases hr : e2eDecodePreKeyRaw bs with
  | none => simp [hr] at h
  | some m' =>
    simp only [hr] at h
    split_ifs at h with heq
    · simp only [Option.some.injEq] at h
      subst h
      exact beq_iff_eq.mp heq

theorem inner_len_lt_bytes (m : PreKeyMessageFields) :
    m.inner.length < (wirePrekey :: m.bytes).length := by
  rw [m_bytes_expand]
  simp only [List.length_cons, List.length_append]
  omega

/-! ## 2. Pure byte-step parser (`Core4`, `PkSt`, `pkStep`, `runFrom`) -/

@[expose] def expLo  : Nat := 0x1a05211200084403
@[expose] def expMid : Nat := 0x0030002800220521
@[expose] def expHi  : Nat := 0x0000080ca1420038

@[expose] def pkExpByte (st : Nat) : Nat :=
  let sh := (st &&& 7) <<< 3
  let tbl := if st < 8 then expLo else if st < 16 then expMid else expHi
  (tbl >>> sh) &&& 255

/-- Bitmask `2^3 + 2^11 + 2^13 + 2^15 + 2^17 = 174088` (`0x2A808`). -/
@[expose] def pkIsVar (st : Nat) : Bool :=
  ((174088 >>> st) &&& 1) == 1

/-- Bitmask `2^6 + 2^9 = 576` (`0x240`). -/
@[expose] def pkIs69 (st : Nat) : Bool :=
  ((576 >>> st) &&& 1) == 1

/-- Control-flow registers `(xD = st, xS = 9 * pos, xP = acc, xF = vp)` of the parser loop. -/
structure Core4 where
  st  : Nat
  pos : Nat
  acc : Nat
  vp  : Nat
  deriving DecidableEq

/-- Full pure state of the parser loop (`core` + 10 scratch output slots `hp + 0 .. hp + 9`). -/
structure PkSt where
  core  : Core4
  slots : Nat → Nat

@[expose] def init4 : Core4 := ⟨0, 0, 0, 1⟩

@[expose] def PkSt.init (m0 : Nat → Nat) (hp : Nat) : PkSt :=
  { core := init4
    slots := Function.update (Function.update (fun j => m0 (hp + j)) 0 0) 1 0 }

/-- Single-iteration transition on `Core4`. -/
@[expose] def step4 (N_c : Nat) (bs : List (BitVec 8)) (q : Core4) : Core4 :=
  if _hpos : q.pos < N_c then
    if hbs : q.pos < bs.length then
      let b := (bs[q.pos]'hbs).toNat
      if pkIsVar q.st then
        let d := b % 128
        let cont := b / 128
        let cap := if q.st = 11 then N_c else 4294967295
        let q1 := (cap - q.acc) / q.vp
        if q1 < d then { q with st := 23 }
        else
          let acc1 := q.acc + d * q.vp
          let pos1 := q.pos + 1
          if cont = 1 then
            let q2 := (cap - acc1) / 128
            if q2 < q.vp then ⟨23, pos1, acc1, q.vp⟩
            else ⟨q.st, pos1, acc1, q.vp * 128⟩
          else
            if 1 < q.vp ∧ d = 0 then ⟨23, pos1, acc1, q.vp⟩
            else if q.st = 11 then
              let rem1 := N_c - pos1
              if rem1 < acc1 then ⟨23, pos1, acc1, q.vp⟩
              else ⟨12, pos1 + acc1, 0, 1⟩
            else ⟨q.st + 1, pos1, 0, 1⟩
      else if q.st = 2 then
        if b = 8 then { q with st := 3, pos := q.pos + 1 }
        else { q with st := 4 }
      else
        if b = pkExpByte q.st then
          let pos1 := q.pos + 1
          let rem1 := N_c - pos1
          if pkIs69 q.st then
            if rem1 < 32 then { q with st := 23, pos := pos1 }
            else { q with st := q.st + 1, pos := pos1 + 32 }
          else if q.st = 21 then
            if rem1 = 1568 then { q with st := 22, pos := N_c }
            else { q with st := 23, pos := pos1 }
          else { q with st := q.st + 1, pos := pos1 }
        else { q with st := 23 }
    else { q with st := 23 }
  else { q with st := 23 }

/-- Single-iteration transition on `PkSt` (`core` evolves purely via `step4`). -/
@[expose] def pkStep (N_c : Nat) (bs : List (BitVec 8)) (s : PkSt) : PkSt :=
  let q := s.core
  let slots' :=
    if _hpos : q.pos < N_c then
      if hbs : q.pos < bs.length then
        let b := (bs[q.pos]'hbs).toNat
        if pkIsVar q.st then
          let d := b % 128
          let cont := b / 128
          let cap := if q.st = 11 then N_c else 4294967295
          let q1 := (cap - q.acc) / q.vp
          if q1 < d then s.slots
          else
            let acc1 := q.acc + d * q.vp
            let pos1 := q.pos + 1
            if cont = 1 then s.slots
            else if 1 < q.vp ∧ d = 0 then s.slots
            else
              let sl1 := Function.update s.slots (q.st / 2) acc1
              if q.st = 11 then
                if N_c - pos1 < acc1 then sl1
                else Function.update sl1 4 (9 * pos1)
              else sl1
        else if q.st = 2 then
          if b = 8 then Function.update s.slots 0 1 else s.slots
        else if b = pkExpByte q.st then
          let pos1 := q.pos + 1
          let rem1 := N_c - pos1
          if pkIs69 q.st then
            if rem1 < 32 then s.slots
            else Function.update s.slots (q.st / 3) (9 * pos1)
          else if q.st = 21 then
            if rem1 = 1568 then Function.update s.slots 9 (9 * pos1)
            else s.slots
          else s.slots
        else s.slots
      else s.slots
    else s.slots
  { core := step4 N_c bs q, slots := slots' }

@[simp] theorem pkStep_core (N_c : Nat) (bs : List (BitVec 8)) (s : PkSt) :
    (pkStep N_c bs s).core = step4 N_c bs s.core := rfl

@[simp] theorem pkStep_iterate_core (N_c : Nat) (bs : List (BitVec 8)) :
    ∀ (j : Nat) (s : PkSt), ((pkStep N_c bs)^[j] s).core = (step4 N_c bs)^[j] s.core
  | 0, _ => rfl
  | j + 1, s => by simp [Function.iterate_succ_apply, pkStep_iterate_core N_c bs j]

/-! ## 3. Well-formedness, potential bound (`≤ 43 + N_c / 128`), and `runFrom` -/

@[expose] def Core4.wf (N_c : Nat) (q : Core4) : Prop :=
  q.st ≤ 23 ∧
  q.pos ≤ N_c ∧
  1 ≤ q.vp ∧
  q.acc ≤ max 4294967295 N_c ∧
  q.vp ≤ max 4294967295 N_c ∧
  (pkIsVar q.st = true ∧ 1 < q.vp → q.vp ≤ if q.st = 11 then N_c else 4294967295) ∧
  (pkIsVar q.st = true → q.acc < q.vp) ∧
  (pkIsVar q.st = false ∧ q.st ≤ 21 → q.acc = 0 ∧ q.vp = 1)

theorem init4_wf (N_c : Nat) : init4.wf N_c := by
  refine ⟨by decide, Nat.zero_le _, le_rfl, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _)
  · rintro ⟨h, -⟩; simp [init4, pkIsVar] at h
  · intro h; simp [init4, pkIsVar] at h
  · intro _; exact ⟨rfl, rfl⟩

theorem wf_fail {N_c pos acc vp : Nat} (hp : pos ≤ N_c) (hv1 : 1 ≤ vp)
    (ha : acc ≤ max 4294967295 N_c) (hv : vp ≤ max 4294967295 N_c) :
    (Core4.mk 23 pos acc vp).wf N_c :=
  ⟨le_rfl, hp, hv1, ha, hv, by rintro ⟨h, -⟩; simp [pkIsVar] at h,
    by intro h; simp [pkIsVar] at h, by dsimp only; rintro ⟨-, h⟩; omega⟩

@[expose] def u32Rem (vp : Nat) : Nat :=
  if vp ≤ 1 then 5
  else if vp ≤ 128 then 4
  else if vp ≤ 16384 then 3
  else if vp ≤ 2097152 then 2
  else if vp ≤ 33554431 then 1
  else 0

theorem u32Rem_le (vp : Nat) : u32Rem vp ≤ 5 := by
  unfold u32Rem; split_ifs <;> omega

theorem u32Rem_mul128 {vp : Nat} (_h1 : 1 ≤ vp) (hcap : vp * 128 ≤ 4294967295) :
    u32Rem (vp * 128) < u32Rem vp := by
  unfold u32Rem; split_ifs <;> omega

@[expose] def pkPot4 (N_c : Nat) (q : Core4) : Nat :=
  if 21 < q.st then 0
  else
    (22 - q.st)
    + (if q.st ≤ 3 then 5 else 0)
    + (if q.st ≤ 11 then N_c / 128 + 1 else 0)
    + (if q.st ≤ 13 then 5 else 0)
    + (if q.st ≤ 15 then 5 else 0)
    + (if q.st ≤ 17 then 5 else 0)
    - (if q.st = 3 ∨ q.st = 13 ∨ q.st = 15 ∨ q.st = 17 then 5 - u32Rem q.vp
       else if q.st = 11 then min (N_c / 128 + 1) (if q.vp ≤ 1 then 0 else q.vp / 128 + 1)
       else 0)

theorem pkPot4_init (N_c : Nat) : pkPot4 N_c init4 = 43 + N_c / 128 := by
  unfold pkPot4 init4 u32Rem
  simp
  omega

theorem isVar_iff_cases {st : Nat} (hst : st ≤ 21) :
    pkIsVar st = true ↔ st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17 := by
  have hlt : st < 22 := by omega
  clear hst
  revert hlt
  decide +revert

theorem is69_iff_cases {st : Nat} (hst : st ≤ 21) :
    pkIs69 st = true ↔ st = 6 ∨ st = 9 := by
  have hlt : st < 22 := by omega
  clear hst
  revert hlt
  decide +revert

theorem pkPot4_pos {N_c : Nat} {q : Core4} (hst : q.st ≤ 21) : 1 ≤ pkPot4 N_c q := by
  unfold pkPot4
  have hnot : ¬ 21 < q.st := by omega
  have hu := u32Rem_le q.vp
  have hm := Nat.min_le_left (N_c / 128 + 1) (if q.vp ≤ 1 then 0 else q.vp / 128 + 1)
  rw [ite_eq_right hnot]
  split_ifs <;> omega

theorem step4_wf_and_pot {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c)
    {q : Core4} (hst : q.st ≤ 21) (hwf : q.wf N_c) :
    (step4 N_c bs q).wf N_c ∧ pkPot4 N_c (step4 N_c bs q) < pkPot4 N_c q := by
  obtain ⟨-, hpos_le, hvp1, hacc_m, hvp_m, hv11, hvar_lt, hnvar⟩ := hwf
  have hpot_pos := pkPot4_pos (N_c := N_c) hst
  have hpot23 : ∀ p a v, pkPot4 N_c (Core4.mk 23 p a v) < pkPot4 N_c q := fun p a v => by
    rw [show pkPot4 N_c (Core4.mk 23 p a v) = 0 from rfl]; omega
  unfold step4
  by_cases hpos : q.pos < N_c
  · have hbs : q.pos < bs.length := hN ▸ hpos
    simp only [hpos, hbs, ↓reduceDIte]
    by_cases hv : pkIsVar q.st = true
    · rw [ite_eq_left hv]
      have hv_cases := (isVar_iff_cases hst).mp hv
      have hacc_vp : q.acc < q.vp := hvar_lt hv
      have hd128 : (bs[q.pos]'hbs).toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
      have hcap_m : (if q.st = 11 then N_c else 4294967295) ≤ max 4294967295 N_c := by
        split_ifs <;> [exact Nat.le_max_right _ _; exact Nat.le_max_left _ _]
      by_cases hq1 : ((if q.st = 11 then N_c else 4294967295) - q.acc) / q.vp <
          (bs[q.pos]'hbs).toNat % 128
      · rw [ite_eq_left hq1]
        exact ⟨wf_fail hpos_le hvp1 hacc_m hvp_m, hpot23 _ _ _⟩
      · rw [ite_eq_right hq1]
        set d := (bs[q.pos]'hbs).toNat % 128
        set cap := if q.st = 11 then N_c else 4294967295
        have hmul1 : d * q.vp ≤ cap - q.acc := (Nat.le_div_iff_mul_le hvp1).mp (by omega)
        have hacc1_m : q.acc + d * q.vp ≤ max 4294967295 N_c := by
          by_cases hle : q.acc ≤ cap
          · exact le_trans (by omega) hcap_m
          · have hd0 : d = 0 := by
              have hsub0 : cap - q.acc = 0 := by omega
              rw [hsub0, Nat.zero_div] at hq1; omega
            simpa [hd0] using hacc_m
        have hacc1_lt : q.acc + d * q.vp < q.vp * 128 := by nlinarith
        by_cases hc1 : (bs[q.pos]'hbs).toNat / 128 = 1
        · rw [ite_eq_left hc1]
          by_cases hq2 : (cap - (q.acc + d * q.vp)) / 128 < q.vp
          · rw [ite_eq_left hq2]
            exact ⟨wf_fail (by omega) hvp1 hacc1_m hvp_m, hpot23 _ _ _⟩
          · rw [ite_eq_right hq2]
            have hvp128_le : q.vp * 128 ≤ cap - (q.acc + d * q.vp) :=
              (Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
            have hvp128_cap : q.vp * 128 ≤ cap := le_trans hvp128_le (Nat.sub_le _ _)
            refine ⟨by dsimp only [Core4.wf]; exact ⟨by omega, by omega, by omega, hacc1_m,
              le_trans hvp128_cap hcap_m, fun _ => hvp128_cap, fun _ => hacc1_lt,
              by rintro ⟨h, -⟩; rw [hv] at h; cases h⟩, ?_⟩
            rcases hv_cases with h | h11 | h | h | h
            · dsimp only [cap] at hvp128_cap; rw [ite_eq_right (by omega)] at hvp128_cap
              have := u32Rem_mul128 hvp1 hvp128_cap; have := u32Rem_le q.vp; unfold pkPot4; simp [h]; omega
            · dsimp only [cap] at hvp128_cap; rw [ite_eq_left h11] at hvp128_cap
              have hdiv_eq : (q.vp * 128) / 128 = q.vp := Nat.mul_div_cancel _ (by norm_num)
              unfold pkPot4; simp [h11, hdiv_eq]; split_ifs <;> omega
            all_goals
              dsimp only [cap] at hvp128_cap; rw [ite_eq_right (by omega)] at hvp128_cap
              have := u32Rem_mul128 hvp1 hvp128_cap; have := u32Rem_le q.vp; unfold pkPot4; simp [h]; omega
        · rw [ite_eq_right hc1]
          by_cases hcan : 1 < q.vp ∧ d = 0
          · rw [ite_eq_left hcan]
            exact ⟨wf_fail (by omega) hvp1 hacc1_m hvp_m, hpot23 _ _ _⟩
          · rw [ite_eq_right hcan]
            have h1_m : 1 ≤ max 4294967295 N_c :=
              le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _)
            by_cases h11 : q.st = 11
            · rw [ite_eq_left h11]
              by_cases hrem : N_c - (q.pos + 1) < q.acc + d * q.vp
              · rw [ite_eq_left hrem]
                exact ⟨wf_fail (by omega) hvp1 hacc1_m hvp_m, hpot23 _ _ _⟩
              · rw [ite_eq_right hrem]
                refine ⟨by dsimp only [Core4.wf]; exact ⟨by decide, by omega, le_rfl,
                  Nat.zero_le _, h1_m, by rintro ⟨-, h⟩; omega, by intro h; simp [pkIsVar] at h,
                  fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
                have hm := Nat.min_le_left (N_c / 128 + 1)
                  (if q.vp ≤ 1 then 0 else q.vp / 128 + 1)
                unfold pkPot4; simp [h11]; split_ifs <;> omega
            · rw [ite_eq_right h11]
              have hnot_var : pkIsVar (q.st + 1) = false := by
                rcases hv_cases with h | h | h | h | h <;> rw [h] <;> decide
              refine ⟨by unfold Core4.wf; dsimp only; refine ⟨by omega, by omega, le_rfl,
                Nat.zero_le _, h1_m, ?_, ?_, ?_⟩
                         · rintro ⟨_, h⟩; omega
                         · intro h; rw [hnot_var] at h; cases h
                         · intro _; exact ⟨rfl, rfl⟩, ?_⟩
              have hu := u32Rem_le q.vp
              rcases hv_cases with h | h | h | h | h
              · unfold pkPot4; simp [h]; omega
              · exact (h11 h).elim
              · unfold pkPot4; simp [h]; omega
              · unfold pkPot4; simp [h]; omega
              · unfold pkPot4; simp [h]; omega
    · rw [ite_eq_right hv]
      have hnv : pkIsVar q.st = false := Bool.eq_false_iff.mpr hv
      obtain ⟨hacc0, hvp_eq1⟩ := hnvar ⟨hnv, hst⟩
      by_cases hst2 : q.st = 2
      · rw [ite_eq_left hst2]
        by_cases hb8 : (bs[q.pos]'hbs).toNat = 8
        · rw [ite_eq_left hb8]
          refine ⟨by dsimp only [Core4.wf]; exact ⟨by decide, by omega, hvp1, hacc_m, hvp_m,
            by rintro ⟨-, h⟩; omega, by intro _; omega,
            by rintro ⟨h, -⟩; simp [pkIsVar] at h⟩, ?_⟩
          unfold pkPot4 u32Rem; simp [hst2, hvp_eq1]
        · rw [ite_eq_right hb8]
          refine ⟨by dsimp only [Core4.wf]; exact ⟨by decide, hpos_le, hvp1, hacc_m, hvp_m,
            by rintro ⟨-, h⟩; omega, by intro h; simp [pkIsVar] at h,
            fun _ => ⟨hacc0, hvp_eq1⟩⟩, ?_⟩
          unfold pkPot4; simp [hst2]
      · rw [ite_eq_right hst2]
        by_cases hexp : (bs[q.pos]'hbs).toNat = pkExpByte q.st
        · rw [ite_eq_left hexp]
          by_cases h69 : pkIs69 q.st = true
          · rw [ite_eq_left h69]
            have h69_cases := (is69_iff_cases hst).mp h69
            by_cases hr32 : N_c - (q.pos + 1) < 32
            · rw [ite_eq_left hr32]
              exact ⟨wf_fail (by omega) hvp1 hacc_m hvp_m, hpot23 _ _ _⟩
            · rw [ite_eq_right hr32]
              have hnv_next : pkIsVar (q.st + 1) = false := by
                rcases h69_cases with h | h <;> rw [h] <;> decide
              refine ⟨by unfold Core4.wf; dsimp only; refine ⟨by omega, by omega, hvp1, hacc_m,
                hvp_m, ?_, ?_, ?_⟩
                         · rintro ⟨_, h⟩; omega
                         · intro h; rw [hnv_next] at h; cases h
                         · intro _; exact ⟨hacc0, hvp_eq1⟩, ?_⟩
              rcases h69_cases with h | h <;> (unfold pkPot4; simp [h])
          · rw [ite_eq_right h69]
            by_cases h21 : q.st = 21
            · rw [ite_eq_left h21]
              by_cases hr1568 : N_c - (q.pos + 1) = 1568
              · rw [ite_eq_left hr1568]
                refine ⟨by dsimp only [Core4.wf]; exact ⟨by decide, le_rfl, hvp1, hacc_m, hvp_m,
                  by rintro ⟨h, -⟩; simp [pkIsVar] at h,
                  by intro h; simp [pkIsVar] at h, by rintro ⟨-, h⟩; omega⟩, ?_⟩
                exact hpot_pos
              · rw [ite_eq_right hr1568]
                exact ⟨wf_fail (by omega) hvp1 hacc_m hvp_m, hpot23 _ _ _⟩
            · rw [ite_eq_right h21]
              refine ⟨by unfold Core4.wf; dsimp only; refine ⟨by omega, by omega, hvp1, hacc_m,
                hvp_m, ?_, ?_, ?_⟩
                         · rintro ⟨_, h⟩; omega
                         · intro _; omega
                         · intro _; exact ⟨hacc0, hvp_eq1⟩, ?_⟩
              have hst_lt : q.st < 21 := by omega
              have hfin : ∀ s < 21, pkPot4 N_c ⟨s + 1, q.pos + 1, 0, 1⟩ < pkPot4 N_c ⟨s, q.pos, 0, 1⟩ := by
                intro s hs
                unfold pkPot4 u32Rem
                interval_cases s <;> (simp; try omega)
              have hq_eq : q = ⟨q.st, q.pos, 0, 1⟩ := by
                cases q; dsimp at hacc0 hvp_eq1; subst hacc0 hvp_eq1; rfl
              rw [hq_eq]
              exact hfin q.st hst_lt
        · rw [ite_eq_right hexp]
          exact ⟨wf_fail hpos_le hvp1 hacc_m hvp_m, hpot23 _ _ _⟩
  · simp only [hpos, ↓reduceDIte]
    exact ⟨wf_fail hpos_le hvp1 hacc_m hvp_m, hpot23 _ _ _⟩

/-- Remaining iterations until `21 < q.st`. -/
@[expose] def stepsLeft (N_c : Nat) (bs : List (BitVec 8)) : Nat → Core4 → Nat
  | 0, _ => 0
  | F + 1, q => if 21 < q.st then 0 else 1 + stepsLeft N_c bs F (step4 N_c bs q)

/-- Fuel-bounded execution of `pkStep` until `21 < s.core.st`. -/
@[expose] def runFrom : Nat → Nat → List (BitVec 8) → PkSt → PkSt
  | 0, _, _, s => s
  | F + 1, N_c, bs, s => if 21 < s.core.st then s else runFrom F N_c bs (pkStep N_c bs s)

theorem stepsLeft_irrel {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (F1 F2 : Nat) (q : Core4), q.wf N_c → pkPot4 N_c q ≤ F1 → pkPot4 N_c q ≤ F2 →
      stepsLeft N_c bs F1 q = stepsLeft N_c bs F2 q
  | 0, F2, q, _, h1, _ => by
    by_cases hgt : 21 < q.st
    · cases F2 <;> simp [stepsLeft, hgt]
    · have := pkPot4_pos (N_c := N_c) (by omega : q.st ≤ 21); omega
  | F1 + 1, 0, q, _, _, h2 => by
    by_cases hgt : 21 < q.st
    · simp [stepsLeft, hgt]
    · have := pkPot4_pos (N_c := N_c) (by omega : q.st ≤ 21); omega
  | F1 + 1, F2 + 1, q, hwf, h1, h2 => by
    simp only [stepsLeft]
    split_ifs with hgt
    · rfl
    · obtain ⟨hwf', hlt⟩ := step4_wf_and_pot bs hN (by omega) hwf
      rw [stepsLeft_irrel bs hN F1 F2 (step4 N_c bs q) hwf' (by omega) (by omega)]

theorem runFrom_irrel {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (F1 F2 : Nat) (s : PkSt), s.core.wf N_c → pkPot4 N_c s.core ≤ F1 → pkPot4 N_c s.core ≤ F2 →
      runFrom F1 N_c bs s = runFrom F2 N_c bs s
  | 0, F2, s, _, h1, _ => by
    by_cases hgt : 21 < s.core.st
    · cases F2 <;> simp [runFrom, hgt]
    · have := pkPot4_pos (N_c := N_c) (by omega : s.core.st ≤ 21); omega
  | F1 + 1, 0, s, _, _, h2 => by
    by_cases hgt : 21 < s.core.st
    · simp [runFrom, hgt]
    · have := pkPot4_pos (N_c := N_c) (by omega : s.core.st ≤ 21); omega
  | F1 + 1, F2 + 1, s, hwf, h1, h2 => by
    simp only [runFrom]
    split_ifs with hgt
    · rfl
    · obtain ⟨hwf', hlt⟩ := step4_wf_and_pot bs hN (by omega) hwf
      exact runFrom_irrel bs hN F1 F2 (pkStep N_c bs s) (by simpa using hwf')
        (by simpa using by omega) (by simpa using by omega)

theorem runFrom_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {s : PkSt} (hst : s.core.st ≤ 21) (hwf : s.core.wf N_c) (hF : pkPot4 N_c s.core ≤ F) :
    runFrom F N_c bs s = runFrom F N_c bs (pkStep N_c bs s) := by
  obtain ⟨hwf', hlt⟩ := step4_wf_and_pot bs hN hst hwf
  cases F with
  | zero => have := pkPot4_pos (N_c := N_c) hst; omega
  | succ F =>
    rw [runFrom, ite_eq_right (by omega)]
    exact runFrom_irrel bs hN F (F + 1) (pkStep N_c bs s) (by simpa using hwf')
      (by simpa using by omega) (by simpa using by omega)

theorem runFrom_halt {F N_c : Nat} {bs : List (BitVec 8)} {s : PkSt} (hgt : 21 < s.core.st) :
    runFrom F N_c bs s = s := by
  cases F <;> simp [runFrom, hgt]

theorem stepsLeft_rem {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (j F : Nat) (q : Core4), q.wf N_c → pkPot4 N_c q ≤ F → j ≤ stepsLeft N_c bs F q →
      ((step4 N_c bs)^[j] q).wf N_c ∧
      pkPot4 N_c ((step4 N_c bs)^[j] q) ≤ pkPot4 N_c q ∧
      stepsLeft N_c bs F ((step4 N_c bs)^[j] q) = stepsLeft N_c bs F q - j
  | 0, F, q, hwf, _, _ => ⟨hwf, le_rfl, Nat.sub_zero _⟩
  | j + 1, 0, _, _, _, hj => by simp [stepsLeft] at hj
  | j + 1, F + 1, q, hwf, hF, hj => by
    simp only [stepsLeft] at hj
    by_cases hgt : 21 < q.st
    · simp [hgt] at hj
    · rw [ite_eq_right hgt] at hj
      obtain ⟨hwf', hlt⟩ := step4_wf_and_pot bs hN (by omega) hwf
      obtain ⟨hwf_j, hpot_j, hrem_j⟩ :=
        stepsLeft_rem bs hN j F (step4 N_c bs q) hwf' (by omega) (by omega)
      rw [Function.iterate_succ_apply]
      refine ⟨hwf_j, le_trans hpot_j (le_of_lt hlt), ?_⟩
      have hirr := stepsLeft_irrel bs hN F (F + 1) ((step4 N_c bs)^[j] (step4 N_c bs q))
        hwf_j (by omega) (by omega)
      rw [← hirr, hrem_j, stepsLeft, ite_eq_right hgt]
      omega

theorem stepsLeft_spec {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (F : Nat) (s : PkSt), s.core.wf N_c → pkPot4 N_c s.core ≤ F →
      let K := stepsLeft N_c bs F s.core
      K ≤ F ∧
      runFrom F N_c bs s = (pkStep N_c bs)^[K] s ∧
      (∀ j, j < K → (((step4 N_c bs)^[j] s.core).st ≤ 21 ∧ ((step4 N_c bs)^[j] s.core).wf N_c)) ∧
      21 < ((step4 N_c bs)^[K] s.core).st ∧
      ((step4 N_c bs)^[K] s.core).wf N_c ∧
      (∀ j, j ≤ K → stepsLeft N_c bs F ((step4 N_c bs)^[j] s.core) = K - j)
  | 0, s, hwf, hF => by
    have hgt : 21 < s.core.st := by
      by_contra hle; have := pkPot4_pos (N_c := N_c) (by omega : s.core.st ≤ 21); omega
    refine ⟨le_rfl, rfl, fun j hj => by simp [stepsLeft] at hj, hgt, hwf, fun j hj => ?_⟩
    simp only [stepsLeft] at hj ⊢
    obtain rfl : j = 0 := by omega
    rfl
  | F + 1, s, hwf, hF => by
    dsimp only
    by_cases hgt : 21 < s.core.st
    · have hK0 : stepsLeft N_c bs (F + 1) s.core = 0 := by simp [stepsLeft, hgt]
      simp only [hK0]
      exact ⟨Nat.zero_le _, by simp [runFrom, hgt], fun j hj => by omega, hgt, hwf,
        fun j hj => by rcases Nat.eq_zero_of_le_zero hj with rfl; exact hK0⟩
    · obtain ⟨hwf', hlt⟩ := step4_wf_and_pot bs hN (by omega) hwf
      have hspec := stepsLeft_spec bs hN F (pkStep N_c bs s) (by simpa using hwf')
        (by dsimp only [pkStep_core]; omega)
      dsimp only [pkStep_core] at hspec
      obtain ⟨hKle, hrun, hmid, hend, hwf_end, _⟩ := hspec
      have hK_eq : stepsLeft N_c bs (F + 1) s.core = 1 + stepsLeft N_c bs F (step4 N_c bs s.core) :=
        by simp [stepsLeft, hgt]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hK_eq, Nat.add_comm 1, Function.iterate_succ_apply, runFrom, ite_eq_right hgt, hrun]
      · intro j hj
        rw [hK_eq] at hj
        rcases j with _ | j
        · simp only [Function.iterate_zero_apply]; exact ⟨by omega, hwf⟩
        · simpa [Function.iterate_succ_apply] using hmid j (by omega)
      · rw [hK_eq, Nat.add_comm 1, Function.iterate_succ_apply]
        exact hend
      · rw [hK_eq, Nat.add_comm 1, Function.iterate_succ_apply]
        exact hwf_end
      · intro j hj
        exact (stepsLeft_rem bs hN j (F + 1) s.core hwf hF hj).2.2

/-! ## 4. Exact correspondence between `runFrom` and `e2eDecodePreKeyMsg` -/

set_option linter.unusedSimpArgs false

theorem drop_eq_cons_iff {α : Type} (l : List α) (pos : Nat) (x : α) (tail : List α) :
    l.drop pos = x :: tail ↔ ∃ h : pos < l.length, l[pos]'h = x ∧ l.drop (pos + 1) = tail := by
  constructor
  · intro hd
    have hlt : pos < l.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hd
      cases hd
    refine ⟨hlt, ?_, ?_⟩
    · have := List.drop_eq_getElem_cons hlt
      rw [hd] at this
      exact (List.cons.inj this).1.symm
    · have := List.drop_eq_getElem_cons hlt
      rw [hd] at this
      exact (List.cons.inj this).2.symm
  · rintro ⟨hlt, rfl, rfl⟩
    exact List.drop_eq_getElem_cons hlt

theorem drop_take_of_drop_append {α : Type} {l a b : List α} {pos : Nat}
    (hpos : pos ≤ l.length) (h : l.drop pos = a ++ b) :
    pos + a.length ≤ l.length ∧ (l.drop pos).take a.length = a ∧ l.drop (pos + a.length) = b := by
  have hlen : (l.drop pos).length = a.length + b.length := by rw [h, List.length_append]
  rw [List.length_drop] at hlen
  refine ⟨by omega, by rw [h, List.take_left], ?_⟩
  rw [← List.drop_drop, h, List.drop_left]

private theorem runFrom_varint_fwd {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st : Nat} (hst : st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17) (hi : Nat) :
    ∀ (pos acc vp : Nat) (slots : Nat → Nat) (rest : List (BitVec 8)),
      bs.drop pos = varint hi ++ rest →
      1 ≤ vp → acc < vp →
      acc + hi * vp ≤ (if st = 11 then N_c else 4294967295) →
      (1 < vp → 0 < hi) → (1 < vp → vp ≤ (if st = 11 then N_c else 4294967295)) →
      (st = 11 → pos + (varint hi).length + (acc + hi * vp) ≤ N_c) →
      pkPot4 N_c ⟨st, pos, acc, vp⟩ ≤ F →
      runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
        runFrom F N_c bs (let v := acc + hi * vp; let p' := pos + (varint hi).length
          let sl1 := Function.update slots (st / 2) v
          if st = 11 then ⟨⟨12, p' + v, 0, 1⟩, Function.update sl1 4 (9 * p')⟩
          else ⟨⟨st + 1, p', 0, 1⟩, sl1⟩) := by
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    intro pos acc vp slots rest hdrop hvp1 hacc_lt hcap hpos_hi hvpCap hrem11 hF
    have hv : pkIsVar st = true := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> decide
    have hst_le : st ≤ 21 := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> omega
    let cap := if st = 11 then N_c else 4294967295
    have hcap_m : cap ≤ max 4294967295 N_c := by dsimp only [cap]; split_ifs <;> [exact Nat.le_max_right _ _; exact Nat.le_max_left _ _]
    have hvp_m : vp ≤ max 4294967295 N_c := by
      by_cases h1 : 1 < vp
      · exact le_trans (hvpCap h1) hcap_m
      · exact le_trans (by omega : vp ≤ 4294967295) (Nat.le_max_left _ _)
    have mkWf : ∀ hpos : pos < bs.length, (Core4.mk st pos acc vp).wf N_c := fun hpos => by
      dsimp only [Core4.wf]
      exact ⟨by omega, by omega, hvp1, le_trans (by omega) hcap_m, hvp_m, fun ⟨_, h1⟩ => hvpCap h1,
        fun _ => hacc_lt, by rintro ⟨h, -⟩; rw [hv] at h; cases h⟩
    by_cases hlt : hi < 128
    · rw [prost_varint_lt hlt, List.singleton_append] at hdrop
      obtain ⟨hpos_lt, hb_eq, _⟩ := (drop_eq_cons_iff bs pos _ rest).mp hdrop
      rw [runFrom_step hN (by dsimp only; omega) (mkWf hpos_lt) hF]
      have htn : (bs[pos]'hpos_lt).toNat = hi := by rw [hb_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hq1 : ¬ ((cap - acc) / vp < hi) := not_lt.mpr ((Nat.le_div_iff_mul_le hvp1).mpr (by omega))
      have hc0 : hi / 128 ≠ 1 := by omega
      have hcan : ¬ (1 < vp ∧ hi = 0) := fun ⟨h1, h0⟩ => by have := hpos_hi h1; omega
      have hstep : pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
          let v := acc + hi * vp; let p' := pos + (varint hi).length; let sl1 := Function.update slots (st / 2) v
          if st = 11 then ⟨⟨12, p' + v, 0, 1⟩, Function.update sl1 4 (9 * p')⟩ else ⟨⟨st + 1, p', 0, 1⟩, sl1⟩ := by
        unfold pkStep step4
        dsimp only [cap] at hq1
        by_cases h11 : st = 11
        · have hrem_ok : ¬ (N_c - (pos + 1) < acc + hi * vp) := by
            have := hrem11 h11; rw [prost_varint_lt hlt, List.length_singleton] at this; omega
          simp only [h11, ↓reduceIte] at hq1
          simp only [show pos < N_c by omega, hpos_lt, ↓reduceDIte, hv, h11, ↓reduceIte,
            show pkIsVar 11 = true by decide, htn, Nat.mod_eq_of_lt hlt, hq1, hc0, hcan,
            hrem_ok, prost_varint_lt hlt, List.length_singleton]
        · simp only [h11, ↓reduceIte] at hq1
          simp only [show pos < N_c by omega, hpos_lt, ↓reduceDIte, hv, h11, ↓reduceIte, htn,
            Nat.mod_eq_of_lt hlt, hq1, hc0, hcan, prost_varint_lt hlt, List.length_singleton]
      rw [hstep]
    · have hge : 128 ≤ hi := by omega
      rw [prost_varint_ge hge, List.cons_append] at hdrop
      obtain ⟨hpos_lt, hb_eq, hdrop'⟩ := (drop_eq_cons_iff bs pos _ _).mp hdrop
      have harith : acc + hi % 128 * vp + hi / 128 * (vp * 128) = acc + hi * vp := by
        have hdm := Nat.div_add_mod hi 128
        calc acc + hi % 128 * vp + hi / 128 * (vp * 128) = acc + (128 * (hi / 128) + hi % 128) * vp := by ring
          _ = acc + hi * vp := by rw [hdm]
      have hmul_pos : vp * 128 ≤ hi / 128 * (vp * 128) := by simpa using Nat.mul_le_mul_right (vp * 128) (show 1 ≤ hi / 128 by omega)
      have hwf := mkWf hpos_lt; have hpot' := (step4_wf_and_pot bs hN hst_le hwf).2
      rw [runFrom_step hN (by dsimp only; omega) hwf hF]
      have htn : (bs[pos]'hpos_lt).toNat = hi % 128 + 128 := by rw [hb_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hq1 : ¬ ((cap - acc) / vp < hi % 128) := not_lt.mpr ((Nat.le_div_iff_mul_le hvp1).mpr (by omega))
      have hq2 : ¬ ((cap - (acc + hi % 128 * vp)) / 128 < vp) := not_lt.mpr ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega))
      have hstep : pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ = ⟨⟨st, pos + 1, acc + hi % 128 * vp, vp * 128⟩, slots⟩ := by
        unfold pkStep step4
        simp only [show pos < N_c by omega, hpos_lt, ↓reduceDIte, hv, ↓reduceIte, htn,
          show (hi % 128 + 128) % 128 = hi % 128 by omega, show (hi % 128 + 128) / 128 = 1 by omega]
        dsimp only [cap] at hq1 hq2; simp only [hq1, hq2, ↓reduceIte]
      have hstep4 : step4 N_c bs ⟨st, pos, acc, vp⟩ = ⟨st, pos + 1, acc + hi % 128 * vp, vp * 128⟩ :=
        congrArg PkSt.core hstep
      rw [hstep]; rw [hstep4] at hpot'
      have hlen_eq : pos + 1 + (varint (hi / 128)).length = pos + (varint hi).length := by
        rw [prost_varint_ge hge, List.length_cons]; omega
      rw [ih (hi / 128) (by omega) (pos + 1) (acc + hi % 128 * vp) (vp * 128) slots rest hdrop' (by omega)
        (by have := Nat.mod_lt hi (by norm_num : 0 < 128); nlinarith) (by omega) (fun _ => by omega)
        (fun _ => by dsimp only [cap] at *; omega) (fun h11 => by rw [hlen_eq, harith]; exact hrem11 h11) (by omega)]
      simp only [harith, hlen_eq]

/-- Forward varint traversal on `varint hi ++ rest` (`st ∈ {3, 13, 15, 17}`). -/
theorem runFrom_varint_u32 {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st : Nat} (hst : st = 3 ∨ st = 13 ∨ st = 15 ∨ st = 17) (hi : Nat) :
    ∀ (pos acc vp : Nat) (slots : Nat → Nat) (rest : List (BitVec 8)),
      bs.drop pos = varint hi ++ rest → 1 ≤ vp → acc < vp → acc + hi * vp ≤ 4294967295 →
      (1 < vp → 0 < hi) → pkPot4 N_c ⟨st, pos, acc, vp⟩ ≤ F →
      runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
        runFrom F N_c bs ⟨⟨st + 1, pos + (varint hi).length, 0, 1⟩, Function.update slots (st / 2) (acc + hi * vp)⟩ := by
  intro pos acc vp slots rest hdrop hvp1 hacc_lt hcap hpos_hi hF
  have hne11 : st ≠ 11 := by rcases hst with rfl | rfl | rfl | rfl <;> decide
  have h5 : st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17 := by rcases hst with h | h | h | h <;> simp [h]
  simpa [hne11] using runFrom_varint_fwd hN h5 hi pos acc vp slots rest hdrop hvp1 hacc_lt
    (by simpa [hne11] using hcap) hpos_hi (fun h1 => by
      have : 1 * vp ≤ hi * vp := Nat.mul_le_mul_right vp (hpos_hi h1); simp [hne11]; omega)
    (fun h => (hne11 h).elim) hF

/-- Forward varint traversal on `st = 11` (`varint inner.length ++ inner ++ rest`). -/
theorem runFrom_varint_11 {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c) (hi : Nat) :
    ∀ (pos acc vp : Nat) (slots : Nat → Nat) (inner rest : List (BitVec 8)),
      bs.drop pos = varint hi ++ (inner ++ rest) → inner.length = acc + hi * vp →
      1 ≤ vp → acc < vp → (1 < vp → 0 < hi) → (1 < vp → vp ≤ N_c) → pkPot4 N_c ⟨11, pos, acc, vp⟩ ≤ F →
      runFrom F N_c bs ⟨⟨11, pos, acc, vp⟩, slots⟩ =
        runFrom F N_c bs ⟨⟨12, pos + (varint hi).length + inner.length, 0, 1⟩,
          Function.update (Function.update slots 5 inner.length) 4 (9 * (pos + (varint hi).length))⟩ := by
  intro pos acc vp slots inner rest hdrop hlen hvp1 hacc_lt hpos_hi hvpN hF
  have hpos_le : pos ≤ bs.length := by
    have hv_ne : varint hi ≠ [] := by by_cases h : hi < 128 <;> [simp [prost_varint_lt h]; simp [prost_varint_ge (by omega : 128 ≤ hi)]]
    by_contra hgt; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; exact hv_ne (List.append_eq_nil_iff.mp hdrop.symm).1
  obtain ⟨hrem_b, -, hd2⟩ := drop_take_of_drop_append hpos_le hdrop
  obtain ⟨hin_b, -, -⟩ := drop_take_of_drop_append hrem_b hd2
  simpa [hlen] using runFrom_varint_fwd hN (Or.inr (Or.inl rfl)) hi pos acc vp slots (inner ++ rest) hdrop hvp1 hacc_lt
    (by simp; omega) hpos_hi (fun h1 => by simpa using hvpN h1) (fun _ => by omega) hF

/-- Inverse varint lemma: if `runFrom` from a varint state reaches `st = 22`, the input at `pos`
begins with a canonical `varint hi` and transitions cleanly to the post-varint state. -/
theorem runFrom_varint_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st : Nat} (hst : st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17) :
    ∀ (rem : Nat) (pos acc vp : Nat) (slots : Nat → Nat),
      N_c - pos = rem →
      (Core4.mk st pos acc vp).wf N_c →
      pkPot4 N_c ⟨st, pos, acc, vp⟩ ≤ F →
      (runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 22 →
      ∃ (hi : Nat),
        let n := acc + hi * vp
        let cap := if st = 11 then N_c else 4294967295
        n ≤ cap ∧
        (1 < vp → 0 < hi) ∧
        bs.drop pos = varint hi ++ bs.drop (pos + (varint hi).length) ∧
        if st = 11 then
          pos + (varint hi).length + n ≤ N_c ∧
          runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
            runFrom F N_c bs ⟨⟨12, pos + (varint hi).length + n, 0, 1⟩,
              Function.update (Function.update slots 5 n) 4 (9 * (pos + (varint hi).length))⟩
        else
          runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
            runFrom F N_c bs ⟨⟨st + 1, pos + (varint hi).length, 0, 1⟩,
              Function.update slots (st / 2) n⟩ := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos acc vp slots hrem hwf hF hok
    have hv : pkIsVar st = true := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> decide
    have hst_le : st ≤ 21 := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpot' := (step4_wf_and_pot bs hN (by dsimp only; exact hst_le) hwf).2
    have hwf' := (step4_wf_and_pot bs hN (by dsimp only; exact hst_le) hwf).1
    have hstep_run := runFrom_step (s := ⟨⟨st, pos, acc, vp⟩, slots⟩) hN
      (by dsimp only; exact hst_le) hwf hF
    rw [hstep_run] at hok ⊢
    by_cases hpos : pos < N_c
    · have hbs : pos < bs.length := hN ▸ hpos
      let b := bs[pos]'hbs
      have hb256 : b.toNat < 256 := b.isLt
      let d := b.toNat % 128
      let cap := if st = 11 then N_c else 4294967295
      have hvp1 : 1 ≤ vp := hwf.2.2.1
      have hpos_le : pos ≤ N_c := hwf.2.1
      by_cases hq1 : (cap - acc) / vp < d
      · have h23 : (pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 23 := by
          unfold pkStep step4; dsimp only [b, d, cap] at hq1; simp [hpos, hbs, hv, hq1]
        rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩) (by rw [h23]; decide),
          h23] at hok
        omega
      · have hmul1 : d * vp ≤ cap - acc := (Nat.le_div_iff_mul_le hvp1).mp (by omega)
        have hacc_le : acc ≤ cap := by
          have hacc_lt : acc < vp := hwf.2.2.2.2.2.2.1 hv
          by_cases h1 : 1 < vp
          · have hvp_cap : vp ≤ cap := hwf.2.2.2.2.2.1 ⟨hv, h1⟩
            omega
          · omega
        by_cases hc1 : b.toNat / 128 = 1
        · by_cases hq2 : (cap - (acc + d * vp)) / 128 < vp
          · have h23 : (pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 23 := by
              unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hq2
              simp [hpos, hbs, hv, hq1, hc1, hq2]
            rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩)
              (by rw [h23]; decide), h23] at hok
            omega
          · have hstep_eq : pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
                ⟨⟨st, pos + 1, acc + d * vp, vp * 128⟩, slots⟩ := by
              unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hq2 ⊢
              simp [hpos, hbs, hv, hq1, hc1, hq2]
            have hstep4_eq : step4 N_c bs ⟨st, pos, acc, vp⟩ =
                ⟨st, pos + 1, acc + d * vp, vp * 128⟩ := congrArg PkSt.core hstep_eq
            rw [hstep_eq] at hok ⊢
            rw [hstep4_eq] at hwf' hpot'
            obtain ⟨hi', hn_le, hpos_hi', hdrop', hrest⟩ :=
              ih (N_c - (pos + 1)) (by omega)
                (pos + 1) (acc + d * vp) (vp * 128) slots rfl hwf' (by omega) hok
            have hhi'_pos : 0 < hi' := hpos_hi' (by omega)
            refine ⟨d + 128 * hi', ?_, fun _ => by omega, ?_, ?_⟩
            · have : acc + (d + 128 * hi') * vp = acc + d * vp + hi' * (vp * 128) := by ring
              change acc + (d + 128 * hi') * vp ≤ cap
              rw [this]; exact hn_le
            · have hge : 128 ≤ d + 128 * hi' := by omega
              have hbv : BitVec.ofNat 8 ((d + 128 * hi') % 128 + 128) = b := by
                apply BitVec.eq_of_toNat_eq
                have hd128 : d < 128 := Nat.mod_lt _ (by norm_num)
                have hmod : (d + 128 * hi') % 128 = d := by omega
                rw [hmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                dsimp only [d]; omega
              have hdiv : (d + 128 * hi') / 128 = hi' := by
                have hd128 : d < 128 := Nat.mod_lt _ (by norm_num); omega
              rw [List.drop_eq_getElem_cons hbs, prost_varint_ge hge, hbv, hdiv, List.cons_append,
                List.length_cons,
                show pos + ((varint hi').length + 1) = pos + 1 + (varint hi').length by omega]
              exact congrArg (b :: ·) hdrop'
            · have hge : 128 ≤ d + 128 * hi' := by omega
              have hdiv : (d + 128 * hi') / 128 = hi' := by
                have hd128 : d < 128 := Nat.mod_lt _ (by norm_num); omega
              have hl_eq : pos + (varint (d + 128 * hi')).length =
                  pos + 1 + (varint hi').length := by
                rw [prost_varint_ge hge, hdiv, List.length_cons]; omega
              have hn_eq : acc + (d + 128 * hi') * vp = acc + d * vp + hi' * (vp * 128) := by ring
              change if st = 11 then _ else _
              rw [hl_eq, hn_eq]
              exact hrest
        · have hblt : b.toNat < 128 := by omega
          have hd_b : d = b.toNat := Nat.mod_eq_of_lt hblt
          by_cases hcan : 1 < vp ∧ d = 0
          · have h23 : (pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 23 := by
              unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hcan
              simp [hpos, hbs, hv, hq1, hc1, hcan]
            rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩)
              (by rw [h23]; decide), h23] at hok
            omega
          · have hbv : BitVec.ofNat 8 d = b := by
              apply BitVec.eq_of_toNat_eq
              rw [hd_b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb256]
            have hdrop_d : bs.drop pos = varint d ++ bs.drop (pos + (varint d).length) := by
              rw [prost_varint_lt (hd_b ▸ hblt), hbv, List.length_singleton, List.singleton_append]
              exact List.drop_eq_getElem_cons hbs
            refine ⟨d, by omega, fun h1 => by by_contra h0; exact hcan ⟨h1, by omega⟩, hdrop_d, ?_⟩
            by_cases h11 : st = 11
            · rw [ite_eq_left h11]
              by_cases hrem1 : N_c - (pos + 1) < acc + d * vp
              · have h23 : (pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 23 := by
                  unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hcan hrem1
                  rw [h11] at hv hq1; simp only [↓reduceIte] at hq1
                  simp [hpos, hbs, hv, hq1, hc1, hcan, h11, hrem1]
                rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩)
                  (by rw [h23]; decide), h23] at hok
                omega
              · rw [prost_varint_lt (hd_b ▸ hblt), List.length_singleton]
                refine ⟨by omega, ?_⟩
                congr 1
                unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hcan hrem1 ⊢
                rw [h11] at hv hq1; simp only [↓reduceIte] at hq1
                simp [hpos, hbs, hv, hq1, hc1, hcan, h11, hrem1]
            · rw [ite_eq_right h11, prost_varint_lt (hd_b ▸ hblt), List.length_singleton]
              congr 1
              unfold pkStep step4; dsimp only [b, d, cap] at hq1 hc1 hcan ⊢
              rw [ite_eq_right h11] at hq1
              simp [hpos, hbs, hv, hq1, hc1, hcan, h11]
    · have h23 : (pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 23 := by
        unfold pkStep step4; simp [hpos]
      rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩) (by rw [h23]; decide),
        h23] at hok
      omega

theorem pkPot4_le_init (N_c st pos acc : Nat) :
    pkPot4 N_c ⟨st, pos, acc, 1⟩ ≤ 43 + N_c / 128 := by
  unfold pkPot4
  by_cases hgt : 21 < st
  · simp [hgt]
  · rw [ite_eq_right hgt]
    have hle (P : Prop) [Decidable P] (c : Nat) : (if P then c else 0) ≤ c := by
      split_ifs <;> omega
    have h1 := hle (st ≤ 3) 5
    have h2 := hle (st ≤ 11) (N_c / 128 + 1)
    have h3 := hle (st ≤ 13) 5
    have h4 := hle (st ≤ 15) 5
    have h5 := hle (st ≤ 17) 5
    dsimp only
    omega

theorem wf_idle (N_c st pos : Nat) (hst : st ≤ 21) (hnv : pkIsVar st = false) (hpos : pos ≤ N_c) :
    (Core4.mk st pos 0 1).wf N_c := by
  unfold Core4.wf
  refine ⟨by dsimp only; omega, hpos, le_rfl, Nat.zero_le _,
    le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _), ?_, ?_, ?_⟩
  · rintro ⟨-, h⟩; dsimp only at h; omega
  · intro h; dsimp only at h; rw [hnv] at h; cases h
  · intro _; exact ⟨rfl, rfl⟩

theorem runFrom_exp_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st pos : Nat} {slots : Nat → Nat} {rest : List (BitVec 8)}
    (hst : st ≤ 20) (hnv : pkIsVar st = false) (hne2 : st ≠ 2) (hn69 : pkIs69 st = false)
    (helt : pkExpByte st < 256)
    (hdrop : bs.drop pos = BitVec.ofNat 8 (pkExpByte st) :: rest)
    (hF : 43 + N_c / 128 ≤ F) :
    runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ =
      runFrom F N_c bs ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩ := by
  obtain ⟨hpos_lt, hb_eq, -⟩ := (drop_eq_cons_iff bs pos _ rest).mp hdrop
  have hpos' : pos < N_c := hN ▸ hpos_lt
  have hwf := wf_idle N_c st pos (by omega) hnv (by omega)
  rw [runFrom_step hN (by dsimp only; omega) hwf (le_trans (pkPot4_le_init N_c st pos 0) hF)]
  have htn : (bs[pos]'hpos_lt).toNat = pkExpByte st := by
    rw [hb_eq]; exact Nat.mod_eq_of_lt helt
  have hne21 : st ≠ 21 := by omega
  unfold pkStep step4
  simp [hpos', hpos_lt, hnv, hne2, htn, hn69, hne21]

theorem runFrom_exp_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st pos : Nat} {slots : Nat → Nat}
    (hst : st ≤ 20) (hnv : pkIsVar st = false) (hne2 : st ≠ 2) (hn69 : pkIs69 st = false)
    (helt : pkExpByte st < 256)
    (hpos_le : pos ≤ N_c) (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 22) :
    pos < N_c ∧
    bs.drop pos = BitVec.ofNat 8 (pkExpByte st) :: bs.drop (pos + 1) ∧
    (runFrom F N_c bs ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩).core.st = 22 := by
  have hwf := wf_idle N_c st pos (by omega) hnv hpos_le
  rw [runFrom_step hN (by dsimp only; omega) hwf (le_trans (pkPot4_le_init N_c st pos 0) hF)] at hok
  have hne21 : st ≠ 21 := by omega
  by_cases hpos : pos < N_c
  · have hbs : pos < bs.length := hN ▸ hpos
    by_cases hexp : (bs[pos]'hbs).toNat = pkExpByte st
    · have hbv : bs[pos]'hbs = BitVec.ofNat 8 (pkExpByte st) := by
        apply BitVec.eq_of_toNat_eq
        rw [hexp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helt]
      have hstep : pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ = ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩ := by
        unfold pkStep step4; simp [hpos, hbs, hnv, hne2, hexp, hn69, hne21]
      rw [hstep] at hok
      exact ⟨hpos, hbv ▸ List.drop_eq_getElem_cons hbs, hok⟩
    · have h23 : (pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 23 := by
        unfold pkStep step4; simp [hpos, hbs, hnv, hne2, hexp]
      rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
        h23] at hok
      omega
  · have h23 : (pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 23 := by
      unfold pkStep step4; simp [hpos]
    rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
      h23] at hok
    omega

theorem runFrom_69_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st pos : Nat} {slots : Nat → Nat} {key rest : List (BitVec 8)}
    (hst : st = 6 ∨ st = 9) (hklen : key.length = 32)
    (hdrop : bs.drop pos = 0x05#8 :: (key ++ rest))
    (hF : 43 + N_c / 128 ≤ F) :
    runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ =
      runFrom F N_c bs ⟨⟨st + 1, pos + 33, 0, 1⟩,
        Function.update slots (st / 3) (9 * (pos + 1))⟩ := by
  have hnv : pkIsVar st = false := by rcases hst with rfl | rfl <;> decide
  have h69 : pkIs69 st = true := by rcases hst with rfl | rfl <;> decide
  have hexp : pkExpByte st = 5 := by rcases hst with rfl | rfl <;> decide
  have hne2 : st ≠ 2 := by rcases hst with rfl | rfl <;> decide
  have hst_le : st ≤ 21 := by rcases hst with rfl | rfl <;> decide
  obtain ⟨hpos_lt, hb_eq, hdrop1⟩ := (drop_eq_cons_iff bs pos _ _).mp hdrop
  obtain ⟨hk_bound, -, -⟩ := drop_take_of_drop_append (by omega) hdrop1
  have hpos' : pos < N_c := hN ▸ hpos_lt
  have hwf := wf_idle N_c st pos hst_le hnv (by omega)
  rw [runFrom_step hN (by dsimp only; exact hst_le) hwf (le_trans (pkPot4_le_init N_c st pos 0) hF)]
  have htn : (bs[pos]'hpos_lt).toNat = pkExpByte st := by rw [hb_eq, hexp]; rfl
  have hrem_ok : ¬ (N_c - (pos + 1) < 32) := by omega
  unfold pkStep step4
  simp [hpos', hpos_lt, hnv, hne2, htn, h69, hrem_ok,
    show pos + 1 + 32 = pos + 33 by omega]

theorem runFrom_69_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st pos : Nat} {slots : Nat → Nat}
    (hst : st = 6 ∨ st = 9) (hpos_le : pos ≤ N_c) (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 22) :
    pos + 33 ≤ N_c ∧
    ((bs.drop (pos + 1)).take 32).length = 32 ∧
    bs.drop pos = 0x05#8 :: ((bs.drop (pos + 1)).take 32 ++ bs.drop (pos + 33)) ∧
    (runFrom F N_c bs ⟨⟨st + 1, pos + 33, 0, 1⟩,
      Function.update slots (st / 3) (9 * (pos + 1))⟩).core.st = 22 := by
  have hnv : pkIsVar st = false := by rcases hst with rfl | rfl <;> decide
  have h69 : pkIs69 st = true := by rcases hst with rfl | rfl <;> decide
  have hexp : pkExpByte st = 5 := by rcases hst with rfl | rfl <;> decide
  have hne2 : st ≠ 2 := by rcases hst with rfl | rfl <;> decide
  have hst_le : st ≤ 21 := by rcases hst with rfl | rfl <;> decide
  have hwf := wf_idle N_c st pos hst_le hnv hpos_le
  rw [runFrom_step hN (by dsimp only; exact hst_le) hwf
    (le_trans (pkPot4_le_init N_c st pos 0) hF)] at hok
  by_cases hpos : pos < N_c
  · have hbs : pos < bs.length := hN ▸ hpos
    by_cases hb5 : (bs[pos]'hbs).toNat = pkExpByte st
    · by_cases hr32 : N_c - (pos + 1) < 32
      · have h23 : (pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 23 := by
          unfold pkStep step4; simp [hpos, hbs, hnv, hne2, hb5, h69, hr32]
        rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
          h23] at hok
        omega
      · have hbv : bs[pos]'hbs = 0x05#8 := by
          apply BitVec.eq_of_toNat_eq; rw [hb5, hexp]; rfl
        have hstep : pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ =
            ⟨⟨st + 1, pos + 33, 0, 1⟩, Function.update slots (st / 3) (9 * (pos + 1))⟩ := by
          unfold pkStep step4
          simp [hpos, hbs, hnv, hne2, hb5, h69, hr32,
            show pos + 1 + 32 = pos + 33 by omega]
        rw [hstep] at hok
        refine ⟨by omega, by simp [List.length_drop, hN]; omega, ?_, hok⟩
        rw [List.drop_eq_getElem_cons hbs, hbv]
        congr 1
        have hsp := List.take_append_drop 32 (bs.drop (pos + 1))
        rw [List.drop_drop, show pos + 1 + 32 = pos + 33 by omega] at hsp
        exact hsp.symm
    · have h23 : (pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 23 := by
        unfold pkStep step4; simp [hpos, hbs, hnv, hne2, hb5]
      rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
        h23] at hok
      omega
  · have h23 : (pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 23 := by
      unfold pkStep step4; simp [hpos]
    rw [runFrom_halt (s := pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
      h23] at hok
    omega

theorem runFrom_21_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {pos : Nat} {slots : Nat → Nat} {ct : List (BitVec 8)}
    (hct : ct.length = 1568)
    (hdrop : bs.drop pos = 0x08#8 :: ct)
    (hF : 43 + N_c / 128 ≤ F) :
    runFrom F N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩ =
      ⟨⟨22, N_c, 0, 1⟩, Function.update slots 9 (9 * (pos + 1))⟩ := by
  have hnv : pkIsVar 21 = false := by decide
  have hn69 : pkIs69 21 = false := by decide
  have hexp : pkExpByte 21 = 8 := by decide
  obtain ⟨hpos_lt, hb_eq, hdrop1⟩ := (drop_eq_cons_iff bs pos _ _).mp hdrop
  have hlen1 : (bs.drop (pos + 1)).length = 1568 := by rw [hdrop1, hct]
  rw [List.length_drop] at hlen1
  have hpos' : pos < N_c := hN ▸ hpos_lt
  have hwf := wf_idle N_c 21 pos (le_refl 21) hnv (by omega)
  rw [runFrom_step hN (by dsimp only; omega) hwf (le_trans (pkPot4_le_init N_c 21 pos 0) hF)]
  have htn : (bs[pos]'hpos_lt).toNat = pkExpByte 21 := by rw [hb_eq, hexp]; rfl
  have hrem1568 : N_c - (pos + 1) = 1568 := by omega
  have hstep : pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩ =
      ⟨⟨22, N_c, 0, 1⟩, Function.update slots 9 (9 * (pos + 1))⟩ := by
    unfold pkStep step4
    simp [hpos', hpos_lt, hnv, htn, hn69, hrem1568]
  rw [hstep, runFrom_halt (by dsimp only; omega)]

theorem runFrom_21_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {pos : Nat} {slots : Nat → Nat}
    (hpos_le : pos ≤ N_c) (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩).core.st = 22) :
    (bs.drop (pos + 1)).length = 1568 ∧
    bs.drop pos = 0x08#8 :: bs.drop (pos + 1) := by
  have hnv : pkIsVar 21 = false := by decide
  have hn69 : pkIs69 21 = false := by decide
  have hexp : pkExpByte 21 = 8 := by decide
  have hwf := wf_idle N_c 21 pos (le_refl 21) hnv hpos_le
  rw [runFrom_step hN (by dsimp only; omega) hwf
    (le_trans (pkPot4_le_init N_c 21 pos 0) hF)] at hok
  by_cases hpos : pos < N_c
  · have hbs : pos < bs.length := hN ▸ hpos
    by_cases hb8 : (bs[pos]'hbs).toNat = pkExpByte 21
    · by_cases hr : N_c - (pos + 1) = 1568
      · have hbv : bs[pos]'hbs = 0x08#8 := by
          apply BitVec.eq_of_toNat_eq; rw [hb8, hexp]; rfl
        exact ⟨by simp [List.length_drop, hN]; omega, hbv ▸ List.drop_eq_getElem_cons hbs⟩
      · have h23 : (pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩).core.st = 23 := by
          unfold pkStep step4; simp [hpos, hbs, hnv, hb8, hn69, hr]
        rw [runFrom_halt (s := pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
          h23] at hok
        omega
    · have h23 : (pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩).core.st = 23 := by
        unfold pkStep step4; simp [hpos, hbs, hnv, hb8]
      rw [runFrom_halt (s := pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
        h23] at hok
      omega
  · have h23 : (pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩).core.st = 23 := by
      unfold pkStep step4; simp [hpos]
    rw [runFrom_halt (s := pkStep N_c bs ⟨⟨21, pos, 0, 1⟩, slots⟩) (by rw [h23]; decide),
      h23] at hok
    omega

/-- Full scratch-slot specification at successful completion (`st = 22`), designed for both
Stage 1 (`wireInnerBytes`) and Stage 2 (`parsePreKeyWire`, `partneredInnerBytes`). -/
@[expose] def PkParsedSlots (bs : List (BitVec 8)) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (hp : Nat) (sl : Nat → Nat) : Prop :=
  sl 0 = (match m.opkId with | none => 0 | some _ => 1) ∧
  sl 1 = (match m.opkId with | none => 0 | some v => v.toNat) ∧
  (∃ bkPos, sl 2 = 9 * bkPos ∧ bkPos + 32 ≤ bs.length ∧
    (bs.drop bkPos).take 32 = m.baseKey.toList) ∧
  (∃ ikPos, sl 3 = 9 * ikPos ∧ ikPos + 32 ≤ bs.length ∧
    (bs.drop ikPos).take 32 = m.idPub.toList) ∧
  (∃ innerPos, sl 4 = 9 * innerPos ∧ innerPos + m.inner.length ≤ bs.length ∧
    (bs.drop innerPos).take m.inner.length = m.inner) ∧
  sl 5 = m.inner.length ∧
  sl 6 = m.regId.toNat ∧
  sl 7 = m.spkId.toNat ∧
  sl 8 = m.kpkId.toNat ∧
  (∃ kyberPos, sl 9 = 9 * kyberPos ∧ kyberPos + 1568 = bs.length ∧
    (bs.drop kyberPos).take 1568 = m.kyberCt.toList) ∧
  (∀ j, 10 ≤ j → sl j = m0 (hp + j))

theorem runFrom_pk_bytes {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (m : PreKeyMessageFields) (hbs_eq : bs = wirePrekey :: m.bytes)
    (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    let sf := runFrom F N_c bs (PkSt.init m0 hp)
    sf.core = ⟨22, N_c, 0, 1⟩ ∧ PkParsedSlots bs m m0 hp sf.slots := by
  let t18 := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList
  let t16 := 0x38#8 :: (varint m.kpkId.toNat ++ t18)
  let t14 := 0x30#8 :: (varint m.spkId.toNat ++ t16)
  let t12 := 0x28#8 :: (varint m.regId.toNat ++ t14)
  let t10 := 0x22#8 :: (varint m.inner.length ++ (m.inner ++ t12))
  let t7  := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (m.idPub.toList ++ t10)
  let t4  := 0x12#8 :: 0x21#8 :: 0x05#8 :: (m.baseKey.toList ++ t7)
  have hd0 : bs.drop 0 = 3#8 :: 0x44#8 :: (uint32Field 1 m.opkId ++ t4) := by
    rw [List.drop_zero, hbs_eq, m_bytes_expand]; simp only [t4, t7, t10, t12, t14, t16, t18, List.cons_append, List.append_assoc]
  have hd1 := ((drop_eq_cons_iff bs 0 _ _).mp hd0).2.2
  have hd2 := ((drop_eq_cons_iff bs 1 _ _).mp hd1).2.2
  have hs0 : runFrom F N_c bs (PkSt.init m0 hp) = runFrom F N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ := by
    unfold PkSt.init init4
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd0 hF]
    exact runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd1 hF
  have hopk : ∃ (p4 : Nat) (sl4 : Nat → Nat), bs.drop p4 = t4 ∧
      sl4 0 = (match m.opkId with | none => 0 | some _ => 1) ∧
      sl4 1 = (match m.opkId with | none => 0 | some v => v.toNat) ∧
      (∀ j, 2 ≤ j → sl4 j = m0 (hp + j)) ∧
      runFrom F N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ = runFrom F N_c bs ⟨⟨4, p4, 0, 1⟩, sl4⟩ := by
    cases ho : m.opkId with
    | none =>
      have hd2' : bs.drop 2 = t4 := by simpa [ho, uint32Field] using hd2
      obtain ⟨h2lt, hb2, -⟩ := (drop_eq_cons_iff bs 2 _ _).mp hd2'
      refine ⟨2, (PkSt.init m0 hp).slots, hd2', by simp [PkSt.init], by simp [PkSt.init],
        fun j hj => by simp only [PkSt.init, Function.update_apply]; rw [ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
      rw [runFrom_step hN (by dsimp only; omega) (wf_idle N_c 2 2 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF)]
      have htn2 : (bs[2]'h2lt).toNat = 0x12 := by rw [hb2]; rfl
      unfold pkStep step4; simp [hN ▸ h2lt, h2lt, show pkIsVar 2 = false by decide, htn2]
    | some v =>
      have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
      have hd2' : bs.drop 2 = 0x08#8 :: (varint v.toNat ++ t4) := by
        simpa [ho, uint32Field, hk1, List.singleton_append, List.cons_append] using hd2
      obtain ⟨h2lt, hb2, hd3⟩ := (drop_eq_cons_iff bs 2 _ _).mp hd2'
      obtain ⟨_, -, hd_p4⟩ := drop_take_of_drop_append (by omega) hd3
      refine ⟨3 + (varint v.toNat).length, Function.update (Function.update (PkSt.init m0 hp).slots 0 1) 1 (0 + v.toNat * 1),
        hd_p4, by simp [Function.update], by simp [Function.update],
        fun j hj => by simp only [PkSt.init, Function.update_apply]; repeat (rw [ite_eq_right (by omega)]), ?_⟩
      rw [runFrom_step hN (by dsimp only; omega) (wf_idle N_c 2 2 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF)]
      have htn2 : (bs[2]'h2lt).toNat = 8 := by rw [hb2]; rfl
      have hstep2 : pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ = ⟨⟨3, 3, 0, 1⟩, Function.update (PkSt.init m0 hp).slots 0 1⟩ := by
        unfold pkStep step4; simp [hN ▸ h2lt, h2lt, show pkIsVar 2 = false by decide, htn2]
      rw [hstep2]
      exact runFrom_varint_u32 hN (Or.inl rfl) v.toNat 3 0 1 _ t4 hd3 le_rfl (by omega) (by have := v.isLt; omega)
        (by omega) (le_trans (pkPot4_le_init N_c 3 3 0) hF)
  obtain ⟨p4, sl4, hd4, hsl0, hsl1, hsl_hi, hrun4⟩ := hopk
  have hd5 := ((drop_eq_cons_iff bs p4 _ _).mp hd4).2.2
  have hd6 := ((drop_eq_cons_iff bs (p4 + 1) _ _).mp hd5).2.2
  obtain ⟨hp4_2_lt, -, hd6_body⟩ := (drop_eq_cons_iff bs (p4 + 1 + 1) _ _).mp hd6
  have hbk_sub := drop_take_of_drop_append (by omega) hd6_body
  have hbk_len : m.baseKey.toList.length = 32 := m.baseKey.2
  set p7 := p4 + 2 + 33
  have hd7 : bs.drop p7 = t7 := by have := hbk_sub.2.2; rw [hbk_len] at this; simpa [p7, Nat.add_assoc] using this
  have hd8 := ((drop_eq_cons_iff bs p7 _ _).mp hd7).2.2
  have hd9 := ((drop_eq_cons_iff bs (p7 + 1) _ _).mp hd8).2.2
  obtain ⟨hp7_2_lt, -, hd9_body⟩ := (drop_eq_cons_iff bs (p7 + 1 + 1) _ _).mp hd9
  have hik_sub := drop_take_of_drop_append (by omega) hd9_body
  have hik_len : m.idPub.toList.length = 32 := m.idPub.2
  set p10 := p7 + 2 + 33
  have hd10 : bs.drop p10 = t10 := by have := hik_sub.2.2; rw [hik_len] at this; simpa [p10, Nat.add_assoc] using this
  obtain ⟨hp10_lt, -, hd11⟩ := (drop_eq_cons_iff bs p10 _ _).mp hd10
  have hvin_sub := drop_take_of_drop_append (by omega) hd11
  have hin_sub := drop_take_of_drop_append hvin_sub.1 hvin_sub.2.2
  set p12 := p10 + 1 + (varint m.inner.length).length + m.inner.length
  have hd12 : bs.drop p12 = t12 := by simpa [p12, Nat.add_assoc] using hin_sub.2.2
  obtain ⟨hp12_lt, -, hd13⟩ := (drop_eq_cons_iff bs p12 _ _).mp hd12
  have hvreg_sub := drop_take_of_drop_append (by omega) hd13
  set p14 := p12 + 1 + (varint m.regId.toNat).length
  have hd14 : bs.drop p14 = t14 := by simpa [p14, Nat.add_assoc] using hvreg_sub.2.2
  obtain ⟨hp14_lt, -, hd15⟩ := (drop_eq_cons_iff bs p14 _ _).mp hd14
  have hvspk_sub := drop_take_of_drop_append (by omega) hd15
  set p16 := p14 + 1 + (varint m.spkId.toNat).length
  have hd16 : bs.drop p16 = t16 := by simpa [p16, Nat.add_assoc] using hvspk_sub.2.2
  obtain ⟨hp16_lt, -, hd17⟩ := (drop_eq_cons_iff bs p16 _ _).mp hd16
  have hvkpk_sub := drop_take_of_drop_append (by omega) hd17
  set p18 := p16 + 1 + (varint m.kpkId.toNat).length
  have hd18 : bs.drop p18 = t18 := by simpa [p18, Nat.add_assoc] using hvkpk_sub.2.2
  have hd19 := ((drop_eq_cons_iff bs p18 _ _).mp hd18).2.2
  have hd20 := ((drop_eq_cons_iff bs (p18 + 1) _ _).mp hd19).2.2
  have hd21 := ((drop_eq_cons_iff bs (p18 + 1 + 1) _ _).mp hd20).2.2
  have hd21_body := ((drop_eq_cons_iff bs (p18 + 1 + 1 + 1) _ _).mp hd21).2.2
  have hct_len : m.kyberCt.toList.length = 1568 := m.kyberCt.2
  have hchain : runFrom F N_c bs (PkSt.init m0 hp) =
      ⟨⟨22, N_c, 0, 1⟩,
        Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update sl4 2 (9 * (p4 + 3))) 3 (9 * (p7 + 3)))
            5 m.inner.length) 4 (9 * (p10 + 1 + (varint m.inner.length).length)))
          6 (0 + m.regId.toNat * 1)) 7 (0 + m.spkId.toNat * 1)) 8 (0 + m.kpkId.toNat * 1)) 9 (9 * (p18 + 4))⟩ := by
    rw [hs0, hrun4]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd4 hF,
      runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd5 hF,
      runFrom_69_step hN (Or.inl rfl) hbk_len hd6 hF]
    simp only [show 6 / 3 = 2 by rfl, show p4 + 1 + 1 + 1 = p4 + 3 by omega, show p4 + 1 + 1 + 33 = p7 by omega]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd7 hF,
      runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd8 hF,
      runFrom_69_step hN (Or.inr rfl) hik_len hd9 hF]
    simp only [show 9 / 3 = 3 by rfl, show p7 + 1 + 1 + 1 = p7 + 3 by omega, show p7 + 1 + 1 + 33 = p10 by omega]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd10 hF,
      runFrom_varint_11 hN m.inner.length (p10 + 1) 0 1 _ m.inner _ hd11 (by omega) le_rfl (by omega) (by omega) (by omega) (le_trans (pkPot4_le_init N_c 11 _ 0) hF)]
    simp only [show p10 + 1 + (varint m.inner.length).length + m.inner.length = p12 by rfl]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd12 hF,
      runFrom_varint_u32 hN (Or.inr (Or.inl rfl)) m.regId.toNat (p12 + 1) 0 1 _ _ hd13 le_rfl (by omega) (by have := m.regId.isLt; omega) (by omega) (le_trans (pkPot4_le_init N_c 13 _ 0) hF)]
    simp only [show 13 / 2 = 6 by rfl, show p12 + 1 + (varint m.regId.toNat).length = p14 by rfl]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd14 hF,
      runFrom_varint_u32 hN (Or.inr (Or.inr (Or.inl rfl))) m.spkId.toNat (p14 + 1) 0 1 _ _ hd15 le_rfl (by omega) (by have := m.spkId.isLt; omega) (by omega) (le_trans (pkPot4_le_init N_c 15 _ 0) hF)]
    simp only [show 15 / 2 = 7 by rfl, show p14 + 1 + (varint m.spkId.toNat).length = p16 by rfl]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd16 hF,
      runFrom_varint_u32 hN (Or.inr (Or.inr (Or.inr rfl))) m.kpkId.toNat (p16 + 1) 0 1 _ _ hd17 le_rfl (by omega) (by have := m.kpkId.isLt; omega) (by omega) (le_trans (pkPot4_le_init N_c 17 _ 0) hF)]
    simp only [show 17 / 2 = 8 by rfl, show p16 + 1 + (varint m.kpkId.toNat).length = p18 by rfl]
    rw [runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd18 hF,
      runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd19 hF,
      runFrom_exp_step hN (by decide) (by decide) (by decide) (by decide) (by decide) hd20 hF]
    simp only [show p18 + 1 + 1 + 1 + 1 = p18 + 4 by omega] at *; rw [runFrom_21_step hN hct_len hd21 hF]
  dsimp only; rw [hchain]; refine ⟨rfl, ?_⟩; unfold PkParsedSlots
  refine ⟨by simp [Function.update, hsl0], by simp [Function.update, hsl1],
    ⟨p4 + 3, by simp [Function.update], by have := hbk_sub.1; rw [hbk_len] at this; omega,
      by have := hbk_sub.2.1; rw [hbk_len] at this; simpa [show p4 + 1 + 1 + 1 = p4 + 3 by omega] using this⟩,
    ⟨p7 + 3, by simp [Function.update], by have := hik_sub.1; rw [hik_len] at this; omega,
      by have := hik_sub.2.1; rw [hik_len] at this; simpa [show p7 + 1 + 1 + 1 = p7 + 3 by omega] using this⟩,
    ⟨p10 + 1 + (varint m.inner.length).length, by simp [Function.update], by have := hin_sub.1; omega, by simpa [Nat.add_assoc] using hin_sub.2.1⟩,
    by simp [Function.update], by simp [Function.update], by simp [Function.update], by simp [Function.update],
    ⟨p18 + 4, by simp [Function.update], ?_, by rw [show bs.drop (p18 + 4) = m.kyberCt.toList by simpa [show p18 + 1 + 1 + 1 + 1 = p18 + 4 by omega] using hd21_body, List.take_of_length_le (by omega)]⟩,
    fun j hj => by simp only [Function.update_apply]; split_ifs <;> first | omega | exact hsl_hi j (by omega)⟩
  have hlen_end : (bs.drop (p18 + 4)).length = 1568 := by simpa [show p18 + 1 + 1 + 1 + 1 = p18 + 4 by omega, hct_len] using congrArg List.length hd21_body
  have hpos18 : p18 + 3 < bs.length := ((drop_eq_cons_iff bs (p18 + 1 + 1 + 1) _ _).mp (by simpa [Nat.add_assoc] using hd21)).1
  rw [List.length_drop] at hlen_end; omega

private theorem wf_var0 (N_c st pos : Nat) (hst : st ≤ 21) (hv : pkIsVar st = true) (hpos : pos ≤ N_c) :
    (Core4.mk st pos 0 1).wf N_c := by
  dsimp only [Core4.wf]
  exact ⟨by omega, hpos, le_rfl, Nat.zero_le _, le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _),
    by rintro ⟨-, h⟩; omega, fun _ => by decide, by rintro ⟨h, -⟩; rw [hv] at h; cases h⟩

/-- Soundness of `runFrom`: if the parser reaches `st = 22`, then `bs = wirePrekey :: m.bytes` for
some `m : PreKeyMessageFields`. -/
theorem runFrom_pk_sound {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {m0 : Nat → Nat} {hp : Nat} (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 22) :
    ∃ m : PreKeyMessageFields, bs = wirePrekey :: m.bytes := by
  set sl0 := (PkSt.init m0 hp).slots
  change (runFrom F N_c bs ⟨⟨0, 0, 0, 1⟩, sl0⟩).core.st = 22 at hok
  obtain ⟨hp0, hd0, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (Nat.zero_le _) hF hok
  obtain ⟨hp1, hd1, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  have hopk : ∃ (opkId : Option (BitVec 32)) (p4 : Nat) (sl4 : Nat → Nat),
      p4 ≤ N_c ∧ bs.drop 2 = uint32Field 1 opkId ++ bs.drop p4 ∧ (runFrom F N_c bs ⟨⟨4, p4, 0, 1⟩, sl4⟩).core.st = 22 := by
    rw [runFrom_step hN (by dsimp only; omega) (wf_idle N_c 2 2 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF)] at hok
    by_cases h2 : 2 < N_c
    · have hbs2 : 2 < bs.length := hN ▸ h2
      have hnv2 : pkIsVar 2 = false := by decide
      by_cases hb8 : (bs[2]'hbs2).toNat = 8
      · have hstep2 : pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩ = ⟨⟨3, 3, 0, 1⟩, Function.update sl0 0 1⟩ := by unfold pkStep step4; simp [h2, hbs2, hnv2, hb8]
        rw [hstep2] at hok
        obtain ⟨v0, hv0_le, -, hd3, hrest3⟩ := runFrom_varint_inv hN (Or.inl rfl) (N_c - 3) 3 0 1 (Function.update sl0 0 1) rfl
          (wf_var0 N_c 3 3 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 3 3 0) hF) hok
        simp only [show ¬ (3 = 11) by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hv0_le hrest3; rw [hrest3] at hok
        have hbv2 : bs[2]'hbs2 = 0x08#8 := by apply BitVec.eq_of_toNat_eq; rw [hb8]; rfl
        have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
        have hv0_eq : (BitVec.ofNat 32 v0).toNat = v0 := Nat.mod_eq_of_lt (by omega)
        refine ⟨some (BitVec.ofNat 32 v0), 3 + (varint v0).length, _, by have := (drop_take_of_drop_append (by omega) hd3).1; omega, ?_, hok⟩
        rw [List.drop_eq_getElem_cons hbs2, hbv2, uint32Field, hk1, hv0_eq, List.singleton_append, List.cons_append]
        exact congrArg (0x08#8 :: ·) (by simpa using hd3)
      · have hstep2 : pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩ = ⟨⟨4, 2, 0, 1⟩, sl0⟩ := by unfold pkStep step4; simp [h2, hbs2, hnv2, hb8]
        rw [hstep2] at hok; exact ⟨none, 2, sl0, by omega, by simp [uint32Field], hok⟩
    · have h23 : (pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩).core.st = 23 := by unfold pkStep step4; simp [h2]
      rw [runFrom_halt (s := pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩) (by rw [h23]; decide), h23] at hok; omega
  obtain ⟨opkId, p4, sl4, hp4_le, hd2, hok⟩ := hopk
  obtain ⟨_, hd4, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) hp4_le hF hok
  obtain ⟨_, hd5, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  obtain ⟨hp7_le, hbk_len, hd6, hok⟩ := runFrom_69_inv hN (Or.inl rfl) (by omega) hF hok
  obtain ⟨_, hd7, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) hp7_le hF hok
  obtain ⟨_, hd8, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  obtain ⟨hp10_le, hik_len, hd9, hok⟩ := runFrom_69_inv hN (Or.inr rfl) (by omega) hF hok
  obtain ⟨hp10_lt, hd10, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) hp10_le hF hok
  set q11 := p4 + 1 + 1 + 33 + 1 + 1 + 33 + 1
  obtain ⟨nin, hnin_le, -, hd11, hrest11⟩ := runFrom_varint_inv hN (Or.inr (Or.inl rfl)) (N_c - q11) q11 0 1 _ rfl
    (wf_var0 N_c 11 q11 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 11 q11 0) hF) hok
  simp only [↓reduceIte, Nat.zero_add, Nat.mul_one] at hnin_le hrest11; obtain ⟨hp12_le, hrun11⟩ := hrest11; rw [hrun11] at hok
  obtain ⟨hp12_lt, hd12, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) hp12_le hF hok
  set q13 := q11 + (varint nin).length + nin + 1
  obtain ⟨regNat, hreg_le, -, hd13, hrest13⟩ := runFrom_varint_inv hN (Or.inr (Or.inr (Or.inl rfl))) (N_c - q13) q13 0 1 _ rfl
    (wf_var0 N_c 13 q13 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 13 q13 0) hF) hok
  simp only [show ¬ (13 = 11) by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hreg_le hrest13; rw [hrest13] at hok
  have hp14_le := (drop_take_of_drop_append (by omega) hd13).1
  obtain ⟨hp14_lt, hd14, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  set q15 := q13 + (varint regNat).length + 1
  obtain ⟨spkNat, hspk_le, -, hd15, hrest15⟩ := runFrom_varint_inv hN (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (N_c - q15) q15 0 1 _ rfl
    (wf_var0 N_c 15 q15 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 15 q15 0) hF) hok
  simp only [show ¬ (15 = 11) by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hspk_le hrest15; rw [hrest15] at hok
  have hp16_le := (drop_take_of_drop_append (by omega) hd15).1
  obtain ⟨hp16_lt, hd16, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  set q17 := q15 + (varint spkNat).length + 1
  obtain ⟨kpkNat, hkpk_le, -, hd17, hrest17⟩ := runFrom_varint_inv hN (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (N_c - q17) q17 0 1 _ rfl
    (wf_var0 N_c 17 q17 (by decide) (by decide) (by omega)) (le_trans (pkPot4_le_init N_c 17 q17 0) hF) hok
  simp only [show ¬ (17 = 11) by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hkpk_le hrest17; rw [hrest17] at hok
  have hp18_le := (drop_take_of_drop_append (by omega) hd17).1
  obtain ⟨_, hd18, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  obtain ⟨_, hd19, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  obtain ⟨_, hd20, hok⟩ := runFrom_exp_inv hN (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hF hok
  obtain ⟨hct_len, hd21⟩ := runFrom_21_inv hN (by omega) hF hok
  set innerPos := q11 + (varint nin).length; set inner := (bs.drop innerPos).take nin
  have hinner_len : inner.length = nin := by simp only [inner, List.length_take, List.length_drop, hN]; omega
  have hinner_split : bs.drop innerPos = inner ++ bs.drop (innerPos + nin) := by
    have hsp := List.take_append_drop nin (bs.drop innerPos); rw [List.drop_drop] at hsp; exact hsp.symm
  refine ⟨⟨BitVec.ofNat 32 regNat, opkId, BitVec.ofNat 32 spkNat, BitVec.ofNat 32 kpkNat, ⟨_, hct_len⟩, ⟨_, hbk_len⟩, ⟨_, hik_len⟩, inner⟩, ?_⟩
  rw [m_bytes_expand]; dsimp only
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show regNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show spkNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show kpkNat < 2 ^ 32 by omega), hinner_len]
  rw [show BitVec.ofNat 8 (pkExpByte 0) = 3#8 by decide] at hd0
  rw [show BitVec.ofNat 8 (pkExpByte 1) = 0x44#8 by decide] at hd1
  rw [show BitVec.ofNat 8 (pkExpByte 4) = 0x12#8 by decide] at hd4
  rw [show BitVec.ofNat 8 (pkExpByte 5) = 0x21#8 by decide] at hd5
  rw [show BitVec.ofNat 8 (pkExpByte 7) = 0x1a#8 by decide] at hd7
  rw [show BitVec.ofNat 8 (pkExpByte 8) = 0x21#8 by decide] at hd8
  rw [show BitVec.ofNat 8 (pkExpByte 10) = 0x22#8 by decide] at hd10
  rw [show BitVec.ofNat 8 (pkExpByte 12) = 0x28#8 by decide] at hd12
  rw [show BitVec.ofNat 8 (pkExpByte 14) = 0x30#8 by decide] at hd14
  rw [show BitVec.ofNat 8 (pkExpByte 16) = 0x38#8 by decide] at hd16
  rw [show BitVec.ofNat 8 (pkExpByte 18) = 0x42#8 by decide] at hd18
  rw [show BitVec.ofNat 8 (pkExpByte 19) = 0xa1#8 by decide] at hd19
  rw [show BitVec.ofNat 8 (pkExpByte 20) = 0x0c#8 by decide] at hd20
  calc bs = bs.drop 0 := rfl
    _ = _ := by
      rw [hd0, hd1, hd2, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hinner_split,
        hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21]
      simp only [List.Vector.toList_mk, List.cons_append, List.append_assoc]

/-- Master pure equivalence for `runFrom`:
- If `e2eDecodePreKeyMsg bs = some m`, `runFrom` halts at `st = 22` with `PkParsedSlots`.
- If `e2eDecodePreKeyMsg bs = none`, `runFrom` halts at `st = 23` and leaves `slots j = m0 (hp + j)`
  for `10 ≤ j`. -/
theorem runFrom_pk_decode_some {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {m : PreKeyMessageFields} (hdec : e2eDecodePreKeyMsg bs = some m)
    (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    let sf := runFrom F N_c bs (PkSt.init m0 hp)
    sf.core = ⟨22, N_c, 0, 1⟩ ∧ PkParsedSlots bs m m0 hp sf.slots :=
  runFrom_pk_bytes hN m (eq_bytes_of_e2eDecodePreKeyMsg hdec) m0 hp hF

theorem runFrom_pk_decode_none {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (hdec : e2eDecodePreKeyMsg bs = none)
    (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 23 := by
  have hspec := stepsLeft_spec bs hN F (PkSt.init m0 hp) (init4_wf N_c)
    (by rw [show (PkSt.init m0 hp).core = init4 from rfl, pkPot4_init]; exact hF)
  obtain ⟨-, hrun, -, hend_gt, hend_wf, -⟩ := hspec
  have hle23 : (runFrom F N_c bs (PkSt.init m0 hp)).core.st ≤ 23 := by
    rw [hrun, pkStep_iterate_core]; exact hend_wf.1
  have hgt21 : 21 < (runFrom F N_c bs (PkSt.init m0 hp)).core.st := by
    rw [hrun, pkStep_iterate_core]; exact hend_gt
  by_contra hne23
  have h22 : (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 22 := by omega
  obtain ⟨m, rfl⟩ := runFrom_pk_sound hN hF h22
  have := e2eDecodePreKeyMsg_bytes m
  rw [hdec] at this; cases this

/-! ## 5. Macro-free Word-RAM parser template (`pkParse`, `pkParse_det`, `wideSum_pkParse`) -/

/-- `rdVal` at 9-bit boundary `9 * pos` (`pos < bs.length`) reads `1 + 2 * bs[pos].toNat`, even if
scratch memory at `≥ hp` has been modified. -/
theorem rdVal_byte {w hbase hp x pos : Nat} (hw : 16 ≤ w) {m0 mem : Nat → Nat}
    {bs : List (BitVec 8)}
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hmem : ∀ z, z < hp → mem z = m0 z)
    (hbs : pos < bs.length) :
    rdVal w (mem (x + 1 + (9 * pos) / w)) (mem (x + 1 + (9 * pos) / w + 1)) ((9 * pos) % w) 9 =
      1 + 2 * (bs[pos]'hbs).toNat := by
  have hw0 : 0 < w := by omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 hBlob
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 9
  · rw [rdVal_sb hw0 mem (x + 1) (9 * pos) 9 t (by omega) ht]
    have hdiv_le : (9 * pos + t) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by omega)
    have hsb_eq : sb w mem (x + 1) (9 * pos + t) = sb w m0 (x + 1) (9 * pos + t) := by
      unfold sb
      rw [hmem _ (by omega)]
    rw [hsb_eq, sb_blob_fl hw0 hBlob (9 * pos + t) (by omega), ← gD_drop, ← fl_drop,
      List.drop_eq_getElem_cons hbs,
      ← enc_gD_fl ((bs[pos]'hbs) :: bs.drop (pos + 1)) (by simp; omega),
      ← cons_lit (bs[pos]'hbs) (bs.drop (pos + 1)) t ht]
  · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 9 (by omega)) (by omega)]
    have hb256 : (bs[pos]'hbs).toNat < 256 := (bs[pos]'hbs).isLt
    symm
    exact testBit_false_of_lt_pow (R := 9) (by omega) (by omega)

/-! ### 5.1 Code blocks (`pkParse` = 171 instructions) -/

/-- Parser prologue (18 instructions; expects `xA = x` on entry). -/
@[expose] def pkInit (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1,
   .load xE xA,
   .bin .sub xE xE u5,
   .bin .add xA xA u5,
   .const xS 0,
   .const xD 0,
   .const xP 0,
   .copy xF u5,
   .store regHp xD,
   .bin .add u1 regHp u5,
   .store u1 xD,
   .const xW w,
   .bin .sub xMask xW u5,
   .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5,
   .bin .add xMask u2 xMask,
   .const xB 511,
   .const u4 21]

@[expose] def pkFail : List (RAMInstr numRegs) := [.const xD 23]

@[expose] def pkReadTail : List (RAMInstr numRegs) :=
  [.const u5 1,
   .bin .shiftRight u3 u3 u5,
   .const u2 174088,
   .bin .shiftRight u2 u2 xD,
   .bin .and u2 u2 u5]

@[expose] def pkReadPre : List (RAMInstr numRegs) := rdCode ++ pkReadTail

@[expose] def pkCapCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 11] ++
    iteCode (.eq xD u4) [.const u4 4294967295] [.const u4 9, .bin .div u4 xE u4] (o + 1)

@[expose] def pkVarDiv1 : List (RAMInstr numRegs) :=
  [.const u5 128,
   .bin .mod u1 u3 u5,
   .bin .div u2 u3 u5,
   .bin .sub u3 u4 xP,
   .bin .div u3 u3 xF]

@[expose] def pkVarUpd : List (RAMInstr numRegs) :=
  [.bin .mul u3 u1 xF,
   .bin .add xP xP u3,
   .const u5 9,
   .bin .add xS xS u5,
   .const u5 1]

@[expose] def pkVarCont (o : Nat) : List (RAMInstr numRegs) :=
  [.const u5 128,
   .bin .sub u3 u4 xP,
   .bin .div u3 u3 u5] ++
    iteCode (.lt u3 xF) [.bin .mul xF xF u5] pkFail (o + 3)

@[expose] def pkVar11Ok : List (RAMInstr numRegs) :=
  [.const u2 4,
   .bin .add u2 regHp u2,
   .store u2 xS,
   .bin .mul u3 xP u4,
   .bin .add xS xS u3,
   .const xD 12,
   .const xP 0,
   .copy xF u5]

@[expose] def pkVar11 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 9,
   .bin .sub u3 xE xS,
   .bin .div u3 u3 u4] ++
    iteCode (.lt u3 xP) pkVar11Ok pkFail (o + 3)

@[expose] def pkVarNext : List (RAMInstr numRegs) :=
  [.bin .add xD xD u5, .const xP 0, .copy xF u5]

@[expose] def pkVarStore (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 xD u5,
   .bin .add u1 regHp u1,
   .store u1 xP,
   .const u4 11] ++
    iteCode (.eq xD u4) pkVarNext (pkVar11 (o + 9)) (o + 4)

@[expose] def pkVarEnd (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub u3 xF u5,
   .bin .sub u1 u5 u1,
   .bin .mul u3 u3 u1,
   .const u4 0] ++
    iteCode (.lt u4 u3) (pkVarStore (o + 5)) pkFail (o + 4)

@[expose] def pkVarOk (o : Nat) : List (RAMInstr numRegs) :=
  pkVarUpd ++ iteCode (.eq u2 u5) (pkVarEnd (o + 6)) (pkVarCont (o + 37)) (o + 5)

@[expose] def pkVar (o : Nat) : List (RAMInstr numRegs) :=
  pkCapCode o ++ pkVarDiv1 ++ iteCode (.lt u3 u1) (pkVarOk (o + 12)) pkFail (o + 11)

@[expose] def pkSt2Then : List (RAMInstr numRegs) :=
  [.store regHp u5, .const u4 9, .bin .add xS xS u4, .const xD 3]

@[expose] def pkSt2 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 8] ++ iteCode (.eq u3 u4) [.const xD 4] pkSt2Then (o + 1)

@[expose] def pkExpTbl (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 8] ++
    iteCode (.lt xD u4)
      ([.const u4 16] ++ iteCode (.lt xD u4) [.const u2 expHi] [.const u2 expMid] (o + 3))
      [.const u2 expLo] (o + 1)

@[expose] def pkExpPost : List (RAMInstr numRegs) :=
  [.const u4 7,
   .bin .and u1 xD u4,
   .const u4 3,
   .bin .shiftLeft u1 u1 u4,
   .bin .shiftRight u2 u2 u1,
   .const u4 255,
   .bin .and u2 u2 u4]

@[expose] def pk69Ok : List (RAMInstr numRegs) :=
  [.const u4 3,
   .bin .div u1 xD u4,
   .bin .add u1 regHp u1,
   .store u1 xS,
   .const u4 288,
   .bin .add xS xS u4,
   .bin .add xD xD u5]

@[expose] def pk69 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 32] ++ iteCode (.lt u3 u4) pk69Ok pkFail (o + 1)

@[expose] def pk21Ok : List (RAMInstr numRegs) :=
  [.const u1 9, .bin .add u1 regHp u1, .store u1 xS, .copy xS xE, .const xD 22]

@[expose] def pk21 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1568] ++ iteCode (.eq u3 u4) pkFail pk21Ok (o + 1)

@[expose] def pkNot69 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 21] ++ iteCode (.eq xD u4) [.bin .add xD xD u5] (pk21 (o + 4)) (o + 1)

@[expose] def pkTagPre : List (RAMInstr numRegs) :=
  [.const u4 9,
   .bin .add xS xS u4,
   .bin .sub u3 xE xS,
   .bin .div u3 u3 u4,
   .const u2 576,
   .bin .shiftRight u2 u2 xD,
   .bin .and u2 u2 u5]

@[expose] def pkTagMatch (o : Nat) : List (RAMInstr numRegs) :=
  pkTagPre ++ iteCode (.eq u2 u5) (pkNot69 (o + 8)) (pk69 (o + 22)) (o + 7)

@[expose] def pkExpTag (o : Nat) : List (RAMInstr numRegs) :=
  pkExpTbl o ++ pkExpPost ++ iteCode (.eq u3 u2) pkFail (pkTagMatch (o + 19)) (o + 16)

@[expose] def pkNonVar (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 2] ++ iteCode (.eq xD u4) (pkExpTag (o + 2)) (pkSt2 (o + 55)) (o + 1)

@[expose] def pkInBounds (o : Nat) : List (RAMInstr numRegs) :=
  pkReadPre ++ iteCode (.eq u2 u5) (pkNonVar (o + 25)) (pkVar (o + 89)) (o + 24)

@[expose] def pkBodyCore (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt xS xE) pkFail (pkInBounds (o + 3)) o

@[expose] def pkBody (oB : Nat) : List (RAMInstr numRegs) :=
  pkBodyCore oB ++ [.const u4 21]

@[expose] def pkLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt u4 xD) (oL + 151 + 2) :: (pkBody (oL + 1) ++ [.jump oL])

/-- Relocatable `PreKeySignalMessage` parser (171 instructions; expects `xA = x`). -/
@[expose] def pkParse (w o : Nat) : List (RAMInstr numRegs) :=
  pkInit w ++ pkLoop (o + 18)

/-- Worst-case step bound of `pkParse` (`18 + 74 * (43 + N_c / 128) + 1 ≤ N_c + 3201`). -/
@[expose] def pkParseExtra (N_c : Nat) : Nat := N_c + 3201

@[simp] theorem pkInit_length (w : Nat) : (pkInit w).length = 18 := rfl
@[simp] theorem pkFail_length : pkFail.length = 1 := rfl
@[simp] theorem pkReadTail_length : pkReadTail.length = 5 := rfl
@[simp] theorem pkReadPre_length : pkReadPre.length = 24 := rfl
@[simp] theorem pkCapCode_length (o : Nat) : (pkCapCode o).length = 6 := rfl
@[simp] theorem pkVarDiv1_length : pkVarDiv1.length = 5 := rfl
@[simp] theorem pkVarUpd_length : pkVarUpd.length = 5 := rfl
@[simp] theorem pkVarCont_length (o : Nat) : (pkVarCont o).length = 7 := rfl
@[simp] theorem pkVar11Ok_length : pkVar11Ok.length = 8 := rfl
@[simp] theorem pkVar11_length (o : Nat) : (pkVar11 o).length = 14 := rfl
@[simp] theorem pkVarNext_length : pkVarNext.length = 3 := rfl
@[simp] theorem pkVarStore_length (o : Nat) : (pkVarStore o).length = 23 := rfl
@[simp] theorem pkVarEnd_length (o : Nat) : (pkVarEnd o).length = 30 := rfl
@[simp] theorem pkVarOk_length (o : Nat) : (pkVarOk o).length = 44 := rfl
@[simp] theorem pkVar_length (o : Nat) : (pkVar o).length = 58 := rfl
@[simp] theorem pkSt2Then_length : pkSt2Then.length = 4 := rfl
@[simp] theorem pkSt2_length (o : Nat) : (pkSt2 o).length = 8 := rfl
@[simp] theorem pkExpTbl_length (o : Nat) : (pkExpTbl o).length = 9 := rfl
@[simp] theorem pkExpPost_length : pkExpPost.length = 7 := rfl
@[simp] theorem pk69Ok_length : pk69Ok.length = 7 := rfl
@[simp] theorem pk69_length (o : Nat) : (pk69 o).length = 11 := rfl
@[simp] theorem pk21Ok_length : pk21Ok.length = 5 := rfl
@[simp] theorem pk21_length (o : Nat) : (pk21 o).length = 9 := rfl
@[simp] theorem pkNot69_length (o : Nat) : (pkNot69 o).length = 13 := rfl
@[simp] theorem pkTagPre_length : pkTagPre.length = 7 := rfl
@[simp] theorem pkTagMatch_length (o : Nat) : (pkTagMatch o).length = 33 := rfl
@[simp] theorem pkExpTag_length (o : Nat) : (pkExpTag o).length = 52 := rfl
@[simp] theorem pkNonVar_length (o : Nat) : (pkNonVar o).length = 63 := rfl
@[simp] theorem pkInBounds_length (o : Nat) : (pkInBounds o).length = 147 := by
  simp [pkInBounds]
@[simp] theorem pkBodyCore_length (o : Nat) : (pkBodyCore o).length = 150 := by
  simp [pkBodyCore]
@[simp] theorem pkBody_length (oB : Nat) : (pkBody oB).length = 151 := by
  simp [pkBody]
@[simp] theorem pkLoop_length (oL : Nat) : (pkLoop oL).length = 153 := by
  simp [pkLoop]
@[simp] theorem pkParse_length (w o : Nat) : (pkParse w o).length = 171 := by
  simp [pkParse]

/-! ### 5.2 Deterministic block semantics (`pkParse_det`) -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem det_seq_ex {o la lb tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c'' => Post c'') tB)
    (ht : tA + tB ≤ t) :
    ∃ g, DetB (spec := spec) w M p o (la + lb) Pre g (fun _ c'' => Post c'') t :=
  AutoTemplatesCore.detSeqEx hA hB rfl rfl ht

/-- State predicate before the final `.const u4 21` of `pkBody`. -/
@[expose] def PkPreEnd (w fp hp x N_c : Nat) (m0 : Nat → Nat) (q0 : Nat) (s : PkSt)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧
  c.data.regs regFp = fp ∧
  c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧
  c.data.regs xB = 511 ∧
  c.data.regs xA = x + 1 ∧
  c.data.regs xE = 9 * N_c ∧
  c.data.regs xD = s.core.st ∧
  c.data.regs xS = 9 * s.core.pos ∧
  c.data.regs xP = s.core.acc ∧
  c.data.regs xF = s.core.vp ∧
  (∀ z, z < hp → c.data.mem z = m0 z) ∧
  (∀ j, c.data.mem (hp + j) = s.slots j)

/-- Full loop invariant for a pure `PkSt` state `s`. -/
@[expose] def PkRealizes (w fp hp x N_c : Nat) (m0 : Nat → Nat) (q0 : Nat) (s : PkSt)
    (c : RAMCfg numRegs) : Prop :=
  PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u4 = 21

theorem pkPreEnd_goto {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    (c : RAMCfg numRegs) (pc' : Nat) (h : PkPreEnd w fp hp x N_c m0 q0 s c) :
    PkPreEnd w fp hp x N_c m0 q0 s (goto c pc') := by
  simpa [PkPreEnd] using h

theorem pkRealizes_goto {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    (c : RAMCfg numRegs) (pc' : Nat) (h : PkRealizes w fp hp x N_c m0 q0 s c) :
    PkRealizes w fp hp x N_c m0 q0 s (goto c pc') := by
  simpa [PkRealizes, PkPreEnd] using h

theorem ite_else_blk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + 1 = o' := by first | rfl | (simp; try omega)) : BlockAt p o' e :=
  AutoTemplatesIte.iteElseBlk hb ho

theorem ite_then_blk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + e.length + 2 = o' := by first | rfl | (simp; try omega)) :
    BlockAt p o' t :=
  AutoTemplatesIte.iteThenBlk hb ho

theorem ite_true_ex (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {L tB oT lt tT : Nat}
    {Pre PreT Post : RAMCfg numRegs → Prop}
    (hT : ∃ gT, DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2)))
    (hoT : o + e.length + 2 = oT := by first | rfl | (simp; try omega))
    (hlt : t.length = lt := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tT + 2 ≤ tB := by first | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  AutoTemplatesIte.iteTrueEx cnd e t o hb hT hc hPT hoT hlt hL ht

theorem ite_false_ex (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {L tB oE le tE : Nat}
    {Pre PreE Post : RAMCfg numRegs → Prop}
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : ∃ gE, DetB (spec := spec) w M p oE le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hoE : o + 1 = oE := by first | rfl | (simp; try omega))
    (hle : e.length = le := by first | rfl | (simp; try omega))
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (ht : tE + 2 ≤ tB := by first | omega | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tB :=
  AutoTemplatesIte.iteFalseEx cnd e t o hb hPost hE hc hPE hoE hle hL ht

private def pkCoreRegs : List (Fin numRegs) :=
  [regFp, regHp, xW, xMask, xB, xA, xE, xD, xS, xP, xF]

private def pkFixedRegs : List (Fin numRegs) :=
  [regFp, regHp, xW, xMask, xB, xA, xE]

private theorem pkPreEnd_regOnly {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c)
    (hok : AutoTemplatesCore.RegOnlyAvoid pkCoreRegs code = true) :
    PkPreEnd w fp hp x N_c m0 q0 s (execs code c) := by
  obtain ⟨hm, hr⟩ := execs_regOnly pkCoreRegs code c hok
  obtain ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hS, hP, hF, hlow, hsl⟩ := h
  exact ⟨(execs_queries _ _).trans hq,
    (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM,
    (hr xB (by decide)).trans hB, (hr xA (by decide)).trans hA,
    (hr xE (by decide)).trans hE, (hr xD (by decide)).trans hD,
    (hr xS (by decide)).trans hS, (hr xP (by decide)).trans hP,
    (hr xF (by decide)).trans hF, by rw [hm]; exact hlow, by rw [hm]; exact hsl⟩

theorem pkPreEnd_const_u4 {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    (c : RAMCfg numRegs) (v : Nat) (h : PkPreEnd w fp hp x N_c m0 q0 s c) :
    PkPreEnd w fp hp x N_c m0 q0 s (execs [.const u4 v] c) :=
  pkPreEnd_regOnly h (by rfl)

theorem pkPreEnd_const_u2 {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    (c : RAMCfg numRegs) (v : Nat) (h : PkPreEnd w fp hp x N_c m0 q0 s c) :
    PkPreEnd w fp hp x N_c m0 q0 s (execs [.const u2 v] c) :=
  pkPreEnd_regOnly h (by rfl)

theorem mem_slot_upd {hp : Nat} {m0 mem : Nat → Nat} {sl : Nat → Nat}
    (hlow : ∀ z, z < hp → mem z = m0 z) (hsl : ∀ j, mem (hp + j) = sl j)
    (idx val : Nat) :
    (∀ z, z < hp → Function.update mem (hp + idx) val z = m0 z) ∧
    (∀ j, Function.update mem (hp + idx) val (hp + j) = Function.update sl idx val j) := by
  refine ⟨fun z hz => ?_, fun j => ?_⟩
  · rw [Function.update_apply, ite_eq_right (by omega)]
    exact hlow z hz
  · simp only [Function.update_apply]
    by_cases h : j = idx
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right h, hsl j]

theorem fits_u64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem pkInit_det (o : Nat) (hb : BlockAt p o (pkInit w)) (fp hp x N_c q0 : Nat)
    (m0 : Nat → Nat) (hw : 64 ≤ w) (hLx : m0 x = 9 * N_c + 1) (hxh : x + 1 ≤ hp)
    (hfLx : Fits w (9 * N_c + 1)) (hfh : Fits w (hp + 10)) :
    ∃ g, DetB (spec := spec) w M p o 18
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = x ∧ c.data.mem = m0)
      g (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (PkSt.init m0 hp) c') 18 := by
  have hw1 : 1 ≤ w := by omega
  have hw16 : 16 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (pkInit w) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl⟩
  · obtain ⟨-, -, hhp, hxA, hm⟩ := hc
    simp +decide only [pkInit, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hhp, hxA, hm, hLx,
      true_and, and_true]
    exact ⟨fits_two_pow_le hw16 (by norm_num), fits_mono hfLx (by omega),
      fits_mono hfh (by omega), fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num), fits_two_pow_le hw16 (by norm_num),
      fits_mono hfh (by omega), hwfit, fits_mono hwfit (Nat.sub_le _ _),
      shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _),
      shift_mask_full_lt hw1, fits_two_pow_le hw16 (by norm_num),
      fits_two_pow_le hw16 (by norm_num)⟩
  · obtain ⟨hq, hfp, hhp, hxA, hm⟩ := hc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp +decide only [pkInit, PkSt.init, init4, execs_cons, execs_nil, exec,
      RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
      hq, hfp, hhp, hxA, hm, hLx, exec_queries, execs_queries]
    · exact shift_mask_full hw1
    · omega
    · intro z hz
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro j
      by_cases hj1 : j = 1
      · subst hj1; simp
      · by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hj1, ite_eq_right hj0]

private theorem pkPreEnd_upd {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s s' : PkSt}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c)
    (hav : AutoTemplatesCore.AvoidRegs pkFixedRegs code = true)
    (hD : (execs code c).data.regs xD = s'.core.st)
    (hS : (execs code c).data.regs xS = 9 * s'.core.pos)
    (hP : (execs code c).data.regs xP = s'.core.acc)
    (hF : (execs code c).data.regs xF = s'.core.vp)
    (hlow' : ∀ z, z < hp → (execs code c).data.mem z = m0 z)
    (hsl' : ∀ j, (execs code c).data.mem (hp + j) = s'.slots j) :
    PkPreEnd w fp hp x N_c m0 q0 s' (execs code c) := by
  have hr := execs_avoidRegs pkFixedRegs code c hav
  obtain ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, _⟩ := h
  exact ⟨(execs_queries _ _).trans hq,
    (hr regFp (by decide)).trans hfp, (hr regHp (by decide)).trans hhp,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM,
    (hr xB (by decide)).trans hB, (hr xA (by decide)).trans hA,
    (hr xE (by decide)).trans hE, hD, hS, hP, hF, hlow', hsl'⟩

private theorem pkPreEnd_updReg {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    {st' pos' acc' vp' : Nat} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c)
    (hok : AutoTemplatesCore.RegOnlyAvoid pkFixedRegs code = true)
    (hD : (execs code c).data.regs xD = st')
    (hS : (execs code c).data.regs xS = 9 * pos')
    (hP : (execs code c).data.regs xP = acc')
    (hF : (execs code c).data.regs xF = vp') :
    PkPreEnd w fp hp x N_c m0 q0 ⟨⟨st', pos', acc', vp'⟩, s.slots⟩ (execs code c) := by
  obtain ⟨hm, hr⟩ := execs_regOnly pkFixedRegs code c hok
  exact pkPreEnd_upd h (Bool.and_eq_true _ _ |>.mp hok).2 hD hS hP hF
    (by rw [hm]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [hm]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem pkFail_det (o : Nat) (hb : BlockAt p o pkFail) (fp hp x N_c q0 : Nat)
    (m0 : Nat → Nat) (s : PkSt) (hw : 64 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 1
      (PkPreEnd w fp hp x N_c m0 q0 s)
      g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 ⟨⟨23, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩ c') 1 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkFail o hb).mono'
    (fun _ _ => ⟨fits_u64 hw (by decide), trivial⟩)
    (fun _ _ hc _ => pkPreEnd_updReg hc (by rfl) (by det_simp [pkFail])
      (by det_simp [pkFail, hc.2.2.2.2.2.2.2.2.2.1]) (by det_simp [pkFail, hc.2.2.2.2.2.2.2.2.2.2.1])
      (by det_simp [pkFail, hc.2.2.2.2.2.2.2.2.2.2.2.1])) le_rfl⟩

theorem pkReadPre_det (o : Nat) (hb : BlockAt p o pkReadPre)
    (hbase fp hp x N_c q0 : Nat) (bs : List (BitVec 8)) (hN : bs.length = N_c)
    (m0 : Nat → Nat) (s : PkSt) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * N_c + 1)) (hpos : s.core.pos < N_c) :
    let hbs : s.core.pos < bs.length := hN ▸ hpos
    ∃ g, DetB (spec := spec) w M p o 24 (PkPreEnd w fp hp x N_c m0 q0 s) g
      (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 s c' ∧
        c'.data.regs u3 = (bs[s.core.pos]'hbs).toNat ∧
        c'.data.regs u2 = (if pkIsVar s.core.st then 1 else 0) ∧ c'.data.regs u5 = 1) 24 := by
  intro hbs; have hw16 : 16 ≤ w := by omega
  obtain ⟨-, -, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have hb' : BlockAt p o (rdCode ++ pkReadTail) := hb
  have hdiv_le : (9 * s.core.pos) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by omega)
  have hA : ∃ gA, DetB (spec := spec) w M p o 19 (PkPreEnd w fp hp x N_c m0 q0 s) gA
      (fun _ c1 => PkPreEnd w fp hp x N_c m0 q0 s c1 ∧ c1.data.regs u3 = 1 + 2 * (bs[s.core.pos]'hbs).toNat) 19 :=
    ⟨_, (rd_det (spec := spec) (M := M) o hb'.left (x + 1) (9 * s.core.pos) hw16
      (fits_mono hfh (by omega)) (fits_mono hfLx (by omega))).mono'
      (fun c hc => ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.1⟩)
      (fun c _ hc ⟨hq1, hm1, hk1, hu3⟩ => by
        obtain ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hS, hP, hF, hlow, hsl⟩ := hc
        rw [rdVal_byte hw16 hBlob hlow hbs] at hu3
        exact ⟨⟨hq1.trans hq, (hk1 regFp (by decide)).trans hfp, (hk1 regHp (by decide)).trans hhp,
          (hk1 xW (by decide)).trans hW, (hk1 xMask (by decide)).trans hM, (hk1 xB (by decide)).trans hB,
          (hk1 xA (by decide)).trans hA, (hk1 xE (by decide)).trans hE, (hk1 xD (by decide)).trans hD,
          (hk1 xS (by decide)).trans hS, (hk1 xP (by decide)).trans hP, (hk1 xF (by decide)).trans hF,
          by rw [hm1]; exact hlow, by rw [hm1]; exact hsl⟩, hu3⟩) le_rfl⟩
  have hB : ∃ gB, DetB (spec := spec) w M p (o + 19) 5
      (fun c1 => PkPreEnd w fp hp x N_c m0 q0 s c1 ∧ c1.data.regs u3 = 1 + 2 * (bs[s.core.pos]'hbs).toNat) gB
      (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 s c' ∧ c'.data.regs u3 = (bs[s.core.pos]'hbs).toNat ∧
        c'.data.regs u2 = (if pkIsVar s.core.st then 1 else 0) ∧ c'.data.regs u5 = 1) 5 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkReadTail (o + 19) hb'.right).mono'
      (fun c1 ⟨_, hu3⟩ => by
        have hb256 : (bs[s.core.pos]'hbs).toNat < 256 := (bs[s.core.pos]'hbs).isLt
        have hmask : Fits w 174088 := fits_u64 hw (by decide)
        det_simp [pkReadTail, hu3]
        exact ⟨fits_u64 hw (by decide), fits_u64 hw (by omega), hmask,
          fits_mono hmask (Nat.shiftRight_le _ _), fits_u64 hw (lt_of_le_of_lt Nat.and_le_right (by decide))⟩)
      (fun c1 _ ⟨hp1, hu3⟩ _ => ⟨pkPreEnd_regOnly hp1 (by rfl),
        by det_simp [pkReadTail, hu3]; rw [Nat.shiftRight_eq_div_pow]; omega,
        by det_simp [pkReadTail, pkIsVar, hp1.2.2.2.2.2.2.2.2.1]
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.and_le_right : ((174088 >>> s.core.st) &&& 1) ≤ 1) with h | h <;> simp [h],
        by det_simp [pkReadTail]⟩) le_rfl⟩
  exact det_seq_ex hA hB le_rfl

private theorem pkConst_det {o v : Nat} (r : Fin numRegs) (hb : BlockAt p o [.const r v])
    {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt} {R : RAMCfg numRegs → Prop}
    (hr : r ∉ pkCoreRegs) (hfv : Fits w v) (hR : ∀ c, R c → R (execs [.const r v] c)) :
    ∃ g, DetB (spec := spec) w M p o 1
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ R c) g
      (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 s c' ∧ c'.data.regs r = v ∧ R c') 1 :=
  ⟨execs [.const r v], (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const r v] o hb).mono'
    (fun _ _ => ⟨hfv, trivial⟩)
    (fun c _ ⟨hp0, hRc⟩ _ => by
      have hne : ∀ q ∈ pkCoreRegs, q ≠ r := fun q hq he => hr (he ▸ hq)
      obtain ⟨hq, hfp, hhp, hW, hM, hB, hA, hE, hD, hS, hP, hF, hlow, hsl⟩ := hp0
      have hk : ∀ q ∈ pkCoreRegs, (execs [.const r v] c).data.regs q = c.data.regs q := fun q hq => by
        simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne (hne q hq)]
      exact ⟨⟨(execs_queries _ _).trans hq, (hk regFp (by decide)).trans hfp, (hk regHp (by decide)).trans hhp,
        (hk xW (by decide)).trans hW, (hk xMask (by decide)).trans hM, (hk xB (by decide)).trans hB,
        (hk xA (by decide)).trans hA, (hk xE (by decide)).trans hE, (hk xD (by decide)).trans hD,
        (hk xS (by decide)).trans hS, (hk xP (by decide)).trans hP, (hk xF (by decide)).trans hF,
        hlow, hsl⟩, by det_simp [], hR c hRc⟩) le_rfl⟩

private theorem pkIte {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L tT tE tOut : Nat}
    (P : Prop) [Decidable P] (hb : BlockAt p o (iteCode cnd e t o))
    {Pre Post : RAMCfg numRegs → Prop} (PreT PreE : RAMCfg numRegs → Prop)
    (hPG : ∀ c pc', Post c → Post (goto c pc'))
    (hC : ∀ c, Pre c → (condHolds c cnd = true ↔ P))
    (hPT : ∀ c pc', Pre c → P → PreT (goto c pc'))
    (hPE : ∀ c pc', Pre c → ¬ P → PreE (goto c pc'))
    (hT : P → BlockAt p (o + e.length + 2) t → ∃ g, DetB (spec := spec) w M p (o + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬ P → BlockAt p (o + 1) e → ∃ g, DetB (spec := spec) w M p (o + 1) e.length PreE g (fun _ c' => Post c') tE)
    (htT : P → tT + 2 ≤ tOut) (htE : ¬ P → tE + 2 ≤ tOut)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L Pre g (fun _ c' => Post c') tOut := by
  by_cases hP : P
  · exact ite_true_ex (tB := tOut) cnd e t o hb (hT hP (ite_then_blk hb))
      (fun c _ h => (hC c h).mpr hP) (fun c _ h => hPT c _ h hP) (hL := hL) (ht := htT hP)
  · exact ite_false_ex (tB := tOut) cnd e t o hb hPG (hE hP (ite_else_blk hb))
      (fun c _ h => Bool.eq_false_iff.mpr fun hc => hP ((hC c h).mp hc)) (fun c _ h => hPE c _ h hP) (hL := hL) (ht := htE hP)

private theorem pkFailT {cnd : RAMCond numRegs} {e : List (RAMInstr numRegs)} {o L tE tOut : Nat}
    {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s sOut : PkSt}
    (P : Prop) [Decidable P] (hw : 64 ≤ w) (hb : BlockAt p o (iteCode cnd e pkFail o))
    {R : RAMCfg numRegs → Prop} (Re : RAMCfg numRegs → Prop)
    (hC : ∀ c, PkPreEnd w fp hp x N_c m0 q0 s c → R c → (condHolds c cnd = true ↔ P))
    (hRe : ∀ c pc', PkPreEnd w fp hp x N_c m0 q0 s c → R c → ¬ P → Re (goto c pc'))
    (hfail : P → sOut = ⟨⟨23, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩)
    (hE : ¬ P → BlockAt p (o + 1) e → ∃ g, DetB (spec := spec) w M p (o + 1) e.length
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ Re c) g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 sOut c') tE)
    (htT : P → 3 ≤ tOut) (htE : ¬ P → tE + 2 ≤ tOut)
    (hL : e.length + 2 + 1 = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ R c) g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 sOut c') tOut :=
  pkIte P hb (PkPreEnd w fp hp x N_c m0 q0 s) (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ Re c)
    pkPreEnd_goto (fun c ⟨hp0, hr⟩ => hC c hp0 hr)
    (fun c pc' ⟨hp0, _⟩ _ => pkPreEnd_goto c pc' hp0)
    (fun c pc' ⟨hp0, hr⟩ hP => ⟨pkPreEnd_goto c pc' hp0, hRe c pc' hp0 hr hP⟩)
    (fun hP hbF => by rw [hfail hP]; exact pkFail_det _ hbF fp hp x N_c q0 m0 s hw) hE htT htE hL

private theorem pkFailF {cnd : RAMCond numRegs} {t : List (RAMInstr numRegs)} {o L tT tOut : Nat}
    {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s sOut : PkSt}
    (P : Prop) [Decidable P] (hw : 64 ≤ w) (hb : BlockAt p o (iteCode cnd pkFail t o))
    {R : RAMCfg numRegs → Prop} (Rt : RAMCfg numRegs → Prop)
    (hC : ∀ c, PkPreEnd w fp hp x N_c m0 q0 s c → R c → (condHolds c cnd = true ↔ P))
    (hRt : ∀ c pc', PkPreEnd w fp hp x N_c m0 q0 s c → R c → P → Rt (goto c pc'))
    (hfail : ¬ P → sOut = ⟨⟨23, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩)
    (hT : P → BlockAt p (o + 3) t → ∃ g, DetB (spec := spec) w M p (o + 3) t.length
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ Rt c) g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 sOut c') tT)
    (htT : P → tT + 2 ≤ tOut) (htE : ¬ P → 3 ≤ tOut)
    (hL : 1 + 2 + t.length = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ R c) g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 sOut c') tOut :=
  pkIte P hb (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ Rt c) (PkPreEnd w fp hp x N_c m0 q0 s)
    pkPreEnd_goto (fun c ⟨hp0, hr⟩ => hC c hp0 hr)
    (fun c pc' ⟨hp0, hr⟩ hP => ⟨pkPreEnd_goto c pc' hp0, hRt c pc' hp0 hr hP⟩)
    (fun c pc' ⟨hp0, _⟩ _ => pkPreEnd_goto c pc' hp0)
    hT (fun hP hbF => by rw [hfail hP]; exact pkFail_det _ hbF fp hp x N_c q0 m0 s hw) htT htE hL

private theorem pkConstIteU4 {v o L tT tE tOut : Nat} {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {fp hp x N_c : Nat} {m0 : Nat → Nat} {q0 : Nat} {s : PkSt}
    (P : Prop) [Decidable P] (hb : BlockAt p o ([.const u4 v] ++ iteCode cnd e t (o + 1))) (hfv : Fits w v)
    {R Post : RAMCfg numRegs → Prop} (PreT PreE : RAMCfg numRegs → Prop)
    (hR : ∀ c, R c → R (execs [.const u4 v] c)) (hPG : ∀ c pc', Post c → Post (goto c pc'))
    (hC : ∀ c, PkPreEnd w fp hp x N_c m0 q0 s c → c.data.regs u4 = v → R c → (condHolds c cnd = true ↔ P))
    (hPT : ∀ c pc', PkPreEnd w fp hp x N_c m0 q0 s c → R c → P → PreT (goto c pc'))
    (hPE : ∀ c pc', PkPreEnd w fp hp x N_c m0 q0 s c → R c → ¬ P → PreE (goto c pc'))
    (hT : P → BlockAt p (o + 1 + e.length + 2) t → ∃ g, DetB (spec := spec) w M p (o + 1 + e.length + 2) t.length PreT g (fun _ c' => Post c') tT)
    (hE : ¬ P → BlockAt p (o + 2) e → ∃ g, DetB (spec := spec) w M p (o + 2) e.length PreE g (fun _ c' => Post c') tE)
    (htT : P → tT + 3 ≤ tOut) (htE : ¬ P → tE + 3 ≤ tOut)
    (hL : 1 + (e.length + 2 + t.length) = L := by first | rfl | (simp; try omega)) :
    ∃ g, DetB (spec := spec) w M p o L
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ R c) g (fun _ c' => Post c') tOut := by
  rw [← hL]
  exact det_seq_ex (pkConst_det u4 hb.left (by decide) hfv hR)
    (pkIte P hb.right PreT PreE hPG (fun c ⟨hp0, hu4, hr⟩ => hC c hp0 hu4 hr)
      (fun c pc' ⟨hp0, _, hr⟩ hP => hPT c pc' hp0 hr hP) (fun c pc' ⟨hp0, _, hr⟩ hP => hPE c pc' hp0 hr hP)
      hT hE
      (fun hP => show tT + 2 ≤ tOut - 1 by have := htT hP; omega)
      (fun hP => show tE + 2 ≤ tOut - 1 by have := htE hP; omega)
      (hL := rfl))
    (t := tOut) (by by_cases hP : P <;> [have := htT hP; have := htE hP] <;> omega)

theorem pkVar_det (o : Nat) (hb : BlockAt p o (pkVar o))
    (fp hp x N_c q0 b : Nat) (bs : List (BitVec 8)) (hN : bs.length = N_c)
    (m0 : Nat → Nat) (s : PkSt) (hw : 64 ≤ w)
    (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * N_c + 1))
    (hst : s.core.st ≤ 21) (hwf : s.core.wf N_c)
    (hpos : s.core.pos < N_c) (hv : pkIsVar s.core.st = true)
    (hb_eq : (bs[s.core.pos]'(hN ▸ hpos)).toNat = b) :
    ∃ g, DetB (spec := spec) w M p o 58
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b)
      g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 45 := by
  have hbs : s.core.pos < bs.length := hN ▸ hpos
  have hb256 : b < 256 := hb_eq ▸ (bs[s.core.pos]'hbs).isLt
  have hvp1 : 1 ≤ s.core.vp := hwf.2.2.1
  have hfN : Fits w N_c := fits_mono hfLx (by omega)
  have hfU32 : Fits w 4294967295 := fits_u64 hw (by decide)
  let cap := if s.core.st = 11 then N_c else 4294967295
  have hfCap : Fits w cap := by dsimp only [cap]; split_ifs <;> assumption
  have hfVp : Fits w s.core.vp := by
    have hm := hwf.2.2.2.2.1; rcases max_choice 4294967295 N_c with h | h <;> (rw [h] at hm; exact fits_mono (by assumption) hm)
  have hb1 : BlockAt p o ((pkCapCode o ++ pkVarDiv1) ++ iteCode (.lt u3 u1) (pkVarOk (o + 12)) pkFail (o + 11)) := hb
  have hCap : ∃ g, DetB (spec := spec) w M p o 6
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b) g
      (fun _ c2 => PkPreEnd w fp hp x N_c m0 q0 s c2 ∧ c2.data.regs u3 = b ∧ c2.data.regs u4 = cap) 5 :=
    pkConstIteU4 (s.core.st = 11) hb1.left.left (fits_u64 hw (by decide))
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b)
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b)
      (fun _ h => by det_simp [h])
      (fun c pc' ⟨hp0, h3, h4⟩ => ⟨pkPreEnd_goto c pc' hp0, h3, h4⟩)
      (fun c hp0 hu4 _ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
      (fun c pc' hp0 h3 _ => ⟨pkPreEnd_goto c pc' hp0, h3⟩) (fun c pc' hp0 h3 _ => ⟨pkPreEnd_goto c pc' hp0, h3⟩)
      (fun h11 hbT => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 9, .bin .div u4 xE u4] _ hbT).mono'
        (fun _ ⟨hp0, _⟩ => by det_simp [hp0.2.2.2.2.2.2.2.1]; exact ⟨fits_u64 hw (by decide), by rw [Nat.mul_div_right _ (by decide)]; exact hfN⟩)
        (fun _ _ ⟨hp0, hu3⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl), by det_simp [hu3], by det_simp [hp0.2.2.2.2.2.2.2.1, cap, h11]; omega⟩) (t' := 2) le_rfl⟩)
      (fun h11 hbE => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 4294967295] _ hbE).mono'
        (fun _ _ => ⟨hfU32, trivial⟩) (fun _ _ ⟨hp0, hu3⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl), by det_simp [hu3],
          by dsimp only [cap]; rw [ite_eq_right h11]; det_simp []⟩) (t' := 1) le_rfl⟩)
      (fun _ => by omega) (fun _ => by omega)
  let d := b % 128; let cont := b / 128; let q1 := (cap - s.core.acc) / s.core.vp
  have hDiv1 : ∃ g, DetB (spec := spec) w M p (o + 6) 5
      (fun c2 => PkPreEnd w fp hp x N_c m0 q0 s c2 ∧ c2.data.regs u3 = b ∧ c2.data.regs u4 = cap) g
      (fun _ c3 => PkPreEnd w fp hp x N_c m0 q0 s c3 ∧ c3.data.regs u1 = d ∧ c3.data.regs u2 = cont ∧ c3.data.regs u3 = q1 ∧ c3.data.regs u4 = cap) 5 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkVarDiv1 (o + 6) hb1.left.right).mono'
      (fun _ ⟨hp0, hu3, hu4⟩ => by
        det_simp [pkVarDiv1, hu3, hu4, hp0.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ⟨fits_u64 hw (by decide), fits_u64 hw (by omega), fits_u64 hw (by omega),
          fits_mono hfCap (Nat.sub_le _ _), fits_mono hfCap (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))⟩)
      (fun _ _ ⟨hp0, hu3, hu4⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl), by det_simp [pkVarDiv1, d, hu3], by det_simp [pkVarDiv1, cont, hu3],
        by det_simp [pkVarDiv1, q1, hu4, hp0.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.1], by det_simp [pkVarDiv1, hu4]⟩) le_rfl⟩
  have hQ1 : ∃ g, DetB (spec := spec) w M p (o + 11) 47
      (fun c3 => PkPreEnd w fp hp x N_c m0 q0 s c3 ∧ c3.data.regs u1 = d ∧ c3.data.regs u2 = cont ∧ c3.data.regs u3 = q1 ∧ c3.data.regs u4 = cap) g
      (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 35 :=
    pkFailT (q1 < d) hw hb1.right
      (fun c => c.data.regs u1 = d ∧ c.data.regs u2 = cont ∧ c.data.regs u4 = cap)
      (fun _ _ ⟨hu1, _, hu3, _⟩ => by simp [condHolds, hu3, hu1])
      (fun _ _ _ ⟨hu1, hu2, _, hu4⟩ _ => ⟨hu1, hu2, hu4⟩)
      (fun hq1 => by unfold pkStep step4; dsimp only [q1, d, cap] at hq1; simp [hpos, hbs, hv, hb_eq, hq1])
      (fun hq1 hbOk => by
        have hmul1 : d * s.core.vp ≤ cap - s.core.acc := (Nat.le_div_iff_mul_le hvp1).mp (by omega)
        have hacc_le : s.core.acc ≤ cap := by
          have := hwf.2.2.2.2.2.2.1 hv
          by_cases h1 : 1 < s.core.vp
          · have := hwf.2.2.2.2.2.1 ⟨hv, h1⟩; dsimp only [cap]; omega
          · omega
        let acc1 := s.core.acc + d * s.core.vp; let pos1 := s.core.pos + 1
        let s1 : PkSt := ⟨⟨s.core.st, pos1, acc1, s.core.vp⟩, s.slots⟩
        have hfAcc1 : Fits w acc1 := fits_mono hfCap (by dsimp only [acc1]; omega)
        have hbOk' : BlockAt p (o + 12) (pkVarUpd ++ iteCode (.eq u2 u5) (pkVarEnd (o + 18)) (pkVarCont (o + 49)) (o + 17)) := hbOk
        have hUpd : ∃ g, DetB (spec := spec) w M p (o + 12) 5
            (fun c3 => PkPreEnd w fp hp x N_c m0 q0 s c3 ∧ c3.data.regs u1 = d ∧ c3.data.regs u2 = cont ∧ c3.data.regs u4 = cap) g
            (fun _ c4 => PkPreEnd w fp hp x N_c m0 q0 s1 c4 ∧ c4.data.regs u1 = d ∧ c4.data.regs u2 = cont ∧ c4.data.regs u4 = cap ∧ c4.data.regs u5 = 1) 5 :=
          ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkVarUpd (o + 12) hbOk'.left).mono'
            (fun _ ⟨hp0, hu1, _, _⟩ => by
              det_simp [pkVarUpd, hu1, hp0.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.1]
              exact ⟨fits_mono hfCap (by omega), hfAcc1, fits_u64 hw (by decide), fits_mono hfLx (by omega), fits_u64 hw (by decide)⟩)
            (fun _ _ ⟨hp0, hu1, hu2, hu4⟩ _ =>
              ⟨pkPreEnd_updReg hp0 (by rfl) (by det_simp [pkVarUpd, hp0.2.2.2.2.2.2.2.2.1])
                (by det_simp [pkVarUpd, hp0.2.2.2.2.2.2.2.2.2.1, pos1]; omega)
                (by det_simp [pkVarUpd, hu1, hp0.2.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.2.1, acc1])
                (by det_simp [pkVarUpd, hp0.2.2.2.2.2.2.2.2.2.2.2.1]),
               by det_simp [pkVarUpd, hu1], by det_simp [pkVarUpd, hu2], by det_simp [pkVarUpd, hu4], by det_simp [pkVarUpd]⟩) le_rfl⟩
        have hContIte : ∃ g, DetB (spec := spec) w M p (o + 17) 39
            (fun c4 => PkPreEnd w fp hp x N_c m0 q0 s1 c4 ∧ c4.data.regs u1 = d ∧ c4.data.regs u2 = cont ∧ c4.data.regs u4 = cap ∧ c4.data.regs u5 = 1) g
            (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 28 :=
          pkIte (cont = 1) hbOk'.right
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u4 = cap)
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u1 = d ∧ c.data.regs u5 = 1)
            pkPreEnd_goto
            (fun _ ⟨_, _, hu2, _, hu5⟩ => by simp [condHolds, hu2, hu5])
            (fun c pc' ⟨hp0, _, _, hu4, _⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu4⟩)
            (fun c pc' ⟨hp0, hu1, _, _, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu1, hu5⟩)
            (fun hc1 hbCont => by
              have hbCont' : BlockAt p (o + 49) ([.const u5 128, .bin .sub u3 u4 xP, .bin .div u3 u3 u5] ++
                iteCode (.lt u3 xF) [.bin .mul xF xF u5] pkFail (o + 52)) := hbCont
              let q2 := (cap - acc1) / 128
              have hC1 : ∃ g, DetB (spec := spec) w M p (o + 49) 3
                  (fun c4 => PkPreEnd w fp hp x N_c m0 q0 s1 c4 ∧ c4.data.regs u4 = cap) g
                  (fun _ c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u3 = q2 ∧ c5.data.regs u5 = 128) 3 :=
                ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 49) hbCont'.left).mono'
                  (fun _ ⟨hp0, hu4⟩ => by det_simp [s1, hu4, hp0.2.2.2.2.2.2.2.2.2.2.1]
                                          exact ⟨fits_u64 hw (by decide), fits_mono hfCap (Nat.sub_le _ _), fits_mono hfCap (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))⟩)
                  (fun _ _ ⟨hp0, hu4⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl), by det_simp [s1, q2, hu4, hp0.2.2.2.2.2.2.2.2.2.2.1], by det_simp []⟩) le_rfl⟩
              have hC2 : ∃ g, DetB (spec := spec) w M p (o + 52) 4
                  (fun c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u3 = q2 ∧ c5.data.regs u5 = 128) g
                  (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 3 :=
                pkFailT (q2 < s.core.vp) hw hbCont'.right (s := s1) (sOut := pkStep N_c bs s)
                  (fun c => c.data.regs u5 = 128)
                  (fun _ hp0 ⟨hu3, _⟩ => by simp [s1, condHolds, hu3, hp0.2.2.2.2.2.2.2.2.2.2.2.1])
                  (fun _ _ _ ⟨_, hu5⟩ _ => hu5)
                  (fun hq2 => by unfold pkStep step4; dsimp only [s1, q1, q2, acc1, pos1, d, cont, cap] at hq1 hc1 hq2 ⊢; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hq2])
                  (fun hq2 hbMul => by
                    have hvp128 : s.core.vp * 128 ≤ cap - acc1 := (Nat.le_div_iff_mul_le (by norm_num)).mp (by omega)
                    rw [show pkStep N_c bs s = ⟨⟨s.core.st, pos1, acc1, s.core.vp * 128⟩, s.slots⟩ by
                      unfold pkStep step4; dsimp only [q1, q2, acc1, pos1, d, cont, cap] at hq1 hc1 hq2 ⊢; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hq2]]
                    exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .mul xF xF u5] _ hbMul).mono'
                      (fun _ ⟨hp0, hu5⟩ => by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.2.1, hu5]; exact fits_mono hfCap (by omega))
                      (fun _ _ ⟨hp0, hu5⟩ _ => pkPreEnd_updReg (s := s1) hp0 (by rfl) (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.1])
                        (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.1]) (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.1])
                        (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.2.1, hu5])) (t' := 1) le_rfl⟩)
                  (fun _ => le_rfl) (fun _ => le_rfl)
              simpa only [pkVarUpd_length, pkVarEnd_length, pkVarCont_length, Nat.add_assoc] using det_seq_ex hC1 hC2 (t := 6) le_rfl)
            (fun hc1 hbEnd => by
              have hbEnd' : BlockAt p (o + 18) ([.bin .sub u3 xF u5, .bin .sub u1 u5 u1, .bin .mul u3 u3 u1, .const u4 0] ++
                iteCode (.lt u4 u3) (pkVarStore (o + 23)) pkFail (o + 22)) := hbEnd
              let canVal := (s.core.vp - 1) * (1 - d)
              have hCanPre : ∃ g, DetB (spec := spec) w M p (o + 18) 4
                  (fun c4 => PkPreEnd w fp hp x N_c m0 q0 s1 c4 ∧ c4.data.regs u1 = d ∧ c4.data.regs u5 = 1) g
                  (fun _ c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u3 = canVal ∧ c5.data.regs u4 = 0 ∧ c5.data.regs u5 = 1) 4 :=
                ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 18) hbEnd'.left).mono'
                  (fun _ ⟨hp0, hu1, hu5⟩ => by
                    have hmul_le : (s.core.vp - 1) * (1 - d) ≤ s.core.vp := le_trans (Nat.mul_le_mul_left _ (Nat.sub_le 1 d)) (by omega)
                    det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.2.1, hu1, hu5]
                    exact ⟨fits_mono hfVp (Nat.sub_le _ _), fits_u64 hw (by omega), fits_mono hfVp hmul_le, fits_u64 hw (by decide)⟩)
                  (fun _ _ ⟨hp0, hu1, hu5⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl),
                    by det_simp [s1, canVal, hp0.2.2.2.2.2.2.2.2.2.2.2.1, hu1, hu5], by det_simp [], by det_simp [hu5]⟩) le_rfl⟩
              have hcan_iff : 0 < canVal ↔ (1 < s.core.vp ∧ d = 0) := by
                dsimp only [canVal]; constructor
                · intro h; by_cases hd0 : d = 0
                  · rw [hd0, Nat.sub_zero, Nat.mul_one] at h; exact ⟨by omega, hd0⟩
                  · have : 1 - d = 0 := by omega
                    simp [this] at h
                · rintro ⟨h1, hd0⟩; rw [hd0]; simp; omega
              have hCanIte : ∃ g, DetB (spec := spec) w M p (o + 22) 26
                  (fun c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u3 = canVal ∧ c5.data.regs u4 = 0 ∧ c5.data.regs u5 = 1) g
                  (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 21 :=
                pkFailT (1 < s.core.vp ∧ d = 0) hw hbEnd'.right (s := s1) (sOut := pkStep N_c bs s)
                  (fun c => c.data.regs u5 = 1)
                  (fun _ _ ⟨hu3, hu4, _⟩ => by simp [condHolds, hu4, hu3, hcan_iff])
                  (fun _ _ _ ⟨_, _, hu5⟩ _ => hu5)
                  (fun hcan => by unfold pkStep step4; dsimp only [s1, q1, acc1, pos1, d, cont, cap] at hq1 hc1 hcan ⊢; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan])
                  (fun hcan hbSt => by
                    have hbSt' : BlockAt p (o + 23) ([.bin .shiftRight u1 xD u5, .bin .add u1 regHp u1, .store u1 xP, .const u4 11] ++
                      iteCode (.eq xD u4) pkVarNext (pkVar11 (o + 32)) (o + 27)) := hbSt
                    let sl1 := Function.update s.slots (s.core.st / 2) acc1
                    let s2 : PkSt := ⟨⟨s.core.st, pos1, acc1, s.core.vp⟩, sl1⟩
                    have hStPre : ∃ g, DetB (spec := spec) w M p (o + 23) 4
                        (fun c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u5 = 1) g
                        (fun _ c6 => PkPreEnd w fp hp x N_c m0 q0 s2 c6 ∧ c6.data.regs u4 = 11 ∧ c6.data.regs u5 = 1) 4 :=
                      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 23) hbSt'.left).mono'
                        (fun _ ⟨hp0, hu5⟩ => by det_simp [s1, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hu5]; rw [Nat.shiftRight_eq_div_pow]
                                                exact ⟨fits_u64 hw (by omega), fits_mono hfh (by omega), fits_u64 hw (by decide)⟩)
                        (fun c5 _ ⟨hp0, hu5⟩ _ => by
                          have hshr : s.core.st >>> 1 = s.core.st / 2 := Nat.shiftRight_eq_div_pow _ 1
                          have hm' := mem_slot_upd hp0.2.2.2.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 (s.core.st / 2) acc1
                          have hmem : (execs [.bin .shiftRight u1 xD u5, .bin .add u1 regHp u1, .store u1 xP, .const u4 11] c5).data.mem =
                              Function.update c5.data.mem (hp + s.core.st / 2) acc1 := by
                            det_simp [s1, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.1, hu5, hshr]
                          exact ⟨pkPreEnd_upd hp0 (by rfl) (by det_simp [s1, s2, hp0.2.2.2.2.2.2.2.2.1])
                            (by det_simp [s1, s2, hp0.2.2.2.2.2.2.2.2.2.1]) (by det_simp [s1, s2, hp0.2.2.2.2.2.2.2.2.2.2.1])
                            (by det_simp [s1, s2, hp0.2.2.2.2.2.2.2.2.2.2.2.1]) (by rw [hmem]; exact hm'.1) (by rw [hmem]; exact hm'.2),
                            by det_simp [], by det_simp [hu5]⟩) le_rfl⟩
                    have hStIte : ∃ g, DetB (spec := spec) w M p (o + 27) 19
                        (fun c6 => PkPreEnd w fp hp x N_c m0 q0 s2 c6 ∧ c6.data.regs u4 = 11 ∧ c6.data.regs u5 = 1) g
                        (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 15 :=
                      pkIte (s.core.st = 11) hbSt'.right
                        (fun c => PkPreEnd w fp hp x N_c m0 q0 s2 c ∧ c.data.regs u5 = 1)
                        (fun c => PkPreEnd w fp hp x N_c m0 q0 s2 c ∧ c.data.regs u5 = 1)
                        pkPreEnd_goto
                        (fun _ ⟨hp0, hu4, _⟩ => by simp [s2, condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
                        (fun c pc' ⟨hp0, _, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu5⟩)
                        (fun c pc' ⟨hp0, _, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu5⟩)
                        (fun h11 hb11 => by
                          have hb11' : BlockAt p (o + 32) ([.const u4 9, .bin .sub u3 xE xS, .bin .div u3 u3 u4] ++
                            iteCode (.lt u3 xP) pkVar11Ok pkFail (o + 35)) := hb11
                          let rem1 := N_c - pos1
                          have h11Pre : ∃ g, DetB (spec := spec) w M p (o + 32) 3
                              (fun c6 => PkPreEnd w fp hp x N_c m0 q0 s2 c6 ∧ c6.data.regs u5 = 1) g
                              (fun _ c7 => PkPreEnd w fp hp x N_c m0 q0 s2 c7 ∧ c7.data.regs u3 = rem1 ∧ c7.data.regs u4 = 9 ∧ c7.data.regs u5 = 1) 3 :=
                            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 32) hb11'.left).mono'
                              (fun _ ⟨hp0, _⟩ => by det_simp [s2, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1]
                                                    exact ⟨fits_u64 hw (by decide), fits_mono hfLx (by omega), fits_mono hfLx (by omega)⟩)
                              (fun _ _ ⟨hp0, hu5⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl),
                                by det_simp [s2, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, rem1, pos1]; omega,
                                by det_simp [], by det_simp [hu5]⟩) le_rfl⟩
                          have h11Ite : ∃ g, DetB (spec := spec) w M p (o + 35) 11
                              (fun c7 => PkPreEnd w fp hp x N_c m0 q0 s2 c7 ∧ c7.data.regs u3 = rem1 ∧ c7.data.regs u4 = 9 ∧ c7.data.regs u5 = 1) g
                              (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 10 :=
                            pkFailT (rem1 < acc1) hw hb11'.right (s := s2) (sOut := pkStep N_c bs s)
                              (fun c => c.data.regs u4 = 9 ∧ c.data.regs u5 = 1)
                              (fun _ hp0 ⟨hu3, _⟩ => by simp [s2, condHolds, hu3, hp0.2.2.2.2.2.2.2.2.2.2.1])
                              (fun _ _ _ ⟨_, hu4, hu5⟩ _ => ⟨hu4, hu5⟩)
                              (fun hrem => by unfold pkStep step4; dsimp only [s2, q1, acc1, pos1, rem1, sl1, d, cont, cap] at hq1 hc1 hcan hrem ⊢
                                              rw [h11] at hv hq1 ⊢; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, hrem])
                              (fun hrem hbOk11 => by
                                rw [show pkStep N_c bs s = ⟨⟨12, pos1 + acc1, 0, 1⟩, Function.update sl1 4 (9 * pos1)⟩ by
                                  unfold pkStep step4; dsimp only [q1, acc1, pos1, rem1, sl1, d, cont, cap] at hq1 hc1 hcan hrem ⊢
                                  rw [h11] at hv hq1 ⊢; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, hrem]]
                                exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkVar11Ok _ hbOk11).mono'
                                  (fun _ ⟨hp0, hu4, hu5⟩ => by
                                    det_simp [s2, pkVar11Ok, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.1, hu4, hu5]
                                    exact ⟨fits_u64 hw (by decide), fits_mono hfh (by omega),
                                      fits_mono hfLx (by dsimp only [rem1, pos1] at hrem ⊢; omega),
                                      fits_mono hfLx (by dsimp only [rem1, pos1] at hrem ⊢; omega), fits_u64 hw (by decide), fits_u64 hw (by decide)⟩)
                                  (fun c7 _ ⟨hp0, hu4, hu5⟩ _ => by
                                    have hm' := mem_slot_upd hp0.2.2.2.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 4 (9 * pos1)
                                    have hmem : (execs pkVar11Ok c7).data.mem = Function.update c7.data.mem (hp + 4) (9 * pos1) := by
                                      det_simp [s2, pkVar11Ok, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1]
                                    exact pkPreEnd_upd (s := s2) hp0 (by rfl) (by det_simp [s2, pkVar11Ok, hp0.2.2.2.2.2.2.2.2.1, hu5, h11])
                                      (by det_simp [s2, pkVar11Ok, hp0.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.2.1, hu4]; ring)
                                      (by det_simp [pkVar11Ok, hu5]) (by det_simp [pkVar11Ok, hu5]) (by rw [hmem]; exact hm'.1) (by rw [hmem]; exact hm'.2)) (t' := 8) le_rfl⟩)
                              (fun _ => by omega) (fun _ => by omega)
                          simpa only [pkVarNext_length, pkVar11_length, List.length_cons, List.length_nil, Nat.add_assoc] using det_seq_ex h11Pre h11Ite (t := 13) le_rfl)
                        (fun h11 hbNxt => by
                          rw [show pkStep N_c bs s = ⟨⟨s.core.st + 1, pos1, 0, 1⟩, sl1⟩ by
                            unfold pkStep step4; dsimp only [q1, acc1, pos1, sl1, d, cont, cap] at hq1 hc1 hcan ⊢
                            rw [ite_eq_right h11] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, h11]]
                          exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkVarNext _ hbNxt).mono'
                            (fun _ ⟨hp0, hu5⟩ => by det_simp [s2, pkVarNext, hp0.2.2.2.2.2.2.2.2.1, hu5]; exact ⟨fits_u64 hw (by omega), fits_u64 hw (by decide)⟩)
                            (fun _ _ ⟨hp0, hu5⟩ _ => pkPreEnd_updReg (s := s2) hp0 (by rfl) (by det_simp [s2, pkVarNext, hp0.2.2.2.2.2.2.2.2.1, hu5])
                              (by det_simp [s2, pkVarNext, hp0.2.2.2.2.2.2.2.2.2.1]) (by det_simp [pkVarNext]) (by det_simp [pkVarNext, hu5])) (t' := 3) le_rfl⟩)
                        (fun _ => by omega) (fun _ => by omega)
                    simpa only [pkVarStore_length, List.length_cons, List.length_nil, Nat.add_assoc] using det_seq_ex hStPre hStIte (t := 19) le_rfl)
                  (fun _ => by omega) (fun _ => by omega)
              simpa only [pkVarUpd_length, pkVarEnd_length, Nat.add_assoc] using det_seq_ex hCanPre hCanIte (t := 25) le_rfl)
            (fun _ => by omega) (fun _ => by omega)
        simpa only [pkCapCode_length, pkVarDiv1_length, pkVarOk_length, List.length_append, Nat.add_assoc] using det_seq_ex hUpd hContIte (t := 33) le_rfl)
      (fun _ => by omega) (fun _ => by omega)
  exact det_seq_ex (det_seq_ex hCap hDiv1 (t := 10) le_rfl) hQ1 le_rfl

theorem pkNonVar_det (o : Nat) (hb : BlockAt p o (pkNonVar o))
    (fp hp x N_c q0 b : Nat) (bs : List (BitVec 8)) (hN : bs.length = N_c)
    (m0 : Nat → Nat) (s : PkSt) (hw : 64 ≤ w)
    (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * N_c + 1))
    (hst : s.core.st ≤ 21) (_hwf : s.core.wf N_c)
    (hpos : s.core.pos < N_c) (hnv : pkIsVar s.core.st = false)
    (hb_eq : (bs[s.core.pos]'(hN ▸ hpos)).toNat = b) :
    ∃ g, DetB (spec := spec) w M p o 63
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
      g (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 40 := by
  have hbs : s.core.pos < bs.length := hN ▸ hpos
  have hR35 : ∀ {v : Nat} (c : RAMCfg numRegs), (c.data.regs u3 = b ∧ c.data.regs u5 = 1) →
      (execs [.const u4 v] c).data.regs u3 = b ∧ (execs [.const u4 v] c).data.regs u5 = 1 :=
    fun _ ⟨h3, h5⟩ => ⟨by det_simp [h3], by det_simp [h5]⟩
  exact pkConstIteU4 (s.core.st = 2) hb (fits_u64 hw (by decide))
    (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
    (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
    hR35 pkPreEnd_goto
    (fun _ hp0 hu4 _ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
    (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩) (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩)
    (fun hst2 hb2 => pkConstIteU4 (tOut := 7) (b = 8) hb2 (fits_u64 hw (by decide))
      (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u5 = 1)
      (PkPreEnd w fp hp x N_c m0 q0 s)
      hR35 pkPreEnd_goto
      (fun _ _ hu4 ⟨hu3, _⟩ => by simp [condHolds, hu3, hu4])
      (fun c pc' hp0 ⟨_, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu5⟩) (fun c pc' hp0 _ _ => pkPreEnd_goto c pc' hp0)
      (fun hb8 hbT => by
        rw [show pkStep N_c bs s = ⟨⟨3, s.core.pos + 1, s.core.acc, s.core.vp⟩, Function.update s.slots 0 1⟩ by
          unfold pkStep step4; rw [hst2] at hnv; simp [hpos, hbs, hnv, hst2, hb_eq, hb8]]
        exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkSt2Then _ hbT).mono'
          (fun _ ⟨hp0, _⟩ => by det_simp [pkSt2Then, hp0.2.2.2.2.2.2.2.2.2.1]; exact ⟨fits_u64 hw (by decide), fits_mono hfLx (by omega), fits_u64 hw (by decide)⟩)
          (fun c2 _ ⟨hp0, hu5⟩ _ => by
            have hm' := mem_slot_upd hp0.2.2.2.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 0 1; rw [Nat.add_zero] at hm'
            have hmem : (execs pkSt2Then c2).data.mem = Function.update c2.data.mem hp 1 := by det_simp [pkSt2Then, hp0.2.2.1, hu5]
            exact pkPreEnd_upd hp0 (by rfl) (by det_simp [pkSt2Then]) (by det_simp [pkSt2Then, hp0.2.2.2.2.2.2.2.2.2.1]; omega)
              (by det_simp [pkSt2Then, hp0.2.2.2.2.2.2.2.2.2.2.1]) (by det_simp [pkSt2Then, hp0.2.2.2.2.2.2.2.2.2.2.2.1])
              (by rw [hmem]; exact hm'.1) (by rw [hmem]; exact hm'.2)) (t' := 4) le_rfl⟩)
      (fun hb8 hbE => by
        rw [show pkStep N_c bs s = ⟨⟨4, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩ by
          unfold pkStep step4; rw [hst2] at hnv; simp [hpos, hbs, hnv, hst2, hb_eq, hb8]]
        exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xD 4] _ hbE).mono'
          (fun _ _ => ⟨fits_u64 hw (by decide), trivial⟩)
          (fun _ _ hp0 _ => pkPreEnd_updReg hp0 (by rfl) (by det_simp []) (by det_simp [hp0.2.2.2.2.2.2.2.2.2.1])
            (by det_simp [hp0.2.2.2.2.2.2.2.2.2.2.1]) (by det_simp [hp0.2.2.2.2.2.2.2.2.2.2.2.1])) (t' := 1) le_rfl⟩)
      (fun _ => by omega) (fun _ => by omega))
    (fun hst2 hbET => by
      have hbET' : BlockAt p (o + 2) ((pkExpTbl (o + 2) ++ pkExpPost) ++ iteCode (.eq u3 u2) pkFail (pkTagMatch (o + 21)) (o + 18)) := hbET
      let tbl := if s.core.st < 8 then expLo else if s.core.st < 16 then expMid else expHi
      have hfTbl : Fits w tbl := by dsimp only [tbl]; split_ifs <;> exact fits_u64 hw (by decide)
      have mkU2 : ∀ {oU v} (hbU : BlockAt p oU [.const u2 v]) (hv : Fits w v) (heq : v = tbl),
          ∃ g, DetB (spec := spec) w M p oU 1 (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1) g
            (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 s c' ∧ c'.data.regs u2 = tbl ∧ c'.data.regs u3 = b ∧ c'.data.regs u5 = 1) 1 := fun hbU hv heq =>
        let ⟨g, hg⟩ := pkConst_det (spec := spec) (M := M) (fp := fp) (hp := hp) (x := x) (N_c := N_c) (m0 := m0) (q0 := q0) (s := s)
          (R := fun c => c.data.regs u3 = b ∧ c.data.regs u5 = 1) u2 hbU (by decide) hv (fun _ ⟨h3, h5⟩ => ⟨by det_simp [h3], by det_simp [h5]⟩)
        ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hp0, hu2, h3, h5⟩ => ⟨hp0, hu2.trans heq, h3, h5⟩) le_rfl⟩
      have hTbl : ∃ g, DetB (spec := spec) w M p (o + 2) 9
          (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1) g
          (fun _ c3 => PkPreEnd w fp hp x N_c m0 q0 s c3 ∧ c3.data.regs u2 = tbl ∧ c3.data.regs u3 = b ∧ c3.data.regs u5 = 1) 7 :=
        pkConstIteU4 (s.core.st < 8) hbET'.left.left (fits_u64 hw (by decide))
          (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
          (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
          hR35
          (fun c pc' ⟨hp0, h2, h3, h5⟩ => ⟨pkPreEnd_goto c pc' hp0, h2, h3, h5⟩)
          (fun _ hp0 hu4 _ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
          (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩) (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩)
          (fun hlt8 hbL => mkU2 hbL (fits_u64 hw (by decide)) (by dsimp only [tbl]; rw [ite_eq_left hlt8]))
          (fun hlt8 hbMH => pkConstIteU4 (tOut := 4) (s.core.st < 16) hbMH (fits_u64 hw (by decide))
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
            hR35
            (fun c pc' ⟨hp0, h2, h3, h5⟩ => ⟨pkPreEnd_goto c pc' hp0, h2, h3, h5⟩)
            (fun _ hp0 hu4 _ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
            (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩) (fun c pc' hp0 h _ => ⟨pkPreEnd_goto c pc' hp0, h⟩)
            (fun hlt16 hbM => mkU2 hbM (fits_u64 hw (by decide)) (by dsimp only [tbl]; rw [ite_eq_right hlt8, ite_eq_left hlt16]))
            (fun hlt16 hbH => mkU2 hbH (fits_u64 hw (by decide)) (by dsimp only [tbl]; rw [ite_eq_right hlt8, ite_eq_right hlt16]))
            (fun _ => by omega) (fun _ => by omega))
          (fun _ => by omega) (fun _ => by omega)
      have hExpP : ∃ g, DetB (spec := spec) w M p (o + 11) 7
          (fun c3 => PkPreEnd w fp hp x N_c m0 q0 s c3 ∧ c3.data.regs u2 = tbl ∧ c3.data.regs u3 = b ∧ c3.data.regs u5 = 1) g
          (fun _ c4 => PkPreEnd w fp hp x N_c m0 q0 s c4 ∧ c4.data.regs u2 = pkExpByte s.core.st ∧ c4.data.regs u3 = b ∧ c4.data.regs u5 = 1) 7 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkExpPost (o + 11) hbET'.left.right).mono'
          (fun _ ⟨hp0, hu2, _, _⟩ => by
            have hsh : (s.core.st &&& 7) <<< 3 < 64 := by have : s.core.st &&& 7 ≤ 7 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; omega
            det_simp [pkExpPost, hp0.2.2.2.2.2.2.2.2.1, hu2]
            exact ⟨fits_u64 hw (by decide), fits_u64 hw (lt_of_le_of_lt Nat.and_le_right (by decide)), fits_u64 hw (by decide),
              fits_u64 hw (by omega), fits_mono hfTbl (Nat.shiftRight_le _ _), fits_u64 hw (by decide), fits_u64 hw (lt_of_le_of_lt Nat.and_le_right (by decide))⟩)
          (fun _ _ ⟨hp0, hu2, hu3, hu5⟩ _ => ⟨pkPreEnd_regOnly hp0 (by rfl), by det_simp [pkExpPost, pkExpByte, tbl, hp0.2.2.2.2.2.2.2.2.1, hu2],
            by det_simp [pkExpPost, hu3], by det_simp [pkExpPost, hu5]⟩) le_rfl⟩
      have hTagIte : ∃ g, DetB (spec := spec) w M p (o + 18) 36
          (fun c4 => PkPreEnd w fp hp x N_c m0 q0 s c4 ∧ c4.data.regs u2 = pkExpByte s.core.st ∧ c4.data.regs u3 = b ∧ c4.data.regs u5 = 1) g
          (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 23 :=
        pkFailF (b = pkExpByte s.core.st) hw hbET'.right (s := s) (sOut := pkStep N_c bs s)
          (fun c => c.data.regs u5 = 1)
          (fun _ _ ⟨hu2, hu3, _⟩ => by simp [condHolds, hu3, hu2])
          (fun _ _ _ ⟨_, _, hu5⟩ _ => hu5)
          (fun hexp => by unfold pkStep step4; simp [hpos, hbs, hnv, hst2, hb_eq, hexp])
          (fun hexp hbTM => by
            have hbTM' : BlockAt p (o + 21) (pkTagPre ++ iteCode (.eq u2 u5) (pkNot69 (o + 29)) (pk69 (o + 43)) (o + 28)) := hbTM
            let pos1 := s.core.pos + 1; let rem1 := N_c - pos1
            let s1 : PkSt := ⟨⟨s.core.st, pos1, s.core.acc, s.core.vp⟩, s.slots⟩
            have hTMPre : ∃ g, DetB (spec := spec) w M p (o + 21) 7
                (fun c4 => PkPreEnd w fp hp x N_c m0 q0 s c4 ∧ c4.data.regs u5 = 1) g
                (fun _ c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u2 = (if pkIs69 s.core.st then 1 else 0) ∧
                  c5.data.regs u3 = rem1 ∧ c5.data.regs u5 = 1) 7 :=
              ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pkTagPre (o + 21) hbTM'.left).mono'
                (fun _ ⟨hp0, hu5⟩ => by
                  det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, hu5]
                  exact ⟨fits_u64 hw (by decide), fits_mono hfLx (by omega), fits_mono hfLx (by omega), fits_mono hfLx (by omega),
                    fits_u64 hw (by decide), fits_u64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by decide)),
                    fits_u64 hw (lt_of_le_of_lt Nat.and_le_right (by decide))⟩)
                (fun _ _ ⟨hp0, hu5⟩ _ =>
                  ⟨pkPreEnd_updReg hp0 (by rfl) (by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.2.1])
                    (by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.2.2.1, pos1]; omega)
                    (by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.2.2.2.1]) (by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.2.2.2.2.1]),
                   by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.2.1, hu5, pkIs69, Nat.and_one_is_mod]
                      cases Nat.mod_two_eq_zero_or_one (576 >>> s.core.st) with | inl h => simp [h] | inr h => simp [h],
                   by det_simp [pkTagPre, hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, rem1, pos1]; omega,
                   by det_simp [pkTagPre, hu5]⟩) le_rfl⟩
            have hR35' : ∀ {v : Nat} (c : RAMCfg numRegs), (c.data.regs u3 = rem1 ∧ c.data.regs u5 = 1) →
                (execs [.const u4 v] c).data.regs u3 = rem1 ∧ (execs [.const u4 v] c).data.regs u5 = 1 :=
              fun _ ⟨h3, h5⟩ => ⟨by det_simp [h3], by det_simp [h5]⟩
            have hTMIte : ∃ g, DetB (spec := spec) w M p (o + 28) 26
                (fun c5 => PkPreEnd w fp hp x N_c m0 q0 s1 c5 ∧ c5.data.regs u2 = (if pkIs69 s.core.st then 1 else 0) ∧
                  c5.data.regs u3 = rem1 ∧ c5.data.regs u5 = 1) g
                (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 14 :=
              pkIte (pkIs69 s.core.st = true) hbTM'.right
                (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u3 = rem1 ∧ c.data.regs u5 = 1)
                (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u3 = rem1 ∧ c.data.regs u5 = 1)
                pkPreEnd_goto
                (fun _ ⟨_, hu2, _, hu5⟩ => by simp [condHolds, hu2, hu5])
                (fun c pc' ⟨hp0, _, hu3, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu3, hu5⟩)
                (fun c pc' ⟨hp0, _, hu3, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu3, hu5⟩)
                (fun h69 hb69 => pkConstIteU4 (tOut := 10) (rem1 < 32) hb69 (fits_u64 hw (by decide))
                  (PkPreEnd w fp hp x N_c m0 q0 s1)
                  (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u5 = 1)
                  hR35' pkPreEnd_goto
                  (fun _ _ hu4 ⟨hu3, _⟩ => by simp [condHolds, hu3, hu4])
                  (fun c pc' hp0 _ _ => pkPreEnd_goto c pc' hp0) (fun c pc' hp0 ⟨_, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu5⟩)
                  (fun hr32 hbF => by
                    rw [show pkStep N_c bs s = ⟨⟨23, pos1, s.core.acc, s.core.vp⟩, s.slots⟩ by
                      unfold pkStep step4; dsimp only [pos1, rem1] at hr32 ⊢; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, hr32]]
                    exact pkFail_det _ hbF fp hp x N_c q0 m0 s1 hw)
                  (fun hr32 hbOk69 => by
                    rw [show pkStep N_c bs s = ⟨⟨s.core.st + 1, pos1 + 32, s.core.acc, s.core.vp⟩, Function.update s.slots (s.core.st / 3) (9 * pos1)⟩ by
                      unfold pkStep step4; dsimp only [pos1, rem1] at hr32 ⊢; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, hr32]]
                    exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pk69Ok _ hbOk69).mono'
                      (fun _ ⟨hp0, hu5⟩ => by
                        det_simp [s1, pk69Ok, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1, hu5]
                        exact ⟨fits_u64 hw (by decide), fits_u64 hw (by omega), fits_mono hfh (by omega),
                          fits_u64 hw (by decide), fits_mono hfLx (by dsimp only [rem1, pos1] at hr32 ⊢; omega), fits_u64 hw (by omega)⟩)
                      (fun c6 _ ⟨hp0, hu5⟩ _ => by
                        have hm' := mem_slot_upd hp0.2.2.2.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 (s.core.st / 3) (9 * pos1)
                        have hmem : (execs pk69Ok c6).data.mem = Function.update c6.data.mem (hp + s.core.st / 3) (9 * pos1) := by
                          det_simp [s1, pk69Ok, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1]
                        exact pkPreEnd_upd (s := s1) hp0 (by rfl) (by det_simp [s1, pk69Ok, hp0.2.2.2.2.2.2.2.2.1, hu5])
                          (by det_simp [s1, pk69Ok, hp0.2.2.2.2.2.2.2.2.2.1]; omega)
                          (by det_simp [s1, pk69Ok, hp0.2.2.2.2.2.2.2.2.2.2.1]) (by det_simp [s1, pk69Ok, hp0.2.2.2.2.2.2.2.2.2.2.2.1])
                          (by rw [hmem]; exact hm'.1) (by rw [hmem]; exact hm'.2)) (t' := 7) le_rfl⟩)
                  (fun _ => by omega) (fun _ => by omega))
                (fun h69 hbN69 => pkConstIteU4 (tOut := 11) (s.core.st = 21) hbN69 (fits_u64 hw (by decide))
                  (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u3 = rem1)
                  (fun c => PkPreEnd w fp hp x N_c m0 q0 s1 c ∧ c.data.regs u5 = 1)
                  hR35' pkPreEnd_goto
                  (fun _ hp0 hu4 _ => by simp [s1, condHolds, hp0.2.2.2.2.2.2.2.2.1, hu4])
                  (fun c pc' hp0 ⟨hu3, _⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu3⟩) (fun c pc' hp0 ⟨_, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu5⟩)
                  (fun h21 hb21 => pkConstIteU4 (tOut := 8) (rem1 = 1568) hb21 (fits_u64 hw (by decide))
                    (PkPreEnd w fp hp x N_c m0 q0 s1) (PkPreEnd w fp hp x N_c m0 q0 s1)
                    (fun _ h3 => by det_simp [h3]) pkPreEnd_goto
                    (fun _ _ hu4 hu3 => by simp [condHolds, hu3, hu4])
                    (fun c pc' hp0 _ _ => pkPreEnd_goto c pc' hp0) (fun c pc' hp0 _ _ => pkPreEnd_goto c pc' hp0)
                    (fun hr1568 hbOk21 => by
                      rw [show pkStep N_c bs s = ⟨⟨22, N_c, s.core.acc, s.core.vp⟩, Function.update s.slots 9 (9 * pos1)⟩ by
                        unfold pkStep step4; dsimp only [pos1, rem1] at hr1568 ⊢; rw [h21] at hnv h69; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, h21, hr1568]]
                      exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) pk21Ok _ hbOk21).mono'
                        (fun _ hp0 => by det_simp [s1, pk21Ok, hp0.2.2.1]; exact ⟨fits_u64 hw (by decide), fits_mono hfh (by omega), fits_u64 hw (by decide)⟩)
                        (fun c7 _ hp0 _ => by
                          have hm' := mem_slot_upd hp0.2.2.2.2.2.2.2.2.2.2.2.2.1 hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 9 (9 * pos1)
                          have hmem : (execs pk21Ok c7).data.mem = Function.update c7.data.mem (hp + 9) (9 * pos1) := by
                            det_simp [s1, pk21Ok, hp0.2.2.1, hp0.2.2.2.2.2.2.2.2.2.1]
                          exact pkPreEnd_upd (s := s1) hp0 (by rfl) (by det_simp [pk21Ok]) (by det_simp [s1, pk21Ok, hp0.2.2.2.2.2.2.2.1])
                            (by det_simp [s1, pk21Ok, hp0.2.2.2.2.2.2.2.2.2.2.1]) (by det_simp [s1, pk21Ok, hp0.2.2.2.2.2.2.2.2.2.2.2.1])
                            (by rw [hmem]; exact hm'.1) (by rw [hmem]; exact hm'.2)) (t' := 5) le_rfl⟩)
                    (fun hr1568 hbF => by
                      rw [show pkStep N_c bs s = ⟨⟨23, pos1, s.core.acc, s.core.vp⟩, s.slots⟩ by
                        unfold pkStep step4; dsimp only [pos1, rem1] at hr1568 ⊢; rw [h21] at hnv h69; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, h21, hr1568]]
                      exact pkFail_det _ hbF fp hp x N_c q0 m0 s1 hw)
                    (fun _ => by omega) (fun _ => by omega))
                  (fun h21 hbInc => by
                    rw [show pkStep N_c bs s = ⟨⟨s.core.st + 1, pos1, s.core.acc, s.core.vp⟩, s.slots⟩ by
                      unfold pkStep step4; dsimp only [pos1]; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, h21]]
                    exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add xD xD u5] _ hbInc).mono'
                      (fun _ ⟨hp0, hu5⟩ => by det_simp [s1, hp0.2.2.2.2.2.2.2.2.1, hu5]; exact fits_u64 hw (by omega))
                      (fun _ _ ⟨hp0, hu5⟩ _ => pkPreEnd_updReg (s := s1) hp0 (by rfl) (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.1, hu5])
                        (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.1]) (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.1])
                        (by det_simp [s1, hp0.2.2.2.2.2.2.2.2.2.2.2.1])) (t' := 1) le_rfl⟩)
                  (fun _ => by omega) (fun _ => by omega))
                (fun _ => by omega) (fun _ => by omega)
            simpa only [pkExpTbl_length, pkExpPost_length, pkTagMatch_length, List.length_append, Nat.add_assoc] using det_seq_ex hTMPre hTMIte (t := 21) le_rfl)
          (fun _ => by omega) (fun _ => by omega)
      simpa only [pkExpTag_length, Nat.add_assoc] using det_seq_ex (det_seq_ex hTbl hExpP (t := 14) le_rfl) hTagIte (t := 37) le_rfl)
    (fun _ => by omega) (fun _ => by omega)

theorem pkBody_det (oB : Nat) (hb : BlockAt p oB (pkBody oB))
    (hbase fp hp x N_c q0 : Nat) (bs : List (BitVec 8)) (hN : bs.length = N_c)
    (m0 : Nat → Nat) (s : PkSt) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * N_c + 1))
    (hst : s.core.st ≤ 21) (hwf : s.core.wf N_c) :
    ∃ g, DetB (spec := spec) w M p oB 151 (PkRealizes w fp hp x N_c m0 q0 s) g
      (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 74 := by
  have hb0 : BlockAt p oB (pkBodyCore oB ++ [.const u4 21]) := hb
  have hCore : ∃ g, DetB (spec := spec) w M p oB 150 (PkRealizes w fp hp x N_c m0 q0 s) g
      (fun _ c1 => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c1) 73 :=
    pkFailF (tT := 71) (s.core.pos < N_c) hw hb0.left (s := s) (sOut := pkStep N_c bs s)
      (fun _ => True)
      (fun _ hp0 _ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1])
      (fun _ _ _ _ _ => trivial) (fun hpos => by unfold pkStep step4; simp [hpos])
      (fun hpos hbIn => by
        have hbIn' : BlockAt p (oB + 3) (pkReadPre ++ iteCode (.eq u2 u5) (pkNonVar (oB + 28)) (pkVar (oB + 92)) (oB + 27)) := hbIn
        have hRd := pkReadPre_det (spec := spec) (M := M) (oB + 3) hbIn'.left hbase fp hp x N_c q0 bs hN m0 s hw hBlob hfh hfLx hpos
        let b := (bs[s.core.pos]'(hN ▸ hpos)).toNat
        have hBr : ∃ g, DetB (spec := spec) w M p (oB + 27) 123
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧
              c.data.regs u2 = (if pkIsVar s.core.st then 1 else 0) ∧ c.data.regs u5 = 1) g
            (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 47 :=
          pkIte (pkIsVar s.core.st = true) hbIn'.right
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b)
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u3 = b ∧ c.data.regs u5 = 1)
            pkPreEnd_goto
            (fun _ ⟨_, _, hu2, hu5⟩ => by simp [condHolds, hu2, hu5])
            (fun c pc' ⟨hp0, hu3, _⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu3⟩)
            (fun c pc' ⟨hp0, hu3, _, hu5⟩ _ => ⟨pkPreEnd_goto c pc' hp0, hu3, hu5⟩)
            (fun hv hbV => pkVar_det (spec := spec) (M := M) (oB + 92) hbV fp hp x N_c q0 b bs hN m0 s hw hfh hfLx hst hwf hpos hv rfl)
            (fun hv hbNV => pkNonVar_det (spec := spec) (M := M) (oB + 28) hbNV fp hp x N_c q0 b bs hN m0 s hw hfh hfLx hst hwf hpos (Bool.eq_false_iff.mpr hv) rfl)
            (fun _ => by omega) (fun _ => by omega)
        have hRd' : ∃ g, DetB (spec := spec) w M p (oB + 3) 24
            (fun c => PkPreEnd w fp hp x N_c m0 q0 s c ∧ True) g
            (fun _ c' => PkPreEnd w fp hp x N_c m0 q0 s c' ∧ c'.data.regs u3 = b ∧
              c'.data.regs u2 = (if pkIsVar s.core.st then 1 else 0) ∧ c'.data.regs u5 = 1) 24 :=
          let ⟨g, hg⟩ := hRd; ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl⟩
        simpa only [pkInBounds_length] using det_seq_ex hRd' hBr (t := 71) (by omega))
      (fun _ => by omega) (fun _ => by omega)
  have hTail : ∃ g, DetB (spec := spec) w M p (oB + 150) 1 (PkPreEnd w fp hp x N_c m0 q0 (pkStep N_c bs s)) g
      (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (pkStep N_c bs s) c') 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 21] (oB + 150) (by simpa only [pkBodyCore_length] using hb0.right)).mono'
      (fun _ _ => ⟨fits_u64 hw (by decide), trivial⟩)
      (fun c1 _ hp0 _ => ⟨pkPreEnd_const_u4 c1 21 hp0, by det_simp []⟩) le_rfl⟩
  exact det_seq_ex hCore hTail le_rfl

/-- Master deterministic block theorem for `pkParse w o` (171 instructions, `≤ N_c + 3350` steps). -/
theorem pkParse_det (o : Nat) (hb : BlockAt p o (pkParse w o))
    (hbase fp hp x q0 : Nat) (bs : List (BitVec 8))
    (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * bs.length + 1)) :
    let N_c := bs.length
    let F := 43 + N_c / 128
    ∃ g, DetB (spec := spec) w M p o 171
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = x ∧ c.data.mem = m0)
      g (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (runFrom F N_c bs (PkSt.init m0 hp)) c')
      (N_c + 3350) := by
  intro N_c F
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, -, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w)
  have hb0 : BlockAt p o (pkInit w ++ pkLoop (o + 18)) := hb
  have hInit := pkInit_det (spec := spec) (M := M) o hb0.left fp hp x N_c q0 m0 hw hLx (by omega)
    hfLx hfh
  set s0 := PkSt.init m0 hp
  have hspec := stepsLeft_spec bs rfl F s0 (init4_wf N_c)
    (by rw [show s0.core = init4 from rfl, pkPot4_init])
  set K := stepsLeft N_c bs F s0.core
  obtain ⟨hKle, hrun, hmid, hend, -, hrem_eq⟩ := hspec
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ PkRealizes w fp hp x N_c m0 q0 ((pkStep N_c bs)^[K - k] s0) c
  let κ (c : RAMCfg numRegs) : Nat :=
    stepsLeft N_c bs F ⟨c.data.regs xD, c.data.regs xS / 9, c.data.regs xP, c.data.regs xF⟩
  have hbL : BlockAt p (o + 18)
      ([RAMInstr.branch (.lt u4 xD) (o + 18 + 151 + 2)] ++
        (pkBody (o + 19) ++ [RAMInstr.jump (o + 18)])) := hb0.right
  have hBr : p[o + 18]? = some (.branch (.lt u4 xD) (o + 18 + 151 + 2)) := hbL.left.singleton
  have hBody : BlockAt p (o + 18 + 1) (pkBody (o + 18 + 1)) := hbL.right.left
  have hJmp : p[o + 18 + 1 + 151]? = some (.jump (o + 18)) := by
    simpa only [List.length_singleton, pkBody_length] using hbL.right.right.singleton
  have hLoop : ∃ gL, DetB (spec := spec) w M p (o + 18) 153
      (Inv K) gL (fun _ c' => Inv 0 c') (loopT (fun _ => 74) K) := by
    refine det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 74) (.lt u4 xD) Inv κ
      hBr hJmp
      (fun k c pc' ⟨hk, hr⟩ => ⟨hk, pkRealizes_goto c pc' hr⟩)
      (fun c _ ⟨_, hp0, hu4⟩ => by
        have hstK : c.data.regs xD = ((step4 N_c bs)^[K] s0.core).st := by
          rw [hp0.2.2.2.2.2.2.2.2.1, Nat.sub_zero, pkStep_iterate_core]
        simp [condHolds, hu4, hstK]
        exact hend)
      (fun k c _ ⟨hk, hp0, hu4⟩ => by
        have hst_j : c.data.regs xD = ((step4 N_c bs)^[K - (k + 1)] s0.core).st := by
          rw [hp0.2.2.2.2.2.2.2.2.1, pkStep_iterate_core]
        have hle21 := (hmid (K - (k + 1)) (by omega)).1
        simp [condHolds, hu4, hst_j]
        omega)
      (fun k c ⟨hk, hp0, _⟩ => by
        set qj := (step4 N_c bs)^[K - (k + 1)] s0.core
        have hxD : c.data.regs xD = qj.st := by
          rw [hp0.2.2.2.2.2.2.2.2.1, pkStep_iterate_core]
        have hxS : c.data.regs xS / 9 = qj.pos := by
          rw [hp0.2.2.2.2.2.2.2.2.2.1, pkStep_iterate_core, Nat.mul_div_right _ (by decide)]
        have hxP : c.data.regs xP = qj.acc := by
          rw [hp0.2.2.2.2.2.2.2.2.2.2.1, pkStep_iterate_core]
        have hxF : c.data.regs xF = qj.vp := by
          rw [hp0.2.2.2.2.2.2.2.2.2.2.2.1, pkStep_iterate_core]
        have hq_eq : (Core4.mk (c.data.regs xD) (c.data.regs xS / 9) (c.data.regs xP)
            (c.data.regs xF)) = qj := by
          rw [hxD, hxS, hxP, hxF]
        dsimp only [κ]
        rw [hq_eq, hrem_eq (K - (k + 1)) (by omega)]
        omega)
      (fun k => ?_) K
    by_cases hk : k + 1 ≤ K
    · obtain ⟨hst_j, hwf_j⟩ := hmid (K - (k + 1)) (by omega)
      obtain ⟨gB, hgB⟩ := pkBody_det (spec := spec) (M := M) (o + 18 + 1) hBody hbase fp hp x N_c
        q0 bs rfl m0 ((pkStep N_c bs)^[K - (k + 1)] s0) hw hBlob hfh hfLx
        (by rw [pkStep_iterate_core]; exact hst_j)
        (by rw [pkStep_iterate_core]; exact hwf_j)
      have hit_eq : pkStep N_c bs ((pkStep N_c bs)^[K - (k + 1)] s0) =
          (pkStep N_c bs)^[K - k] s0 := by
        rw [← Function.iterate_succ_apply' (f := pkStep N_c bs),
          show (K - (k + 1)).succ = K - k by omega]
      rw [hit_eq] at hgB
      exact ⟨gB, hgB.mono' (fun _ h => h.2) (fun _ _ _ h => ⟨by omega, h⟩) (by omega)⟩
    · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (o + 18 + 1) 151 74 id
        (fun _ _ => False)).mono' (fun _ h => absurd h.1 hk) (fun _ _ _ h => h.elim) le_rfl⟩
  have hLoop' : ∃ gL, DetB (spec := spec) w M p (o + 18) 153
      (PkRealizes w fp hp x N_c m0 q0 s0) gL
      (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (runFrom F N_c bs s0) c') (N_c + 3332) := by
    obtain ⟨gL, hgL⟩ := hLoop
    have ht_eq := loopT_const 74 K
    refine ⟨gL, hgL.mono' (fun c hr => ⟨le_rfl, by simpa [Nat.sub_self] using hr⟩)
      (fun c _ _ ⟨_, hr⟩ => by rw [hrun]; simpa [Nat.sub_zero] using hr) ?_⟩
    rw [ht_eq]
    dsimp only [F] at hKle
    omega
  exact det_seq_ex hInit hLoop' (by omega)

end Det

/-! ### 5.3 Wide-field accounting (`wideSum_pkParse ≤ 770`) -/

section Wide

@[expose] def JmpLe (N : Nat) : RAMInstr numRegs → Prop
  | .jump t => t ≤ N
  | .branch _ t => t ≤ N
  | .macro m _ _ _ _ => m ≤ N
  | _ => True

@[expose] def JmpAll (N : Nat) : List (RAMInstr numRegs) → Prop
  | [] => True
  | i :: p => JmpLe N i ∧ JmpAll N p

theorem jmpAll_append {N : Nat} {p q : List (RAMInstr numRegs)} :
    JmpAll N (p ++ q) ↔ JmpAll N p ∧ JmpAll N q := by
  induction p with
  | nil => simp [JmpAll]
  | cons i p ih => simp only [List.cons_append, JmpAll, ih, and_assoc]

theorem jmpAll_ite {N o : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs))
    (he : JmpAll N e) (ht : JmpAll N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    JmpAll N (iteCode cnd e t o) := by
  simp only [iteCode, JmpAll, JmpLe, jmpAll_append]
  exact ⟨by omega, he, by omega, ht⟩

@[expose] def constBound : RAMInstr numRegs → Nat
  | .const _ v =>
    if v ≤ 15 then 0
    else if v < 2 ^ 6 then 14
    else if v < 2 ^ 8 then 18
    else if v < 2 ^ 9 then 20
    else if v < 2 ^ 11 then 24
    else if v < 2 ^ 18 then 38
    else if v < 2 ^ 32 then 66
    else if v < 2 ^ 44 then 90
    else if v < 2 ^ 54 then 110
    else if v < 2 ^ 61 then 124
    else natFieldBits v
  | _ => 0

theorem wideBits_le_constBound {N : Nat} (hN : 15 ≤ N) {i : RAMInstr numRegs} (hj : JmpLe N i) :
    wideBits N i ≤ constBound i := by
  cases i with
  | const d v =>
    simp only [constBound]
    by_cases h15 : v ≤ 15
    · rw [ite_eq_left h15, wideBits_eq_zero (instrFieldsLe_of_smallF hN (by simp [SmallF]; omega))]
    · rw [ite_eq_right h15]
      have hd16 : d.val < 16 := d.isLt
      change (if max d.val v ≤ N then 0 else natFieldBits (max d.val v)) ≤ _
      by_cases hle : max d.val v ≤ N
      · rw [ite_eq_left hle]; exact Nat.zero_le _
      · rw [ite_eq_right hle]
        have hlt : ∀ m, v < 2 ^ m → natFieldBits (max d.val v) ≤ 2 * m + 2 := fun m hm => by
          rw [show max d.val v = v by omega]; unfold natFieldBits; have := (natToBits_length_le_iff v m).mpr hm; omega
        split_ifs with h6 h8 h9 h11 h18 h32 h44 h54 h61
        · exact hlt 6 h6
        · exact hlt 8 h8
        · exact hlt 9 h9
        · exact hlt 11 h11
        · exact hlt 18 h18
        · exact hlt 32 h32
        · exact hlt 44 h44
        · exact hlt 54 h54
        · exact hlt 61 h61
        · rw [show max d.val v = v by omega]
  | jump t | branch _ t | «macro» t _ _ _ _ =>
    rw [wideBits_eq_zero (instrFieldsLe_of_smallF hN (by simpa [SmallF, JmpLe] using hj : SmallF N _))]; rfl
  | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | halt _ _ =>
    rw [wideBits_eq_zero (instrFieldsLe_of_smallF hN (by trivial : SmallF N _))]; rfl

@[expose] def constSum (prog : List (RAMInstr numRegs)) : Nat :=
  (prog.map constBound).sum

theorem constSum_cons (i : RAMInstr numRegs) (prog : List (RAMInstr numRegs)) :
    constSum (i :: prog) = constBound i + constSum prog := by simp [constSum]

theorem wideSum_le_constSum {N : Nat} (hN : 15 ≤ N) :
    ∀ {prog : List (RAMInstr numRegs)}, JmpAll N prog → wideSum N prog ≤ constSum prog
  | [], _ => le_rfl
  | i :: prog, ⟨hi, hp⟩ => by
    rw [wideSum_cons, constSum_cons]
    exact Nat.add_le_add (wideBits_le_constBound hN hi) (wideSum_le_constSum hN hp)

theorem constSum_append (p q : List (RAMInstr numRegs)) :
    constSum (p ++ q) = constSum p + constSum q := by simp [constSum, List.map_append, List.sum_append]

theorem constSum_ite (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    constSum (iteCode cnd e t o) = constSum e + constSum t := by
  simp [iteCode, constSum, constBound, List.map_append, List.sum_append]

theorem constSum_pkNonVar_le (o : Nat) : constSum (pkNonVar o) ≤ 508 := by
  simp only [pkNonVar, pkExpTag, pkExpTbl, pkTagMatch, pkNot69, pk21, pk69, pkSt2,
    constSum_append, constSum_ite]; decide

theorem constSum_pkVar_le (o : Nat) : constSum (pkVar o) ≤ 158 := by
  simp only [pkVar, pkCapCode, pkVarOk, pkVarEnd, pkVarStore, pkVar11, pkVarCont,
    constSum_append, constSum_ite]; decide

theorem constSum_pkLoop_le (oL : Nat) : constSum (pkLoop oL) ≤ 732 := by
  simp only [pkLoop, pkBody, pkBodyCore, pkInBounds, constSum_cons, constSum_append, constSum_ite]
  have h4 := constSum_pkNonVar_le (oL + 1 + 3 + 25)
  have h5 := constSum_pkVar_le (oL + 1 + 3 + 89)
  have h0 : constBound (.branch (.lt u4 xD) (oL + 151 + 2)) = 0 := rfl
  have h1 : constBound (RAMInstr.jump oL) = 0 := rfl
  have h2 : constSum ([] : List (RAMInstr numRegs)) = 0 := rfl
  have h3 : constSum pkFail = 14 := by decide
  have h6 : constSum pkReadPre = 38 := by decide
  have h7 : constBound (RAMInstr.const u4 21) = 14 := by decide
  omega

theorem jmpAll_pkLoop {N oL : Nat} (ho : oL + 153 ≤ N) : JmpAll N (pkLoop oL) := by
  simp only [pkLoop, pkBody, pkBodyCore, pkInBounds, pkNonVar, pkExpTag, pkExpTbl, pkTagMatch,
    pkNot69, pk21, pk69, pkSt2, pkVar, pkCapCode, pkVarOk, pkVarEnd, pkVarStore, pkVar11, pkVarCont,
    pkFail, pkReadPre, rdCode, pkReadTail, pkExpPost, pkTagPre, pk21Ok, pk69Ok, pkSt2Then,
    pkVarDiv1, pkVarUpd, pkVarNext, pkVar11Ok, iteCode, JmpAll, JmpLe, jmpAll_append,
    List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil,
    true_and, and_true]
  omega

theorem wideSum_pkParse {N w o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ho : o + 171 ≤ N) :
    wideSum N (pkParse w o) ≤ 770 := by
  rw [pkParse, wideSum_append]
  have hL := le_trans (wideSum_le_constSum hN (jmpAll_pkLoop (oL := o + 18) (by omega)))
    (constSum_pkLoop_le (o + 18))
  have hI : wideSum N (pkInit w) ≤ 34 := by
    have heq : pkInit w =
        [.const u5 1, .load xE xA, .bin .sub xE xE u5, .bin .add xA xA u5,
         .const xS 0, .const xD 0, .const xP 0, .copy xF u5, .store regHp xD,
         .bin .add u1 regHp u5, .store u1 xD, .const xW w, .bin .sub xMask xW u5,
         .bin .shiftLeft u2 u5 xMask, .bin .sub xMask u2 u5, .bin .add xMask u2 xMask] ++
        [.const xB 511, .const u4 21] := rfl
    have h1 : SmallP N [.const u5 1, .load xE xA, .bin .sub xE xE u5, .bin .add xA xA u5,
         .const xS 0, .const xD 0, .const xP 0, .copy xF u5, .store regHp xD,
         .bin .add u1 regHp u5, .store u1 xD, .const xW w, .bin .sub xMask xW u5,
         .bin .shiftLeft u2 u5 xMask, .bin .sub xMask u2 u5, .bin .add xMask u2 xMask] := by
      simp only [SmallP, SmallF, true_and, and_true]; omega
    rw [heq, wideSum_append, wideSum_of_smallP hN h1]
    have h2 := wideSum_le_constSum hN (prog := [.const xB 511, .const u4 21]) (by trivial)
    have hc2 : constSum [.const xB 511, .const u4 21] = 34 := by decide
    omega
  omega

end Wide

end Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse
