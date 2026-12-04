/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `spqrStateJoin` finisher template (lane L1c)

Untrusted. Relocatable word-RAM finisher `spqrJoinFin w dst o` for `AtomicPureOp.spqrStateJoin`
(`spqrStatePartsT → B 32`, `cost = 11200`) at `64 ≤ w`, zero `.macro` instructions:

1. Reserves 12 random-access scratch words at `hp .. hp + 11` (`JoinSt`, monotone slot hierarchy
   `KeepScr`) and opens a packed `OutSt` bit-stream at `hp + 12` (`xD = hp + 13`).
2. Serializes `vn?` (`VersionNegotiationPB`, tag `1`), `ch?` (`ChainPB`, tag `2`, with arbitrary
   `links` list of `(send?, recv?)` `EpochDirectionPB`s and `joinSpqrPrev entries tail`), and `v1?`
   (raw `V1State` bytes, tag `3`), computing exact submessage lengths via read-only header/varint
   walks before each length-delimited header.
3. Clamps the packed stream to `32 * 11000 = 352000` bytes via `WrapPreKey.closeClamp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_sb
  unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode stepCode copyLoop rd_det Keep rdCode_length wrCode_length
  copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_append fl_length fl_take
  SegSt setupCode finCode seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len sb_blob_fl gD_app_l gD_app_r
  gD_take blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_true_det ite_false_det fits_64 shl_32 mul_mask_64 loopT_const)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop
  fixCode_length cbodyCode_length convLoop_length frameV fix_det)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length encode_bv_getD
  div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (OutSt outSt_goto segSt_congr
  openOut step0 step1 maskLoad32 lenBlob emit1 emitVar copyAll prepClamp closeClamp VSpec
  openOut_length step0_length step1_length maskLoad32_length lenBlob_length emit1_length
  emitVar_length copyAll_length prepClamp_length closeClamp_length
  openOut_det wrStep9_det emit1_det emitVar_det copyAll_det closeClamp_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (RegOnlyAvoid
  execs_regOnly blkSplit loopParts detStraightLen detSeqEx detLiftEx detMonoEx detParamEx detVacEx detParamWit)

/-! ## 1. Pure protobuf wire model & step budget -/

/-- Arbitrary-`ℕ` LEB128 varint encoder (matching `Proto.encodeVarint` on `BitVec 64`). -/
def leb (n : Nat) : List (BitVec 8) :=
  if n < 128 then [BitVec.ofNat 8 n]
  else BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128)
termination_by n
decreasing_by omega

theorem leb_facts :
    ∀ n : Nat, VSpec n (leb n) ∧ (leb n).length ≤ n / 128 + 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [leb]
    split_ifs with hlt
    · refine ⟨⟨by simp, fun j hj => ?_, by simp [hlt], fun i hi => by simp at hi⟩, by simp⟩
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 8), vbyte, Nat.pow_zero, Nat.div_one,
        Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt]
      omega
    · have hge : 128 ≤ n := by omega
      obtain ⟨hv, hlen⟩ := ih (n / 128) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩, ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
            vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]
          omega
        · simp only [List.getElem_cons_succ]
          rw [← vbyte_succ]
          exact hv.bytes j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m, (leb (n / 128)).length = m + 1 :=
          ⟨(leb (n / 128)).length - 1, by have := hv.len_pos; omega⟩
        have hlast := hv.last_lt
        rw [hm] at hlast ⊢
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; exact hge
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact hv.cont_ge i (by omega)
      · simp only [List.length_cons]
        have hq : 1 ≤ n / 128 := by omega
        have hdiv : (n / 128) / 128 + 1 ≤ n / 128 := by omega
        omega

private theorem leb_len_pow :
    ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → (leb n).length ≤ k
  | 0, _, hk, _ => by omega
  | k + 1, n, _, hn => by
    rw [leb]
    split_ifs with hlt
    · simp
    · simp only [List.length_cons]
      rcases k with _ | k'
      · simp only [Nat.zero_add, Nat.pow_one] at hn; omega
      · have hn' : n / 128 < 128 ^ (k' + 1) := by rw [Nat.pow_succ'] at hn; omega
        have := leb_len_pow (k' + 1) (n / 128) (by omega) hn'
        omega

theorem leb_len_u32 {n : Nat} (h : n < 2 ^ 32) : (leb n).length ≤ 5 :=
  leb_len_pow 5 n (by decide) (lt_trans h (by decide))

theorem leb_len_u64 {n : Nat} (h : n < 2 ^ 64) : (leb n).length ≤ 10 :=
  leb_len_pow 10 n (by decide) (lt_trans h (by decide))

theorem leb_len_mod64 (n : Nat) : (leb (n % 2 ^ 64)).length ≤ 10 :=
  leb_len_u64 (Nat.mod_lt _ (by decide))

/-- Unsigned 64-bit value of `(BitVec.ofNat 32 u).signExtend 64` for `u < 2 ^ 32`. -/
@[expose] def sext32 (u : Nat) : Nat :=
  if u < 2 ^ 31 then u else u + (2 ^ 64 - 2 ^ 32)

theorem sext32_lt {u : Nat} (hu : u < 2 ^ 32) : sext32 u < 2 ^ 64 := by
  unfold sext32
  have hMK : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (2 : Nat) ^ 64 = K, (2 : Nat) ^ 32 = M at hMK hu ⊢
  split_ifs <;> omega

theorem sext32_eq_zero_iff {u : Nat} (_hu : u < 2 ^ 32) : sext32 u = 0 ↔ u = 0 := by
  unfold sext32
  have hHM : (0 : Nat) < 2 ^ 31 := by norm_num
  have hMK : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (2 : Nat) ^ 64 = K, (2 : Nat) ^ 32 = M, (2 : Nat) ^ 31 = H at hHM hMK ⊢
  split_ifs <;> omega

theorem sext32_eval {u : Nat} (hu : u < 2 ^ 32) :
    u + ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 = sext32 u := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  unfold sext32
  split_ifs with hlt
  · rw [Nat.div_eq_of_lt hlt]; simp
  · have hdiv : u / 2 ^ 31 = 1 := by
      have h2 : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
      omega
    have hmul : (2 ^ 32 - 1) * 2 ^ 32 = 2 ^ 64 - 2 ^ 32 := by decide
    rw [hdiv, Nat.one_mul, hmul]

/-- 4-byte big-endian encoding of `u < 2 ^ 32`. -/
@[expose] def be4 (u : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 ((u / 2 ^ 24) % 256),
   BitVec.ofNat 8 ((u / 2 ^ 16) % 256),
   BitVec.ofNat 8 ((u / 2 ^ 8) % 256),
   BitVec.ofNat 8 (u % 256)]

/-- 32-byte little-endian encoding of `k : BitVec 256`. -/
@[expose] def le32 (k : BitVec 256) : List (BitVec 8) :=
  List.ofFn fun j : Fin 32 => k.extractLsb' (8 * j.val) 8

@[simp] theorem be4_length (u : Nat) : (be4 u).length = 4 := rfl
@[simp] theorem le32_length (k : BitVec 256) : (le32 k).length = 32 := by simp [le32]

abbrev ParamsData := Nat × Nat
abbrev VnData := List (BitVec 8) × Nat × Nat × Option ParamsData
abbrev PrevEntry := Nat × BitVec 256
abbrev DirData := Nat × List (BitVec 8) × List PrevEntry × List (BitVec 8)
abbrev LinkData := Option DirData × Option DirData
abbrev ChainData := Nat × Nat × List LinkData × List (BitVec 8) × Nat × Option ParamsData
abbrev PartsData := Option (List (BitVec 8)) × Option VnData × Option ChainData

@[expose] def encU32Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) :=
  if u = 0 then [] else tag :: leb u

@[expose] def encI32Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) :=
  if u = 0 then [] else tag :: leb (sext32 u)

@[expose] def encU64Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) :=
  if u = 0 then [] else tag :: leb u

@[expose] def encBytesUncond (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  [tag] ++ leb (bs.length % 2 ^ 64) ++ bs

@[expose] def encBytesField (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  if bs.isEmpty then [] else encBytesUncond tag bs

@[expose] def encSubMsg (tag : BitVec 8) (raw : List (BitVec 8)) : List (BitVec 8) :=
  [tag] ++ leb (raw.length % 2 ^ 64) ++ raw

@[expose] def encParamsRaw (p : ParamsData) : List (BitVec 8) :=
  encU32Field 0x08#8 p.1 ++ encU32Field 0x10#8 p.2

@[expose] def encOptParams (tag : BitVec 8) : Option ParamsData → List (BitVec 8)
  | none => []
  | some p => encSubMsg tag (encParamsRaw p)

@[expose] def encVnRaw (vn : VnData) : List (BitVec 8) :=
  encBytesField 0x0a#8 vn.1 ++ encI32Field 0x10#8 vn.2.1 ++
    encI32Field 0x18#8 vn.2.2.1 ++ encOptParams 0x22#8 vn.2.2.2

@[expose] def encOptVn : Option VnData → List (BitVec 8)
  | none => []
  | some vn => encSubMsg 0x0a#8 (encVnRaw vn)

@[expose] def encPrev (entries : List PrevEntry) (tail : List (BitVec 8)) : List (BitVec 8) :=
  (entries.flatMap fun e => be4 e.1 ++ le32 e.2) ++ tail.take 35

@[expose] def encDirRaw (d : DirData) : List (BitVec 8) :=
  encU32Field 0x08#8 d.1 ++ encBytesField 0x12#8 d.2.1 ++
    encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)

@[expose] def encOptDir (tag : BitVec 8) : Option DirData → List (BitVec 8)
  | none => []
  | some d => encSubMsg tag (encDirRaw d)

@[expose] def encLinkRaw (lk : LinkData) : List (BitVec 8) :=
  encOptDir 0x0a#8 lk.1 ++ encOptDir 0x12#8 lk.2

@[expose] def encLinks (lks : List LinkData) : List (BitVec 8) :=
  lks.flatMap fun lk => encSubMsg 0x1a#8 (encLinkRaw lk)

@[expose] def encChainRaw (ch : ChainData) : List (BitVec 8) :=
  encI32Field 0x08#8 ch.1 ++ encU64Field 0x10#8 ch.2.1 ++
    encLinks ch.2.2.1 ++ encBytesField 0x22#8 ch.2.2.2.1 ++
    encU64Field 0x28#8 ch.2.2.2.2.1 ++ encOptParams 0x32#8 ch.2.2.2.2.2

@[expose] def encOptChain : Option ChainData → List (BitVec 8)
  | none => []
  | some ch => encSubMsg 0x12#8 (encChainRaw ch)

@[expose] def encOptV1 : Option (List (BitVec 8)) → List (BitVec 8)
  | none => []
  | some v1 => encBytesUncond 0x1a#8 v1

@[expose] def encJoinRaw (parts : PartsData) : List (BitVec 8) :=
  encOptVn parts.2.1 ++ encOptChain parts.2.2 ++ encOptV1 parts.1

@[expose] def spqrJoinCap : Nat := 32 * 11000

/-- Per-substructure step budget (`≤ 1377 * cost + 1377 * ioW`). -/
@[expose] def dirExtra (d : DirData) : Nat :=
  40 * d.2.1.length + 2000 * d.2.2.1.length + 4000

@[expose] def optDirExtra : Option DirData → Nat
  | none => 100
  | some d => dirExtra d

@[expose] def linkExtra (lk : LinkData) : Nat :=
  1800 + optDirExtra lk.1 + optDirExtra lk.2

@[expose] def chExtra : Option ChainData → Nat
  | none => 200
  | some ch => 40 * ch.2.2.2.1.length + 1200 * ch.2.2.1.length +
      (ch.2.2.1.map linkExtra).sum + 5000

@[expose] def vnExtra : Option VnData → Nat
  | none => 200
  | some vn => 40 * vn.1.length + 3000

@[expose] def v1Extra : Option (List (BitVec 8)) → Nat
  | none => 200
  | some v1 => 40 * v1.length + 1000

@[expose] def spqrJoinExtra (parts : PartsData) : Nat :=
  5000 + v1Extra parts.1 + vnExtra parts.2.1 + chExtra parts.2.2

theorem encPrev_length (entries : List PrevEntry) (tail : List (BitVec 8)) :
    (encPrev entries tail).length = 36 * entries.length + min 35 tail.length := by
  unfold encPrev
  rw [List.length_append, List.length_flatMap, List.length_take]
  have hmap : List.map (fun e : PrevEntry => (be4 e.1 ++ le32 e.2).length) entries =
      List.replicate entries.length 36 := by
    induction entries with
    | nil => rfl
    | cons _ tl ih =>
      simp only [List.map_cons, List.length_append, be4_length, le32_length, List.length_cons,
        List.replicate_succ, ← ih]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private theorem encU32Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 32) :
    (encU32Field tag u).length ≤ 6 := by
  unfold encU32Field; split_ifs; · simp
  simp only [List.length_cons]; have := leb_len_u32 hu; omega

private theorem encI32Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 32) :
    (encI32Field tag u).length ≤ 11 := by
  unfold encI32Field; split_ifs; · simp
  simp only [List.length_cons]; have := leb_len_u64 (sext32_lt hu); omega

private theorem encU64Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 64) :
    (encU64Field tag u).length ≤ 11 := by
  unfold encU64Field; split_ifs; · simp
  simp only [List.length_cons]; have := leb_len_u64 hu; omega

private theorem encBytesUncond_len_le (tag : BitVec 8) (bs : List (BitVec 8)) :
    (encBytesUncond tag bs).length ≤ bs.length + 11 := by
  unfold encBytesUncond
  simp only [List.length_append, List.length_singleton]
  have := leb_len_mod64 bs.length; omega

private theorem encBytesField_len_le (tag : BitVec 8) (bs : List (BitVec 8)) :
    (encBytesField tag bs).length ≤ bs.length + 11 := by
  unfold encBytesField; split_ifs; · simp
  exact encBytesUncond_len_le tag bs

private theorem encSubMsg_len_le (tag : BitVec 8) (raw : List (BitVec 8)) :
    (encSubMsg tag raw).length ≤ raw.length + 11 := by
  unfold encSubMsg
  simp only [List.length_append, List.length_singleton]
  have := leb_len_mod64 raw.length; omega

theorem encParamsRaw_len_le {p : ParamsData} (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 2 ^ 32) :
    (encParamsRaw p).length ≤ 12 := by
  unfold encParamsRaw; rw [List.length_append]
  have := encU32Field_len_le 0x08#8 h1; have := encU32Field_len_le 0x10#8 h2; omega

theorem encOptParams_len_eq (tag : BitVec 8) {p : ParamsData}
    (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 2 ^ 32) :
    (encOptParams tag (some p)).length = 2 + (encParamsRaw p).length := by
  have hle := encParamsRaw_len_le h1 h2
  have h64 : (encParamsRaw p).length < 2 ^ 64 := lt_of_le_of_lt hle (by decide)
  have h128 : (encParamsRaw p).length < 128 := by omega
  unfold encOptParams encSubMsg
  rw [List.length_append, List.length_append, List.length_singleton,
    Nat.mod_eq_of_lt h64, leb]
  simp only [h128, ↓reduceIte, List.length_singleton]

private theorem encOptParams_len_le (tag : BitVec 8) :
    ∀ cp? : Option ParamsData,
      (∀ p, cp? = some p → p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) →
      (encOptParams tag cp?).length ≤ 14
  | none, _ => by simp [encOptParams]
  | some p, hp => by
    obtain ⟨h1, h2⟩ := hp p rfl
    rw [encOptParams_len_eq tag h1 h2]
    have := encParamsRaw_len_le h1 h2; omega

/-! ## 2. Heap layout predicates -/

@[expose] def U32At (hp : Nat) (m0 : Nat → Nat) (p v : Nat) : Prop :=
  p + 1 < hp ∧ v < 2 ^ 32 ∧ m0 (p + 1) % 2 ^ 32 = v

@[expose] def U64At (hp : Nat) (m0 : Nat → Nat) (p v : Nat) : Prop :=
  p + 1 < hp ∧ v < 2 ^ 64 ∧ m0 (p + 1) % 2 ^ 64 = v

@[expose] def BytesAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (bs : List (BitVec 8)) : Prop :=
  BlobAt w m0 hb0 hp p (BitCodec.encode bs) ∧ Fits w (9 * bs.length + 1)

@[expose] def Key256At (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (k : BitVec 256) : Prop :=
  BlobAt w m0 hb0 hp p (BitCodec.encode k)

@[expose] def OptAt {α : Type} (P : Nat → α → Prop) (hp : Nat) (m0 : Nat → Nat) (pOpt : Nat) :
    Option α → Prop
  | none => pOpt = 0
  | some x => 0 < pOpt ∧ pOpt < hp ∧ P (m0 pOpt) x

@[expose] def ListAt {α : Type} (P : Nat → α → Prop) (w hp : Nat) (m0 : Nat → Nat)
    (pList : Nat) (xs : List α) : Prop :=
  pList + 1 < hp ∧ m0 pList = xs.length ∧ Fits w xs.length ∧
    ∀ k (hk : k < xs.length),
      cellPtr m0 (m0 (pList + 1)) k + 1 < hp ∧
      P (m0 (cellPtr m0 (m0 (pList + 1)) k)) xs[k]

@[expose] def ParamsAt (hp : Nat) (m0 : Nat → Nat) (p : Nat) (d : ParamsData) : Prop :=
  p + 1 < hp ∧ U32At hp m0 (m0 p) d.1 ∧ U32At hp m0 (m0 (p + 1)) d.2

@[expose] def VnAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (vn : VnData) : Prop :=
  ∃ p1 p2, p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧
    BytesAt w hb0 hp m0 (m0 p) vn.1 ∧
    U32At hp m0 (m0 p1) vn.2.1 ∧
    U32At hp m0 (m0 p2) vn.2.2.1 ∧
    OptAt (ParamsAt hp m0) hp m0 (m0 (p2 + 1)) vn.2.2.2

@[expose] def PrevEntryAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (e : PrevEntry) : Prop :=
  p + 1 < hp ∧ U32At hp m0 (m0 p) e.1 ∧ Key256At w hb0 hp m0 (m0 (p + 1)) e.2

@[expose] def DirAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (d : DirData) : Prop :=
  ∃ p1 p2, p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧
    U32At hp m0 (m0 p) d.1 ∧
    BytesAt w hb0 hp m0 (m0 p1) d.2.1 ∧
    ListAt (PrevEntryAt w hb0 hp m0) w hp m0 (m0 p2) d.2.2.1 ∧
    BytesAt w hb0 hp m0 (m0 (p2 + 1)) d.2.2.2

@[expose] def LinkAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (lk : LinkData) : Prop :=
  p + 1 < hp ∧
    OptAt (DirAt w hb0 hp m0) hp m0 (m0 p) lk.1 ∧
    OptAt (DirAt w hb0 hp m0) hp m0 (m0 (p + 1)) lk.2

@[expose] def ChainAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (ch : ChainData) : Prop :=
  ∃ p1 p2 p3 p4,
    p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧ p3 + 1 < hp ∧ p4 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧ m0 (p2 + 1) = p3 ∧ m0 (p3 + 1) = p4 ∧
    U32At hp m0 (m0 p) ch.1 ∧
    U64At hp m0 (m0 p1) ch.2.1 ∧
    ListAt (LinkAt w hb0 hp m0) w hp m0 (m0 p2) ch.2.2.1 ∧
    BytesAt w hb0 hp m0 (m0 p3) ch.2.2.2.1 ∧
    U64At hp m0 (m0 p4) ch.2.2.2.2.1 ∧
    OptAt (ParamsAt hp m0) hp m0 (m0 (p4 + 1)) ch.2.2.2.2.2

@[expose] def PartsAt (w fp hp hb0 dst : Nat) (m0 : Nat → Nat) (parts : PartsData) : Prop :=
  fp + (dst + 1) < hb0 ∧ hb0 ≤ hp ∧
    ∃ p0 p1, p0 + 1 < hp ∧ p1 + 1 < hp ∧
      m0 (fp + (dst + 1)) = p0 ∧ m0 (p0 + 1) = p1 ∧
      OptAt (BytesAt w hb0 hp m0) hp m0 (m0 p0) parts.1 ∧
      OptAt (VnAt w hb0 hp m0) hp m0 (m0 p1) parts.2.1 ∧
      OptAt (ChainAt w hb0 hp m0) hp m0 (m0 (p1 + 1)) parts.2.2

/-- Total serialized byte-length bound `9 * |encJoinRaw parts| + 100 ≤ spqrJoinExtra parts` for any
well-laid-out `parts`. -/
theorem encJoinRaw_len_bound {w fp hp hb0 dst : Nat} {m0 : Nat → Nat} {parts : PartsData}
    (L : PartsAt w fp hp hb0 dst m0 parts) :
    9 * (encJoinRaw parts).length + 100 ≤ spqrJoinExtra parts := by
  obtain ⟨_, _, p0, p1, _, _, _, _, hV1, hVn, hCh⟩ := L
  have hv1_bnd : 9 * (encOptV1 parts.1).length ≤ v1Extra parts.1 := by
    cases hv1 : parts.1 with
    | none => simp [encOptV1, v1Extra]
    | some bs =>
      have := encBytesUncond_len_le 0x1a#8 bs
      simp only [encOptV1, v1Extra]; omega
  have hvn_bnd : 9 * (encOptVn parts.2.1).length ≤ vnExtra parts.2.1 := by
    cases hvn : parts.2.1 with
    | none => simp [encOptVn, vnExtra]
    | some vn =>
      rw [hvn] at hVn
      obtain ⟨_, hp_pos, hVn'⟩ := hVn
      obtain ⟨_, _, _, _, _, _, _, _, hu1, hu2, hcp⟩ := hVn'
      have hsub := encSubMsg_len_le 0x0a#8 (encVnRaw vn)
      have hb1 := encBytesField_len_le 0x0a#8 vn.1
      have hi1 := encI32Field_len_le 0x10#8 hu1.2.1
      have hi2 := encI32Field_len_le 0x18#8 hu2.2.1
      have hpm := encOptParams_len_le 0x22#8 vn.2.2.2 (fun p hp' => by
        rw [hp'] at hcp; exact ⟨hcp.2.2.2.1.2.1, hcp.2.2.2.2.2.1⟩)
      simp only [encOptVn, encVnRaw, List.length_append, vnExtra] at *
      omega
  have hdir_bnd : ∀ pOpt (d? : Option DirData), OptAt (DirAt w hb0 hp m0) hp m0 pOpt d? →
      ∀ tag, 9 * (encOptDir tag d?).length ≤ optDirExtra d? - 90 := by
    intro pOpt d? hd tag
    cases d? with
    | none => simp [encOptDir, optDirExtra]
    | some d =>
      obtain ⟨_, _, hDir⟩ := hd
      obtain ⟨_, _, _, _, _, _, _, huCtr, _, _, _⟩ := hDir
      have hsub := encSubMsg_len_le tag (encDirRaw d)
      have hc := encU32Field_len_le 0x08#8 huCtr.2.1
      have hn := encBytesField_len_le 0x12#8 d.2.1
      have hpv := encBytesField_len_le 0x1a#8 (encPrev d.2.2.1 d.2.2.2)
      rw [encPrev_length] at hpv
      simp only [encOptDir, encDirRaw, List.length_append, optDirExtra, dirExtra] at *
      omega
  have hch_bnd : 9 * (encOptChain parts.2.2).length ≤ chExtra parts.2.2 := by
    cases hch : parts.2.2 with
    | none => simp [encOptChain, chExtra]
    | some ch =>
      rw [hch] at hCh
      obtain ⟨_, _, hCh'⟩ := hCh
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, huDir, huCe, hLks, -, huSe, hcp⟩ := hCh'
      have hsub := encSubMsg_len_le 0x12#8 (encChainRaw ch)
      have hd1 := encI32Field_len_le 0x08#8 huDir.2.1
      have he1 := encU64Field_len_le 0x10#8 huCe.2.1
      have hnr := encBytesField_len_le 0x22#8 ch.2.2.2.1
      have he2 := encU64Field_len_le 0x28#8 huSe.2.1
      have hpm := encOptParams_len_le 0x32#8 ch.2.2.2.2.2 (fun p hp' => by
        rw [hp'] at hcp; exact ⟨hcp.2.2.2.1.2.1, hcp.2.2.2.2.2.1⟩)
      have hlks_bnd : 9 * (encLinks ch.2.2.1).length ≤ (ch.2.2.1.map linkExtra).sum := by
        have hall : ∀ k (hk : k < ch.2.2.1.length),
            9 * (encSubMsg 0x1a#8 (encLinkRaw ch.2.2.1[k])).length ≤ linkExtra ch.2.2.1[k] := by
          intro k hk
          obtain ⟨-, hs1, hs2⟩ := (hLks.2.2.2 k hk).2
          have hs' := hdir_bnd _ _ hs1 0x0a#8
          have hr' := hdir_bnd _ _ hs2 0x12#8
          have hlsub := encSubMsg_len_le 0x1a#8 (encLinkRaw ch.2.2.1[k])
          simp only [encLinkRaw, List.length_append, linkExtra] at *
          omega
        clear hLks hsub hd1 he1 hnr he2 hpm huDir huCe huSe hcp hch hV1 hVn
        revert hall
        induction ch.2.2.1 with
        | nil => intro _; simp [encLinks]
        | cons lk tl ih =>
          intro hall
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          have ih' := ih (fun k hk => hall (k + 1) (by simp only [List.length_cons]; omega))
          simp only [encLinks, List.flatMap_cons, List.length_append, List.map_cons,
            List.sum_cons] at *
          omega
      simp only [encOptChain, encChainRaw, List.length_append, chExtra] at *
      omega
  simp only [encJoinRaw, List.length_append, spqrJoinExtra]
  omega

/-! ## 3. Finisher code & `@[simp]` instruction lengths -/

@[expose] def slotV1Opt : Fin 12 := ⟨0, by decide⟩
@[expose] def slotVnOpt : Fin 12 := ⟨1, by decide⟩
@[expose] def slotChOpt : Fin 12 := ⟨2, by decide⟩
@[expose] def slotCur : Fin 12 := ⟨3, by decide⟩
@[expose] def slotChAcc : Fin 12 := ⟨4, by decide⟩
@[expose] def slotLinkCell : Fin 12 := ⟨5, by decide⟩
@[expose] def slotLinkRem : Fin 12 := ⟨6, by decide⟩
@[expose] def slotLinkPtr : Fin 12 := ⟨7, by decide⟩
@[expose] def slotDirPtr : Fin 12 := ⟨8, by decide⟩
@[expose] def slotEntCell : Fin 12 := ⟨9, by decide⟩
@[expose] def slotEntRem : Fin 12 := ⟨10, by decide⟩
@[expose] def slotTmp : Fin 12 := ⟨11, by decide⟩

/-- Read scratch slot `k` (`hp + k`) into `r` (3 instructions). -/
@[expose] def rdScr (k : Fin 12) (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 (12 - k.val), .bin .sub u5 regHp u5, .load r u5]

/-- Write register `r` into scratch slot `k` (`hp + k`) (3 instructions). -/
@[expose] def wrScr (k : Fin 12) (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 (12 - k.val), .bin .sub u5 regHp u5, .store u5 r]

/-- Unpack `(v1?, (vn?, ch?))` into scratch slots `0..2` and advance `regHp += 12` (18 instrs). -/
@[expose] def initScr (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .store regHp u2] ++
  step1 ++
  [.load u2 u1, .const u5 1, .bin .add u3 regHp u5, .store u3 u2,
   .bin .add u1 u1 u5, .load u2 u1, .bin .add u3 u3 u5, .store u3 u2,
   .const u5 12, .bin .add regHp regHp u5]

/-- Open `JoinSt` stream at `hp + 12` (32 instructions). -/
@[expose] def openJoin (w dst : Nat) : List (RAMInstr numRegs) :=
  initScr dst ++ openOut w

/-- Run `body` when `regs r ≠ regs z`, skip when equal (`body.length + 2` instructions). -/
@[expose] def whenNeZero (r z : Fin numRegs) (body : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  iteCode (.eq r z) body [] o

/-- Mask `xA := xA % 2 ^ 64` (7 instructions, constants `≤ 32`). -/
@[expose] def m64Code : List (RAMInstr numRegs) :=
  [.const u5 1, .const u3 32, .bin .shiftLeft u3 u5 u3,
   .bin .sub u4 u3 u5, .bin .add u3 u3 u5, .bin .mul u3 u4 u3,
   .bin .and xA xA u3]

/-- Load low 64 bits of scalar blob `u1` into `xA` (10 instructions). -/
@[expose] def loadU64 : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load xA u1] ++ m64Code

/-- Sign-extend `xA < 2 ^ 32` to 64 bits `sext32 xA` (10 instructions). -/
@[expose] def sext32Code : List (RAMInstr numRegs) :=
  [.const u5 31, .bin .shiftRight u4 xA u5,
   .const u5 1, .const u3 32, .bin .shiftLeft u3 u5 u3, .bin .sub u5 u3 u5,
   .bin .mul u4 u4 u5, .const u3 32, .bin .shiftLeft u4 u4 u3, .bin .add xA xA u4]

/-- Loop body adding `(leb xA).length` to `xF` (5 instructions). -/
@[expose] def varLenBody : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xF xF u5, .const u5 7, .bin .shiftRight xA xA u5, .copy xS xA]

/-- Loop of `varLenCode` (7 instructions). -/
@[expose] def varLenLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 5 + 2) :: (varLenBody ++ [.jump oL])

/-- Add `(leb xA).length` to `xF` (9 instructions). -/
@[expose] def varLenCode (oV : Nat) : List (RAMInstr numRegs) :=
  [.const xS 1, .const xE 0] ++ varLenLoop (oV + 2)

@[expose] def addU32Len (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 11)) (o + 8)

@[expose] def addI32Len (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (sext32Code ++ [.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 21))
      (o + 8)

@[expose] def addU64Len (o : Nat) : List (RAMInstr numRegs) :=
  loadU64 ++ [.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 14)) (o + 11)

@[expose] def addBytesLen (o : Nat) : List (RAMInstr numRegs) :=
  lenBlob ++ [.const xE 0] ++
    whenNeZero xA xE
      ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 17))
      (o + 6)

/-- Given `u1 = pD2` (`[pEntries, pTail]`), set `xA := 36 * |entries| + min 35 |tail|` (16 instrs). -/
@[expose] def calcPrevLen : List (RAMInstr numRegs) :=
  [.load u2 u1, .load u2 u2, .const u5 36, .bin .mul u3 u2 u5] ++
  step1 ++ lenBlob ++
  [.const u4 35, .bin .sub u5 u4 xA, .bin .sub u4 u4 u5, .bin .add xA u3 u4]

@[expose] def addPrevLen (o : Nat) : List (RAMInstr numRegs) :=
  calcPrevLen ++ [.const xE 0] ++
    whenNeZero xA xE
      ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 28))
      (o + 17)

@[expose] def paramsRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ [.const xF 0] ++ step0 ++ addU32Len (o + 5) ++
    rdScr slotTmp u1 ++ step1 ++ addU32Len (o + 32)

@[expose] def addOptParamsLen (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (wrScr slotDirPtr xF ++ step0 ++ paramsRawLen (o + 6) ++ rdScr slotDirPtr u3 ++
        [.const u5 2, .bin .add xF xF u5, .bin .add xF xF u3])
      (o + 1)

@[expose] def dirRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotDirPtr u1 ++ [.const xF 0] ++
    step0 ++ addU32Len (o + 5) ++
    rdScr slotDirPtr u1 ++ step1 ++ step0 ++ addBytesLen (o + 33) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ addPrevLen (o + 69)

@[expose] def addOptDirLen (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (wrScr slotTmp xF ++ step0 ++ dirRawLen (o + 6) ++ rdScr slotTmp u3 ++
        [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
        m64Code ++ varLenCode (o + 127))
      (o + 1)

@[expose] def linkRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotLinkPtr u1 ++ [.const xF 0] ++
    step0 ++ addOptDirLen (o + 5) ++
    rdScr slotLinkPtr u1 ++ step1 ++ addOptDirLen (o + 148)

@[expose] def linksLenInit : List (RAMInstr numRegs) :=
  wrScr slotChAcc xF ++ [.load xS u1] ++ wrScr slotLinkRem xS ++
    step1 ++ wrScr slotLinkCell u1 ++ [.const xE 0]

@[expose] def linksLenStepPre : List (RAMInstr numRegs) :=
  rdScr slotLinkCell u1 ++ [.load u2 u1] ++ step1 ++ wrScr slotLinkCell u1 ++
    rdScr slotLinkRem u3 ++ [.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotLinkRem u3 ++
    [.copy u1 u2]

@[expose] def linksLenStepPost (oP : Nat) : List (RAMInstr numRegs) :=
  rdScr slotChAcc u3 ++ [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
    m64Code ++ varLenCode (oP + 14) ++
    wrScr slotChAcc xF ++ rdScr slotLinkRem xS ++ [.const xE 0]

@[expose] def linksLenBody (oB : Nat) : List (RAMInstr numRegs) :=
  linksLenStepPre ++ linkRawLen (oB + 19) ++ linksLenStepPost (oB + 304)

@[expose] def linksLenWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 334 + 2) :: (linksLenBody (oL + 1) ++ [.jump oL])

@[expose] def linksLenLoop (o : Nat) : List (RAMInstr numRegs) :=
  linksLenInit ++ linksLenWhile (o + 14) ++ rdScr slotChAcc xF

@[expose] def vnRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotCur u1 ++ [.const xF 0] ++
    step0 ++ addBytesLen (o + 5) ++
    rdScr slotCur u1 ++ step1 ++ step0 ++ addI32Len (o + 39) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ addI32Len (o + 80) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ addOptParamsLen (o + 123)

@[expose] def chRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotCur u1 ++ [.const xF 0] ++
    step0 ++ addI32Len (o + 5) ++
    rdScr slotCur u1 ++ step1 ++ step0 ++ addU64Len (o + 43) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ linksLenLoop (o + 77) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ addBytesLen (o + 443) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ addU64Len (o + 486) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++ addOptParamsLen (o + 528)

/-- Emit `[tag] ++ leb (xF % 2 ^ 64)` (64 instructions). -/
@[expose] def emitSubHdr (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xA xF] ++ m64Code ++ emit1 tag ++ emitVar (o + 32)

@[expose] def emitU32Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (emit1 tag ++ emitVar (o + 33)) (o + 8)

@[expose] def emitI32Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (sext32Code ++ emit1 tag ++ emitVar (o + 43)) (o + 8)

@[expose] def emitU64Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  loadU64 ++ [.const xE 0] ++
    whenNeZero xA xE (emit1 tag ++ emitVar (o + 36)) (o + 11)

@[expose] def emitBytesUncond (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ lenBlob ++ m64Code ++ emit1 tag ++ emitVar (o + 39) ++
    rdScr slotTmp u1 ++ copyAll (o + 74)

@[expose] def emitBytesField (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ lenBlob ++ [.const xE 0] ++
    whenNeZero xA xE
      (m64Code ++ emit1 tag ++ emitVar (o + 41) ++ rdScr slotTmp u1 ++ copyAll (o + 76))
      (o + 9)

@[expose] def emitOptParams (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ wrScr slotDirPtr u1 ++ paramsRawLen (o + 6) ++ emitSubHdr tag (o + 59) ++
        rdScr slotDirPtr u1 ++ step0 ++ emitU32Field 0x08#8 (o + 127) ++
        rdScr slotDirPtr u1 ++ step1 ++ emitU32Field 0x10#8 (o + 199))
      (o + 1)

@[expose] def emitBeByte (sh : Nat) : List (RAMInstr numRegs) :=
  [.const u4 sh, .bin .shiftRight u3 xA u4] ++ fixCode ++
    (wrCode ++ [.const u5 9, .bin .add xP xP u5])

@[expose] def emitBe4 : List (RAMInstr numRegs) :=
  emitBeByte 24 ++ emitBeByte 16 ++ emitBeByte 8 ++ emitBeByte 0

@[expose] def emitKey32Prep : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xA u1 u5, .const xS 0, .const u4 64, .const u5 4, .bin .mul xE u4 u5]

@[expose] def emitKey32 (o : Nat) : List (RAMInstr numRegs) :=
  emitKey32Prep ++ convLoop (o + 6)

@[expose] def copyTake35 (o : Nat) : List (RAMInstr numRegs) :=
  prepClamp 35 1 ++ copyLoop (o + 14)

@[expose] def entInit : List (RAMInstr numRegs) :=
  [.load xS u1] ++ wrScr slotEntRem xS ++ step1 ++ wrScr slotEntCell u1 ++ [.const xE 0]

@[expose] def entStepPre : List (RAMInstr numRegs) :=
  rdScr slotEntCell u1 ++ [.load u2 u1] ++ step1 ++ wrScr slotEntCell u1 ++
    rdScr slotEntRem u3 ++ [.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotEntRem u3 ++
    wrScr slotTmp u2 ++ [.copy u1 u2] ++ step0 ++ maskLoad32

@[expose] def entBody (oB : Nat) : List (RAMInstr numRegs) :=
  entStepPre ++ emitBe4 ++ rdScr slotTmp u1 ++ step1 ++ emitKey32 (oB + 128) ++
    rdScr slotEntRem xS ++ [.const xE 0]

@[expose] def entWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 182 + 2) :: (entBody (oL + 1) ++ [.jump oL])

@[expose] def emitPrevEntries (o : Nat) : List (RAMInstr numRegs) :=
  entInit ++ entWhile (o + 11)

@[expose] def emitPrevBody (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xF xA] ++ emitSubHdr 0x1a#8 (o + 19) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ step0 ++ emitPrevEntries (o + 93) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ step1 ++ copyTake35 (o + 300)

@[expose] def emitPrevField (o : Nat) : List (RAMInstr numRegs) :=
  calcPrevLen ++ ([.const xE 0] ++ whenNeZero xA xE (emitPrevBody o) (o + 17))

@[expose] def emitOptDir (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ wrScr slotDirPtr u1 ++ dirRawLen (o + 6) ++ emitSubHdr tag (o + 113) ++
        rdScr slotDirPtr u1 ++ step0 ++ emitU32Field 0x08#8 (o + 181) ++
        rdScr slotDirPtr u1 ++ step1 ++ step0 ++ emitBytesField 0x12#8 (o + 254) ++
        rdScr slotDirPtr u1 ++ step1 ++ step1 ++ emitPrevField (o + 384))
      (o + 1)

@[expose] def emitLinksInit : List (RAMInstr numRegs) :=
  [.load xS u1] ++ wrScr slotLinkRem xS ++ step1 ++ wrScr slotLinkCell u1 ++ [.const xE 0]

@[expose] def emitLinksBody (oB : Nat) : List (RAMInstr numRegs) :=
  linksLenStepPre ++ linkRawLen (oB + 19) ++ emitSubHdr 0x1a#8 (oB + 304) ++
    rdScr slotLinkPtr u1 ++ step0 ++ emitOptDir 0x0a#8 (oB + 372) ++
    rdScr slotLinkPtr u1 ++ step1 ++ emitOptDir 0x12#8 (oB + 1116) ++
    rdScr slotLinkRem xS ++ [.const xE 0]

@[expose] def emitLinksWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 1858 + 2) :: (emitLinksBody (oL + 1) ++ [.jump oL])

@[expose] def emitLinksLoop (o : Nat) : List (RAMInstr numRegs) :=
  emitLinksInit ++ emitLinksWhile (o + 11)

@[expose] def segVn (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotVnOpt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ vnRawLen (o + 6) ++ emitSubHdr 0x0a#8 (o + 195) ++
        rdScr slotCur u1 ++ step0 ++ emitBytesField 0x0a#8 (o + 263) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitI32Field 0x10#8 (o + 391) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitI32Field 0x18#8 (o + 477) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x22#8 (o + 565))
      (o + 4)

@[expose] def segCh (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotChOpt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ chRawLen (o + 6) ++ emitSubHdr 0x12#8 (o + 600) ++
        rdScr slotCur u1 ++ step0 ++ emitI32Field 0x08#8 (o + 668) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitU64Field 0x10#8 (o + 751) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitLinksLoop (o + 830) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitBytesField 0x22#8 (o + 2714) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++
          emitU64Field 0x28#8 (o + 2851) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++
          emitOptParams 0x32#8 (o + 2938))
      (o + 4)

@[expose] def segV1 (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotV1Opt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4 (step0 ++ emitBytesUncond 0x1a#8 (o + 6)) (o + 4)

/-- Complete `spqrStateJoin` finisher (4221 instructions). -/
@[expose] def spqrJoinFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  openJoin w dst ++ segVn (o + 32) ++ segCh (o + 864) ++ segV1 (o + 4069) ++
    closeClamp spqrJoinCap dst

@[simp] theorem rdScr_length (k : Fin 12) (r : Fin numRegs) : (rdScr k r).length = 3 := rfl
@[simp] theorem wrScr_length (k : Fin 12) (r : Fin numRegs) : (wrScr k r).length = 3 := rfl
@[simp] theorem initScr_length (dst : Nat) : (initScr dst).length = 18 := rfl
@[simp] theorem openJoin_length (w dst : Nat) : (openJoin w dst).length = 32 := by simp [openJoin]
@[simp] theorem whenNeZero_length (r z : Fin numRegs) (b : List (RAMInstr numRegs)) (o : Nat) :
    (whenNeZero r z b o).length = b.length + 2 := by simp [whenNeZero]
@[simp] theorem m64Code_length : m64Code.length = 7 := rfl
@[simp] theorem loadU64_length : loadU64.length = 10 := rfl
@[simp] theorem sext32Code_length : sext32Code.length = 10 := rfl
@[simp] theorem varLenBody_length : varLenBody.length = 5 := rfl
@[simp] theorem varLenLoop_length (oL : Nat) : (varLenLoop oL).length = 7 := rfl
@[simp] theorem varLenCode_length (oV : Nat) : (varLenCode oV).length = 9 := rfl
@[simp] theorem addU32Len_length (o : Nat) : (addU32Len o).length = 21 := by simp [addU32Len]
@[simp] theorem addI32Len_length (o : Nat) : (addI32Len o).length = 31 := by simp [addI32Len]
@[simp] theorem addU64Len_length (o : Nat) : (addU64Len o).length = 24 := by simp [addU64Len]
@[simp] theorem addBytesLen_length (o : Nat) : (addBytesLen o).length = 27 := by simp [addBytesLen]
@[simp] theorem calcPrevLen_length : calcPrevLen.length = 16 := rfl
@[simp] theorem addPrevLen_length (o : Nat) : (addPrevLen o).length = 38 := by simp [addPrevLen]
@[simp] theorem paramsRawLen_length (o : Nat) : (paramsRawLen o).length = 53 := by
  simp [paramsRawLen]
@[simp] theorem addOptParamsLen_length (o : Nat) : (addOptParamsLen o).length = 66 := by
  simp [addOptParamsLen]
@[simp] theorem dirRawLen_length (o : Nat) : (dirRawLen o).length = 107 := by simp [dirRawLen]
@[simp] theorem addOptDirLen_length (o : Nat) : (addOptDirLen o).length = 137 := by
  simp [addOptDirLen]
@[simp] theorem linkRawLen_length (o : Nat) : (linkRawLen o).length = 285 := by simp [linkRawLen]
@[simp] theorem linksLenInit_length : linksLenInit.length = 14 := rfl
@[simp] theorem linksLenStepPre_length : linksLenStepPre.length = 19 := rfl
@[simp] theorem linksLenStepPost_length (oP : Nat) : (linksLenStepPost oP).length = 30 := by
  simp [linksLenStepPost]
@[simp] theorem linksLenBody_length (oB : Nat) : (linksLenBody oB).length = 334 := by
  simp [linksLenBody]
@[simp] theorem linksLenWhile_length (oL : Nat) : (linksLenWhile oL).length = 336 := by
  simp [linksLenWhile]
@[simp] theorem linksLenLoop_length (o : Nat) : (linksLenLoop o).length = 353 := by
  simp [linksLenLoop]
@[simp] theorem vnRawLen_length (o : Nat) : (vnRawLen o).length = 189 := by
  unfold vnRawLen
  simp only [List.length_append, List.length_cons, List.length_nil, wrScr_length, rdScr_length,
    step0_length, step1_length, addBytesLen_length, addI32Len_length, addOptParamsLen_length]
@[simp] theorem chRawLen_length (o : Nat) : (chRawLen o).length = 594 := by
  unfold chRawLen
  simp only [List.length_append, List.length_cons, List.length_nil, wrScr_length, rdScr_length,
    step0_length, step1_length, addI32Len_length, addU64Len_length, linksLenLoop_length,
    addBytesLen_length, addOptParamsLen_length]
@[simp] theorem emitSubHdr_length (tag : BitVec 8) (o : Nat) : (emitSubHdr tag o).length = 64 := by
  simp [emitSubHdr]
@[simp] theorem emitU32Field_length (tag : BitVec 8) (o : Nat) :
    (emitU32Field tag o).length = 66 := by simp [emitU32Field]
@[simp] theorem emitI32Field_length (tag : BitVec 8) (o : Nat) :
    (emitI32Field tag o).length = 76 := by simp [emitI32Field]
@[simp] theorem emitU64Field_length (tag : BitVec 8) (o : Nat) :
    (emitU64Field tag o).length = 69 := by simp [emitU64Field]
@[simp] theorem emitBytesUncond_length (tag : BitVec 8) (o : Nat) :
    (emitBytesUncond tag o).length = 118 := by simp [emitBytesUncond]
@[simp] theorem emitBytesField_length (tag : BitVec 8) (o : Nat) :
    (emitBytesField tag o).length = 121 := by simp [emitBytesField]
@[simp] theorem emitOptParams_length (tag : BitVec 8) (o : Nat) :
    (emitOptParams tag o).length = 266 := by simp [emitOptParams]
@[simp] theorem emitBeByte_length (sh : Nat) : (emitBeByte sh).length = 23 := by simp [emitBeByte]
@[simp] theorem emitBe4_length : emitBe4.length = 92 := by simp [emitBe4]
@[simp] theorem emitKey32Prep_length : emitKey32Prep.length = 6 := rfl
@[simp] theorem emitKey32_length (o : Nat) : (emitKey32 o).length = 50 := by
  simp [emitKey32, convLoop_length]
@[simp] theorem copyTake35_length (o : Nat) : (copyTake35 o).length = 52 := by
  simp [copyTake35, copyLoop_length]
@[simp] theorem entInit_length : entInit.length = 11 := rfl
@[simp] theorem entStepPre_length : entStepPre.length = 30 := rfl
@[simp] theorem entBody_length (oB : Nat) : (entBody oB).length = 182 := by simp [entBody]
@[simp] theorem entWhile_length (oL : Nat) : (entWhile oL).length = 184 := by simp [entWhile]
@[simp] theorem emitPrevEntries_length (o : Nat) : (emitPrevEntries o).length = 195 := by
  simp [emitPrevEntries]
@[simp] theorem emitPrevBody_length (o : Nat) : (emitPrevBody o).length = 334 := by
  unfold emitPrevBody
  simp only [List.length_append, List.length_cons, List.length_nil, emitSubHdr_length, rdScr_length,
    step0_length, step1_length, emitPrevEntries_length, copyTake35_length]
@[simp] theorem emitPrevField_length (o : Nat) : (emitPrevField o).length = 353 := by
  unfold emitPrevField
  simp only [List.length_append, List.length_cons, List.length_nil, calcPrevLen_length,
    whenNeZero_length, emitPrevBody_length]
@[simp] theorem emitOptDir_length (tag : BitVec 8) (o : Nat) :
    (emitOptDir tag o).length = 738 := by
  unfold emitOptDir
  simp only [List.length_append, List.length_cons, List.length_nil, whenNeZero_length,
    step0_length, step1_length, wrScr_length, rdScr_length, dirRawLen_length, emitSubHdr_length,
    emitU32Field_length, emitBytesField_length, emitPrevField_length]
@[simp] theorem emitLinksInit_length : emitLinksInit.length = 11 := rfl
@[simp] theorem emitLinksBody_length (oB : Nat) : (emitLinksBody oB).length = 1858 := by
  unfold emitLinksBody
  simp only [List.length_append, List.length_cons, List.length_nil, linksLenStepPre_length,
    linkRawLen_length, emitSubHdr_length, rdScr_length, step0_length, step1_length,
    emitOptDir_length]
@[simp] theorem emitLinksWhile_length (oL : Nat) : (emitLinksWhile oL).length = 1860 := by
  simp [emitLinksWhile]
@[simp] theorem emitLinksLoop_length (o : Nat) : (emitLinksLoop o).length = 1871 := by
  simp [emitLinksLoop]
@[simp] theorem segVn_length (o : Nat) : (segVn o).length = 832 := by
  unfold segVn
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length,
    whenNeZero_length, step0_length, step1_length, vnRawLen_length, emitSubHdr_length,
    emitBytesField_length, emitI32Field_length, emitOptParams_length]
@[simp] theorem segCh_length (o : Nat) : (segCh o).length = 3205 := by
  unfold segCh
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length,
    whenNeZero_length, step0_length, step1_length, chRawLen_length, emitSubHdr_length,
    emitI32Field_length, emitU64Field_length, emitLinksLoop_length, emitBytesField_length,
    emitOptParams_length]
@[simp] theorem segV1_length (o : Nat) : (segV1 o).length = 125 := by
  unfold segV1
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length,
    whenNeZero_length, step0_length, emitBytesUncond_length]
@[simp] theorem spqrJoinFin_length (w dst o : Nat) : (spqrJoinFin w dst o).length = 4221 := by
  unfold spqrJoinFin
  simp only [List.length_append, openJoin_length, segVn_length, segCh_length, segV1_length,
    closeClamp_length]

/-! ## 4. `JoinSt`, scratch-slot operations, and control combinators -/

section JoinState

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def mscr (m0 : Nat → Nat) (hp : Nat) (s : Fin 12 → Nat) (a : Nat) : Nat :=
  if a < hp then m0 a else if h : a - hp < 12 then s ⟨a - hp, h⟩ else m0 a

theorem mscr_lt {m0 : Nat → Nat} {hp a : Nat} {s : Fin 12 → Nat} (ha : a < hp) :
    mscr m0 hp s a = m0 a := by simp only [mscr, ha, ↓reduceIte]

theorem mscr_slot (m0 : Nat → Nat) (hp : Nat) (s : Fin 12 → Nat) (k : Fin 12) :
    mscr m0 hp s (hp + k.val) = s k := by
  have h1 : ¬ hp + k.val < hp := by omega
  have h2 : hp + k.val - hp < 12 := by omega
  simp only [mscr, h1, ↓reduceIte, h2, ↓reduceDIte]; congr 1; ext; dsimp; omega

theorem blobAt_mscr {hb0 hp p0 : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List Bool}
    (hw0 : 0 < w) (hb : BlobAt w m0 hb0 hp p0 bs) :
    BlobAt w (mscr m0 hp s) hb0 (hp + 12) p0 bs := by
  obtain ⟨hm, hlo, hhi, hunp⟩ := hb
  refine ⟨by rw [mscr_lt (by omega), hm], hlo, by omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢
  intro i hi; rw [← hunp i hi]; unfold sb
  rw [mscr_lt (by have := div_lt_wordsFor hw0 hi; omega)]

@[expose] def JoinSt (w fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat)
    (bs : List (BitVec 8)) (c : RAMCfg numRegs) : Prop :=
  OutSt w fp (hp + 12) (mscr m0 hp s) q0 bs c

@[expose] def scrOf (hp : Nat) (c : RAMCfg numRegs) : Fin 12 → Nat :=
  fun k => c.data.mem (hp + k.val)

theorem joinSt_scrOf {fp hp : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat} {q0 : Nat}
    {bs : List (BitVec 8)} {c : RAMCfg numRegs} (h : JoinSt w fp hp m0 s q0 bs c) :
    scrOf hp c = s := by
  funext k; unfold scrOf; rw [h.2.2.2.2.2.2.2.2.1 (hp + k.val) (by omega), mscr_slot]

theorem joinSt_goto {fp hp : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat} {q0 : Nat}
    {bs : List (BitVec 8)} (c : RAMCfg numRegs) (pc' : Nat) (h : JoinSt w fp hp m0 s q0 bs c) :
    JoinSt w fp hp m0 s q0 bs (goto c pc') := outSt_goto c pc' h

@[expose] def KeepScr (k : Nat) (s s' : Fin 12 → Nat) : Prop :=
  ∀ i : Fin 12, i.val < k → s' i = s i

theorem keepScr_refl (k : Nat) (s : Fin 12 → Nat) : KeepScr k s s := fun _ _ => rfl
theorem keepScr_trans {k : Nat} {s1 s2 s3 : Fin 12 → Nat}
    (h1 : KeepScr k s1 s2) (h2 : KeepScr k s2 s3) : KeepScr k s1 s3 := fun i hi => (h2 i hi).trans (h1 i hi)
theorem keepScr_mono {k1 k2 : Nat} {s s' : Fin 12 → Nat} (hle : k1 ≤ k2) (h : KeepScr k2 s s') :
    KeepScr k1 s s' := fun i hi => h i (lt_of_lt_of_le hi hle)
theorem keepScr_update {k : Nat} (s : Fin 12 → Nat) (j : Fin 12) (v : Nat) (hj : k ≤ j.val) :
    KeepScr k s (Function.update s j v) := fun i hi =>
  Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _

/-- Core registers preserved by every `JoinSt`-friendly straight-line block. -/
private def joinCoreRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

private theorem joinSt_of_agree {fp hp q0 : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hJ : JoinSt w fp hp m0 s q0 bs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ r ∈ joinCoreRegs, c'.data.regs r = c.data.regs r) :
    JoinSt w fp hp m0 s q0 bs c' := by
  obtain ⟨h0, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩ := hJ
  refine ⟨hq.trans h0, (hr regFp (by decide)).trans hF, (hr regHp (by decide)).trans hH,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hMk, (hr xB (by decide)).trans hB,
    (hr xD (by decide)).trans hD, (hr xP (by decide)).trans hP, ?_, ?_, ?_, ?_⟩
  all_goals rwa [hm]

private theorem joinSt_regOnly {code : List (RAMInstr numRegs)} {fp hp q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {c : RAMCfg numRegs}
    (hJ : JoinSt w fp hp m0 s q0 bs c) (hok : RegOnlyAvoid joinCoreRegs code = true) :
    JoinSt w fp hp m0 s q0 bs (execs code c) :=
  let ⟨hm, hr⟩ := execs_regOnly joinCoreRegs code c hok
  joinSt_of_agree hJ (execs_queries _ _) hm hr

private theorem joinSt_of_keep {fp hp q0 : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hJ : JoinSt w fp hp m0 s q0 bs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hkeep : Keep c c') :
    JoinSt w fp hp m0 s q0 bs c' :=
  joinSt_of_agree hJ hq hm fun r hr => hkeep r (by
    simp only [joinCoreRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem joinSt_mem_lt {fp hp q0 a : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c : RAMCfg numRegs} (hJ : JoinSt w fp hp m0 s q0 bs c) (ha : a < hp) :
    c.data.mem a = m0 a := by rw [hJ.2.2.2.2.2.2.2.2.1 a (by omega), mscr_lt ha]

private theorem joinSt_mem_slot {fp hp q0 : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c : RAMCfg numRegs} (hJ : JoinSt w fp hp m0 s q0 bs c) (k : Fin 12) :
    c.data.mem (hp + k.val) = s k := by rw [hJ.2.2.2.2.2.2.2.2.1 (hp + k.val) (by omega), mscr_slot]

/-- Lift a `s`-indexed `DetB` to an existential `(∃ s, JoinSt ... s ... ∧ P s c)` precondition. -/
theorem jLift {o len t : Nat} {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List (BitVec 8)}
    {P : (Fin 12 → Nat) → RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → Prop}
    (h : ∀ s, ∃ g, DetB (spec := spec) w M p o len
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ P s c) g (fun _ c' => Post c') t) :
    ∃ g, DetB (spec := spec) w M p o len
      (fun c => ∃ s, JoinSt w fp hp m0 s q0 bs c ∧ P s c) g (fun _ c' => Post c') t :=
  det_param _ (scrOf hp) (fun s c => JoinSt w fp hp m0 s q0 bs c ∧ P s c) (fun _ c' => Post c')
    (fun c ⟨s, hj, hp0⟩ => by have hs := joinSt_scrOf hj; subst hs; exact ⟨hj, hp0⟩)
    (fun s => let ⟨g, hg⟩ := h s; ⟨g, hg.mono' (fun _ hc => hc) (fun _ _ _ hq _ => hq) le_rfl⟩)

/-- Top-down sequencing combinator: propagates concrete remaining length `l - la` and budget `t - tA`. -/
private theorem jSeq {o la l tA t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) (l - la) Mid gB (fun _ c'' => Post c'') (t - tA))
    (hl : la ≤ l := by omega) (ht : tA ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t :=
  detSeqEx hA hB rfl (by omega) (by omega)

/-- Sequence an existential `DetB` yielding `∃ s1, KeepScr k s s1 ∧ P1 s1 ∧ JoinSt s1 bs1 ∧ R`
with a continuation indexed by `s1`. Eliminates all `jLift + by_cases + det_vac` boilerplate. -/
private theorem jSeqKeepP {o l1 l t1 t k : Nat} {fp hp q0 : Nat} {m0 : Nat → Nat}
    {s : Fin 12 → Nat} {bs1 : List (BitVec 8)}
    {Pre : RAMCfg numRegs → Prop} {P1 : (Fin 12 → Nat) → Prop}
    {R Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g, DetB (spec := spec) w M p o l1 Pre g
      (fun _ c' => ∃ s1, KeepScr k s s1 ∧ P1 s1 ∧ JoinSt w fp hp m0 s1 q0 bs1 c' ∧ R c') t1)
    (h2 : ∀ s1, KeepScr k s s1 → P1 s1 → ∃ g, DetB (spec := spec) w M p (o + l1) (l - l1)
      (fun c => JoinSt w fp hp m0 s1 q0 bs1 c ∧ R c) g (fun _ c' => Post c') (t - t1))
    (hl : l1 ≤ l := by omega) (ht : t1 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t := by
  have h1' := detMonoEx
    (Post' := fun c' => ∃ s1, JoinSt w fp hp m0 s1 q0 bs1 c' ∧ KeepScr k s s1 ∧ P1 s1 ∧ R c')
    h1 (fun _ h => h) (fun _ _ _ ⟨s1, hk, hp1, hj, hr⟩ => ⟨s1, hj, hk, hp1, hr⟩)
  have h2' := jLift (spec := spec) (M := M) (p := p) (o := o + l1) (len := l - l1) (t := t - t1)
    (fp := fp) (hp := hp) (m0 := m0) (q0 := q0) (bs := bs1)
    (P := fun s1 c => KeepScr k s s1 ∧ P1 s1 ∧ R c) (Post := Post) fun s1 => by
      by_cases hG : KeepScr k s s1 ∧ P1 s1
      · exact detMonoEx (h2 s1 hG.1 hG.2) (fun _ ⟨hj, _, _, hr⟩ => ⟨hj, hr⟩) (fun _ _ _ h => h)
      · exact detVacEx fun _ ⟨_, hk, hp1, _⟩ => hG ⟨hk, hp1⟩
  exact detSeqEx h1' h2' rfl (by omega) (by omega)

/-- Sequence when the first stage produces `∃ s1, KeepScr k s s1 ∧ JoinSt s1 bs1 ∧ R`. -/
private theorem jSeqKeep {o l1 l t1 t k : Nat} {fp hp q0 : Nat} {m0 : Nat → Nat}
    {s : Fin 12 → Nat} {bs1 : List (BitVec 8)} {Pre R Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g, DetB (spec := spec) w M p o l1 Pre g
      (fun _ c' => ∃ s1, KeepScr k s s1 ∧ JoinSt w fp hp m0 s1 q0 bs1 c' ∧ R c') t1)
    (h2 : ∀ s1, KeepScr k s s1 → ∃ g, DetB (spec := spec) w M p (o + l1) (l - l1)
      (fun c => JoinSt w fp hp m0 s1 q0 bs1 c ∧ R c) g (fun _ c' => Post c') (t - t1))
    (hl : l1 ≤ l := by omega) (ht : t1 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  jSeqKeepP (P1 := fun _ => True)
    (detMonoEx h1 (fun _ h => h) (fun _ _ _ ⟨s1, hk, hj, hr⟩ => ⟨s1, hk, trivial, hj, hr⟩))
    (fun s1 hk _ => h2 s1 hk) hl ht

/-- Sequence when the first stage produces `∃ s1, KeepScr k s s1 ∧ JoinSt s1 bs1`. -/
private theorem jSeqKeep1 {o l1 l t1 t k : Nat} {fp hp q0 : Nat} {m0 : Nat → Nat}
    {s : Fin 12 → Nat} {bs1 : List (BitVec 8)} {Pre Post : RAMCfg numRegs → Prop}
    (h1 : ∃ g, DetB (spec := spec) w M p o l1 Pre g
      (fun _ c' => ∃ s1, KeepScr k s s1 ∧ JoinSt w fp hp m0 s1 q0 bs1 c') t1)
    (h2 : ∀ s1, KeepScr k s s1 → ∃ g, DetB (spec := spec) w M p (o + l1) (l - l1)
      (JoinSt w fp hp m0 s1 q0 bs1) g (fun _ c' => Post c') (t - t1))
    (hl : l1 ≤ l := by omega) (ht : t1 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  jSeqKeep (R := fun _ => True)
    (detMonoEx h1 (fun _ h => h) (fun _ _ _ ⟨s1, hk, hj⟩ => ⟨s1, hk, hj, trivial⟩))
    (fun s1 hk => detMonoEx (h2 s1 hk) (fun _ h => h.1) (fun _ _ _ h => h)) hl ht

theorem whenNeZero_zero_det (r z : Fin numRegs) (body : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (whenNeZero r z body o)) {Pre : RAMCfg numRegs → Prop}
    (hc : ∀ c, c.pc = o → Pre c → c.data.regs r = c.data.regs z)
    (hgoto : ∀ c pc', Pre c → Pre (goto c pc')) :
    ∃ g, DetB (spec := spec) w M p o (body.length + 2) Pre g (fun _ c' => Pre c') 2 := by
  unfold whenNeZero at hb
  have hNil : DetB (spec := spec) w M p (o + body.length + 2) 0 Pre (execs []) (fun _ c' => Pre c') 0 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ (fun _ hk => by simp at hk)).mono'
      (fun _ _ => trivial) (fun _ _ h _ => h) le_rfl
  exact ite_true_det (Pre := Pre) (.eq r z) body [] o hb hNil
    (fun c hpc hp0 => by simp [condHolds, hc c hpc hp0]) (fun c _ hp0 => hgoto c _ hp0)

theorem whenNeZero_ne_det (r z : Fin numRegs) (body : List (RAMInstr numRegs)) (o lb : Nat)
    (hb : BlockAt p o (whenNeZero r z body o)) (hlb : body.length = lb)
    {Pre PreB Post : RAMCfg numRegs → Prop} (tB : Nat)
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hB : BlockAt p (o + 1) body →
      ∃ gB, DetB (spec := spec) w M p (o + 1) lb PreB gB (fun _ c' => Post c') tB)
    (hc : ∀ c, c.pc = o → Pre c → c.data.regs r ≠ c.data.regs z)
    (hPB : ∀ c, c.pc = o → Pre c → PreB (goto c (o + 1))) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c' => Post c') (tB + 2) := by
  subst hlb; unfold whenNeZero at hb
  have hb' : BlockAt p o ([RAMInstr.branch (.eq r z) (o + body.length + 2)] ++
      (body ++ [RAMInstr.jump (o + (body.length + 2 + 0))])) := by simpa [iteCode] using hb
  obtain ⟨gB, hgB⟩ := hB hb'.right.left
  exact ite_false_det (Pre := Pre) (.eq r z) body [] o hb hPost hgB
    (fun c hpc hp0 => by simp [condHolds, hc c hpc hp0]) hPB

/-- Straight-line `[.const z 0] ++ whenNeZero r z body (o + 1)` combinator. -/
private theorem jWhenZero {o lb l t : Nat} (r z : Fin numRegs) (body : List (RAMInstr numRegs))
    (hb : BlockAt p o ([.const z 0] ++ whenNeZero r z body (o + 1)))
    {fp hp q0 v : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {P Post : RAMCfg numRegs → Prop}
    (hw : 64 ≤ w) (hz : z ∉ joinCoreRegs) (hzr : z ≠ r)
    (hP_const : ∀ c, P c → P (execs [.const z 0] c))
    (hP_goto : ∀ c pc', P c → P (goto c pc'))
    (hPost_goto : ∀ c pc', Post c → Post (goto c pc'))
    (hlb : body.length = lb) (hl : lb + 3 = l := by omega)
    (h0 : v = 0 → 3 ≤ t ∧ ∀ c, JoinSt w fp hp m0 s q0 bs c → P c → Post c)
    (hne : v ≠ 0 → BlockAt p (o + 2) body →
      (∃ g, DetB (spec := spec) w M p (o + 2) lb
        (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ P c) g
        (fun _ c' => Post c') (t - 3)) ∧ 3 ≤ t) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ P c) g
      (fun _ c' => Post c') t := by
  obtain ⟨hbC, hbW⟩ := blkSplit hb (oB := o + 1) (by simp)
  have hC : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ P c) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs r = v ∧ c'.data.regs z = 0 ∧ P c') 1 :=
    ⟨execs [.const z 0], (det_straight [.const z 0] o hbC).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hj, hr, hp0⟩ _ => ⟨joinSt_of_agree hj (execs_queries _ _) rfl (fun q hq => by
          have hqz : q ≠ z := fun h => hz (h ▸ hq)
          simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hqz]),
        by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hzr.symm, hr],
        by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_self],
        hP_const c hp0⟩) le_rfl⟩
  by_cases hv : v = 0
  · obtain ⟨ht3, h0p⟩ := h0 hv
    have hW := whenNeZero_zero_det (spec := spec) (w := w) (M := M) r z body (o + 1) hbW
      (Pre := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ c.data.regs z = 0 ∧ P c)
      (fun _ _ ⟨_, hr, hzc, _⟩ => by rw [hr, hv, hzc])
      (fun c pc' ⟨hj, hr, hzc, hp0⟩ => ⟨joinSt_goto c pc' hj, hr, hzc, hP_goto c pc' hp0⟩)
    exact detSeqEx hC (detMonoEx hW (fun _ h => h) (fun _ _ _ ⟨hj, _, _, hp0⟩ => h0p _ hj hp0))
      rfl (by omega) (by omega)
  · have hW := whenNeZero_ne_det (spec := spec) (w := w) (M := M) r z body (o + 1) lb hbW hlb
      (Pre := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ c.data.regs z = 0 ∧ P c)
      (PreB := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs r = v ∧ P c)
      (Post := Post) (t - 3) hPost_goto
      (fun hbB => (hne hv (by simpa only [Nat.add_assoc] using hbB)).1)
      (fun _ _ ⟨_, hr, hzc, _⟩ => by rw [hr, hzc]; exact hv)
      (fun c _ ⟨hj, hr, _, hp0⟩ => ⟨joinSt_goto c _ hj, hr, hP_goto c _ hp0⟩)
    have ht3 : 3 ≤ t := by
      unfold whenNeZero at hbW
      have hb' : BlockAt p (o + 1) ([RAMInstr.branch (.eq r z) (o + 1 + body.length + 2)] ++
          (body ++ [RAMInstr.jump (o + 1 + (body.length + 2 + 0))])) := by simpa [iteCode] using hbW
      exact (hne hv (by simpa only [List.length_singleton, Nat.add_assoc] using hb'.right.left)).2
    exact detSeqEx hC hW rfl (by omega) (by omega)

theorem rdScr_det (k : Fin 12) (r : Fin numRegs) (o : Nat) (hb : BlockAt p o (rdScr k r))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12))
    (hr : r ≠ regFp ∧ r ≠ regHp ∧ r ≠ xW ∧ r ≠ xMask ∧ r ≠ xB ∧ r ≠ xD ∧ r ≠ xP ∧ r ≠ u5) :
    DetB (spec := spec) w M p o 3 (JoinSt w fp hp m0 s q0 bs) (execs (rdScr k r))
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs r = s k ∧
        ∀ q : Fin numRegs, q ≠ r → q ≠ u5 → c'.data.regs q = c.data.regs q) 3 := by
  have hsub : hp + 12 - (12 - k.val) = hp + k.val := by have := k.isLt; omega
  obtain ⟨hrF, hrH, hrW, hrM, hrB, hrD, hrP, hr5⟩ := hr
  refine (det_straight (rdScr k r) o hb).mono'
    (fun c hc => by
      det_simp [rdScr, hc.2.2.1]; exact ⟨fits_64 hw (by omega), fits_mono hfh (by omega)⟩)
    (fun c _ hc _ => by
      have hm : c.data.mem (hp + k.val) = s k := joinSt_mem_slot hc k
      have hregs : ∀ q : Fin numRegs, q ≠ r → q ≠ u5 →
          (execs (rdScr k r) c).data.regs q = c.data.regs q := fun q hqr hq5 => by
        simp only [rdScr, execs_cons, execs_nil, exec, set_regs,
          Function.update_of_ne hqr, Function.update_of_ne hq5]
      refine ⟨joinSt_of_agree hc (execs_queries _ _) rfl fun q hq => by
          simp only [joinCoreRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hregs _ hrF.symm (by decide)
          · exact hregs _ hrH.symm (by decide)
          · exact hregs _ hrW.symm (by decide)
          · exact hregs _ hrM.symm (by decide)
          · exact hregs _ hrB.symm (by decide)
          · exact hregs _ hrD.symm (by decide)
          · exact hregs _ hrP.symm (by decide),
        by simp only [rdScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hc.2.2.1, hsub, hm],
        hregs⟩) le_rfl

theorem wrScr_det (k : Fin 12) (r : Fin numRegs) (o : Nat) (hb : BlockAt p o (wrScr k r))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12)) (hr5 : r ≠ u5) :
    DetB (spec := spec) w M p o 3 (JoinSt w fp hp m0 s q0 bs) (execs (wrScr k r))
      (fun c c' => JoinSt w fp hp m0 (Function.update s k (c.data.regs r)) q0 bs c' ∧
        ∀ q : Fin numRegs, q ≠ u5 → c'.data.regs q = c.data.regs q) 3 := by
  have hsub : hp + 12 - (12 - k.val) = hp + k.val := by have := k.isLt; omega
  refine (det_straight (wrScr k r) o hb).mono'
    (fun c hc => by
      det_simp [wrScr, hc.2.2.1]; exact ⟨fits_64 hw (by omega), fits_mono hfh (by omega)⟩)
    (fun c _ hc _ => by
      obtain ⟨hq, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hbits, hinv⟩ := hc
      have hm1 : (execs (wrScr k r) c).data.mem = Function.update c.data.mem (hp + k.val) (c.data.regs r) := by
        simp only [wrScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_self, Function.update_of_ne hr5, Function.update_of_ne (by decide : regHp ≠ u5),
          hH, hsub]
      have hregs : ∀ q : Fin numRegs, q ≠ u5 → (execs (wrScr k r) c).data.regs q = c.data.regs q :=
        fun q hq5 => by simp only [wrScr, execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hq5]
      refine ⟨⟨by simp only [execs_queries, hq],
        (hregs _ (by decide)).trans hF, (hregs _ (by decide)).trans hH,
        (hregs _ (by decide)).trans hW, (hregs _ (by decide)).trans hMk,
        (hregs _ (by decide)).trans hB, (hregs _ (by decide)).trans hD,
        (hregs _ (by decide)).trans hP, ?_, ?_, ?_, ?_⟩, hregs⟩
      · intro x hx; rw [hm1]
        by_cases hxk : x = hp + k.val
        · subst hxk; rw [Function.update_self, mscr_slot, Function.update_self]
        · rw [Function.update_of_ne hxk, hlow x hx]; unfold mscr
          split_ifs with h1 h2
          · rfl
          · rw [Function.update_of_ne (fun he => by have := congrArg Fin.val he; dsimp at this; omega)]
          · rfl
      · rw [hm1, Function.update_of_ne (by have := k.isLt; omega)]; exact hhd
      · intro i hi; rw [hm1, ← hbits i hi]; unfold sb
        rw [Function.update_of_ne (by have := k.isLt; have := Nat.zero_le (i / w); omega)]
      · rw [hm1, Function.update_of_ne (by have := k.isLt; have := Nat.zero_le (9 * bs.length / w); omega)]
        exact hinv) le_rfl

theorem openJoin_det (dst o : Nat) (hb : BlockAt p o (openJoin w dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (parts : PartsData)
    (L : PartsAt w fp hp hb0 dst m0 parts) (hw : 64 ≤ w) (hfh : Fits w (hp + 13)) :
    ∃ (s0 : Fin 12 → Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      OptAt (BytesAt w hb0 hp m0) hp m0 (s0 slotV1Opt) parts.1 ∧
      OptAt (VnAt w hb0 hp m0) hp m0 (s0 slotVnOpt) parts.2.1 ∧
      OptAt (ChainAt w hb0 hp m0) hp m0 (s0 slotChOpt) parts.2.2 ∧
      DetB (spec := spec) w M p o 32 (ProPre fp hp m0 q0 f0) g
        (fun _ c' => JoinSt w fp hp m0 s0 q0 [] c') 32 := by
  obtain ⟨hdst, hhb, p0, p1, hp0, hp1, hm_arg, hm_p0, hV1, hVn, hCh⟩ := L
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 18) hb (by simp)
  let s0 : Fin 12 → Nat := fun k =>
    if k.val = 0 then m0 p0 else if k.val = 1 then m0 p1
    else if k.val = 2 then m0 (p1 + 1) else m0 (hp + k.val)
  have hm_eq : Function.update (Function.update (Function.update m0 hp (m0 p0)) (hp + 1) (m0 p1))
      (hp + 2) (m0 (p1 + 1)) = mscr m0 hp s0 := by
    funext a
    by_cases h2 : a = hp + 2
    · subst h2; simp [mscr, s0]
    · rw [Function.update_of_ne h2]
      by_cases h1 : a = hp + 1
      · subst h1; simp [mscr, s0]
      · rw [Function.update_of_ne h1]
        by_cases h0 : a = hp
        · subst h0; simp [mscr, s0]
        · rw [Function.update_of_ne h0]; unfold mscr s0
          split_ifs with ha hk k0 k1 k2
          · rfl
          · dsimp at k0; omega
          · dsimp at k1; omega
          · dsimp at k2; omega
          · exact congrArg m0 (by dsimp; omega)
          · rfl
  have h1 : DetB (spec := spec) w M p o 18 (ProPre fp hp m0 q0 f0) (execs (initScr dst))
      (fun _ c' => ProPre fp (hp + 12) (mscr m0 hp s0) q0 f0 c') 18 :=
    (det_straight (initScr dst) o hb1).mono'
      (fun c ⟨_, hF, hH, hm, _⟩ => by
        det_simp [initScr, ldArg, step1, hF, hH, hm, hm_arg, hm_p0,
          show p0 + 1 ≠ hp by omega, show p1 ≠ hp by omega, show p1 + 1 ≠ hp by omega,
          show p1 + 1 ≠ hp + 1 by omega]
        exact ⟨fits_mono hfh (by omega), fits_mono hfh (by omega), fits_64 hw (by decide),
          fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_mono hfh (by omega), fits_mono hfh (by omega), fits_64 hw (by decide),
          fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hq, hF, hH, hm, hFf⟩ _ => ⟨by simp only [execs_queries, hq],
        by det_simp [initScr, ldArg, step1, hF],
        by det_simp [initScr, ldArg, step1, hH],
        by det_simp [initScr, ldArg, step1, hF, hH, hm, hm_arg, hm_p0,
             show p0 + 1 ≠ hp by omega, show p1 ≠ hp by omega, show p1 + 1 ≠ hp by omega,
             show p1 + 1 ≠ hp + 1 by omega]
           rw [show hp + 1 + 1 = hp + 2 by omega]; exact hm_eq,
        by det_simp [initScr, ldArg, step1, hFf]⟩) le_rfl
  obtain ⟨_, h2⟩ := openOut_det (spec := spec) (M := M) (o + 18) hb2 fp (hp + 12)
    (mscr m0 hp s0) q0 f0 hw hfh
  exact ⟨s0, _, hV1, hVn, hCh, (det_seq h1 h2 (fun _ _ _ hq => hq)).mono' (fun _ h => h)
    (fun _ _ _ hq => hq.2) le_rfl⟩

theorem closeJoin_det (dst o : Nat) (hb : BlockAt p o (closeClamp spqrJoinCap dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * bs.length + 1)) (hfh : Fits w ((hp + 12) + 9 * bs.length / w + 2)) :
    ∃ g, DetB (spec := spec) w M p o 27 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' =>
        c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = (hp + 12) + 1 +
          wordsFor w (9 * (bs.take spqrJoinCap).length + 1) ∧
        (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
        c'.data.mem (fp + dst) = hp + 12 ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp + 12)
          (BitCodec.encode (bs.take spqrJoinCap))) 27 := by
  obtain ⟨g, hg⟩ := closeClamp_det (spec := spec) (M := M) spqrJoinCap dst o hb fp (hp + 12) hb0
    (mscr m0 hp s) q0 bs hw hdst (by omega) (fits_64 hw (by unfold spqrJoinCap; decide)) hfL hfh
  exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨hq, hF, hH, hlow, hdst_eq, hm1, hlo, hhi, hunp⟩ =>
    ⟨hq, hF, hH, fun x hx hne => by rw [hlow x (by omega) hne, mscr_lt hx],
     hdst_eq, hm1, hlo, by rw [hH]; exact hhi, hunp⟩) le_rfl⟩

/-! ## 5. Substructure length bounds, navigation combinators, and length calculators -/

theorem cellPtr_succ_right (mem : Nat → Nat) :
    ∀ (ptr d : Nat), cellPtr mem ptr (d + 1) = mem (cellPtr mem ptr d + 1)
  | _, 0 => rfl
  | ptr, d + 1 => cellPtr_succ_right mem (mem (ptr + 1)) d

theorem encDirRaw_len_le {hb0 hp : Nat} {m0 : Nat → Nat} {pDir : Nat} {d : DirData}
    (hd : DirAt w hb0 hp m0 pDir d) : 9 * (encDirRaw d).length + 200 ≤ dirExtra d := by
  obtain ⟨_, _, _, _, _, _, _, hctr, _⟩ := hd
  have hc := encU32Field_len_le 0x08#8 hctr.2.1
  have hn := encBytesField_len_le 0x12#8 d.2.1
  have hpv := encBytesField_len_le 0x1a#8 (encPrev d.2.2.1 d.2.2.2)
  rw [encPrev_length] at hpv; simp only [encDirRaw, List.length_append, dirExtra] at *; omega

theorem encOptDir_len_le {hb0 hp : Nat} {m0 : Nat → Nat} {pOpt : Nat} {d? : Option DirData}
    (hd : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?) (tag : BitVec 8) :
    9 * (encOptDir tag d?).length ≤ optDirExtra d? - 90 := by
  cases d? with
  | none => simp [encOptDir, optDirExtra]
  | some d =>
    have := encDirRaw_len_le hd.2.2; have := encSubMsg_len_le tag (encDirRaw d)
    simp only [encOptDir, optDirExtra] at *; omega

theorem encLinkRaw_len_le {hb0 hp : Nat} {m0 : Nat → Nat} {pLk : Nat} {lk : LinkData}
    (hlk : LinkAt w hb0 hp m0 pLk lk) :
    9 * (encSubMsg 0x1a#8 (encLinkRaw lk)).length ≤ linkExtra lk ∧
    9 * (encLinkRaw lk).length + 100 ≤ linkExtra lk := by
  have := encOptDir_len_le hlk.2.1 0x0a#8; have := encOptDir_len_le hlk.2.2 0x12#8
  have := encSubMsg_len_le 0x1a#8 (encLinkRaw lk)
  simp only [encLinkRaw, List.length_append, linkExtra] at *; omega

theorem encLinks_take_succ (lks : List LinkData) {d : Nat} (hd : d < lks.length) :
    encLinks (lks.take (d + 1)) = encLinks (lks.take d) ++ encSubMsg 0x1a#8 (encLinkRaw lks[d]) := by
  unfold encLinks
  rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]

private theorem step0_j_det (o ptr : Nat) (hb : BlockAt p o step0)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hptr : ptr < hp) :
    DetB (spec := spec) w M p o 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) (execs step0)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = m0 ptr ∧
        c'.data.regs xF = c.data.regs xF) 1 :=
  (det_straight step0 o hb).mono' (fun _ _ => ⟨trivial, trivial⟩)
    (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [step0, hu1, joinSt_mem_lt hc hptr], by det_simp [step0]⟩) le_rfl

private theorem step1_j_det (o ptr : Nat) (hb : BlockAt p o step1)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hfh : Fits w (hp + 12)) :
    DetB (spec := spec) w M p o 3
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) (execs step1)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = m0 (ptr + 1) ∧
        c'.data.regs xF = c.data.regs xF) 3 :=
  (det_straight step1 o hb).mono'
    (fun _ ⟨_, hu1⟩ => by det_simp [step1, hu1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
    (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [step1, hu1, joinSt_mem_lt hc hptr], by det_simp [step1]⟩) le_rfl

private theorem loadU32_j_det (o ptr u : Nat) (hb : BlockAt p o maskLoad32)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : U32At hp m0 ptr u) (hfh : Fits w (hp + 12)) :
    DetB (spec := spec) w M p o 7
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) (execs maskLoad32)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧
        c'.data.regs xF = c.data.regs xF) 7 := by
  obtain ⟨hptr, hu_lt, hmod⟩ := hu
  have hm32 : m0 (ptr + 1) &&& (2 ^ 32 - 1) = u := by rw [and_two_pow_sub_one, hmod]
  exact (det_straight maskLoad32 o hb).mono'
    (fun c ⟨hc, hu1⟩ => by
      det_simp [maskLoad32, hu1, joinSt_mem_lt hc hptr, shl_32, hm32]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (lt_trans hu_lt (by decide))⟩)
    (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [maskLoad32, hu1, joinSt_mem_lt hc hptr, shl_32, hm32],
      by det_simp [maskLoad32]⟩) le_rfl

private theorem lenBlob_j_det (o ptr hb0 : Nat) (hb : BlockAt p o lenBlob)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 ptr src) :
    DetB (spec := spec) w M p o 5
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) (execs lenBlob)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = src.length ∧
        c'.data.regs xF = c.data.regs xF) 5 := by
  obtain ⟨hblob, hfS⟩ := hsrc; obtain ⟨hLv, _, hhi⟩ := blob_facts (by omega) hblob
  have hptr : ptr < hp := by have := Nat.zero_le (9 * src.length / w); omega
  have hdiv : (9 * src.length + 1 - 1) / 9 = src.length := by omega
  exact (det_straight lenBlob o hb).mono'
    (fun c ⟨hc, hu1⟩ => by
      det_simp [lenBlob, hu1, joinSt_mem_lt hc hptr, hLv, hdiv]
      exact ⟨fits_64 hw (by decide), fits_mono hfS (by omega), fits_64 hw (by decide),
        fits_mono hfS (by omega)⟩)
    (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [lenBlob, hu1, joinSt_mem_lt hc hptr, hLv, hdiv],
      by det_simp [lenBlob]⟩) le_rfl

private theorem m64_j_det (o n : Nat) (hb : BlockAt p o m64Code)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 7
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = n) (execs m64Code)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = n % 2 ^ 64 ∧
        c'.data.regs xF = c.data.regs xF) 7 := by
  have hm64 : n &&& (2 ^ 64 - 1) = n % 2 ^ 64 := and_two_pow_sub_one n 64
  exact (det_straight m64Code o hb).mono'
    (fun _ ⟨_, hA⟩ => by
      det_simp [m64Code, hA, shl_32, mul_mask_64, hm64]
      exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (Nat.mod_lt _ (by decide))⟩)
    (fun c _ ⟨hc, hA⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [m64Code, hA, shl_32, mul_mask_64, hm64], by det_simp [m64Code]⟩) le_rfl

private theorem loadU64_j_det (o ptr u : Nat) (hb : BlockAt p o loadU64)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : U64At hp m0 ptr u) (hfh : Fits w (hp + 12)) :
    DetB (spec := spec) w M p o 10
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) (execs loadU64)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧
        c'.data.regs xF = c.data.regs xF) 10 := by
  obtain ⟨hptr, _, hmod⟩ := hu
  have h1 : DetB (spec := spec) w M p o 3
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr)
      (execs [.const u5 1, .bin .add u1 u1 u5, .load xA u1])
      (fun c c' => (JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = m0 (ptr + 1)) ∧
        c'.data.regs xF = c.data.regs xF) 3 :=
    (det_straight [.const u5 1, .bin .add u1 u1 u5, .load xA u1] o hb.left).mono'
      (fun _ ⟨_, hu1⟩ => by det_simp [hu1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hc, hu1⟩ _ => ⟨⟨joinSt_regOnly hc (by rfl),
        by det_simp [hu1, joinSt_mem_lt hc hptr]⟩, by det_simp []⟩) le_rfl
  exact (det_seq h1 (m64_j_det (o + 3) (m0 (ptr + 1)) hb.right fp hp m0 s q0 bs hw)
    (fun _ _ _ hq => hq.1)).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hF1⟩, hj2, hA2, hF2⟩ => ⟨hj2, by rw [hA2, hmod], hF2.trans hF1⟩) le_rfl

private theorem sext32_j_det (o u : Nat) (hb : BlockAt p o sext32Code)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    DetB (spec := spec) w M p o 10
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u) (execs sext32Code)
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = sext32 u ∧
        c'.data.regs xF = c.data.regs xF) 10 := by
  have hev := sext32_eval hu; have hlt := sext32_lt hu
  have hsr : u >>> 31 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hmul_lt : (u >>> 31) * (2 ^ 32 - 1) < 2 ^ 32 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsr with h | h <;> simp [h]
  have hshl_lt : ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsr with h | h <;> simp [h]
  exact (det_straight sext32Code o hb).mono'
    (fun _ ⟨_, hA⟩ => by
      det_simp [sext32Code, hA, shl_32, hev]
      exact ⟨fits_64 hw (by decide), fits_64 hw (lt_of_le_of_lt hsr (by decide)),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (lt_trans hmul_lt (by decide)),
        fits_64 hw (by decide), fits_64 hw hshl_lt, fits_64 hw hlt⟩)
    (fun c _ ⟨hc, hA⟩ _ => ⟨joinSt_regOnly hc (by rfl),
      by det_simp [sext32Code, hA, shl_32, hev], by det_simp [sext32Code]⟩) le_rfl

/-- Lift `c.data.regs xF = acc` through any `DetB` preserving `xF`. -/
private theorem jLiftF2 {o n t acc : Nat} {A B C D : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (h : DetB (spec := spec) w M p o n (fun c => A c ∧ B c) g
      (fun c c' => C c' ∧ D c' ∧ c'.data.regs xF = c.data.regs xF) t) :
    ∃ g', DetB (spec := spec) w M p o n (fun c => A c ∧ B c ∧ c.data.regs xF = acc) g'
      (fun _ c' => C c' ∧ D c' ∧ c'.data.regs xF = acc) t :=
  detLiftEx h (fun _ ⟨ha, hb, _⟩ => ⟨ha, hb⟩) (fun _ _ ⟨_, _, hF⟩ ⟨hc, hd, hF'⟩ => ⟨hc, hd, hF'.trans hF⟩)

/-- Drop the third conjunct (typically `xF` preservation) from a `DetB`. -/
private theorem jDrop3 {o n t : Nat} {Pre : RAMCfg numRegs → Prop}
    {C D : RAMCfg numRegs → Prop} {E : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (h : DetB (spec := spec) w M p o n Pre g (fun c c' => C c' ∧ D c' ∧ E c c') t) :
    ∃ g', DetB (spec := spec) w M p o n Pre g' (fun _ c' => C c' ∧ D c') t :=
  detLiftEx h (fun _ h => h) (fun _ _ _ ⟨hc, hd, _⟩ => ⟨hc, hd⟩)

/-- CPS navigation combinators: prepend `rdScr`/`wrScr`/`step0`/`step1` top-down onto a continuation. -/
private theorem jPreRdF {o l t : Nat} (k : Fin 12) {fp hp acc acc' ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (rdScr k u1 ++ rest))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12)) (hs : s k = ptr) (hf : acc = acc' := by rfl)
    (h : BlockAt p (o + 3) rest → ∃ g, DetB (spec := spec) w M p (o + 3) (l - 3)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc') g
      (fun _ c' => Post c') (t - 3))
    (hl : 3 ≤ l := by omega) (ht : 3 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xF = acc) g (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jSeq (detLiftEx (rdScr_det k u1 o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hF⟩ ⟨hj, hu1, hr⟩ =>
      ⟨hj, hu1.trans hs, by rw [hr xF (by decide) (by decide), hF, hf]⟩)) (h hb2) hl ht

private theorem jPreS0F {o l t : Nat} {fp hp acc ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (step0 ++ rest)) (hptr : ptr < hp)
    (h : BlockAt p (o + 1) rest → ∃ g, DetB (spec := spec) w M p (o + 1) (l - 1)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = m0 ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => Post c') (t - 1))
    (hl : 1 ≤ l := by omega) (ht : 1 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 1) hb (by simp)
  exact jSeq (detLiftEx (step0_j_det o ptr hb1 fp hp m0 s q0 bs hptr)
    (fun _ ⟨hj, hu1, _⟩ => ⟨hj, hu1⟩)
    (fun _ _ ⟨_, _, hF⟩ ⟨hj, hu1, hF'⟩ => ⟨hj, hu1, hF'.trans hF⟩)) (h hb2) hl ht

private theorem jPreS1F {o l t : Nat} {fp hp acc ptr pNext q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (step1 ++ rest))
    (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hfh : Fits w (hp + 12)) (hm : m0 (ptr + 1) = pNext := by rfl)
    (h : BlockAt p (o + 3) rest → ∃ g, DetB (spec := spec) w M p (o + 3) (l - 3)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pNext ∧ c.data.regs xF = acc) g
      (fun _ c' => Post c') (t - 3))
    (hl : 3 ≤ l := by omega) (ht : 3 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jSeq (detLiftEx (step1_j_det o ptr hb1 fp hp m0 s q0 bs hw hptr hfh)
    (fun _ ⟨hj, hu1, _⟩ => ⟨hj, hu1⟩)
    (fun _ _ ⟨_, _, hF⟩ ⟨hj, hu1, hF'⟩ => ⟨hj, hu1.trans hm, hF'.trans hF⟩)) (h hb2) hl ht

private theorem jPreWrInit0 {o l t : Nat} (k : Fin 12) {fp hp ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (wrScr k u1 ++ ([.const xF 0] ++ rest)))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12))
    (h : BlockAt p (o + 4) rest → ∃ g, DetB (spec := spec) w M p (o + 4) (l - 4)
      (fun c => JoinSt w fp hp m0 (Function.update s k ptr) q0 bs c ∧
        c.data.regs u1 = ptr ∧ c.data.regs xF = 0) g (fun _ c' => Post c') (t - 4))
    (hl : 4 ≤ l := by omega) (ht : 4 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g (fun _ c' => Post c') t := by
  obtain ⟨hbW, hbR1⟩ := blkSplit (oB := o + 3) hb (by simp)
  obtain ⟨hbC, hbR2⟩ := blkSplit (oB := o + 4) hbR1 (by simp)
  have d1 : ∃ g, DetB (spec := spec) w M p o 3
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => JoinSt w fp hp m0 (Function.update s k ptr) q0 bs c' ∧ c'.data.regs u1 = ptr) 3 :=
    detLiftEx (wrScr_det k u1 o hbW fp hp m0 s q0 bs hw hfh (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hu1⟩ ⟨hj, hr⟩ =>
        ⟨by simpa [hu1] using hj, by rw [hr u1 (by decide), hu1]⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 3) 1
      (fun c => JoinSt w fp hp m0 (Function.update s k ptr) q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => JoinSt w fp hp m0 (Function.update s k ptr) q0 bs c' ∧
        c'.data.regs u1 = ptr ∧ c'.data.regs xF = 0) 1 :=
    ⟨execs [.const xF 0], (det_straight [.const xF 0] (o + 3) hbC).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hj, hu1⟩ _ => ⟨joinSt_regOnly hj (by rfl), by det_simp [hu1], by det_simp []⟩) le_rfl⟩
  exact jSeq (detSeqEx d1 d2 rfl rfl le_rfl) (h hbR2) hl ht

private theorem jPreRd {o l t : Nat} (k : Fin 12) {fp hp ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (rdScr k u1 ++ rest))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12)) (hs : s k = ptr)
    (h : BlockAt p (o + 3) rest → ∃ g, DetB (spec := spec) w M p (o + 3) (l - 3)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g (fun _ c' => Post c') (t - 3))
    (hl : 3 ≤ l := by omega) (ht : 3 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l (JoinSt w fp hp m0 s q0 bs) g (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jSeq (detLiftEx (rdScr_det k u1 o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h) (fun _ _ _ ⟨hj, hu1, _⟩ => ⟨hj, hu1.trans hs⟩)) (h hb2) hl ht

private theorem jPreWr {o l t : Nat} (k : Fin 12) {fp hp ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (wrScr k u1 ++ rest))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12))
    (h : BlockAt p (o + 3) rest → ∃ g, DetB (spec := spec) w M p (o + 3) (l - 3)
      (fun c => JoinSt w fp hp m0 (Function.update s k ptr) q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => Post c') (t - 3))
    (hl : 3 ≤ l := by omega) (ht : 3 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jSeq (detLiftEx (wrScr_det k u1 o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu1⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [hu1] using hj, by rw [hr u1 (by decide), hu1]⟩)) (h hb2) hl ht

private theorem jPreS0 {o l t : Nat} {fp hp ptr q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (step0 ++ rest)) (hptr : ptr < hp)
    (h : BlockAt p (o + 1) rest → ∃ g, DetB (spec := spec) w M p (o + 1) (l - 1)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = m0 ptr) g (fun _ c' => Post c') (t - 1))
    (hl : 1 ≤ l := by omega) (ht : 1 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 1) hb (by simp)
  exact jSeq (detLiftEx (step0_j_det o ptr hb1 fp hp m0 s q0 bs hptr)
    (fun _ h => h) (fun _ _ _ ⟨hj, hu1, _⟩ => ⟨hj, hu1⟩)) (h hb2) hl ht

private theorem jPreS1 {o l t : Nat} {fp hp ptr pNext q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {Post : RAMCfg numRegs → Prop}
    {rest : List (RAMInstr numRegs)} (hb : BlockAt p o (step1 ++ rest))
    (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hfh : Fits w (hp + 12)) (hm : m0 (ptr + 1) = pNext := by rfl)
    (h : BlockAt p (o + 3) rest → ∃ g, DetB (spec := spec) w M p (o + 3) (l - 3)
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pNext) g (fun _ c' => Post c') (t - 3))
    (hl : 3 ≤ l := by omega) (ht : 3 ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g (fun _ c' => Post c') t := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jSeq (detLiftEx (step1_j_det o ptr hb1 fp hp m0 s q0 bs hw hptr hfh)
    (fun _ h => h) (fun _ _ _ ⟨hj, hu1, _⟩ => ⟨hj, hu1.trans hm⟩)) (h hb2) hl ht

@[expose] def VarLenInv (w fp hp n acc : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let N := (leb n).length
  k ≤ N ∧ JoinSt w fp hp m0 s q0 bs c ∧
    c.data.regs xA = n / 128 ^ (N - k) ∧ c.data.regs xF = acc + (N - k) ∧
    c.data.regs xE = 0 ∧ (c.data.regs xS = 0 ↔ k = 0)

private theorem varLen_det (oV n acc : Nat) (hb : BlockAt p oV (varLenCode oV))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfn : Fits w n) (hfF : Fits w (acc + (leb n).length)) :
    ∃ g, DetB (spec := spec) w M p oV 9
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = n ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (leb n).length)
      (7 * (leb n).length + 3) := by
  obtain ⟨hv_pos, _, hv_last, hv_cont⟩ := (leb_facts n).1
  let N := (leb n).length
  obtain ⟨hbr, hbody, hj⟩ := loopParts 5 hb.right
  have hInit : ∃ g, DetB (spec := spec) w M p oV 2
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = n ∧ c.data.regs xF = acc) g
      (fun _ c' => VarLenInv w fp hp n acc m0 s q0 bs N c') 2 :=
    ⟨execs [.const xS 1, .const xE 0], (det_straight [.const xS 1, .const xE 0] oV hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hc, hA, hFf⟩ _ => by
        simp only [VarLenInv, N, Nat.sub_self, pow_zero, Nat.div_one, Nat.add_zero]
        exact ⟨le_rfl, joinSt_regOnly hc (by rfl), by det_simp [hA], by det_simp [hFf],
          by det_simp [], by det_simp []; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩⟩) le_rfl⟩
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oV + 2 + 1) 5
      (VarLenInv w fp hp n acc m0 s q0 bs (k + 1)) fn
      (fun _ c' => VarLenInv w fp hp n acc m0 s q0 bs k c') 5 := fun k => by
    by_cases hk : k < N
    swap
    · exact detVacEx fun _ hc => by have := hc.1; omega
    let d := (leb n).length - (k + 1)
    have hd1 : d + 1 = (leb n).length - k := by omega
    have hshr : (n / 128 ^ ((leb n).length - (k + 1))) >>> 7 = n / 128 ^ (d + 1) := by
      show (n / 128 ^ d) >>> 7 = n / 128 ^ (d + 1)
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    refine ⟨execs varLenBody, (det_straight varLenBody (oV + 2 + 1) hbody).mono'
      (fun _ ⟨_, _, hA, hFf, _, _⟩ => by
        det_simp [varLenBody, hA, hFf, hshr]
        exact ⟨fits_64 hw (by decide), fits_mono hfF (by omega),
          fits_64 hw (by decide), fits_mono hfn (Nat.div_le_self _ _)⟩)
      (fun c _ ⟨_, hc, hA, hFf, hE, _⟩ _ => by
        refine ⟨by omega, joinSt_regOnly hc (by rfl),
          by det_simp [varLenBody, hA, hshr, hd1],
          by det_simp [varLenBody, hFf]; omega,
          by det_simp [varLenBody, hE], ?_⟩
        det_simp [varLenBody, hA, hshr]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [iff_true]; rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_eq_of_lt hv_last
        · simp only [show k ≠ 0 by omega, iff_false]
          have := hv_cont d (by dsimp only [d] at *; omega)
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega) le_rfl⟩
  have hLoop := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 5) (.eq xS xE)
    (VarLenInv w fp hp n acc m0 s q0 bs) (fun c => acc + N - c.data.regs xF) hbr hj
    (fun _ c pc' h => ⟨h.1, joinSt_goto c pc' h.2.1, h.2.2⟩)
    (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.1, (hc.2.2.2.2.2).2 rfl])
    (fun _ _ _ hc => by
      have hS : _ ≠ 0 := fun h0 => by have := (hc.2.2.2.2.2).1 h0; omega
      simp [condHolds, hS, hc.2.2.2.2.1])
    (fun _ _ hc => by have := hc.1; rw [hc.2.2.2.1]; omega) hBody N
  exact detSeqEx hInit (detMonoEx hLoop (fun _ h => h)
    (fun _ _ _ hq => by simpa [Nat.sub_zero] using (⟨hq.2.1, hq.2.2.2.1⟩ : JoinSt _ _ _ _ _ _ _ _ ∧ _)))
    rfl rfl (by rw [loopT_const]; omega)

/-- Shared body of `addU32Len`, `addI32Len`, `addU64Len`: `[const u5 1, add xF xF u5] ++ varLenCode`. -/
private theorem addTagVarLen_det (o v acc : Nat)
    (hb : BlockAt p o ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 2)))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfv : Fits w v) (hfF : Fits w (acc + (1 + (leb v).length))) :
    ∃ g, DetB (spec := spec) w M p o 11
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = v ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (1 + (leb v).length))
      (7 * (leb v).length + 5) := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 2) hb (by simp)
  have h1 : ∃ g, DetB (spec := spec) w M p o 2
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = v ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = v ∧ c'.data.regs xF = acc + 1) 2 :=
    ⟨execs [.const u5 1, .bin .add xF xF u5], (det_straight [.const u5 1, .bin .add xF xF u5] o hb1).mono'
      (fun _ ⟨_, _, hFf⟩ => by det_simp [hFf]; exact ⟨fits_64 hw (by decide), fits_mono hfF (by omega)⟩)
      (fun c _ ⟨hc, hA, hFf⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hA], by det_simp [hFf]⟩) le_rfl⟩
  exact detSeqEx h1 (detMonoEx (varLen_det (o + 2) v (acc + 1) hb2 fp hp m0 s q0 bs hw hfv
    (fits_mono hfF (by omega))) (fun _ h => h) (fun _ _ _ ⟨hj, hFf⟩ => ⟨hj, by omega⟩)) rfl rfl (by omega)

private theorem addU32Len_det (tag : BitVec 8) (o ptr u acc : Nat)
    (hb : BlockAt p o (addU32Len o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U32At hp m0 ptr u)
    (hfh : Fits w (hp + 12)) (hfF : Fits w (acc + (encU32Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 21
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (encU32Field tag u).length) 60 := by
  unfold addU32Len at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 7) hb (by simp)
  have d1 := jLiftF2 (spec := spec) (M := M) (acc := acc) (loadU32_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu hfh)
  refine detSeqEx d1 (jWhenZero (lb := 11) (t := 53) xA xE _ hb2 (v := u) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨hj, hF⟩ => ⟨joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj hF => ⟨hj, by simpa [encU32Field, hu0] using hF⟩⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encU32Field tag u).length = 1 + (leb u).length := by simp [encU32Field, hu0]; omega
  have := leb_len_u32 hu.2.1
  exact detMonoEx (addTagVarLen_det (o + 9) u acc (by simpa only [Nat.add_assoc] using hbB)
    fp hp m0 s q0 bs hw (fits_64 hw (lt_trans hu.2.1 (by decide))) (by rwa [← hl]))
    (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hl]⟩) (by omega)

private theorem addI32Len_det (tag : BitVec 8) (o ptr u acc : Nat)
    (hb : BlockAt p o (addI32Len o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U32At hp m0 ptr u)
    (hfh : Fits w (hp + 12)) (hfF : Fits w (acc + (encI32Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 31
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (encI32Field tag u).length) 100 := by
  unfold addI32Len at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 7) hb (by simp)
  have d1 := jLiftF2 (spec := spec) (M := M) (acc := acc) (loadU32_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu hfh)
  refine detSeqEx d1 (jWhenZero (lb := 21) (t := 93) xA xE _ hb2 (v := u) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨hj, hF⟩ => ⟨joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj hF => ⟨hj, by simpa [encI32Field, hu0] using hF⟩⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encI32Field tag u).length = 1 + (leb (sext32 u)).length := by simp [encI32Field, hu0]; omega
  have := leb_len_u64 (sext32_lt hu.2.1)
  have hbB' : BlockAt p (o + 9) (sext32Code ++ ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 21))) := by
    simpa only [List.append_assoc, Nat.add_assoc] using hbB
  obtain ⟨hbS, hbV⟩ := blkSplit (oB := o + 19) hbB' (by simp)
  have dS := jLiftF2 (spec := spec) (M := M) (acc := acc) (sext32_j_det (o + 9) u hbS fp hp m0 s q0 bs hw hu.2.1)
  exact detSeqEx dS (detMonoEx (addTagVarLen_det (o + 19) (sext32 u) acc hbV fp hp m0 s q0 bs hw
    (fits_64 hw (sext32_lt hu.2.1)) (by rwa [← hl])) (fun _ h => h)
    (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hl]⟩)) rfl rfl (by omega)

private theorem addU64Len_det (tag : BitVec 8) (o ptr u acc : Nat)
    (hb : BlockAt p o (addU64Len o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U64At hp m0 ptr u)
    (hfh : Fits w (hp + 12)) (hfF : Fits w (acc + (encU64Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 24
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (encU64Field tag u).length) 100 := by
  unfold addU64Len at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 10) hb (by simp)
  have d1 := jLiftF2 (spec := spec) (M := M) (acc := acc) (loadU64_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu hfh)
  refine detSeqEx d1 (jWhenZero (lb := 11) (t := 90) xA xE _ hb2 (v := u) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨hj, hF⟩ => ⟨joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj hF => ⟨hj, by simpa [encU64Field, hu0] using hF⟩⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encU64Field tag u).length = 1 + (leb u).length := by simp [encU64Field, hu0]; omega
  have := leb_len_u64 hu.2.1
  exact detMonoEx (addTagVarLen_det (o + 12) u acc (by simpa only [Nat.add_assoc] using hbB)
    fp hp m0 s q0 bs hw (fits_64 hw hu.2.1) (by rwa [← hl]))
    (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hl]⟩) (by omega)

private theorem addLenPayload_det (o L acc : Nat)
    (hb : BlockAt p o ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 10)))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfF : Fits w (acc + (1 + (leb (L % 2 ^ 64)).length + L))) :
    ∃ g, DetB (spec := spec) w M p o 19
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = L ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (1 + (leb (L % 2 ^ 64)).length + L)) 83 := by
  simp only [List.append_assoc] at hb
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 3) hb (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 10) hbR (by simp)
  have d1 : ∃ g, DetB (spec := spec) w M p o 3
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = L ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = L ∧ c'.data.regs xF = acc + 1 + L) 3 :=
    ⟨execs [.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA],
     (det_straight [.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] o hb1).mono'
       (fun _ ⟨_, hA, hF⟩ => by
         det_simp [hA, hF]; exact ⟨fits_64 hw (by decide), fits_mono hfF (by omega), fits_mono hfF (by omega)⟩)
       (fun c _ ⟨hc, hA, hF⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hA], by det_simp [hA, hF]⟩) le_rfl⟩
  have d2 := jLiftF2 (spec := spec) (M := M) (acc := acc + 1 + L) (m64_j_det (o + 3) L hb2 fp hp m0 s q0 bs hw)
  have := leb_len_mod64 L
  exact detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl)
    (detMonoEx (varLen_det (o + 10) (L % 2 ^ 64) (acc + 1 + L) hb3 fp hp m0 s q0 bs hw
      (fits_64 hw (Nat.mod_lt _ (by decide))) (fits_mono hfF (by omega)))
      (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by omega⟩)) rfl rfl (by omega)

/-- Shared submessage-length combiner (`addOptDirLen` & `linksLenStepPost`):
reads saved `acc` from `slot` into `u3`, adds `1 + (leb (rawL % 2^64)).length + rawL`. -/
private theorem addSubLenFromScr_det (slot : Fin 12) (o rawL acc : Nat)
    (hb : BlockAt p o (rdScr slot u3 ++
      ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++ (m64Code ++ varLenCode (o + 14)))))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12)) (hs : s slot = acc)
    (hfF : Fits w (acc + (1 + (leb (rawL % 2 ^ 64)).length + rawL))) :
    ∃ g, DetB (spec := spec) w M p o 23
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xF = rawL) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧
        c'.data.regs xF = acc + (1 + (leb (rawL % 2 ^ 64)).length + rawL)) 90 := by
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 3) hb (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 7) hbR1 (by simp)
  obtain ⟨hb3, hb4⟩ := blkSplit (oB := o + 14) hbR2 (by simp)
  have d1 := detLiftEx (spec := spec) (M := M) (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xF = rawL)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u3 = acc ∧ c'.data.regs xF = rawL)
    (rdScr_det slot u3 o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hF⟩ ⟨hj, hu3, hr⟩ =>
      ⟨hj, hu3.trans hs, by rw [hr xF (by decide) (by decide), hF]⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 3) 4
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u3 = acc ∧ c.data.regs xF = rawL) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = rawL ∧ c'.data.regs xF = rawL + 1 + acc) 4 :=
    ⟨execs [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3],
     (det_straight [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] (o + 3) hb2).mono'
       (fun _ ⟨_, hu3, hF⟩ => by
         det_simp [hu3, hF]; exact ⟨fits_64 hw (by decide), fits_mono hfF (by omega), fits_mono hfF (by omega)⟩)
       (fun c _ ⟨hc, hu3, hF⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hF], by det_simp [hu3, hF]⟩) le_rfl⟩
  have d3 := jLiftF2 (spec := spec) (M := M) (acc := rawL + 1 + acc) (m64_j_det (o + 7) rawL hb3 fp hp m0 s q0 bs hw)
  have := leb_len_mod64 rawL
  exact detSeqEx (detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl le_rfl)
    (detMonoEx (varLen_det (o + 14) (rawL % 2 ^ 64) (rawL + 1 + acc) hb4 fp hp m0 s q0 bs hw
      (fits_64 hw (Nat.mod_lt _ (by decide))) (fits_mono hfF (by omega)))
      (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by omega⟩)) rfl rfl (by omega)

private theorem addBytesLen_det (tag : BitVec 8) (o ptr hb0 acc : Nat)
    (hb : BlockAt p o (addBytesLen o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs src : List (BitVec 8)) (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 ptr src)
    (hfF : Fits w (acc + (encBytesField tag src).length)) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = acc + (encBytesField tag src).length) 100 := by
  unfold addBytesLen at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 5) hb (by simp)
  have d1 := jLiftF2 (spec := spec) (M := M) (acc := acc) (lenBlob_j_det o ptr hb0 hb1 fp hp m0 s q0 bs src hw hsrc)
  refine detSeqEx d1 (jWhenZero (lb := 19) (t := 95) xA xE _ hb2 (v := src.length) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨hj, hF⟩ => ⟨joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun h0 => ⟨by omega, fun _ hj hF => by
      have hn : src = [] := List.eq_nil_of_length_eq_zero h0
      exact ⟨hj, by simpa [hn, encBytesField] using hF⟩⟩)
    (fun hne hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encBytesField tag src).length = 1 + (leb (src.length % 2 ^ 64)).length + src.length := by
    cases src with | nil => exact absurd rfl hne | cons b tl => simp [encBytesField, encBytesUncond]; omega
  exact detMonoEx (addLenPayload_det (o + 7) src.length acc (by simpa only [Nat.add_assoc, List.append_assoc] using hbB)
    fp hp m0 s q0 bs hw (by rwa [← hl])) (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hl]⟩) (by omega)

private theorem calcPrevLen_det (o p2 hb0 : Nat) (hb : BlockAt p o calcPrevLen)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat)
    (bs tail : List (BitVec 8)) (entries : List PrevEntry)
    (hw : 64 ≤ w) (hp2 : p2 + 1 < hp)
    (hent : ListAt (PrevEntryAt w hb0 hp m0) w hp m0 (m0 p2) entries)
    (htail : BytesAt w hb0 hp m0 (m0 (p2 + 1)) tail)
    (hfh : Fits w (hp + 12)) (hfPv : Fits w (36 * entries.length + 35)) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = p2) g
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧
        c'.data.regs xA = (encPrev entries tail).length ∧ c'.data.regs xF = c.data.regs xF) 16 := by
  obtain ⟨hpL, hmL, _, _⟩ := hent
  have hb' : BlockAt p o ([.load u2 u1, .load u2 u2, .const u5 36, .bin .mul u3 u2 u5] ++
      (step1 ++ (lenBlob ++ [.const u4 35, .bin .sub u5 u4 xA, .bin .sub u4 u4 u5, .bin .add xA u3 u4]))) := by
    unfold calcPrevLen at hb; simpa only [List.append_assoc] using hb
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 4) hb' (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 7) hbR1 (by simp)
  obtain ⟨hb3, hb4⟩ := blkSplit (oB := o + 12) hbR2 (by simp)
  have d1 : DetB (spec := spec) w M p o 4
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = p2)
      (execs [.load u2 u1, .load u2 u2, .const u5 36, .bin .mul u3 u2 u5])
      (fun c c' => (JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = p2) ∧
        c'.data.regs u3 = 36 * entries.length ∧ c'.data.regs xF = c.data.regs xF) 4 :=
    (det_straight [.load u2 u1, .load u2 u2, .const u5 36, .bin .mul u3 u2 u5] o hb1).mono'
      (fun c ⟨hc, hu1⟩ => by
        det_simp [hu1, joinSt_mem_lt hc (by omega : p2 < hp), joinSt_mem_lt hc (by omega : m0 p2 < hp), hmL]
        exact ⟨fits_64 hw (by decide), fits_mono hfPv (by omega)⟩)
      (fun c _ ⟨hc, hu1⟩ _ => ⟨⟨joinSt_regOnly hc (by rfl), by det_simp [hu1]⟩,
        by det_simp [hu1, joinSt_mem_lt hc (by omega : p2 < hp),
            joinSt_mem_lt hc (by omega : m0 p2 < hp), hmL]; omega,
        by det_simp []⟩) le_rfl
  have d2 := (step1_j_det (spec := spec) (M := M) (o + 4) p2 hb2 fp hp m0 s q0 bs hw hp2 hfh).mono'
    (Pre' := fun c => (JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = p2) ∧ c.data.regs u3 = 36 * entries.length)
    (Q' := fun c c' => (JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = m0 (p2 + 1)) ∧
      c'.data.regs u3 = 36 * entries.length ∧ c'.data.regs xF = c.data.regs xF)
    (fun _ h => h.1) (fun c _ ⟨_, hu3⟩ ⟨hj, hu1, hF⟩ => ⟨⟨hj, hu1⟩, by det_simp [step1, hu3], hF⟩) le_rfl
  have d3 := (lenBlob_j_det (spec := spec) (M := M) (o + 7) (m0 (p2 + 1)) hb0 hb3 fp hp m0 s q0 bs tail hw htail).mono'
    (Pre' := fun c => (JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = m0 (p2 + 1)) ∧ c.data.regs u3 = 36 * entries.length)
    (Q' := fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = tail.length ∧
      c'.data.regs u3 = 36 * entries.length ∧ c'.data.regs xF = c.data.regs xF)
    (fun _ h => h.1) (fun c _ ⟨_, hu3⟩ ⟨hj, hA, hF⟩ => ⟨hj, hA, by det_simp [lenBlob, hu3], hF⟩) le_rfl
  have d4 : DetB (spec := spec) w M p (o + 12) 4
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = tail.length ∧ c.data.regs u3 = 36 * entries.length)
      (execs [.const u4 35, .bin .sub u5 u4 xA, .bin .sub u4 u4 u5, .bin .add xA u3 u4])
      (fun c c' => JoinSt w fp hp m0 s q0 bs c' ∧
        c'.data.regs xA = (encPrev entries tail).length ∧ c'.data.regs xF = c.data.regs xF) 4 :=
    (det_straight [.const u4 35, .bin .sub u5 u4 xA, .bin .sub u4 u4 u5, .bin .add xA u3 u4] (o + 12) hb4).mono'
      (fun _ ⟨_, hA, hu3⟩ => by
        det_simp [hA, hu3]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_mono hfPv (by omega)⟩)
      (fun c _ ⟨hc, hA, hu3⟩ _ => ⟨joinSt_regOnly hc (by rfl),
        by det_simp [hA, hu3]; rw [encPrev_length]; omega, by det_simp []⟩) le_rfl
  have s12 := det_seq d1 d2 (fun _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
  have s123 := det_seq s12 d3 (fun _ _ _ ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩)
  have s1234 := det_seq s123 d4 (fun _ _ _ ⟨_, h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)
  exact ⟨_, s1234.mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨⟨_, _, hF1⟩, _, _, hF2⟩, _, _, _, hF3⟩, hj, hA, hF4⟩ =>
      ⟨hj, hA, hF4.trans (hF3.trans (hF2.trans hF1))⟩) le_rfl⟩

private theorem addPrevLen_det (o p2 hb0 acc : Nat) (hb : BlockAt p o (addPrevLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat)
    (bs tail : List (BitVec 8)) (entries : List PrevEntry)
    (hw : 64 ≤ w) (hp2 : p2 + 1 < hp)
    (hent : ListAt (PrevEntryAt w hb0 hp m0) w hp m0 (m0 p2) entries)
    (htail : BytesAt w hb0 hp m0 (m0 (p2 + 1)) tail)
    (hfh : Fits w (hp + 12)) (hfPv : Fits w (36 * entries.length + 35))
    (hfF : Fits w (acc + (encBytesField 0x1a#8 (encPrev entries tail)).length)) :
    ∃ g, DetB (spec := spec) w M p o 38
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = p2 ∧ c.data.regs xF = acc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧
        c'.data.regs xF = acc + (encBytesField 0x1a#8 (encPrev entries tail)).length) 110 := by
  unfold addPrevLen at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 16) hb (by simp)
  obtain ⟨_, h1r⟩ := calcPrevLen_det (spec := spec) (M := M) o p2 hb0 hb1 fp hp m0 s q0 bs tail entries hw hp2 hent htail hfh hfPv
  have d1 := jLiftF2 (spec := spec) (M := M) (acc := acc) h1r
  refine detSeqEx d1 (jWhenZero (lb := 19) (t := 94) xA xE _ hb2 (v := (encPrev entries tail).length)
    (P := fun c => c.data.regs xF = acc) hw (by decide) (by decide)
    (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨hj, hF⟩ => ⟨joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun h0 => ⟨by omega, fun _ hj hF => by
      have hn : encPrev entries tail = [] := List.eq_nil_of_length_eq_zero h0
      exact ⟨hj, by simpa [hn, encBytesField] using hF⟩⟩)
    (fun hne hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encBytesField 0x1a#8 (encPrev entries tail)).length =
      1 + (leb ((encPrev entries tail).length % 2 ^ 64)).length + (encPrev entries tail).length := by
    cases h : encPrev entries tail with
    | nil => exact absurd (by simp [h]) hne
    | cons b tl => simp [encBytesField, encBytesUncond]; omega
  exact detMonoEx (addLenPayload_det (o + 18) (encPrev entries tail).length acc
    (by simpa only [Nat.add_assoc, List.append_assoc] using hbB) fp hp m0 s q0 bs hw (by rwa [← hl]))
    (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hl]⟩) (by omega)

private theorem paramsRawLen_det (o pP : Nat) (hb : BlockAt p o (paramsRawLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (pm : ParamsData) (hw : 64 ≤ w) (hpm : ParamsAt hp m0 pP pm) (hfh : Fits w (hp + 12)) :
    ∃ g, DetB (spec := spec) w M p o 53
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pP) g
      (fun _ c' => ∃ s', KeepScr 11 s s' ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = (encParamsRaw pm).length) 140 := by
  obtain ⟨hpP, hu1_pm, hu2_pm⟩ := hpm
  have hpm_le := encParamsRaw_len_le hu1_pm.2.1 hu2_pm.2.1
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ ([.const xF 0] ++
      (step0 ++ (addU32Len (o + 5) ++ (rdScr slotTmp u1 ++ (step1 ++ addU32Len (o + 32))))))) := by
    unfold paramsRawLen at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotTmp pP
  let L1 := (encU32Field 0x08#8 pm.1).length
  exact jPreWrInit0 slotTmp hb' hw hfh (fun hb =>
    jPreS0F hb (by omega) (fun hb => by
      obtain ⟨hbA1, hbR1⟩ := blkSplit (oB := o + 26) hb (by simp)
      refine jSeq (addU32Len_det 0x08#8 (o + 5) (m0 pP) pm.1 0 hbA1 fp hp m0 s1 q0 bs hw hu1_pm hfh
        (fits_64 hw (by have := encU32Field_len_le 0x08#8 hu1_pm.2.1; omega))) ?_
      exact jPreRdF slotTmp hbR1 hw hfh (by simp [s1]) (by omega : 0 + L1 = L1) (fun hb =>
        jPreS1F hb hw hpP hfh rfl (fun hb =>
          detMonoEx (addU32Len_det 0x10#8 (o + 32) (m0 (pP + 1)) pm.2 L1 hb fp hp m0 s1 q0 bs hw hu2_pm hfh
            (fits_64 hw (by unfold encParamsRaw at hpm_le; rw [List.length_append] at hpm_le; omega)))
            (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨s1, keepScr_update s slotTmp pP (by decide), hj,
              by simpa [encParamsRaw, L1] using hF⟩)))))

private theorem addOptParamsLen_det (tag : BitVec 8) (o pOpt acc : Nat)
    (hb : BlockAt p o (addOptParamsLen o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (cp? : Option ParamsData)
    (hw : 64 ≤ w) (hcp : OptAt (ParamsAt hp m0) hp m0 pOpt cp?)
    (hfh : Fits w (hp + 12)) (hfF : Fits w (acc + (encOptParams tag cp?).length)) :
    ∃ g, DetB (spec := spec) w M p o 66
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt ∧ c.data.regs xF = acc) g
      (fun _ c' => ∃ s', KeepScr 8 s s' ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = acc + (encOptParams tag cp?).length) 160 := by
  refine jWhenZero (lb := 63) (t := 160) u1 u4 _ hb (v := pOpt) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨s', hk, hj, hF⟩ => ⟨s', hk, joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun hp0 => ⟨by omega, fun _ hj hF => by
      cases cp? with
      | none => exact ⟨s, keepScr_refl 8 s, hj, by simpa [encOptParams] using hF⟩
      | some _ => exact absurd hp0 (by have := hcp.1; omega)⟩)
    (fun hpne hbB => ⟨?_, by omega⟩)
  cases cp? with
  | none => exact absurd hcp hpne
  | some pm =>
    obtain ⟨_, hp_lt, hpm⟩ := hcp
    have hlen_eq := encOptParams_len_eq tag hpm.2.1.2.1 hpm.2.2.2.1
    simp only [List.append_assoc] at hbB
    obtain ⟨hbW, hbR1⟩ := blkSplit (oB := o + 5) hbB (by simp)
    let s1 := Function.update s slotDirPtr acc
    have hk1 : KeepScr 8 s s1 := keepScr_update s slotDirPtr acc (by decide)
    have dW := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt ∧ c.data.regs xF = acc)
      (Post := fun c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs u1 = pOpt)
      (wrScr_det slotDirPtr xF (o + 2) hbW fp hp m0 s q0 bs hw hfh (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hu1, hF⟩ ⟨hj, hr⟩ =>
        ⟨by simpa [s1, hF] using hj, by rw [hr u1 (by decide), hu1]⟩)
    refine jSeq dW (jPreS0 hbR1 hp_lt fun hb => ?_)
    obtain ⟨hbP, hbR2⟩ := blkSplit (oB := o + 59) hb (by simp)
    refine jSeqKeep (paramsRawLen_det (o + 6) (m0 pOpt) hbP fp hp m0 s1 q0 bs pm hw hpm hfh)
      (fun s2 hk2 => ?_)
    obtain ⟨hbRd, hbAdd⟩ := blkSplit (oB := o + 62) hbR2 (by simp)
    have dRd := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => JoinSt w fp hp m0 s2 q0 bs c ∧ c.data.regs xF = (encParamsRaw pm).length)
      (Post := fun c' => JoinSt w fp hp m0 s2 q0 bs c' ∧ c'.data.regs u3 = acc ∧ c'.data.regs xF = (encParamsRaw pm).length)
      (rdScr_det slotDirPtr u3 (o + 59) hbRd fp hp m0 s2 q0 bs hw hfh (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hF⟩ ⟨hj, hu3, hr⟩ =>
        ⟨hj, by rw [hu3, hk2 slotDirPtr (by decide)]; simp [s1],
         by rw [hr xF (by decide) (by decide), hF]⟩)
    have dAdd : ∃ g, DetB (spec := spec) w M p (o + 62) 3
        (fun c => JoinSt w fp hp m0 s2 q0 bs c ∧ c.data.regs u3 = acc ∧ c.data.regs xF = (encParamsRaw pm).length) g
        (fun _ c' => ∃ s', KeepScr 8 s s' ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
          c'.data.regs xF = acc + (encOptParams tag (some pm)).length) 3 :=
      ⟨execs [.const u5 2, .bin .add xF xF u5, .bin .add xF xF u3],
       (det_straight [.const u5 2, .bin .add xF xF u5, .bin .add xF xF u3] (o + 62) hbAdd).mono'
         (fun _ ⟨_, hu3, hF⟩ => by
           det_simp [hu3, hF]; exact ⟨fits_64 hw (by decide), fits_mono hfF (by omega), fits_mono hfF (by omega)⟩)
         (fun c _ ⟨hc, hu3, hF⟩ _ => ⟨s2, keepScr_trans hk1 (keepScr_mono (by decide) hk2),
           joinSt_regOnly hc (by rfl), by det_simp [hu3, hF]; rw [hlen_eq]; omega⟩) le_rfl⟩
    exact detSeqEx dRd dAdd rfl rfl (by omega)

private theorem dirRawLen_det (o pDir hb0 : Nat) (hb : BlockAt p o (dirRawLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (d : DirData) (hw : 64 ≤ w) (hd : DirAt w hb0 hp m0 pDir d)
    (hfh : Fits w (hp + 12)) (hfD : Fits w (dirExtra d)) :
    let s' := Function.update s slotDirPtr pDir
    ∃ g, DetB (spec := spec) w M p o 107
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pDir) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs xF = (encDirRaw d).length) 320 := by
  intro s'; have hd_le := encDirRaw_len_le hd
  obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTail⟩ := hd
  have hb' : BlockAt p o (wrScr slotDirPtr u1 ++ ([.const xF 0] ++
      (step0 ++ (addU32Len (o + 5) ++ (rdScr slotDirPtr u1 ++ (step1 ++ (step0 ++ (addBytesLen (o + 33) ++
        (rdScr slotDirPtr u1 ++ (step1 ++ (step1 ++ addPrevLen (o + 69)))))))))))) := by
    unfold dirRawLen at hb; simpa only [List.append_assoc] using hb
  let L1 := (encU32Field 0x08#8 d.1).length
  let L2 := L1 + (encBytesField 0x12#8 d.2.1).length
  have hraw : (encDirRaw d).length = L2 + (encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)).length := by
    simp [encDirRaw, L2, L1, Nat.add_assoc]
  exact jPreWrInit0 slotDirPtr hb' hw hfh (fun hb =>
    jPreS0F hb (by omega) (fun hb => by
      obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 26) hb (by simp)
      refine jSeq (addU32Len_det 0x08#8 (o + 5) (m0 pDir) d.1 0 hb1 fp hp m0 s' q0 bs hw huCtr hfh
        (fits_mono hfD (by omega))) ?_
      exact jPreRdF slotDirPtr hbR1 hw hfh (by simp [s']) (by omega : 0 + L1 = L1) (fun hb =>
        jPreS1F hb hw hp0 hfh hm1 (fun hb =>
          jPreS0F hb (by omega) (fun hb => by
            obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 60) hb (by simp)
            refine jSeq (addBytesLen_det 0x12#8 (o + 33) (m0 p1) hb0 L1 hb2 fp hp m0 s' q0 bs d.2.1
              hw hNext (fits_mono hfD (by omega))) ?_
            exact jPreRdF slotDirPtr hbR2 hw hfh (by simp [s']) rfl (fun hb =>
              jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                  detMonoEx (addPrevLen_det (o + 69) p2 hb0 L2 hb fp hp m0 s' q0 bs d.2.2.2 d.2.2.1
                    hw hp2 hEnt hTail hfh (fits_mono hfD (by simp only [dirExtra]; omega))
                    (fits_mono hfD (by omega)))
                    (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨hj, by rwa [hraw]⟩)))))))))

private theorem addOptDirLen_det (tag : BitVec 8) (o pOpt hb0 acc : Nat)
    (hb : BlockAt p o (addOptDirLen o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (d? : Option DirData)
    (hw : 64 ≤ w) (hd : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?)
    (hfh : Fits w (hp + 12)) (hfD : Fits w (optDirExtra d?))
    (hfF : Fits w (acc + (encOptDir tag d?).length)) :
    ∃ g, DetB (spec := spec) w M p o 137
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt ∧ c.data.regs xF = acc) g
      (fun _ c' => ∃ s', KeepScr 8 s s' ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = acc + (encOptDir tag d?).length) 420 := by
  refine jWhenZero (lb := 134) (t := 420) u1 u4 _ hb (v := pOpt) (P := fun c => c.data.regs xF = acc) hw
    (by decide) (by decide) (fun _ h => by det_simp [h]) (fun _ _ h => h)
    (fun c pc' ⟨s', hk, hj, hF⟩ => ⟨s', hk, joinSt_goto c pc' hj, hF⟩) (by simp) rfl
    (fun hp0 => ⟨by omega, fun _ hj hF => by
      cases d? with
      | none => exact ⟨s, keepScr_refl 8 s, hj, by simpa [encOptDir] using hF⟩
      | some _ => exact absurd hp0 (by have := hd.1; omega)⟩)
    (fun hpne hbB => ⟨?_, by omega⟩)
  cases d? with
  | none => exact absurd hd hpne
  | some d =>
    obtain ⟨_, hp_lt, hDir⟩ := hd
    let rawL := (encDirRaw d).length
    have hlen_eq : (encOptDir tag (some d)).length = 1 + (leb (rawL % 2 ^ 64)).length + rawL := by
      simp [encOptDir, encSubMsg, rawL]; omega
    simp only [List.append_assoc] at hbB
    obtain ⟨hbW, hbR1⟩ := blkSplit (oB := o + 5) hbB (by simp)
    let s1 := Function.update s slotTmp acc
    let s2 := Function.update s1 slotDirPtr (m0 pOpt)
    have hk : KeepScr 8 s s2 := keepScr_trans (keepScr_update _ slotTmp _ (by decide))
      (keepScr_update _ slotDirPtr _ (by decide))
    have dW := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt ∧ c.data.regs xF = acc)
      (Post := fun c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs u1 = pOpt)
      (wrScr_det slotTmp xF (o + 2) hbW fp hp m0 s q0 bs hw hfh (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hu1, hF⟩ ⟨hj, hr⟩ =>
        ⟨by simpa [s1, hF] using hj, by rw [hr u1 (by decide), hu1]⟩)
    refine jSeq dW (jPreS0 hbR1 hp_lt fun hb => ?_)
    obtain ⟨hbD, hbSub⟩ := blkSplit (oB := o + 113) hb (by simp)
    refine jSeq (dirRawLen_det (o + 6) (m0 pOpt) hb0 hbD fp hp m0 s1 q0 bs d hw hDir hfh
      (by simpa [optDirExtra] using hfD)) ?_
    exact detMonoEx (addSubLenFromScr_det slotTmp (o + 113) rawL acc
      (by simpa only [List.append_assoc, Nat.add_assoc] using hbSub) fp hp m0 s2 q0 bs hw hfh
      (by simp [s2, s1, slotDirPtr, slotTmp]) (by rwa [← hlen_eq]))
      (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨s2, hk, hj, by rwa [hlen_eq]⟩) (by omega)

private theorem linkRawLen_det (o pLk hb0 : Nat) (hb : BlockAt p o (linkRawLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (lk : LinkData) (hw : 64 ≤ w) (hlk : LinkAt w hb0 hp m0 pLk lk)
    (hfh : Fits w (hp + 12)) (hfLk : Fits w (linkExtra lk)) :
    ∃ g, DetB (spec := spec) w M p o 285
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pLk) g
      (fun _ c' => ∃ s', KeepScr 7 s s' ∧ s' slotLinkPtr = pLk ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = (encLinkRaw lk).length) 860 := by
  have hlk_le := (encLinkRaw_len_le hlk).2; obtain ⟨hpLk, hs1_opt, hs2_opt⟩ := hlk
  have hb' : BlockAt p o (wrScr slotLinkPtr u1 ++ ([.const xF 0] ++
      (step0 ++ (addOptDirLen (o + 5) ++ (rdScr slotLinkPtr u1 ++ (step1 ++ addOptDirLen (o + 148))))))) := by
    unfold linkRawLen at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotLinkPtr pLk
  have hk1 : KeepScr 7 s s1 := keepScr_update s slotLinkPtr pLk (by decide)
  let L1 := (encOptDir 0x0a#8 lk.1).length
  exact jPreWrInit0 slotLinkPtr hb' hw hfh (fun hb =>
    jPreS0F hb (by omega) (fun hb => by
      obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 142) hb (by simp)
      refine jSeqKeep (addOptDirLen_det 0x0a#8 (o + 5) (m0 pLk) hb0 0 hb1 fp hp m0 s1 q0 bs lk.1 hw
        hs1_opt hfh (fits_mono hfLk (by simp only [linkExtra]; omega))
        (fits_mono hfLk (by simp only [encLinkRaw, List.length_append] at hlk_le; omega)))
        (fun s2 hk2 => ?_)
      have hs2 : s2 slotLinkPtr = pLk := by rw [hk2 slotLinkPtr (by decide)]; simp [s1]
      exact jPreRdF slotLinkPtr hbR hw hfh hs2 (by omega : 0 + L1 = L1) (fun hb =>
        jPreS1F hb hw hpLk hfh rfl (fun hb =>
          detMonoEx (addOptDirLen_det 0x12#8 (o + 148) (m0 (pLk + 1)) hb0 L1 hb fp hp m0 s2 q0 bs lk.2 hw
            hs2_opt hfh (fits_mono hfLk (by simp only [linkExtra]; omega))
            (fits_mono hfLk (by simp only [encLinkRaw, List.length_append] at hlk_le; omega)))
            (fun _ h => h) (fun _ _ _ ⟨s3, hk3, hj, hF⟩ =>
              ⟨s3, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2) (keepScr_mono (by decide) hk3)),
               by rw [hk3 slotLinkPtr (by decide), hs2], hj, by simpa [encLinkRaw, L1] using hF⟩)))))

/-- Shared list-loop initializer (`entInit` / `emitLinksInit`, and suffix of `linksLenInit`):
`[.load xS u1] ++ wrScr slotRem xS ++ step1 ++ wrScr slotCell u1 ++ [.const xE 0]`. -/
private theorem listInit_det (slotRem slotCell : Fin 12) (o pL N : Nat)
    (hb : BlockAt p o ([.load xS u1] ++ (wrScr slotRem xS ++ (step1 ++ (wrScr slotCell u1 ++ [.const xE 0])))))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hpL : pL + 1 < hp) (hmL : m0 pL = N) (hfh : Fits w (hp + 12)) :
    let s' := Function.update (Function.update s slotRem N) slotCell (m0 (pL + 1))
    ∃ g, DetB (spec := spec) w M p o 11
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pL) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs xS = N ∧ c'.data.regs xE = 0) 11 := by
  intro s'
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 1) hb (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 4) hbR1 (by simp)
  obtain ⟨hb3, hbR3⟩ := blkSplit (oB := o + 7) hbR2 (by simp)
  obtain ⟨hb4, hb5⟩ := blkSplit (oB := o + 10) hbR3 (by simp)
  let sa := Function.update s slotRem N
  have d1 : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pL) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = pL ∧ c'.data.regs xS = N) 1 :=
    ⟨execs [.load xS u1], (det_straight [.load xS u1] o hb1).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hu1],
        by det_simp [hu1, joinSt_mem_lt hc (by omega : pL < hp), hmL]⟩) le_rfl⟩
  have d2 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pL ∧ c.data.regs xS = N)
    (Post := fun c' => JoinSt w fp hp m0 sa q0 bs c' ∧ c'.data.regs u1 = pL ∧ c'.data.regs xS = N)
    (wrScr_det slotRem xS (o + 1) hb2 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu1, hS⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [sa, hS] using hj, by rw [hr u1 (by decide), hu1], by rw [hr xS (by decide), hS]⟩)
  have d3 : ∃ g, DetB (spec := spec) w M p (o + 4) 3
      (fun c => JoinSt w fp hp m0 sa q0 bs c ∧ c.data.regs u1 = pL ∧ c.data.regs xS = N) g
      (fun _ c' => JoinSt w fp hp m0 sa q0 bs c' ∧ c'.data.regs u1 = m0 (pL + 1) ∧ c'.data.regs xS = N) 3 :=
    ⟨execs step1, (det_straight step1 (o + 4) hb3).mono'
      (fun _ ⟨_, hu1, _⟩ => by det_simp [step1, hu1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hc, hu1, hS⟩ _ => ⟨joinSt_regOnly hc (by rfl),
        by det_simp [step1, hu1, joinSt_mem_lt hc hpL], by det_simp [step1, hS]⟩) le_rfl⟩
  have d4 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 sa q0 bs c ∧ c.data.regs u1 = m0 (pL + 1) ∧ c.data.regs xS = N)
    (Post := fun c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs xS = N)
    (wrScr_det slotCell u1 (o + 7) hb4 fp hp m0 sa q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu1, hS⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [s', sa, hu1] using hj, by rw [hr xS (by decide), hS]⟩)
  have d5 : ∃ g, DetB (spec := spec) w M p (o + 10) 1
      (fun c => JoinSt w fp hp m0 s' q0 bs c ∧ c.data.regs xS = N) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs xS = N ∧ c'.data.regs xE = 0) 1 :=
    ⟨execs [.const xE 0], (det_straight [.const xE 0] (o + 10) hb5).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hc, hS⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hS], by det_simp []⟩) le_rfl⟩
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl le_rfl) d4 rfl rfl le_rfl) d5

/-- Shared list-cell pop (`linksLenStepPre` & prefix of `entStepPre`):
advances `slotCell` to `m0 (cell + 1)`, decrements `slotRem` from `k + 1` to `k`, leaves `u2 = m0 cell`. -/
private theorem listPop_det (slotCell slotRem : Fin 12) (hne : slotCell ≠ slotRem) (o cell k : Nat)
    (hb : BlockAt p o (rdScr slotCell u1 ++ ([.load u2 u1] ++ (step1 ++ (wrScr slotCell u1 ++
      (rdScr slotRem u3 ++ ([.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotRem u3)))))))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hcell : cell + 1 < hp) (hfh : Fits w (hp + 12)) (hfk : Fits w (k + 1))
    (hs_cell : s slotCell = cell) (hs_rem : s slotRem = k + 1) :
    let s' := Function.update (Function.update s slotCell (m0 (cell + 1))) slotRem k
    ∃ g, DetB (spec := spec) w M p o 18 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u2 = m0 cell) 18 := by
  intro s'
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 3) hb (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 4) hbR1 (by simp)
  obtain ⟨hb3, hbR3⟩ := blkSplit (oB := o + 7) hbR2 (by simp)
  obtain ⟨hb4, hbR4⟩ := blkSplit (oB := o + 10) hbR3 (by simp)
  obtain ⟨hb5, hbR5⟩ := blkSplit (oB := o + 13) hbR4 (by simp)
  obtain ⟨hb6, hb7⟩ := blkSplit (oB := o + 15) hbR5 (by simp)
  let s1 := Function.update s slotCell (m0 (cell + 1))
  have hs1_rem : s1 slotRem = k + 1 := by dsimp only [s1]; rw [Function.update_of_ne hne.symm]; exact hs_rem
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = cell)
    (rdScr_det slotCell u1 o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h) (fun _ _ _ ⟨hj, hu1, _⟩ => ⟨hj, hu1.trans hs_cell⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 3) 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = cell) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = cell ∧ c'.data.regs u2 = m0 cell) 1 :=
    ⟨execs [.load u2 u1], (det_straight [.load u2 u1] (o + 3) hb2).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hu1⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hu1],
        by det_simp [hu1, joinSt_mem_lt hc (by omega : cell < hp)]⟩) le_rfl⟩
  have d3 : ∃ g, DetB (spec := spec) w M p (o + 4) 3
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = cell ∧ c.data.regs u2 = m0 cell) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u1 = m0 (cell + 1) ∧ c'.data.regs u2 = m0 cell) 3 :=
    ⟨execs step1, (det_straight step1 (o + 4) hb3).mono'
      (fun _ ⟨_, hu1, _⟩ => by det_simp [step1, hu1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hc, hu1, hu2⟩ _ => ⟨joinSt_regOnly hc (by rfl),
        by det_simp [step1, hu1, joinSt_mem_lt hc hcell], by det_simp [step1, hu2]⟩) le_rfl⟩
  have d4 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = m0 (cell + 1) ∧ c.data.regs u2 = m0 cell)
    (Post := fun c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs u2 = m0 cell)
    (wrScr_det slotCell u1 (o + 7) hb4 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu1, hu2⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [s1, hu1] using hj, by rw [hr u2 (by decide), hu2]⟩)
  have d5 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s1 q0 bs c ∧ c.data.regs u2 = m0 cell)
    (Post := fun c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs u2 = m0 cell ∧ c'.data.regs u3 = k + 1)
    (rdScr_det slotRem u3 (o + 10) hb5 fp hp m0 s1 q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu2⟩ ⟨hj, hu3, hr⟩ =>
      ⟨hj, by rw [hr u2 (by decide) (by decide), hu2], hu3.trans hs1_rem⟩)
  have d6 : ∃ g, DetB (spec := spec) w M p (o + 13) 2
      (fun c => JoinSt w fp hp m0 s1 q0 bs c ∧ c.data.regs u2 = m0 cell ∧ c.data.regs u3 = k + 1) g
      (fun _ c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs u2 = m0 cell ∧ c'.data.regs u3 = k) 2 :=
    ⟨execs [.const u5 1, .bin .sub u3 u3 u5], (det_straight [.const u5 1, .bin .sub u3 u3 u5] (o + 13) hb6).mono'
      (fun _ ⟨_, _, hu3⟩ => by det_simp [hu3]; exact ⟨fits_64 hw (by decide), fits_mono hfk (by omega)⟩)
      (fun c _ ⟨hc, hu2, hu3⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hu2], by det_simp [hu3]; omega⟩) le_rfl⟩
  have d7 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s1 q0 bs c ∧ c.data.regs u2 = m0 cell ∧ c.data.regs u3 = k)
    (Post := fun c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u2 = m0 cell)
    (wrScr_det slotRem u3 (o + 15) hb7 fp hp m0 s1 q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu2, hu3⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [s', s1, hu3] using hj, by rw [hr u2 (by decide), hu2]⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx d1 d2) d3) d4) d5) d6) d7

/-- Shared loop-tail reload: `rdScr slotRem xS ++ [.const xE 0]`. -/
private theorem jReloadRem {o : Nat} (slotRem : Fin 12) {fp hp k q0 : Nat}
    {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    (hb : BlockAt p o (rdScr slotRem xS ++ [.const xE 0]))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 12)) (hs : s slotRem = k) :
    ∃ g, DetB (spec := spec) w M p o 4 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xS = k ∧ c'.data.regs xE = 0) 4 := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xS = k)
    (rdScr_det slotRem xS o hb1 fp hp m0 s q0 bs hw hfh (by decide))
    (fun _ h => h) (fun _ _ _ ⟨hj, hS, _⟩ => ⟨hj, hS.trans hs⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 3) 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xS = k) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xS = k ∧ c'.data.regs xE = 0) 1 :=
    ⟨execs [.const xE 0], (det_straight [.const xE 0] (o + 3) hb2).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hc, hS⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hS], by det_simp []⟩) le_rfl⟩
  exact detSeqEx d1 d2

private theorem linksLenStepPre_det (o cell k : Nat) (hb : BlockAt p o linksLenStepPre)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hcell : cell + 1 < hp) (hfh : Fits w (hp + 12)) (hfk : Fits w (k + 1))
    (hs_cell : s slotLinkCell = cell) (hs_rem : s slotLinkRem = k + 1) :
    let s' := Function.update (Function.update s slotLinkCell (m0 (cell + 1))) slotLinkRem k
    ∃ g, DetB (spec := spec) w M p o 19 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u1 = m0 cell) 19 := by
  intro s'
  have hb' : BlockAt p o ((rdScr slotLinkCell u1 ++ ([.load u2 u1] ++ (step1 ++ (wrScr slotLinkCell u1 ++
      (rdScr slotLinkRem u3 ++ ([.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotLinkRem u3)))))) ++
      [.copy u1 u2]) := by unfold linksLenStepPre at hb; simpa only [List.append_assoc] using hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 18) hb' (by simp)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 18) 1
      (fun c => JoinSt w fp hp m0 s' q0 bs c ∧ c.data.regs u2 = m0 cell) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u1 = m0 cell) 1 :=
    ⟨execs [.copy u1 u2], (det_straight [.copy u1 u2] (o + 18) hb2).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hu2⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hu2]⟩) le_rfl⟩
  exact detSeqEx (listPop_det slotLinkCell slotLinkRem (by decide) o cell k hb1 fp hp m0 s q0 bs
    hw hcell hfh hfk hs_cell hs_rem) d2

@[expose] def LinksLenInv (w fp hp pLks acc : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (lks : List LinkData) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let N := lks.length
  ∃ s, JoinSt w fp hp m0 s q0 bs c ∧ KeepScr 4 s0 s ∧ k ≤ N ∧
    s slotChAcc = acc + (encLinks (lks.take (N - k))).length ∧
    s slotLinkRem = k ∧ s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) (N - k) ∧
    c.data.regs xS = k ∧ c.data.regs xE = 0

private theorem linksLenLoop_det (o pLks hb0 acc : Nat) (hb : BlockAt p o (linksLenLoop o))
    (fp hp : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (lks : List LinkData) (hw : 64 ≤ w)
    (hlks : ListAt (LinkAt w hb0 hp m0) w hp m0 pLks lks)
    (hfh : Fits w (hp + 12))
    (hfLks : ∀ j (hj : j < lks.length), Fits w (linkExtra lks[j]))
    (hfF : Fits w (acc + (encLinks lks).length)) :
    ∃ g, DetB (spec := spec) w M p o 353
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pLks ∧ c.data.regs xF = acc) g
      (fun _ c' => ∃ s', KeepScr 4 s0 s' ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = acc + (encLinks lks).length) (1000 * lks.length + 30) := by
  obtain ⟨hpLks, hmLks, hfN, hcells⟩ := hlks; let N := lks.length
  unfold linksLenLoop at hb; simp only [List.append_assoc] at hb
  obtain ⟨hbI, hbR1⟩ := blkSplit (oB := o + 14) hb (by simp)
  obtain ⟨hbW, hbEnd⟩ := blkSplit (oB := o + 350) hbR1 (by simp)
  have hInit : ∃ g, DetB (spec := spec) w M p o 14
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pLks ∧ c.data.regs xF = acc) g
      (fun _ c' => LinksLenInv w fp hp pLks acc m0 s0 q0 bs lks N c') 14 := by
    have hbI' : BlockAt p o (wrScr slotChAcc xF ++
        ([.load xS u1] ++ (wrScr slotLinkRem xS ++ (step1 ++ (wrScr slotLinkCell u1 ++ [.const xE 0]))))) := by
      unfold linksLenInit at hbI; simpa only [List.append_assoc] using hbI
    obtain ⟨hbW0, hbLi⟩ := blkSplit (oB := o + 3) hbI' (by simp)
    let sa := Function.update s0 slotChAcc acc
    have d0 := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pLks ∧ c.data.regs xF = acc)
      (Post := fun c' => JoinSt w fp hp m0 sa q0 bs c' ∧ c'.data.regs u1 = pLks)
      (wrScr_det slotChAcc xF o hbW0 fp hp m0 s0 q0 bs hw hfh (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hu1, hF⟩ ⟨hj, hr⟩ =>
        ⟨by simpa [sa, hF] using hj, by rw [hr u1 (by decide), hu1]⟩)
    exact detSeqEx d0 (detMonoEx (listInit_det slotLinkRem slotLinkCell (o + 3) pLks N hbLi fp hp m0 sa q0 bs
      hw hpLks hmLks hfh) (fun _ h => h) (fun _ _ _ ⟨hj, hS, hE⟩ =>
      ⟨_, hj, keepScr_trans (keepScr_update _ slotChAcc _ (by decide))
        (keepScr_trans (keepScr_update _ slotLinkRem _ (by decide)) (keepScr_update _ slotLinkCell _ (by decide))),
       le_rfl, by simp [sa, N, encLinks, slotLinkCell, slotLinkRem, slotChAcc],
       by simp [slotLinkCell, slotLinkRem], by simp [N, cellPtr, slotLinkCell], hS, hE⟩))
  let oL := o + 14
  obtain ⟨hbr, hbody, hjmp⟩ := loopParts 334 hbW
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oL + 1) 334
      (LinksLenInv w fp hp pLks acc m0 s0 q0 bs lks (k + 1)) fn
      (fun _ c' => LinksLenInv w fp hp pLks acc m0 s0 q0 bs lks k c') 980 := fun k => by
    by_cases hk : k < N
    swap
    · exact detVacEx fun _ ⟨_, _, _, hk', _⟩ => by omega
    let d := N - (k + 1)
    have hd_lt : d < lks.length := by omega
    have hd1 : d + 1 = N - k := by omega
    obtain ⟨hcell_lt, hlk_d⟩ := hcells d hd_lt
    let acc_d := acc + (encLinks (lks.take d)).length
    let rawL := (encLinkRaw lks[d]).length
    have hacc_next : acc + (encLinks (lks.take (N - k))).length =
        acc_d + (1 + (leb (rawL % 2 ^ 64)).length + rawL) := by
      rw [← hd1, encLinks_take_succ lks hd_lt, List.length_append]
      simp only [acc_d, rawL, encSubMsg, List.length_append, List.length_singleton]; omega
    have hsub_le : (encLinks (lks.take (N - k))).length ≤ (encLinks lks).length := by
      have hs : lks = lks.take (N - k) ++ lks.drop (N - k) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hs]
      simp only [encLinks, List.flatMap_append, List.length_append]
      exact Nat.le_add_right _ _
    refine jLift (fp := fp) (hp := hp) (m0 := m0) (q0 := q0) (bs := bs)
      (P := fun s c => KeepScr 4 s0 s ∧ k + 1 ≤ N ∧ s slotChAcc = acc_d ∧
        s slotLinkRem = k + 1 ∧ s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d ∧
        c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
      (Post := LinksLenInv w fp hp pLks acc m0 s0 q0 bs lks k) fun s => by
      by_cases hPs : KeepScr 4 s0 s ∧ s slotChAcc = acc_d ∧ s slotLinkRem = k + 1 ∧
          s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d
      swap
      · exact detVacEx fun _ ⟨_, hk0, _, h1, h2, h3, _⟩ => hPs ⟨hk0, h1, h2, h3⟩
      obtain ⟨hk0, hs_acc, hs_rem, hs_cell⟩ := hPs
      have hbB : BlockAt p (oL + 1) (linksLenStepPre ++ (linkRawLen (oL + 1 + 19) ++
          linksLenStepPost (oL + 1 + 304))) := by unfold linksLenBody at hbody; simpa only [List.append_assoc] using hbody
      obtain ⟨hbb1, hbR1⟩ := blkSplit (oB := oL + 1 + 19) hbB (by simp)
      obtain ⟨hbb2, hbPost⟩ := blkSplit (oB := oL + 1 + 304) hbR1 (by simp)
      let cell := cellPtr m0 (m0 (pLks + 1)) d
      let s1 := Function.update (Function.update s slotLinkCell (m0 (cell + 1))) slotLinkRem k
      have hk1 : KeepScr 4 s0 s1 := keepScr_trans hk0 (keepScr_trans
        (keepScr_update _ slotLinkCell _ (by decide)) (keepScr_update _ slotLinkRem _ (by decide)))
      have hs1_acc : s1 slotChAcc = acc_d := by
        simp only [s1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hs_acc
      have hs1_cell : s1 slotLinkCell = cellPtr m0 (m0 (pLks + 1)) (N - k) := by
        simp only [s1, Function.update_of_ne (by decide : slotLinkCell ≠ slotLinkRem), Function.update_self]
        rw [← hd1, cellPtr_succ_right]
      have dPre := detMonoEx (spec := spec) (M := M)
        (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ KeepScr 4 s0 s ∧ k + 1 ≤ N ∧ s slotChAcc = acc_d ∧
          s slotLinkRem = k + 1 ∧ s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d ∧
          c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
        (linksLenStepPre_det (oL + 1) cell k hbb1 fp hp m0 s q0 bs hw hcell_lt hfh
          (fits_mono hfN (by omega)) hs_cell hs_rem) (fun _ h => h.1) (fun _ _ _ h => h)
      have d12 := detSeqEx dPre (linkRawLen_det (oL + 1 + 19) (m0 cell) hb0 hbb2 fp hp m0 s1 q0 bs
        lks[d] hw hlk_d hfh (hfLks d hd_lt)) rfl rfl le_rfl
      refine jSeqKeepP (P1 := fun s2 => s2 slotLinkPtr = m0 cell) d12 (fun s2 hk2 _ => ?_)
      let oP := oL + 1 + 304
      have hbP : BlockAt p oP ((rdScr slotChAcc u3 ++ ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
          (m64Code ++ varLenCode (oP + 14)))) ++ (wrScr slotChAcc xF ++ (rdScr slotLinkRem xS ++ [.const xE 0]))) := by
        unfold linksLenStepPost at hbPost; simpa only [List.append_assoc] using hbPost
      obtain ⟨hpSub, hpR⟩ := blkSplit (oB := oP + 23) hbP (by simp)
      obtain ⟨hpWr, hpRel⟩ := blkSplit (oB := oP + 26) hpR (by simp)
      have dSub := addSubLenFromScr_det (spec := spec) (M := M) slotChAcc oP rawL acc_d hpSub fp hp m0 s2 q0 bs hw hfh
        (by rw [hk2 slotChAcc (by decide), hs1_acc]) (fits_mono hfF (by omega))
      let acc_next := acc + (encLinks (lks.take (N - k))).length
      let s3 := Function.update s2 slotChAcc acc_next
      have dWr := detLiftEx (spec := spec) (M := M)
        (Pre' := fun c => JoinSt w fp hp m0 s2 q0 bs c ∧ c.data.regs xF = acc_d + (1 + (leb (rawL % 2 ^ 64)).length + rawL))
        (Post := JoinSt w fp hp m0 s3 q0 bs)
        (wrScr_det slotChAcc xF (oP + 23) hpWr fp hp m0 s2 q0 bs hw hfh (by decide))
        (fun _ h => h.1) (fun _ _ ⟨_, hF⟩ ⟨hj, _⟩ => by simpa [s3, acc_next, hacc_next, hF] using hj)
      exact detSeqEx (detSeqEx dSub dWr)
        (detMonoEx (jReloadRem slotLinkRem hpRel hw hfh
          (by dsimp only [s3]; rw [Function.update_of_ne (by decide), hk2 slotLinkRem (by decide)]; simp [s1]))
          (fun _ h => h) (fun _ _ _ ⟨hj, hS, hE⟩ =>
            ⟨s3, hj, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2)
              (keepScr_update _ slotChAcc _ (by decide))), by omega, by simp [s3, acc_next, N],
             by dsimp only [s3]; rw [Function.update_of_ne (by decide), hk2 slotLinkRem (by decide)]; simp [s1],
             by dsimp only [s3]; rw [Function.update_of_ne (by decide), hk2 slotLinkCell (by decide), hs1_cell],
             hS, hE⟩)) rfl rfl (by omega)
  have hLoop := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 980) (.eq xS xE)
    (LinksLenInv w fp hp pLks acc m0 s0 q0 bs lks) (fun c => c.data.regs xS) hbr hjmp
    (fun _ c pc' ⟨s, hj, h1, h2, h3, h4, h5, hS, hE⟩ => ⟨s, joinSt_goto c pc' hj, h1, h2, h3, h4, h5, hS, hE⟩)
    (fun _ _ ⟨_, _, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨_, _, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ ⟨_, _, _, _, _, _, _, hS, _⟩ => hS) hBody N
  refine jSeqKeepP (P1 := fun s => s slotChAcc = acc + (encLinks lks).length)
    (detMonoEx (detSeqEx hInit hLoop rfl rfl le_rfl)
      (fun _ h => h) (fun _ _ _ ⟨s, hj, hk0, _, h1, _⟩ => ⟨s, hk0, by simpa [N] using h1, hj, trivial⟩)
      (by rw [loopT_const]))
    (fun s hk0 hAcc =>
      detMonoEx (detLiftEx (rdScr_det slotChAcc xF (o + 350) hbEnd fp hp m0 s q0 bs hw hfh (by decide))
        (fun _ h => h.1) (fun _ _ _ ⟨hj, hF, _⟩ => ⟨s, hk0, hj, hF.trans hAcc⟩))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)) (ht := by omega)

private theorem vnRawLen_det (o pVn hb0 : Nat) (hb : BlockAt p o (vnRawLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (vn : VnData) (hw : 64 ≤ w) (hvn : VnAt w hb0 hp m0 pVn vn)
    (hfh : Fits w (hp + 12)) (hfVn : Fits w (vnExtra (some vn))) :
    ∃ g, DetB (spec := spec) w M p o 189
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pVn) g
      (fun _ c' => ∃ s', KeepScr 3 s s' ∧ s' slotCur = pVn ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = (encVnRaw vn).length) 500 := by
  obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ := hvn
  have hvn_le : (encVnRaw vn).length ≤ vn.1.length + 48 := by
    have := encBytesField_len_le 0x0a#8 vn.1; have := encI32Field_len_le 0x10#8 hDir.2.1
    have := encI32Field_len_le 0x18#8 hMin.2.1
    have := encOptParams_len_le 0x22#8 vn.2.2.2 (fun pm hp' => by rw [hp'] at hCp; exact ⟨hCp.2.2.2.1.2.1, hCp.2.2.2.2.2.1⟩)
    simp only [encVnRaw, List.length_append] at *; omega
  have hb' : BlockAt p o (wrScr slotCur u1 ++ ([.const xF 0] ++
      (step0 ++ (addBytesLen (o + 5) ++
        (rdScr slotCur u1 ++ (step1 ++ (step0 ++ (addI32Len (o + 39) ++
          (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step0 ++ (addI32Len (o + 80) ++
            (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step1 ++ addOptParamsLen (o + 123)))))))))))))))))) := by
    unfold vnRawLen at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotCur pVn
  let L1 := (encBytesField 0x0a#8 vn.1).length
  let L2 := L1 + (encI32Field 0x10#8 vn.2.1).length
  let L3 := L2 + (encI32Field 0x18#8 vn.2.2.1).length
  have hraw : (encVnRaw vn).length = L3 + (encOptParams 0x22#8 vn.2.2.2).length := by
    simp [encVnRaw, L3, L2, L1, Nat.add_assoc]
  exact jPreWrInit0 slotCur hb' hw hfh (fun hb =>
    jPreS0F hb (by omega) (fun hb => by
      obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 32) hb (by simp)
      refine jSeq (addBytesLen_det 0x0a#8 (o + 5) (m0 pVn) hb0 0 hb1 fp hp m0 s1 q0 bs vn.1 hw hAuth
        (fits_mono hfVn (by simp only [vnExtra]; omega))) ?_
      exact jPreRdF slotCur hbR1 hw hfh (by simp [s1]) (by omega : 0 + L1 = L1) (fun hb =>
        jPreS1F hb hw hp0 hfh hm1 (fun hb =>
          jPreS0F hb (by omega) (fun hb => by
            obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 70) hb (by simp)
            refine jSeq (addI32Len_det 0x10#8 (o + 39) (m0 p1) vn.2.1 L1 hb2 fp hp m0 s1 q0 bs hw hDir hfh
              (fits_mono hfVn (by simp only [vnExtra]; omega))) ?_
            exact jPreRdF slotCur hbR2 hw hfh (by simp [s1]) rfl (fun hb =>
              jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                  jPreS0F hb (by omega) (fun hb => by
                    obtain ⟨hb3, hbR3⟩ := blkSplit (oB := o + 111) hb (by simp)
                    refine jSeq (addI32Len_det 0x18#8 (o + 80) (m0 p2) vn.2.2.1 L2 hb3 fp hp m0 s1 q0 bs hw hMin hfh
                      (fits_mono hfVn (by simp only [vnExtra]; omega))) ?_
                    exact jPreRdF slotCur hbR3 hw hfh (by simp [s1]) rfl (fun hb =>
                      jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                        jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                          jPreS1F hb hw hp2 hfh rfl (fun hb =>
                            detMonoEx (addOptParamsLen_det 0x22#8 (o + 123) (m0 (p2 + 1)) L3 hb fp hp m0 s1 q0 bs
                              vn.2.2.2 hw hCp hfh (fits_mono hfVn (by simp only [vnExtra]; omega)))
                              (fun _ h => h) (fun _ _ _ ⟨s2, hk2, hj, hF⟩ =>
                                ⟨s2, keepScr_trans (keepScr_update _ slotCur _ (by decide)) (keepScr_mono (by decide) hk2),
                                 by rw [hk2 slotCur (by decide)]; simp [s1], hj, by rwa [hraw]⟩))))))))))))))

private theorem chRawLen_det (o pCh hb0 : Nat) (hb : BlockAt p o (chRawLen o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (ch : ChainData) (hw : 64 ≤ w) (hch : ChainAt w hb0 hp m0 pCh ch)
    (hfh : Fits w (hp + 12)) (hfCh : Fits w (chExtra (some ch))) :
    ∃ g, DetB (spec := spec) w M p o 594
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pCh) g
      (fun _ c' => ∃ s', KeepScr 3 s s' ∧ s' slotCur = pCh ∧ JoinSt w fp hp m0 s' q0 bs c' ∧
        c'.data.regs xF = (encChainRaw ch).length) (1000 * ch.2.2.1.length + 720) := by
  obtain ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ := hch
  have hlks_bnd : 9 * (encLinks ch.2.2.1).length ≤ (ch.2.2.1.map linkExtra).sum := by
    have hall : ∀ k (hk : k < ch.2.2.1.length),
        9 * (encSubMsg 0x1a#8 (encLinkRaw ch.2.2.1[k])).length ≤ linkExtra ch.2.2.1[k] :=
      fun k hk => (encLinkRaw_len_le (hLks.2.2.2 k hk).2).1
    clear hLks hDir hCe hNr hSe hCp hfCh; revert hall
    induction ch.2.2.1 with
    | nil => intro _; simp [encLinks]
    | cons lk tl ih =>
      intro hall; have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero] at h0
      have ih' := ih (fun k hk => hall (k + 1) (by simp only [List.length_cons]; omega))
      simp only [encLinks, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at *; omega
  have hch_le : 9 * (encChainRaw ch).length + 100 ≤ chExtra (some ch) := by
    have := encI32Field_len_le 0x08#8 hDir.2.1; have := encU64Field_len_le 0x10#8 hCe.2.1
    have := encBytesField_len_le 0x22#8 ch.2.2.2.1; have := encU64Field_len_le 0x28#8 hSe.2.1
    have := encOptParams_len_le 0x32#8 ch.2.2.2.2.2 (fun pm hp' => by rw [hp'] at hCp; exact ⟨hCp.2.2.2.1.2.1, hCp.2.2.2.2.2.1⟩)
    simp only [encChainRaw, List.length_append, chExtra] at *; omega
  have hf_lks : ∀ j (hj : j < ch.2.2.1.length), Fits w (linkExtra ch.2.2.1[j]) := fun j hj =>
    fits_mono hfCh (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := linkExtra) (List.getElem_mem hj)); simp only [chExtra]; omega)
  have hb' : BlockAt p o (wrScr slotCur u1 ++ ([.const xF 0] ++
      (step0 ++ (addI32Len (o + 5) ++
        (rdScr slotCur u1 ++ (step1 ++ (step0 ++ (addU64Len (o + 43) ++
          (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step0 ++ (linksLenLoop (o + 77) ++
            (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step1 ++ (step0 ++ (addBytesLen (o + 443) ++
              (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step1 ++ (step1 ++ (step0 ++ (addU64Len (o + 486) ++
                (rdScr slotCur u1 ++ (step1 ++ (step1 ++ (step1 ++ (step1 ++ (step1 ++
                  addOptParamsLen (o + 528))))))))))))))))))))))))))))))))) := by
    unfold chRawLen at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotCur pCh
  have hk1 : KeepScr 3 s s1 := keepScr_update s slotCur pCh (by decide)
  let L1 := (encI32Field 0x08#8 ch.1).length
  let L2 := L1 + (encU64Field 0x10#8 ch.2.1).length
  let L3 := L2 + (encLinks ch.2.2.1).length
  let L4 := L3 + (encBytesField 0x22#8 ch.2.2.2.1).length
  let L5 := L4 + (encU64Field 0x28#8 ch.2.2.2.2.1).length
  have hraw : (encChainRaw ch).length = L5 + (encOptParams 0x32#8 ch.2.2.2.2.2).length := by
    simp [encChainRaw, L5, L4, L3, L2, L1, Nat.add_assoc]
  exact jPreWrInit0 slotCur hb' hw hfh (fun hb =>
    jPreS0F hb (by omega) (fun hb => by
      obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 36) hb (by simp)
      refine jSeq (addI32Len_det 0x08#8 (o + 5) (m0 pCh) ch.1 0 hb1 fp hp m0 s1 q0 bs hw hDir hfh
        (fits_mono hfCh (by omega))) ?_
      exact jPreRdF slotCur hbR1 hw hfh (by simp [s1]) (by omega : 0 + L1 = L1) (fun hb =>
        jPreS1F hb hw hp0 hfh hm1 (fun hb =>
          jPreS0F hb (by omega) (fun hb => by
            obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 67) hb (by simp)
            refine jSeq (addU64Len_det 0x10#8 (o + 43) (m0 p1) ch.2.1 L1 hb2 fp hp m0 s1 q0 bs hw hCe hfh
              (fits_mono hfCh (by omega))) ?_
            exact jPreRdF slotCur hbR2 hw hfh (by simp [s1]) rfl (fun hb =>
              jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                  jPreS0F hb (by omega) (fun hb => by
                    obtain ⟨hb3, hbR3⟩ := blkSplit (oB := o + 430) hb (by simp)
                    refine jSeqKeep (linksLenLoop_det (o + 77) (m0 p2) hb0 L2 hb3 fp hp m0 s1 q0 bs
                      ch.2.2.1 hw hLks hfh hf_lks (fits_mono hfCh (by omega))) (fun s2 hk2 => ?_)
                    have hs2 : s2 slotCur = pCh := by rw [hk2 slotCur (by decide)]; simp [s1]
                    refine detMonoEx (t := 460) ?_ (fun _ h => h) (fun _ _ _ h => h) (by omega)
                    exact jPreRdF slotCur hbR3 hw hfh hs2 rfl (fun hb =>
                      jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                        jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                          jPreS1F hb hw hp2 hfh hm3 (fun hb =>
                            jPreS0F hb (by omega) (fun hb => by
                              obtain ⟨hb4, hbR4⟩ := blkSplit (oB := o + 470) hb (by simp)
                              refine jSeq (addBytesLen_det 0x22#8 (o + 443) (m0 p3) hb0 L3 hb4 fp hp m0 s2 q0 bs
                                ch.2.2.2.1 hw hNr (fits_mono hfCh (by omega))) ?_
                              exact jPreRdF slotCur hbR4 hw hfh hs2 rfl (fun hb =>
                                jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                                  jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                                    jPreS1F hb hw hp2 hfh hm3 (fun hb =>
                                      jPreS1F hb hw hp3 hfh hm4 (fun hb =>
                                        jPreS0F hb (by omega) (fun hb => by
                                          obtain ⟨hb5, hbR5⟩ := blkSplit (oB := o + 510) hb (by simp)
                                          refine jSeq (addU64Len_det 0x28#8 (o + 486) (m0 p4) ch.2.2.2.2.1 L4 hb5
                                            fp hp m0 s2 q0 bs hw hSe hfh (fits_mono hfCh (by omega))) ?_
                                          exact jPreRdF slotCur hbR5 hw hfh hs2 rfl (fun hb =>
                                            jPreS1F hb hw hp0 hfh hm1 (fun hb =>
                                              jPreS1F hb hw hp1 hfh hm2 (fun hb =>
                                                jPreS1F hb hw hp2 hfh hm3 (fun hb =>
                                                  jPreS1F hb hw hp3 hfh hm4 (fun hb =>
                                                    jPreS1F hb hw hp4 hfh rfl (fun hb =>
                                                      detMonoEx (addOptParamsLen_det 0x32#8 (o + 528) (m0 (p4 + 1)) L5 hb
                                                        fp hp m0 s2 q0 bs ch.2.2.2.2.2 hw hCp hfh (fits_mono hfCh (by omega)))
                                                        (fun _ h => h) (fun _ _ _ ⟨s3, hk3, hj, hF⟩ =>
                                                          ⟨s3, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2)
                                                            (keepScr_mono (by decide) hk3)),
                                                           by rw [hk3 slotCur (by decide), hs2], hj, by rwa [hraw]⟩)))))))))))))))))))))))))))

/-! ## 5b. Field and submessage emitters -/

/-- Single monotone word-width witness covering scratch slots and `totalBytes` of packed output. -/
@[expose] def JoinRoom (w hp totalBytes : Nat) : Prop :=
  Fits w (hp + 9 * totalBytes + 20)

private theorem joinRoom_mono {hp a b : Nat} (h : JoinRoom w hp b) (hab : a ≤ b) : JoinRoom w hp a :=
  fits_mono h (by omega)
private theorem joinRoom_hfh {hp a : Nat} (h : JoinRoom w hp a) : Fits w (hp + 12) := fits_mono h (by omega)
private theorem joinRoom_hfP {hp a : Nat} (h : JoinRoom w hp a) : Fits w (9 * a) := fits_mono h (by omega)
private theorem joinRoom_hfd {hp a : Nat} (h : JoinRoom w hp a) : Fits w ((hp + 12) + 1 + 9 * a / w + 1) :=
  fits_mono h (by have := Nat.div_le_self (9 * a) w; omega)

private theorem jEmit1_det (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emit1 b))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hr : JoinRoom w hp (bs.length + 1)) :
    ∃ g, DetB (spec := spec) w M p o 24 (JoinSt w fp hp m0 s q0 bs) g
      (fun c c' => JoinSt w fp hp m0 s q0 (bs ++ [b]) c' ∧ c'.data.regs xA = c.data.regs xA) 24 :=
  emit1_det b o hb fp (hp + 12) (mscr m0 hp s) q0 bs hw (joinRoom_hfP hr) (joinRoom_hfd (joinRoom_mono hr (by omega)))

private theorem jEmitVar_det (oV n : Nat) (hb : BlockAt p oV (emitVar oV))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfn : Fits w n) (hr : JoinRoom w hp (bs.length + (leb n).length)) :
    ∃ g, DetB (spec := spec) w M p oV 32
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = n) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ leb n) c') (30 * (leb n).length + 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := (leb_facts n).1
  exact emitVar_det oV hb fp (hp + 12) n (mscr m0 hp s) q0 bs (leb n) hw hfn h1 h2 h3 h4
    (joinRoom_hfP hr) (joinRoom_hfd hr)

private theorem jCopyAll_det (oC hb0 pSrc : Nat) (hb : BlockAt p oC (copyAll oC))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 pSrc src) (hr : JoinRoom w hp (bs.length + src.length)) :
    ∃ g, DetB (spec := spec) w M p oC 44
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ src) c') (38 * src.length + 7) :=
  copyAll_det oC hb fp (hp + 12) hb0 pSrc (mscr m0 hp s) q0 bs src hw
    (blobAt_mscr (by omega) hsrc.1) hsrc.2 (joinRoom_hfP hr) (joinRoom_hfd hr)

/-- Shared `emit1 tag ++ emitVar (o + 24)` emitter (56 instrs). -/
private theorem emitTagVar_det (tag : BitVec 8) (o v : Nat)
    (hb : BlockAt p o (emit1 tag ++ emitVar (o + 24)))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfv : Fits w v) (hr : JoinRoom w hp (bs.length + 1 + (leb v).length)) :
    ∃ g, DetB (spec := spec) w M p o 56
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = v) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ ([tag] ++ leb v)) c') (30 * (leb v).length + 27) := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 24) hb (by simp)
  obtain ⟨_, d1r⟩ := jEmit1_det (spec := spec) (M := M) tag o hb1 fp hp m0 s q0 bs hw (joinRoom_mono hr (by omega))
  have d1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = v)
    (Post := fun c' => JoinSt w fp hp m0 s q0 (bs ++ [tag]) c' ∧ c'.data.regs xA = v)
    d1r (fun _ h => h.1) (fun _ _ ⟨_, hA⟩ ⟨hj, hA'⟩ => ⟨hj, hA'.trans hA⟩)
  exact detSeqEx d1 (detMonoEx (jEmitVar_det (o + 24) v hb2 fp hp m0 s q0 (bs ++ [tag]) hw hfv
    (joinRoom_mono hr (by simp))) (fun _ h => h)
    (fun _ _ _ hj => by simpa only [List.append_assoc] using hj)) rfl rfl (by omega)

private theorem emitSubHdr_det (tag : BitVec 8) (o L : Nat) (hb : BlockAt p o (emitSubHdr tag o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hr : JoinRoom w hp (bs.length + 1 + (leb (L % 2 ^ 64)).length)) :
    ∃ g, DetB (spec := spec) w M p o 64
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xF = L) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ ([tag] ++ leb (L % 2 ^ 64))) c') 350 := by
  have hb' : BlockAt p o ([.copy xA xF] ++ (m64Code ++ (emit1 tag ++ emitVar (o + 32)))) := by
    unfold emitSubHdr at hb; simpa only [List.append_assoc] using hb
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 1) hb' (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 8) hbR (by simp)
  have d1 : ∃ g, DetB (spec := spec) w M p o 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xF = L) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = L) 1 :=
    ⟨execs [.copy xA xF], (det_straight [.copy xA xF] o hb1).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hF⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hF]⟩) le_rfl⟩
  have d2 := jDrop3 (spec := spec) (M := M) (m64_j_det (o + 1) L hb2 fp hp m0 s q0 bs hw)
  have := leb_len_mod64 L
  exact detSeqEx (detSeqEx d1 d2) (emitTagVar_det tag (o + 8) (L % 2 ^ 64)
    (by simpa only [Nat.add_assoc] using hb3) fp hp m0 s q0 bs hw
    (fits_64 hw (Nat.mod_lt _ (by decide))) hr) rfl rfl (by omega)

private theorem emitU32Field_det (tag : BitVec 8) (o ptr u : Nat)
    (hb : BlockAt p o (emitU32Field tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U32At hp m0 ptr u)
    (hr : JoinRoom w hp (bs.length + (encU32Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 66
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ encU32Field tag u) c') 200 := by
  unfold emitU32Field at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 7) hb (by simp)
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧ True)
    (loadU32_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu (joinRoom_hfh hr))
    (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA, trivial⟩)
  refine detSeqEx d1 (jWhenZero (lb := 56) (t := 193) xA xE _ hb2 (v := u) (P := fun _ => True) hw (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' hj => joinSt_goto c pc' hj) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj _ => by simpa [encU32Field, hu0] using hj⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encU32Field tag u).length = 1 + (leb u).length := by simp [encU32Field, hu0]; omega
  have := leb_len_u32 hu.2.1
  exact detMonoEx (emitTagVar_det tag (o + 9) u (by simpa only [Nat.add_assoc] using hbB) fp hp m0 s q0 bs hw
    (fits_64 hw (lt_trans hu.2.1 (by decide))) (joinRoom_mono hr (by omega)))
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ hj => by simpa [encU32Field, hu0] using hj) (by omega)

private theorem emitI32Field_det (tag : BitVec 8) (o ptr u : Nat)
    (hb : BlockAt p o (emitI32Field tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U32At hp m0 ptr u)
    (hr : JoinRoom w hp (bs.length + (encI32Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 76
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ encI32Field tag u) c') 360 := by
  unfold emitI32Field at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 7) hb (by simp)
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧ True)
    (loadU32_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu (joinRoom_hfh hr))
    (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA, trivial⟩)
  refine detSeqEx d1 (jWhenZero (lb := 66) (t := 353) xA xE _ hb2 (v := u) (P := fun _ => True) hw (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' hj => joinSt_goto c pc' hj) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj _ => by simpa [encI32Field, hu0] using hj⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encI32Field tag u).length = 1 + (leb (sext32 u)).length := by simp [encI32Field, hu0]; omega
  have := leb_len_u64 (sext32_lt hu.2.1)
  have hbB' : BlockAt p (o + 9) (sext32Code ++ (emit1 tag ++ emitVar (o + 43))) := by
    simpa only [List.append_assoc, Nat.add_assoc] using hbB
  obtain ⟨hbS, hbTV⟩ := blkSplit (oB := o + 19) hbB' (by simp)
  have dS := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u ∧ True)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = sext32 u)
    (sext32_j_det (o + 9) u hbS fp hp m0 s q0 bs hw hu.2.1)
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA⟩)
  exact detSeqEx dS (detMonoEx (emitTagVar_det tag (o + 19) (sext32 u)
    (by simpa only [Nat.add_assoc] using hbTV) fp hp m0 s q0 bs hw
    (fits_64 hw (sext32_lt hu.2.1)) (joinRoom_mono hr (by omega)))
    (fun _ h => h) (fun _ _ _ hj => by simpa [encI32Field, hu0] using hj)) rfl rfl (by omega)

private theorem emitU64Field_det (tag : BitVec 8) (o ptr u : Nat)
    (hb : BlockAt p o (emitU64Field tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hu : U64At hp m0 ptr u)
    (hr : JoinRoom w hp (bs.length + (encU64Field tag u).length)) :
    ∃ g, DetB (spec := spec) w M p o 69
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ encU64Field tag u) c') 360 := by
  unfold emitU64Field at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 10) hb (by simp)
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧ True)
    (loadU64_j_det o ptr u hb1 fp hp m0 s q0 bs hw hu (joinRoom_hfh hr))
    (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA, trivial⟩)
  refine detSeqEx d1 (jWhenZero (lb := 56) (t := 350) xA xE _ hb2 (v := u) (P := fun _ => True) hw (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' hj => joinSt_goto c pc' hj) (by simp) rfl
    (fun hu0 => ⟨by omega, fun _ hj _ => by simpa [encU64Field, hu0] using hj⟩)
    (fun hu0 hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hl : (encU64Field tag u).length = 1 + (leb u).length := by simp [encU64Field, hu0]; omega
  have := leb_len_u64 hu.2.1
  exact detMonoEx (emitTagVar_det tag (o + 12) u (by simpa only [Nat.add_assoc] using hbB) fp hp m0 s q0 bs hw
    (fits_64 hw hu.2.1) (joinRoom_mono hr (by omega)))
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ hj => by simpa [encU64Field, hu0] using hj) (by omega)

/-- Shared body of `emitBytesUncond` and `emitBytesField` (110 instrs). -/
private theorem emitBytesBody_det (tag : BitVec 8) (o ptr hb0 : Nat)
    (hb : BlockAt p o (m64Code ++ ((emit1 tag ++ emitVar (o + 31)) ++ (rdScr slotTmp u1 ++ copyAll (o + 66)))))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hs : s slotTmp = ptr) (hsrc : BytesAt w hb0 hp m0 ptr src)
    (hr : JoinRoom w hp (bs.length + (encBytesUncond tag src).length)) :
    ∃ g, DetB (spec := spec) w M p o 110
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = src.length) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ encBytesUncond tag src) c') (38 * src.length + 345) := by
  have hlen : (encBytesUncond tag src).length = 1 + (leb (src.length % 2 ^ 64)).length + src.length := by
    simp [encBytesUncond]; omega
  have := leb_len_mod64 src.length
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 7) hb (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 63) hbR1 (by simp)
  have d1 := jDrop3 (spec := spec) (M := M) (m64_j_det o src.length hb1 fp hp m0 s q0 bs hw)
  have d2 := emitTagVar_det (spec := spec) (M := M) tag (o + 7) (src.length % 2 ^ 64)
    (by simpa only [Nat.add_assoc] using hb2) fp hp m0 s q0 bs hw
    (fits_64 hw (Nat.mod_lt _ (by decide))) (joinRoom_mono hr (by omega))
  let bs1 := bs ++ ([tag] ++ leb (src.length % 2 ^ 64))
  exact jSeq (detSeqEx d1 d2) (jPreRd slotTmp hb3 hw (joinRoom_hfh hr) hs fun hb =>
    detMonoEx (jCopyAll_det (o + 66) hb0 ptr hb fp hp m0 s q0 bs1 src hw hsrc
      (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
      (fun _ h => h) (fun _ _ _ hj => by simpa [bs1, encBytesUncond, List.append_assoc] using hj))

private theorem emitBytesUncond_det (tag : BitVec 8) (o ptr hb0 : Nat)
    (hb : BlockAt p o (emitBytesUncond tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs src : List (BitVec 8)) (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 ptr src)
    (hr : JoinRoom w hp (bs.length + (encBytesUncond tag src).length)) :
    ∃ g, DetB (spec := spec) w M p o 118
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => ∃ s', KeepScr 11 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encBytesUncond tag src) c')
      (38 * src.length + 360) := by
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++
      (m64Code ++ ((emit1 tag ++ emitVar (o + 39)) ++ (rdScr slotTmp u1 ++ copyAll (o + 74)))))) := by
    unfold emitBytesUncond at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotTmp ptr
  exact jPreWr slotTmp hb' hw (joinRoom_hfh hr) (fun hb => by
    obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 8) hb (by simp)
    exact detSeqEx (detLiftEx (lenBlob_j_det (o + 3) ptr hb0 hb1 fp hp m0 s1 q0 bs src hw hsrc)
        (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA⟩))
      (detMonoEx (emitBytesBody_det tag (o + 8) ptr hb0 (by simpa only [Nat.add_assoc] using hb2)
        fp hp m0 s1 q0 bs src hw (by simp [s1]) hsrc hr)
        (fun _ h => h) (fun _ _ _ hj => ⟨s1, keepScr_update _ slotTmp _ (by decide), hj⟩))
      rfl rfl (by omega)) (ht := by omega)

private theorem emitBytesField_det (tag : BitVec 8) (o ptr hb0 : Nat)
    (hb : BlockAt p o (emitBytesField tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs src : List (BitVec 8)) (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 ptr src)
    (hr : JoinRoom w hp (bs.length + (encBytesField tag src).length)) :
    ∃ g, DetB (spec := spec) w M p o 121
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = ptr) g
      (fun _ c' => ∃ s', KeepScr 11 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encBytesField tag src) c')
      (38 * src.length + 370) := by
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++ ([.const xE 0] ++ whenNeZero xA xE
      (m64Code ++ emit1 tag ++ emitVar (o + 41) ++ rdScr slotTmp u1 ++ copyAll (o + 76)) (o + 9)))) := by
    unfold emitBytesField at hb; simpa only [List.append_assoc] using hb
  let s1 := Function.update s slotTmp ptr
  have hk1 : KeepScr 11 s s1 := keepScr_update s slotTmp ptr (by decide)
  exact jPreWr slotTmp hb' hw (joinRoom_hfh hr) (fun hb => by
    obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 8) hb (by simp)
    refine detSeqEx (detLiftEx (lenBlob_j_det (o + 3) ptr hb0 hb1 fp hp m0 s1 q0 bs src hw hsrc)
        (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA, trivial⟩))
      (jWhenZero (lb := 110) (t := 38 * src.length + 362) xA xE _ hb2 (v := src.length) (P := fun _ => True) hw (by decide) (by decide)
        (fun _ _ => trivial) (fun _ _ _ => trivial)
        (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩) (by simp) rfl
        (fun h0 => ⟨by omega, fun _ hj _ => by
          have hn : src = [] := List.eq_nil_of_length_eq_zero h0
          exact ⟨s1, hk1, by simpa [hn, encBytesField] using hj⟩⟩)
        (fun hne hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
    have hEq : encBytesField tag src = encBytesUncond tag src := by
      cases src with | nil => exact absurd rfl hne | cons _ _ => simp [encBytesField]
    exact detMonoEx (emitBytesBody_det tag (o + 10) ptr hb0
      (by simpa only [List.append_assoc, Nat.add_assoc] using hbB) fp hp m0 s1 q0 bs src hw
      (by simp [s1]) hsrc (by rwa [← hEq]))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ hj => ⟨s1, hk1, by rwa [hEq]⟩) (by omega)) (ht := by omega)

private theorem emitOptParams_det (tag : BitVec 8) (o pOpt : Nat)
    (hb : BlockAt p o (emitOptParams tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (cp? : Option ParamsData)
    (hw : 64 ≤ w) (hcp : OptAt (ParamsAt hp m0) hp m0 pOpt cp?)
    (hr : JoinRoom w hp (bs.length + (encOptParams tag cp?).length)) :
    ∃ g, DetB (spec := spec) w M p o 266
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt) g
      (fun _ c' => ∃ s', KeepScr 8 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encOptParams tag cp?) c') 950 := by
  refine detMonoEx (jWhenZero (lb := 263) (t := 950) u1 u4 _ hb (v := pOpt) (P := fun _ => True) hw (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩) (by simp) rfl
    (fun hp0 => ⟨by omega, fun _ hj _ => by
      cases cp? with
      | none => exact ⟨s, keepScr_refl 8 s, by simpa [encOptParams] using hj⟩
      | some _ => exact absurd hp0 (by have := hcp.1; omega)⟩)
    (fun hpne hbB => ⟨?_, by omega⟩)) (fun _ ⟨hj, hu1⟩ => ⟨hj, hu1, trivial⟩) (fun _ _ _ h => h)
  cases cp? with
  | none => exact absurd hcp hpne
  | some pm =>
    obtain ⟨_, hp_lt, hpm⟩ := hcp; obtain ⟨hpP, hu1_pm, hu2_pm⟩ := hpm
    have hfh := joinRoom_hfh hr; let rawL := (encParamsRaw pm).length
    have hlen : (encOptParams tag (some pm)).length =
        1 + (leb (rawL % 2 ^ 64)).length + (encU32Field 0x08#8 pm.1).length + (encU32Field 0x10#8 pm.2).length := by
      simp [encOptParams, encSubMsg, encParamsRaw, rawL]; omega
    simp only [List.append_assoc] at hbB
    refine detMonoEx (t := 947) (jPreS0 hbB hp_lt fun hb =>
      jPreWr slotDirPtr hb hw hfh fun hb => by
        obtain ⟨hbLen, hbR⟩ := blkSplit (oB := o + 59) hb (by simp)
        let s1 := Function.update s slotDirPtr (m0 pOpt)
        have hk1 : KeepScr 8 s s1 := keepScr_update s slotDirPtr (m0 pOpt) (by decide)
        refine jSeqKeep (paramsRawLen_det (o + 6) (m0 pOpt) hbLen fp hp m0 s1 q0 bs pm hw ⟨hpP, hu1_pm, hu2_pm⟩ hfh)
          (fun s2 hk2 => ?_)
        have hs2 : s2 slotDirPtr = m0 pOpt := by rw [hk2 slotDirPtr (by decide)]; simp [s1]
        obtain ⟨hbH, hbR1⟩ := blkSplit (oB := o + 123) hbR (by simp)
        let bs1 := bs ++ ([tag] ++ leb (rawL % 2 ^ 64))
        let bs2 := bs1 ++ encU32Field 0x08#8 pm.1
        refine jSeq (emitSubHdr_det tag (o + 59) rawL hbH fp hp m0 s2 q0 bs hw (joinRoom_mono hr (by omega)))
          (jPreRd slotDirPtr hbR1 hw hfh hs2 fun hb =>
            jPreS0 hb (by omega) fun hb => by
              obtain ⟨hbF1, hbR2⟩ := blkSplit (oB := o + 193) hb (by simp)
              exact jSeq (emitU32Field_det 0x08#8 (o + 127) (m0 (m0 pOpt)) pm.1 hbF1 fp hp m0 s2 q0 bs1 hw hu1_pm
                (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
                (jPreRd slotDirPtr hbR2 hw hfh hs2 fun hb =>
                  jPreS1 hb hw hpP hfh rfl fun hb =>
                    detMonoEx (emitU32Field_det 0x10#8 (o + 199) (m0 (m0 pOpt + 1)) pm.2 hb fp hp m0 s2 q0 bs2 hw hu2_pm
                      (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton]; omega)))
                      (fun _ h => h) (fun _ _ _ hj =>
                        ⟨s2, keepScr_trans hk1 (keepScr_mono (by decide) hk2),
                         by simpa [bs2, bs1, rawL, encOptParams, encSubMsg, encParamsRaw, List.append_assoc] using hj⟩))))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)

private theorem frameV_eq (g : Nat) : frameV g = 1 + 2 * (g % 256) := by
  have h0 : ∀ x : Nat, ((x <<< 1) ||| 1) = 1 + 2 * x := fun x => by
    apply Nat.eq_of_testBit_eq; intro i
    rcases i with _ | i
    · simp [Nat.testBit, Nat.shiftLeft_eq]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp only [show i + 1 ≥ 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel,
        Nat.testBit_lt_two_pow (x := 1) (i := i + 1) (by have := Nat.one_lt_two_pow (n := i + 1) (by omega); omega),
        Bool.or_false, Nat.testBit_succ, show (1 + 2 * x) / 2 = x by omega]
  unfold frameV; rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, and_two_pow_sub_one]; exact h0 (g % 256)

private theorem emitBeByte_det (sh o u : Nat) (hb : BlockAt p o (emitBeByte sh))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hsh : sh < 64) (hfu : Fits w u) (hr : JoinRoom w hp (bs.length + 1)) :
    let b := BitVec.ofNat 8 ((u / 2 ^ sh) % 256)
    ∃ g, DetB (spec := spec) w M p o 23
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ [b]) c' ∧ c'.data.regs xA = u) 23 := by
  intro b; unfold emitBeByte at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 2) hb (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 7) hbR (by simp)
  have d1 : ∃ g, DetB (spec := spec) w M p o 2
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = u ∧ c'.data.regs u3 = u / 2 ^ sh) 2 :=
    ⟨execs [.const u4 sh, .bin .shiftRight u3 xA u4], (det_straight [.const u4 sh, .bin .shiftRight u3 xA u4] o hb1).mono'
      (fun _ ⟨_, hA⟩ => by det_simp [hA]; exact ⟨fits_64 hw (by omega), fits_mono hfu (Nat.shiftRight_le _ _)⟩)
      (fun c _ ⟨hc, hA⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hA],
        by det_simp [hA, Nat.shiftRight_eq_div_pow]⟩) le_rfl⟩
  have hb_nat : frameV (u / 2 ^ sh) = 1 + 2 * b.toNat := by rw [frameV_eq]; simp [b]
  have d2 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u ∧ c.data.regs u3 = u / 2 ^ sh)
    (Post := fun c' => (JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs u3 = 1 + 2 * b.toNat) ∧ c'.data.regs xA = u)
    (fix_det (w := w) (o + 2) hb2 (u / 2 ^ sh) (by omega))
    (fun _ ⟨hj, _, hu3⟩ => ⟨hj.2.2.2.2.2.1, hu3⟩)
    (fun _ _ ⟨hj, hA, _⟩ ⟨hq, hm, hkeep, hu3⟩ =>
      ⟨⟨joinSt_of_keep hj hq hm hkeep, hu3.trans hb_nat⟩, (hkeep xA (by decide)).trans hA⟩)
  obtain ⟨_, d3r⟩ := wrStep9_det (spec := spec) (M := M) (o + 7) (by simpa only [List.append_assoc] using hb3) fp (hp + 12)
    (mscr m0 hp s) q0 bs b hw (joinRoom_hfP hr) (joinRoom_hfd (joinRoom_mono hr (by omega)))
  have d3 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧ c.data.regs xA = u)
    (Post := fun c' => JoinSt w fp hp m0 s q0 (bs ++ [b]) c' ∧ c'.data.regs xA = u)
    d3r (fun _ h => h.1) (fun _ _ ⟨_, hA⟩ ⟨hj, hA', _⟩ => ⟨hj, hA'.trans hA⟩)
  exact detSeqEx (detSeqEx d1 d2) d3

private theorem emitBe4_det (o u : Nat) (hb : BlockAt p o emitBe4)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfu : Fits w u) (hr : JoinRoom w hp (bs.length + 4)) :
    ∃ g, DetB (spec := spec) w M p o 92
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = u) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ be4 u) c') 92 := by
  unfold emitBe4 at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 23) hb (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 46) hbR1 (by simp)
  obtain ⟨hb3, hb4⟩ := blkSplit (oB := o + 69) hbR2 (by simp)
  let b0 := BitVec.ofNat 8 ((u / 2 ^ 24) % 256); let b1 := BitVec.ofNat 8 ((u / 2 ^ 16) % 256)
  let b2 := BitVec.ofNat 8 ((u / 2 ^ 8) % 256); let b3 := BitVec.ofNat 8 ((u / 2 ^ 0) % 256)
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx
    (emitBeByte_det 24 o u hb1 fp hp m0 s q0 bs hw (by decide) hfu (joinRoom_mono hr (by omega)))
    (emitBeByte_det 16 (o + 23) u hb2 fp hp m0 s q0 (bs ++ [b0]) hw (by decide) hfu (joinRoom_mono hr (by simp))))
    (emitBeByte_det 8 (o + 46) u hb3 fp hp m0 s q0 ((bs ++ [b0]) ++ [b1]) hw (by decide) hfu (joinRoom_mono hr (by simp))))
    (emitBeByte_det 0 (o + 69) u hb4 fp hp m0 s q0 (((bs ++ [b0]) ++ [b1]) ++ [b2]) hw (by decide) hfu (joinRoom_mono hr (by simp))))
    (fun _ h => h) (fun _ _ _ ⟨hj, _⟩ => by simpa [be4, b0, b1, b2, b3, List.append_assoc] using hj)

@[expose] def Key32Inv (w fp hp pKey : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat)
    (bs : List (BitVec 8)) (key : BitVec 256) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 32 ∧ JoinSt w fp hp m0 s q0 (bs ++ (le32 key).take (32 - k)) c ∧
    c.data.regs xA = pKey + 1 ∧ c.data.regs xS = 8 * (32 - k) ∧ c.data.regs xE = 256

private theorem emitKey32_det (o hb0 pKey : Nat) (hb : BlockAt p o (emitKey32 o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (key : BitVec 256) (hw : 64 ≤ w) (hkey : Key256At w hb0 hp m0 pKey key)
    (hr : JoinRoom w hp (bs.length + 32)) :
    ∃ g, DetB (spec := spec) w M p o 50
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pKey) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ le32 key) c') 1415 := by
  have hw0 : 0 < w := by omega
  have hfh := joinRoom_hfh hr
  have hp_lt : pKey < hp := by
    have := hkey.2.2.1; have := div_lt_wordsFor hw0 (w := w) (i := 0) (L := (BitCodec.encode key).length)
      (by rw [encode_bv_length]; omega); omega
  obtain ⟨hbP, hbL⟩ := blkSplit (oB := o + 6) hb (by simp)
  have hPrep : ∃ g, DetB (spec := spec) w M p o 6
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pKey) g
      (fun _ c' => Key32Inv w fp hp pKey m0 s q0 bs key 32 c') 6 :=
    ⟨execs emitKey32Prep, (det_straight emitKey32Prep o hbP).mono'
      (fun _ ⟨_, hu1⟩ => by
        det_simp [emitKey32Prep, hu1]
        exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide),
          fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide)⟩)
      (fun c _ ⟨hc, hu1⟩ _ => by
        simp only [Key32Inv, Nat.sub_self, List.take_zero, List.append_nil, Nat.mul_zero]
        exact ⟨le_rfl, joinSt_regOnly hc (by rfl), by det_simp [emitKey32Prep, hu1],
          by det_simp [emitKey32Prep], by det_simp [emitKey32Prep]⟩) le_rfl⟩
  let oL := o + 6; obtain ⟨hbr, hbody, hjmp⟩ := loopParts 42 hbL
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oL + 1) 42
      (Key32Inv w fp hp pKey m0 s q0 bs key (k + 1)) fn
      (fun _ c' => Key32Inv w fp hp pKey m0 s q0 bs key k c') 42 := fun k => by
    by_cases hk : k < 32
    swap
    · exact detVacEx fun _ hc => by have := hc.1; omega
    let d := 32 - (k + 1)
    have hd_lt : d < 32 := by omega
    have hd1 : d + 1 = 32 - k := by omega
    let b : BitVec 8 := (le32 key)[d]'(by rw [le32_length]; exact hd_lt)
    have hb_eq : b = key.extractLsb' (8 * d) 8 :=
      List.getElem_ofFn (f := fun j : Fin 32 => key.extractLsb' (8 * j.val) 8) (i := d) (by simp [hd_lt])
    let bs_d := bs ++ (le32 key).take d
    have hcur_len : bs_d.length = bs.length + d := by simp only [bs_d, List.length_append, List.length_take, le32_length]; omega
    have htk_succ : bs ++ (le32 key).take (32 - k) = bs_d ++ [b] := by
      rw [← hd1, List.take_add_one, List.getElem?_eq_getElem (by rw [le32_length]; exact hd_lt),
        Option.toList_some, List.append_assoc]
    have hbC : BlockAt p (oL + 1) (rdCode ++ (fixCode ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++
        [.const u5 8, .bin .add xS xS u5]))) := by
      unfold cbodyCode step8Code at hbody; simpa only [List.append_assoc, List.cons_append, List.nil_append] using hbody
    obtain ⟨hb1, hbR1⟩ := blkSplit (oB := oL + 1 + 19) hbC (by simp)
    obtain ⟨hb2, hbR2⟩ := blkSplit (oB := oL + 1 + 24) hbR1 (by simp)
    obtain ⟨hb3, hb4⟩ := blkSplit (oB := oL + 1 + 40) hbR2 (by simp)
    have hfa : (pKey + 1) + (8 * d) / w + 1 ≤ hp := by
      have := div_lt_wordsFor hw0 (i := 8 * d) (L := (BitCodec.encode key).length) (by rw [encode_bv_length]; omega)
      have := hkey.2.2.1; omega
    refine detParamWit (fun c => c.data.mem) fun m ⟨c0, ⟨_, hj0, _, _, _⟩, hm0_eq⟩ => ?_
    let gVal := rdVal w (m ((pKey + 1) + (8 * d) / w)) (m ((pKey + 1) + (8 * d) / w + 1)) ((8 * d) % w) 9
    have hg_byte : gVal % 256 = b.toNat := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [show 256 = 2 ^ 8 from rfl, ← and_two_pow_sub_one, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases ht : t < 8
      · simp only [ht, decide_true, Bool.and_true]; dsimp only [gVal]
        rw [rdVal_sb hw0 m (pKey + 1) (8 * d) 9 t (by omega) (by omega)]
        have hlt_hp : (pKey + 1) + (8 * d + t) / w < hp := by
          have := div_lt_wordsFor hw0 (i := 8 * d + t) (L := (BitCodec.encode key).length) (by rw [encode_bv_length]; omega)
          have := hkey.2.2.1; omega
        have hsb_eq : sb w m (pKey + 1) (8 * d + t) = sb w m0 (pKey + 1) (8 * d + t) := by
          unfold sb; rw [← hm0_eq, joinSt_mem_lt hj0 hlt_hp]
        have hget : (BitCodec.encode key)[8 * d + t]'(by rw [encode_bv_length]; omega) =
            (BitCodec.encode key).getD (8 * d + t) false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [encode_bv_length]; omega), Option.getD_some]
        rw [hsb_eq, ((unpackWords_eq_iff_sb hw0) _ _ _).mp hkey.2.2.2 (8 * d + t) (by rw [encode_bv_length]; omega),
          hget, encode_bv_getD, hb_eq, BitVec.extractLsb'_toNat, ← and_two_pow_sub_one,
          Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
        simp only [ht, decide_true, Bool.and_true]; rfl
      · simp only [ht, decide_false, Bool.and_false]; symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have d1 := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => Key32Inv w fp hp pKey m0 s q0 bs key (k + 1) c ∧ c.data.mem = m)
      (Post := fun c' => JoinSt w fp hp m0 s q0 bs_d c' ∧ c'.data.regs u3 = gVal ∧
        c'.data.regs xA = pKey + 1 ∧ c'.data.regs xS = 8 * d ∧ c'.data.regs xE = 256)
      (rd_det (oL + 1) hb1 (pKey + 1) (8 * d) (by omega)
        (fits_mono hfh (by omega)) (fits_64 hw (by omega)))
      (fun _ ⟨⟨_, hj, hA, hS, _⟩, _⟩ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hA, hS, hj.2.2.2.2.2.1⟩)
      (fun _ _ ⟨⟨_, hj, hA, hS, hE⟩, hm_c⟩ ⟨hq, hm', hkeep, hu3⟩ =>
        ⟨joinSt_of_keep hj hq hm' hkeep, by simpa [gVal, hm_c] using hu3,
         (hkeep xA (by decide)).trans hA, (hkeep xS (by decide)).trans hS, (hkeep xE (by decide)).trans hE⟩)
    have d2 := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => JoinSt w fp hp m0 s q0 bs_d c ∧ c.data.regs u3 = gVal ∧
        c.data.regs xA = pKey + 1 ∧ c.data.regs xS = 8 * d ∧ c.data.regs xE = 256)
      (Post := fun c' => (JoinSt w fp hp m0 s q0 bs_d c' ∧ c'.data.regs u3 = 1 + 2 * b.toNat) ∧
        c'.data.regs xA = pKey + 1 ∧ c'.data.regs xS = 8 * d ∧ c'.data.regs xE = 256)
      (fix_det (w := w) (oL + 1 + 19) hb2 gVal (by omega))
      (fun _ ⟨hj, hu3, _⟩ => ⟨hj.2.2.2.2.2.1, hu3⟩)
      (fun _ _ ⟨hj, _, hA, hS, hE⟩ ⟨hq, hm', hkeep, hu3⟩ =>
        ⟨⟨joinSt_of_keep hj hq hm' hkeep, hu3.trans (by rw [frameV_eq, hg_byte])⟩,
         (hkeep xA (by decide)).trans hA, (hkeep xS (by decide)).trans hS, (hkeep xE (by decide)).trans hE⟩)
    have hr_d : JoinRoom w hp (bs_d.length + 1) := joinRoom_mono hr (by omega)
    obtain ⟨_, d3r⟩ := wrStep9_det (spec := spec) (M := M) (oL + 1 + 24) hb3 fp (hp + 12) (mscr m0 hp s) q0 bs_d b hw
      (joinRoom_hfP hr_d) (joinRoom_hfd (joinRoom_mono hr_d (by omega)))
    have d3 := detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => (JoinSt w fp hp m0 s q0 bs_d c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧
        c.data.regs xA = pKey + 1 ∧ c.data.regs xS = 8 * d ∧ c.data.regs xE = 256)
      (Post := fun c' => JoinSt w fp hp m0 s q0 (bs_d ++ [b]) c' ∧
        c'.data.regs xA = pKey + 1 ∧ c'.data.regs xS = 8 * d ∧ c'.data.regs xE = 256)
      d3r (fun _ h => h.1)
      (fun _ _ ⟨_, hA, hS, hE⟩ ⟨hj, hA', hS', hE', _⟩ => ⟨hj, hA'.trans hA, hS'.trans hS, hE'.trans hE⟩)
    have d4 : ∃ g, DetB (spec := spec) w M p (oL + 1 + 40) 2
        (fun c => JoinSt w fp hp m0 s q0 (bs_d ++ [b]) c ∧ c.data.regs xA = pKey + 1 ∧ c.data.regs xS = 8 * d ∧ c.data.regs xE = 256) g
        (fun _ c' => Key32Inv w fp hp pKey m0 s q0 bs key k c') 2 :=
      ⟨execs [.const u5 8, .bin .add xS xS u5], (det_straight [.const u5 8, .bin .add xS xS u5] (oL + 1 + 40) hb4).mono'
        (fun _ ⟨_, _, hS, _⟩ => by det_simp [hS]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩)
        (fun c _ ⟨hc, hA, hS, hE⟩ _ => ⟨by omega,
          by rw [htk_succ]; exact joinSt_regOnly hc (by rfl),
          by det_simp [hA], by det_simp [hS]; omega, by det_simp [hE]⟩) le_rfl⟩
    exact detSeqEx (detSeqEx (detSeqEx d1 d2) d3) d4
  have hLoop := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 42) (.eq xS xE)
    (Key32Inv w fp hp pKey m0 s q0 bs key) (fun c => (256 - c.data.regs xS) / 8) hbr hjmp
    (fun _ c pc' h => ⟨h.1, joinSt_goto c pc' h.2.1, h.2.2⟩)
    (fun _ _ ⟨_, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨_, _, _, hS, hE⟩ => by simp [condHolds, hS, hE]; omega)
    (fun _ _ ⟨_, _, _, hS, _⟩ => by rw [hS]; omega) hBody 32
  exact detSeqEx hPrep (detMonoEx hLoop (fun _ h => h) (fun _ _ _ ⟨_, hj, _⟩ =>
    by simpa [Nat.sub_zero, List.take_of_length_le (by simp : (le32 key).length ≤ 32)] using hj))
    rfl rfl (by simp [loopT_const])

private theorem copyTake35_det (o hb0 pSrc : Nat) (hb : BlockAt p o (copyTake35 o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hsrc : BytesAt w hb0 hp m0 pSrc src)
    (hr : JoinRoom w hp (bs.length + (src.take 35).length)) :
    ∃ g, DetB (spec := spec) w M p o 52
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => JoinSt w fp hp m0 s q0 (bs ++ src.take 35) c') 1350 := by
  have hw0 : 0 < w := by omega
  have hblob := blobAt_mscr (s := s) hw0 hsrc.1
  have hfS := hsrc.2; obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  have hzS := Nat.zero_le (9 * src.length / w); have hfp := joinRoom_hfh hr
  let n₁ := 35 - (35 - src.length)
  have htk_len : (src.take 35).length = n₁ := by rw [List.length_take]; dsimp only [n₁]; omega
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 14) hb (by simp)
  have hdiv9 : (9 * src.length + 1 - 1) / 9 = src.length := by omega
  have d1 : ∃ g, DetB (spec := spec) w M p o 14
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => SegSt w fp (hp + 12) 0 (mscr m0 hp s) q0 (fun i => (fl bs).getD i false) (9 * bs.length) c' ∧
        c'.data.regs xA = pSrc + 1 ∧ c'.data.regs xS = 0 ∧ c'.data.regs xE = 0 + 9 * n₁ ∧ c'.data.regs xF = 9 * n₁) 14 :=
    ⟨execs (prepClamp 35 1), (det_straight (prepClamp 35 1) o hb1).mono'
      (fun c ⟨hc, hu1⟩ => by
        have hm1 : c.data.mem pSrc = 9 * src.length + 1 := by rw [hc.2.2.2.2.2.2.2.2.1 _ (by omega), hLv]
        det_simp [prepClamp, hu1, hm1, hdiv9]
        exact ⟨fits_64 hw (by decide), fits_mono hfS (by omega), fits_64 hw (by decide),
          fits_mono hfS (by omega), fits_64 hw (by decide), fits_64 hw (by decide),
          fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_64 hw (by decide), fits_mono hfp (by omega)⟩)
      (fun c _ ⟨hc, hu1⟩ _ => by
        have hm1 : c.data.mem pSrc = 9 * src.length + 1 := by rw [hc.2.2.2.2.2.2.2.2.1 _ (by omega), hLv]
        exact ⟨joinSt_regOnly hc (by rfl), by det_simp [prepClamp, hu1], by det_simp [prepClamp],
          by det_simp [prepClamp, hu1, hm1, hdiv9]; dsimp only [n₁]; omega,
          by det_simp [prepClamp, hu1, hm1, hdiv9]; dsimp only [n₁]; omega⟩) le_rfl⟩
  exact detSeqEx d1 (detMonoEx (seg_loop (o + 14) hb2 fp (hp + 12) 0 (mscr m0 hp s) q0 (fun i => (fl bs).getD i false)
      (9 * bs.length) (pSrc + 1) 0 n₁ (9 * n₁) (by omega) (by rw [Nat.zero_add]; exact fits_64 hw (by omega))
      (by rw [Nat.zero_add]; exact fits_mono hfp (by have : 9 * n₁ / w ≤ 9 * src.length / w := Nat.div_le_div_right (by omega); omega))
      (by rw [show 9 * bs.length + 9 * n₁ = 9 * (bs.length + (src.take 35).length) by rw [htk_len]; omega]; exact joinRoom_hfP hr)
      (by rw [show 9 * bs.length + 9 * n₁ = 9 * (bs.length + (src.take 35).length) by rw [htk_len]; omega]; exact joinRoom_hfd hr)
      (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by omega); omega))
    (fun _ h => h) (fun _ _ _ ⟨hseg, _⟩ => by
      rw [show 9 * bs.length + 9 * n₁ = 9 * (bs ++ src.take 35).length by rw [List.length_append, htk_len]; omega] at hseg
      refine segSt_congr hseg fun i hi => ?_
      rw [List.length_append, htk_len] at hi; rw [fl_append]; split
      · rename_i hlt; rw [gD_app_l (by rw [fl_length]; exact hlt)]
      · rename_i hge
        rw [Nat.zero_add, sb_blob_fl hw0 hblob (i - 9 * bs.length) (by omega),
          gD_app_r (by rw [fl_length]; omega), fl_length, fl_take, gD_take (by dsimp only [n₁] at hi; omega)]))
    rfl rfl (by omega)

private theorem prevEntries_take_succ (es : List PrevEntry) {d : Nat} (hd : d < es.length) :
    (es.take (d + 1)).flatMap (fun e => be4 e.1 ++ le32 e.2) =
      (es.take d).flatMap (fun e => be4 e.1 ++ le32 e.2) ++ (be4 es[d].1 ++ le32 es[d].2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some, List.flatMap_append, List.flatMap_singleton]

private theorem prevEntries_flat_len (es : List PrevEntry) :
    (es.flatMap fun e => be4 e.1 ++ le32 e.2).length = 36 * es.length := by
  simpa [encPrev] using encPrev_length es []

private theorem entStepPre_det (o hb0 cell k : Nat) (hb : BlockAt p o entStepPre)
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (e : PrevEntry) (hw : 64 ≤ w) (hcell : cell + 1 < hp)
    (he : PrevEntryAt w hb0 hp m0 (m0 cell) e)
    (hfh : Fits w (hp + 12)) (hfk : Fits w (k + 1))
    (hs_cell : s slotEntCell = cell) (hs_rem : s slotEntRem = k + 1) :
    let s' := Function.update (Function.update (Function.update s slotEntCell (m0 (cell + 1))) slotEntRem k) slotTmp (m0 cell)
    ∃ g, DetB (spec := spec) w M p o 30 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs xA = e.1) 30 := by
  intro s'; obtain ⟨hpE, huIdx, _⟩ := he
  have hb' : BlockAt p o ((rdScr slotEntCell u1 ++ ([.load u2 u1] ++ (step1 ++ (wrScr slotEntCell u1 ++
      (rdScr slotEntRem u3 ++ ([.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotEntRem u3)))))) ++
      (wrScr slotTmp u2 ++ ([.copy u1 u2] ++ (step0 ++ maskLoad32)))) := by
    unfold entStepPre at hb; simpa only [List.append_assoc] using hb
  obtain ⟨hbPop, hbR1⟩ := blkSplit (oB := o + 18) hb' (by simp)
  obtain ⟨hbW, hbR2⟩ := blkSplit (oB := o + 21) hbR1 (by simp)
  obtain ⟨hbCp, hbR3⟩ := blkSplit (oB := o + 22) hbR2 (by simp)
  let s2 := Function.update (Function.update s slotEntCell (m0 (cell + 1))) slotEntRem k
  have dW := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => JoinSt w fp hp m0 s2 q0 bs c ∧ c.data.regs u2 = m0 cell)
    (Post := fun c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u2 = m0 cell)
    (wrScr_det slotTmp u2 (o + 18) hbW fp hp m0 s2 q0 bs hw hfh (by decide))
    (fun _ h => h.1) (fun _ _ ⟨_, hu2⟩ ⟨hj, hr⟩ =>
      ⟨by simpa [s', s2, hu2] using hj, by rw [hr u2 (by decide), hu2]⟩)
  have dCp : ∃ g, DetB (spec := spec) w M p (o + 21) 1
      (fun c => JoinSt w fp hp m0 s' q0 bs c ∧ c.data.regs u2 = m0 cell) g
      (fun _ c' => JoinSt w fp hp m0 s' q0 bs c' ∧ c'.data.regs u1 = m0 cell) 1 :=
    ⟨execs [.copy u1 u2], (det_straight [.copy u1 u2] (o + 21) hbCp).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hu2⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hu2]⟩) le_rfl⟩
  exact jSeq (detSeqEx (detSeqEx (listPop_det slotEntCell slotEntRem (by decide) o cell k hbPop
      fp hp m0 s q0 bs hw hcell hfh hfk hs_cell hs_rem) dW) dCp)
    (jPreS0 hbR3 (by omega) fun hb =>
      jDrop3 (spec := spec) (M := M) (loadU32_j_det (o + 23) (m0 (m0 cell)) e.1 hb fp hp m0 s' q0 bs hw huIdx hfh))

@[expose] def PrevEntInv (w fp hp pEnt : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat) (q0 : Nat)
    (bs : List (BitVec 8)) (entries : List PrevEntry) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let N := entries.length
  ∃ s, JoinSt w fp hp m0 s q0 (bs ++ (entries.take (N - k)).flatMap (fun e => be4 e.1 ++ le32 e.2)) c ∧
    KeepScr 9 s0 s ∧ k ≤ N ∧ s slotEntRem = k ∧
    s slotEntCell = cellPtr m0 (m0 (pEnt + 1)) (N - k) ∧ c.data.regs xS = k ∧ c.data.regs xE = 0

private theorem emitPrevEntries_det (o hb0 pEnt : Nat) (hb : BlockAt p o (emitPrevEntries o))
    (fp hp : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (entries : List PrevEntry) (hw : 64 ≤ w)
    (hent : ListAt (PrevEntryAt w hb0 hp m0) w hp m0 pEnt entries)
    (hr : JoinRoom w hp (bs.length + 36 * entries.length)) :
    ∃ g, DetB (spec := spec) w M p o 195
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pEnt) g
      (fun _ c' => ∃ s', KeepScr 9 s0 s' ∧
        JoinSt w fp hp m0 s' q0 (bs ++ entries.flatMap (fun e => be4 e.1 ++ le32 e.2)) c')
      (1600 * entries.length + 20) := by
  obtain ⟨hpEnt, hmEnt, hfN, hcells⟩ := hent; have hfh := joinRoom_hfh hr; let N := entries.length
  obtain ⟨hbI, hbW⟩ := blkSplit (oB := o + 11) hb (by simp)
  have hInit : ∃ g, DetB (spec := spec) w M p o 11
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pEnt) g
      (fun _ c' => PrevEntInv w fp hp pEnt m0 s0 q0 bs entries N c') 11 :=
    detMonoEx (listInit_det slotEntRem slotEntCell o pEnt N
      (by unfold entInit at hbI; simpa only [List.append_assoc] using hbI) fp hp m0 s0 q0 bs hw hpEnt hmEnt hfh)
      (fun _ h => h) (fun _ _ _ ⟨hj, hS, hE⟩ =>
        ⟨_, by simpa [N] using hj, keepScr_trans (keepScr_update _ slotEntRem _ (by decide))
          (keepScr_update _ slotEntCell _ (by decide)), le_rfl,
         by simp [N, slotEntCell, slotEntRem], by simp [N, cellPtr, slotEntCell], hS, hE⟩)
  let oL := o + 11; obtain ⟨hbr, hbody, hjmp⟩ := loopParts 182 hbW
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oL + 1) 182
      (PrevEntInv w fp hp pEnt m0 s0 q0 bs entries (k + 1)) fn
      (fun _ c' => PrevEntInv w fp hp pEnt m0 s0 q0 bs entries k c') 1580 := fun k => by
    by_cases hk : k < N
    swap
    · exact detVacEx fun _ ⟨_, _, _, hk', _⟩ => by omega
    let d := N - (k + 1)
    have hd_lt : d < entries.length := by omega
    have hd1 : d + 1 = N - k := by omega
    obtain ⟨hcell_lt, hpE, huIdx, hKey⟩ := hcells d hd_lt
    let bs_d := bs ++ (entries.take d).flatMap (fun e => be4 e.1 ++ le32 e.2)
    have hbs_d_len : bs_d.length = bs.length + 36 * d := by simp only [bs_d, List.length_append, prevEntries_flat_len, List.length_take]; omega
    have hbs_next : bs ++ (entries.take (N - k)).flatMap (fun e => be4 e.1 ++ le32 e.2) =
        (bs_d ++ be4 entries[d].1) ++ le32 entries[d].2 := by
      rw [← hd1, prevEntries_take_succ entries hd_lt]; simp only [bs_d, List.append_assoc]
    refine jLift (fp := fp) (hp := hp) (m0 := m0) (q0 := q0) (bs := bs_d)
      (P := fun s c => KeepScr 9 s0 s ∧ k + 1 ≤ N ∧ s slotEntRem = k + 1 ∧
        s slotEntCell = cellPtr m0 (m0 (pEnt + 1)) d ∧ c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
      (Post := PrevEntInv w fp hp pEnt m0 s0 q0 bs entries k) fun s => by
      by_cases hPs : KeepScr 9 s0 s ∧ s slotEntRem = k + 1 ∧ s slotEntCell = cellPtr m0 (m0 (pEnt + 1)) d
      swap
      · exact detVacEx fun _ ⟨_, hk0, _, h1, h2, _⟩ => hPs ⟨hk0, h1, h2⟩
      obtain ⟨hk0, hs_rem, hs_cell⟩ := hPs; let oB := oL + 1
      have hbB : BlockAt p oB (entStepPre ++ (emitBe4 ++ (rdScr slotTmp u1 ++ (step1 ++
          (emitKey32 (oB + 128) ++ (rdScr slotEntRem xS ++ [.const xE 0])))))) := by
        unfold entBody at hbody; simpa only [List.append_assoc] using hbody
      obtain ⟨hb1, hbR1⟩ := blkSplit (oB := oB + 30) hbB (by simp)
      obtain ⟨hb2, hbR2⟩ := blkSplit (oB := oB + 122) hbR1 (by simp)
      let cell := cellPtr m0 (m0 (pEnt + 1)) d
      let s' := Function.update (Function.update (Function.update s slotEntCell (m0 (cell + 1))) slotEntRem k) slotTmp (m0 cell)
      have hk' : KeepScr 9 s0 s' := keepScr_trans hk0 (keepScr_trans (keepScr_update _ slotEntCell _ (by decide))
        (keepScr_trans (keepScr_update _ slotEntRem _ (by decide)) (keepScr_update _ slotTmp _ (by decide))))
      have hs'_rem : s' slotEntRem = k := by dsimp only [s']; rw [Function.update_of_ne (by decide), Function.update_self]
      have hs'_cell : s' slotEntCell = cellPtr m0 (m0 (pEnt + 1)) (N - k) := by
        dsimp only [s']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_self, ← hd1, cellPtr_succ_right]
      have d1 := detMonoEx (spec := spec) (M := M)
        (Pre' := fun c => JoinSt w fp hp m0 s q0 bs_d c ∧ KeepScr 9 s0 s ∧ k + 1 ≤ N ∧ s slotEntRem = k + 1 ∧
          s slotEntCell = cellPtr m0 (m0 (pEnt + 1)) d ∧ c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
        (entStepPre_det oB hb0 cell k hb1 fp hp m0 s q0 bs_d entries[d] hw hcell_lt
          ⟨hpE, huIdx, hKey⟩ hfh (fits_mono hfN (by omega)) hs_cell hs_rem) (fun _ h => h.1) (fun _ _ _ h => h)
      have d2 := emitBe4_det (spec := spec) (M := M) (oB + 30) entries[d].1 hb2 fp hp m0 s' q0 bs_d hw
        (fits_64 hw (lt_trans huIdx.2.1 (by decide))) (joinRoom_mono hr (by omega))
      exact jSeq (detSeqEx d1 d2) (jPreRd slotTmp hbR2 hw hfh (by simp [s', cell]) fun hb =>
        jPreS1 hb hw hpE hfh rfl fun hb => by
          obtain ⟨hbK, hbRel⟩ := blkSplit (oB := oB + 178) hb (by simp; omega)
          exact detSeqEx (emitKey32_det (oB + 128) hb0 (m0 (m0 cell + 1)) hbK fp hp m0 s' q0
            (bs_d ++ be4 entries[d].1) entries[d].2 hw hKey (joinRoom_mono hr (by simp; omega)))
            (detMonoEx (jReloadRem slotEntRem hbRel hw hfh hs'_rem) (fun _ h => h)
              (fun _ _ _ ⟨hj, hS, hE⟩ => ⟨s', by rw [hbs_next]; exact hj, hk', by omega, hs'_rem, hs'_cell, hS, hE⟩))
            rfl rfl (by omega))
  have hLoop := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 1580) (.eq xS xE)
    (PrevEntInv w fp hp pEnt m0 s0 q0 bs entries) (fun c => c.data.regs xS) hbr hjmp
    (fun _ c pc' ⟨s, hj, h1, h2, h3, h4, hS, hE⟩ => ⟨s, joinSt_goto c pc' hj, h1, h2, h3, h4, hS, hE⟩)
    (fun _ _ ⟨_, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨_, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ ⟨_, _, _, _, _, _, hS, _⟩ => hS) hBody N
  exact detSeqEx hInit (detMonoEx hLoop (fun _ h => h)
    (fun _ _ _ ⟨s', hj', hk0, _⟩ => ⟨s', hk0, by simpa [N, Nat.sub_zero, List.take_length] using hj'⟩))
    rfl rfl (by rw [loopT_const]; omega)

private theorem emitPrevField_det (o pDir p1 p2 hb0 : Nat) (hb : BlockAt p o (emitPrevField o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat)
    (bs tail : List (BitVec 8)) (entries : List PrevEntry)
    (hw : 64 ≤ w) (hp0 : pDir + 1 < hp) (hp1 : p1 + 1 < hp) (hp2 : p2 + 1 < hp)
    (hm1 : m0 (pDir + 1) = p1) (hm2 : m0 (p1 + 1) = p2) (hs_dir : s slotDirPtr = pDir)
    (hent : ListAt (PrevEntryAt w hb0 hp m0) w hp m0 (m0 p2) entries)
    (htail : BytesAt w hb0 hp m0 (m0 (p2 + 1)) tail)
    (hfPv : Fits w (36 * entries.length + 35))
    (hr : JoinRoom w hp (bs.length + (encBytesField 0x1a#8 (encPrev entries tail)).length)) :
    ∃ g, DetB (spec := spec) w M p o 353
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = p2) g
      (fun _ c' => ∃ s', KeepScr 9 s s' ∧
        JoinSt w fp hp m0 s' q0 (bs ++ encBytesField 0x1a#8 (encPrev entries tail)) c')
      (1600 * entries.length + 1800) := by
  have hfh := joinRoom_hfh hr
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 16) hb (by simp)
  obtain ⟨_, h1r⟩ := calcPrevLen_det (spec := spec) (M := M) o p2 hb0 hb1 fp hp m0 s q0 bs tail entries hw hp2 hent htail hfh hfPv
  have d1 := detLiftEx (spec := spec) (M := M)
    (Post := fun c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xA = (encPrev entries tail).length ∧ True)
    h1r (fun _ h => h) (fun _ _ _ ⟨hj, hA, _⟩ => ⟨hj, hA, trivial⟩)
  refine detSeqEx d1 (jWhenZero (lb := 334) (t := 1600 * entries.length + 1784) xA xE _ hb2 (v := (encPrev entries tail).length) (P := fun _ => True) hw
    (by decide) (by decide) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩) (by simp) rfl
    (fun h0 => ⟨by omega, fun _ hj _ => by
      have hn : encPrev entries tail = [] := List.eq_nil_of_length_eq_zero h0
      exact ⟨s, keepScr_refl 9 s, by simpa [hn, encBytesField] using hj⟩⟩)
    (fun hne hbB => ⟨?_, by omega⟩)) rfl rfl (by omega)
  have hne' : (encPrev entries tail).isEmpty = false := Bool.eq_false_iff.mpr fun h => hne (by simp [List.isEmpty_iff.mp h])
  let pvL := (encPrev entries tail).length
  have hpv_eq : encBytesField 0x1a#8 (encPrev entries tail) =
      ([0x1a#8] ++ leb (pvL % 2 ^ 64)) ++ (entries.flatMap fun e => be4 e.1 ++ le32 e.2) ++ tail.take 35 := by
    simp only [encBytesField, hne', Bool.false_eq_true, ↓reduceIte, encBytesUncond, pvL]; unfold encPrev; simp only [List.append_assoc]
  have hpv_len : (encBytesField 0x1a#8 (encPrev entries tail)).length =
      1 + (leb (pvL % 2 ^ 64)).length + 36 * entries.length + (tail.take 35).length := by
    rw [hpv_eq]; simp only [List.length_append, List.length_singleton, prevEntries_flat_len]
  have hbB' : BlockAt p (o + 18) ([.copy xF xA] ++ (emitSubHdr 0x1a#8 (o + 19) ++
      (rdScr slotDirPtr u1 ++ (step1 ++ (step1 ++ (step0 ++ (emitPrevEntries (o + 93) ++
        (rdScr slotDirPtr u1 ++ (step1 ++ (step1 ++ (step1 ++ copyTake35 (o + 300)))))))))))) := by
    unfold emitPrevBody at hbB; simpa only [List.append_assoc, Nat.add_assoc] using hbB
  obtain ⟨hbCp, hbR1⟩ := blkSplit (oB := o + 19) hbB' (by simp)
  obtain ⟨hbHdr, hbR2⟩ := blkSplit (oB := o + 83) hbR1 (by simp)
  have d0 : ∃ g, DetB (spec := spec) w M p (o + 18) 1
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs xA = pvL ∧ True) g
      (fun _ c' => JoinSt w fp hp m0 s q0 bs c' ∧ c'.data.regs xF = pvL) 1 :=
    ⟨execs [.copy xF xA], (det_straight [.copy xF xA] (o + 18) hbCp).mono' (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨hc, hA, _⟩ _ => ⟨joinSt_regOnly hc (by rfl), by det_simp [hA]⟩) le_rfl⟩
  let bs1 := bs ++ ([0x1a#8] ++ leb (pvL % 2 ^ 64))
  let bs2 := bs1 ++ entries.flatMap (fun e => be4 e.1 ++ le32 e.2)
  refine jSeq (detSeqEx d0 (emitSubHdr_det 0x1a#8 (o + 19) pvL hbHdr fp hp m0 s q0 bs hw (joinRoom_mono hr (by omega))))
    (jPreRd slotDirPtr hbR2 hw hfh hs_dir fun hb =>
      jPreS1 hb hw hp0 hfh hm1 fun hb =>
        jPreS1 hb hw hp1 hfh hm2 fun hb =>
          jPreS0 hb (by omega) fun hb => by
            obtain ⟨hbEnt, hbTail⟩ := blkSplit (oB := o + 288) hb (by simp)
            refine jSeqKeep1 (emitPrevEntries_det (o + 93) hb0 (m0 p2) hbEnt fp hp m0 s q0 bs1 entries hw hent
              (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
              (fun s1 hk1 => ?_)
            have hs1 : s1 slotDirPtr = pDir := by rw [hk1 slotDirPtr (by decide), hs_dir]
            exact jPreRd slotDirPtr hbTail hw hfh hs1 fun hb =>
              jPreS1 hb hw hp0 hfh hm1 fun hb =>
                jPreS1 hb hw hp1 hfh hm2 fun hb =>
                  jPreS1 hb hw hp2 hfh rfl fun hb =>
                    detMonoEx (copyTake35_det (o + 300) hb0 (m0 (p2 + 1)) hb fp hp m0 s1 q0 bs2 tail hw htail
                      (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton, prevEntries_flat_len]; omega)))
                      (fun _ h => h) (fun _ _ _ hj => ⟨s1, hk1, by rw [hpv_eq]; simpa [bs2, bs1, List.append_assoc] using hj⟩))

private theorem emitOptDir_det (tag : BitVec 8) (o pOpt hb0 : Nat)
    (hb : BlockAt p o (emitOptDir tag o)) (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat)
    (q0 : Nat) (bs : List (BitVec 8)) (d? : Option DirData)
    (hw : 64 ≤ w) (hd : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?)
    (hfD : Fits w (optDirExtra d?))
    (hr : JoinRoom w hp (bs.length + (encOptDir tag d?).length)) :
    ∃ g, DetB (spec := spec) w M p o 738
      (fun c => JoinSt w fp hp m0 s q0 bs c ∧ c.data.regs u1 = pOpt) g
      (fun _ c' => ∃ s', KeepScr 8 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encOptDir tag d?) c')
      (optDirExtra d?) := by
  refine detMonoEx (jWhenZero (lb := 735) (t := optDirExtra d?) u1 u4 _ hb (v := pOpt) (P := fun _ => True) hw (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩)
    (by simp only [List.length_append, step0_length, step1_length, wrScr_length, rdScr_length,
          dirRawLen_length, emitSubHdr_length, emitU32Field_length, emitBytesField_length, emitPrevField_length]) rfl
    (fun hp0 => ⟨by cases d? <;> simp [optDirExtra, dirExtra], fun _ hj _ => by
      cases d? with
      | none => exact ⟨s, keepScr_refl 8 s, by simpa [encOptDir] using hj⟩
      | some _ => exact absurd hp0 (by have := hd.1; omega)⟩)
    (fun hpne hbB => ⟨?_, by cases d? with | none => exact absurd hd hpne | some _ => simp [optDirExtra, dirExtra]⟩))
    (fun _ ⟨hj, hu1⟩ => ⟨hj, hu1, trivial⟩) (fun _ _ _ h => h)
  cases d? with
  | none => exact absurd hd hpne
  | some d =>
    obtain ⟨_, hp_lt, hDir⟩ := hd; have hfh := joinRoom_hfh hr
    have hfDir : Fits w (dirExtra d) := by simpa [optDirExtra] using hfD
    let pDir := m0 pOpt; obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTailD⟩ := hDir
    let rawL := (encDirRaw d).length
    have hdir_eq : encOptDir tag (some d) = ([tag] ++ leb (rawL % 2 ^ 64)) ++ encU32Field 0x08#8 d.1 ++
        encBytesField 0x12#8 d.2.1 ++ encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2) := by
      simp [encOptDir, encSubMsg, encDirRaw, rawL, List.append_assoc]
    have hdir_len : (encOptDir tag (some d)).length = 1 + (leb (rawL % 2 ^ 64)).length +
        (encU32Field 0x08#8 d.1).length + (encBytesField 0x12#8 d.2.1).length +
        (encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)).length := by
      rw [hdir_eq]; simp only [List.length_append, List.length_singleton]
    simp only [List.append_assoc] at hbB
    let s1 := Function.update s slotDirPtr pDir
    have hk1 : KeepScr 8 s s1 := keepScr_update s slotDirPtr pDir (by decide)
    have hs1_id : Function.update s1 slotDirPtr pDir = s1 := by
      funext j; dsimp only [s1]; by_cases hj : j = slotDirPtr <;> simp [hj]
    let bs1 := bs ++ ([tag] ++ leb (rawL % 2 ^ 64))
    let bs2 := bs1 ++ encU32Field 0x08#8 d.1
    let bs3 := bs2 ++ encBytesField 0x12#8 d.2.1
    refine detMonoEx (t := optDirExtra (some d) - 3) (jPreS0 hbB hp_lt (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
      jPreWr slotDirPtr hb hw hfh (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb => by
        obtain ⟨hbLen, hbR1⟩ := blkSplit (oB := o + 113) hb (by simp)
        obtain ⟨hbHdr, hbR2⟩ := blkSplit (oB := o + 177) hbR1 (by simp)
        have dLen := detMonoEx (spec := spec) (M := M)
          (Post' := fun c' => JoinSt w fp hp m0 s1 q0 bs c' ∧ c'.data.regs xF = rawL)
          (dirRawLen_det (o + 6) pDir hb0 hbLen fp hp m0 s1 q0 bs d hw
            ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTailD⟩ hfh hfDir)
          (fun _ h => h) (fun _ _ _ ⟨hj, hF⟩ => ⟨by simpa [hs1_id] using hj, hF⟩)
        refine jSeq (detSeqEx dLen (emitSubHdr_det tag (o + 113) rawL hbHdr fp hp m0 s1 q0 bs hw (joinRoom_mono hr (by omega))))
          (jPreRd slotDirPtr hbR2 hw hfh (Function.update_self slotDirPtr pDir s) (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
            jPreS0 hb (by omega) (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb => by
              obtain ⟨hbU, hbR3⟩ := blkSplit (oB := o + 247) hb (by simp)
              exact jSeq (emitU32Field_det 0x08#8 (o + 181) (m0 pDir) d.1 hbU fp hp m0 s1 q0 bs1 hw huCtr
                (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
                (jPreRd slotDirPtr hbR3 hw hfh (Function.update_self slotDirPtr pDir s) (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
                  jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
                    jPreS0 hb (by omega) (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb => by
                      obtain ⟨hbB2, hbR4⟩ := blkSplit (oB := o + 375) hb (by simp)
                      refine jSeqKeep1 (emitBytesField_det 0x12#8 (o + 254) (m0 p1) hb0 hbB2 fp hp m0 s1 q0 bs2 d.2.1 hw hNext
                        (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton]; omega)))
                        (fun s2 hk2 => ?_) (ht := by simp only [optDirExtra, dirExtra]; omega)
                      have hs2 : s2 slotDirPtr = pDir := by rw [hk2 slotDirPtr (by decide)]; simp [s1]
                      exact jPreRd slotDirPtr hbR4 hw hfh hs2 (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
                        jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
                          jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [optDirExtra, dirExtra]; omega) fun hb =>
                            detMonoEx (emitPrevField_det (o + 384) pDir p1 p2 hb0 hb fp hp m0 s2 q0 bs3 d.2.2.2 d.2.2.1
                              hw hp0 hp1 hp2 hm1 hm2 hs2 hEnt hTailD (fits_mono hfDir (by simp only [dirExtra]; omega))
                              (joinRoom_mono hr (by simp only [bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                              (fun _ h => h) (fun _ _ _ ⟨s3, hk3, hj⟩ =>
                                ⟨s3, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2) (keepScr_mono (by decide) hk3)),
                                 by rw [hdir_eq]; simpa [bs3, bs2, bs1, List.append_assoc] using hj⟩)
                              (by simp only [optDirExtra, dirExtra]; omega))
                (ht := by simp only [optDirExtra, dirExtra]; omega))
          (ht := by simp only [optDirExtra, dirExtra]; omega))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)

private theorem loopT_rev_eq {α : Type} (f : α → Nat) :
    ∀ xs : List α,
      loopT (fun k => if h : xs.length - (k + 1) < xs.length then f (xs[xs.length - (k + 1)]'h) else 0)
        xs.length = (xs.map f).sum + 2 * xs.length + 1
  | [] => by simp [loopT]
  | x :: tl => by
    simp only [List.length_cons]; rw [loopT_succ]
    have htop : (if h : (tl.length + 1) - (tl.length + 1) < tl.length + 1
        then f ((x :: tl)[(tl.length + 1) - (tl.length + 1)]'h) else 0) = f x := by simp
    have hcongr : loopT (fun k => if h : (tl.length + 1) - (k + 1) < tl.length + 1
          then f ((x :: tl)[(tl.length + 1) - (k + 1)]'h) else 0) tl.length =
        loopT (fun k => if h : tl.length - (k + 1) < tl.length
          then f (tl[tl.length - (k + 1)]'h) else 0) tl.length := by
      unfold loopT; congr 2; apply List.map_congr_left; intro k hk
      have hk_lt : k < tl.length := List.mem_range.mp hk
      have hidx : (tl.length + 1) - (k + 1) = (tl.length - (k + 1)) + 1 := by omega
      simp only [show (tl.length + 1) - (k + 1) < tl.length + 1 by omega,
        show tl.length - (k + 1) < tl.length by omega, ↓reduceDIte]
      congr 1; simp only [hidx, List.getElem_cons_succ]
    rw [htop, hcongr, loopT_rev_eq f tl, List.map_cons, List.sum_cons]; omega

@[expose] def EmitLinksInv (w fp hp pLks : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat) (q0 : Nat)
    (bs : List (BitVec 8)) (lks : List LinkData) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let N := lks.length
  ∃ s, JoinSt w fp hp m0 s q0 (bs ++ encLinks (lks.take (N - k))) c ∧
    KeepScr 5 s0 s ∧ k ≤ N ∧ s slotLinkRem = k ∧
    s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) (N - k) ∧ c.data.regs xS = k ∧ c.data.regs xE = 0

private theorem emitLinksLoop_det (o hb0 pLks : Nat) (hb : BlockAt p o (emitLinksLoop o))
    (fp hp : Nat) (m0 : Nat → Nat) (s0 : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (lks : List LinkData) (hw : 64 ≤ w)
    (hlks : ListAt (LinkAt w hb0 hp m0) w hp m0 pLks lks)
    (hfLks : ∀ j (hj : j < lks.length), Fits w (linkExtra lks[j]))
    (hr : JoinRoom w hp (bs.length + (encLinks lks).length)) :
    ∃ g, DetB (spec := spec) w M p o 1871
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pLks) g
      (fun _ c' => ∃ s', KeepScr 5 s0 s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encLinks lks) c')
      ((lks.map linkExtra).sum + 2 * lks.length + 20) := by
  obtain ⟨hpLks, hmLks, hfN, hcells⟩ := hlks; have hfh := joinRoom_hfh hr; let N := lks.length
  obtain ⟨hbI, hbW⟩ := blkSplit (oB := o + 11) hb (by simp)
  have hInit : ∃ g, DetB (spec := spec) w M p o 11
      (fun c => JoinSt w fp hp m0 s0 q0 bs c ∧ c.data.regs u1 = pLks) g
      (fun _ c' => EmitLinksInv w fp hp pLks m0 s0 q0 bs lks N c') 11 :=
    detMonoEx (listInit_det slotLinkRem slotLinkCell o pLks N
      (by unfold emitLinksInit at hbI; simpa only [List.append_assoc] using hbI) fp hp m0 s0 q0 bs hw hpLks hmLks hfh)
      (fun _ h => h) (fun _ _ _ ⟨hj, hS, hE⟩ =>
        ⟨_, by simpa [N, encLinks] using hj, keepScr_trans (keepScr_update _ slotLinkRem _ (by decide))
          (keepScr_update _ slotLinkCell _ (by decide)), le_rfl,
         by simp [slotLinkCell, slotLinkRem, N], by simp [N, cellPtr, slotLinkCell], hS, hE⟩)
  let oL := o + 11
  let tB : Nat → Nat := fun k => if h : lks.length - (k + 1) < lks.length then linkExtra (lks[lks.length - (k + 1)]'h) else 0
  obtain ⟨hbr, hbody, hjmp⟩ := loopParts 1858 hbW
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oL + 1) 1858
      (EmitLinksInv w fp hp pLks m0 s0 q0 bs lks (k + 1)) fn
      (fun _ c' => EmitLinksInv w fp hp pLks m0 s0 q0 bs lks k c') (tB k) := fun k => by
    by_cases hk : k < N
    swap
    · exact detVacEx fun _ ⟨_, _, _, hk', _⟩ => by omega
    let d := N - (k + 1)
    have hd_lt : d < lks.length := by omega
    have hd1 : d + 1 = N - k := by omega
    rw [show tB k = linkExtra lks[d] by dsimp only [tB, d, N]; rw [dite_eq_left hd_lt]]
    obtain ⟨hcell_lt, hpLk, hs1_opt, hs2_opt⟩ := hcells d hd_lt; have hf_lk := hfLks d hd_lt
    let bs_d := bs ++ encLinks (lks.take d); let rawL := (encLinkRaw lks[d]).length
    have hsub_le : (encLinks (lks.take (N - k))).length ≤ (encLinks lks).length := by
      have hs : lks = lks.take (N - k) ++ lks.drop (N - k) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hs]
      simp only [encLinks, List.flatMap_append, List.length_append]
      exact Nat.le_add_right _ _
    have hbs_next : bs ++ encLinks (lks.take (N - k)) =
        ((bs_d ++ ([0x1a#8] ++ leb (rawL % 2 ^ 64))) ++ encOptDir 0x0a#8 lks[d].1) ++ encOptDir 0x12#8 lks[d].2 := by
      rw [← hd1, encLinks_take_succ lks hd_lt]; simp only [bs_d, rawL, encSubMsg, encLinkRaw, List.append_assoc]
    have hlen_next : bs.length + (encLinks (lks.take (N - k))).length =
        bs_d.length + 1 + (leb (rawL % 2 ^ 64)).length + (encOptDir 0x0a#8 lks[d].1).length + (encOptDir 0x12#8 lks[d].2).length := by
      have := congrArg List.length hbs_next; simp only [List.length_append, List.length_singleton] at this; omega
    refine jLift (fp := fp) (hp := hp) (m0 := m0) (q0 := q0) (bs := bs_d)
      (P := fun s c => KeepScr 5 s0 s ∧ k + 1 ≤ N ∧ s slotLinkRem = k + 1 ∧
        s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d ∧ c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
      (Post := EmitLinksInv w fp hp pLks m0 s0 q0 bs lks k) fun s => by
      by_cases hPs : KeepScr 5 s0 s ∧ s slotLinkRem = k + 1 ∧ s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d
      swap
      · exact detVacEx fun _ ⟨_, hk0, _, h1, h2, _⟩ => hPs ⟨hk0, h1, h2⟩
      obtain ⟨hk0, hs_rem, hs_cell⟩ := hPs; let oB := oL + 1
      have hbB : BlockAt p oB (linksLenStepPre ++ (linkRawLen (oB + 19) ++ (emitSubHdr 0x1a#8 (oB + 304) ++
          (rdScr slotLinkPtr u1 ++ (step0 ++ (emitOptDir 0x0a#8 (oB + 372) ++
            (rdScr slotLinkPtr u1 ++ (step1 ++ (emitOptDir 0x12#8 (oB + 1116) ++
              (rdScr slotLinkRem xS ++ [.const xE 0])))))))))) := by
        unfold emitLinksBody at hbody; simpa only [List.append_assoc] using hbody
      obtain ⟨hb1, hbR1⟩ := blkSplit (oB := oB + 19) hbB (by simp)
      obtain ⟨hb2, hbR2⟩ := blkSplit (oB := oB + 304) hbR1 (by simp)
      let cell := cellPtr m0 (m0 (pLks + 1)) d
      let s1 := Function.update (Function.update s slotLinkCell (m0 (cell + 1))) slotLinkRem k
      have hk1 : KeepScr 5 s0 s1 := keepScr_trans hk0 (keepScr_trans
        (keepScr_update _ slotLinkCell _ (by decide)) (keepScr_update _ slotLinkRem _ (by decide)))
      have hs1_rem : s1 slotLinkRem = k := by simp [s1]
      have hs1_cell : s1 slotLinkCell = cellPtr m0 (m0 (pLks + 1)) (N - k) := by
        dsimp only [s1]; rw [Function.update_of_ne (by decide), Function.update_self, ← hd1, cellPtr_succ_right]
      have dPre := detMonoEx (spec := spec) (M := M)
        (Pre' := fun c => JoinSt w fp hp m0 s q0 bs_d c ∧ KeepScr 5 s0 s ∧ k + 1 ≤ N ∧ s slotLinkRem = k + 1 ∧
          s slotLinkCell = cellPtr m0 (m0 (pLks + 1)) d ∧ c.data.regs xS = k + 1 ∧ c.data.regs xE = 0)
        (linksLenStepPre_det oB cell k hb1 fp hp m0 s q0 bs_d hw hcell_lt hfh
          (fits_mono hfN (by omega)) hs_cell hs_rem) (fun _ h => h.1) (fun _ _ _ h => h)
      have d12 := detSeqEx dPre (linkRawLen_det (oB + 19) (m0 cell) hb0 hb2 fp hp m0 s1 q0 bs_d lks[d]
        hw ⟨hpLk, hs1_opt, hs2_opt⟩ hfh hf_lk) rfl rfl le_rfl
      refine jSeqKeepP (P1 := fun s2 => s2 slotLinkPtr = m0 cell) d12 (fun s2 hk2 hs2 => ?_)
        (ht := by simp only [linkExtra]; omega)
      obtain ⟨hbH, hbR3⟩ := blkSplit (oB := oB + 368) hbR2 (by simp)
      let bs1 := bs_d ++ ([0x1a#8] ++ leb (rawL % 2 ^ 64))
      let bs2 := bs1 ++ encOptDir 0x0a#8 lks[d].1
      let bs3 := bs2 ++ encOptDir 0x12#8 lks[d].2
      refine jSeq (emitSubHdr_det 0x1a#8 (oB + 304) rawL hbH fp hp m0 s2 q0 bs_d hw (joinRoom_mono hr (by omega)))
        (jPreRd slotLinkPtr hbR3 hw hfh hs2 (ht := by simp only [linkExtra]; omega) fun hb =>
          jPreS0 hb (by dsimp only [cell]; omega) (ht := by simp only [linkExtra]; omega) fun hb => by
            obtain ⟨hbD1, hbR4⟩ := blkSplit (oB := oB + 1110) hb (by simp; omega)
            refine jSeqKeep1 (emitOptDir_det 0x0a#8 (oB + 372) (m0 (m0 cell)) hb0 hbD1 fp hp m0 s2 q0 bs1 lks[d].1
              hw hs1_opt (fits_mono hf_lk (by simp only [linkExtra]; omega))
              (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
              (fun s3 hk3 => ?_) (ht := by simp only [linkExtra]; omega)
            have hs3 : s3 slotLinkPtr = m0 cell := by rw [hk3 slotLinkPtr (by decide), hs2]
            exact jPreRd slotLinkPtr hbR4 hw hfh hs3 (ht := by simp only [linkExtra]; omega) fun hb =>
              jPreS1 hb hw hpLk hfh rfl (ht := by simp only [linkExtra]; omega) fun hb => by
                obtain ⟨hbD2, hbRel⟩ := blkSplit (oB := oB + 1854) hb (by simp; omega)
                refine jSeqKeep1 (emitOptDir_det 0x12#8 (oB + 1116) (m0 (m0 cell + 1)) hb0 hbD2 fp hp m0 s3 q0 bs2 lks[d].2
                  hw hs2_opt (fits_mono hf_lk (by simp only [linkExtra]; omega))
                  (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton]; omega)))
                  (fun s4 hk4 => ?_) (ht := by simp only [linkExtra]; omega)
                have hs4_rem : s4 slotLinkRem = k := by
                  rw [hk4 slotLinkRem (by decide), hk3 slotLinkRem (by decide), hk2 slotLinkRem (by decide), hs1_rem]
                have hs4_cell : s4 slotLinkCell = cellPtr m0 (m0 (pLks + 1)) (N - k) := by
                  rw [hk4 slotLinkCell (by decide), hk3 slotLinkCell (by decide), hk2 slotLinkCell (by decide), hs1_cell]
                exact detMonoEx (jReloadRem slotLinkRem hbRel hw hfh hs4_rem) (fun _ h => h)
                  (fun _ _ _ ⟨hj, hS, hE⟩ => ⟨s4, by rw [hbs_next]; exact hj,
                    keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2)
                      (keepScr_trans (keepScr_mono (by decide) hk3) (keepScr_mono (by decide) hk4))),
                    by omega, hs4_rem, hs4_cell, hS, hE⟩) (by simp only [linkExtra]; omega))
        (ht := by simp only [linkExtra]; omega)
  have hLoop := det_loopK (spec := spec) (w := w) (M := M) (p := p) tB (.eq xS xE)
    (EmitLinksInv w fp hp pLks m0 s0 q0 bs lks) (fun c => c.data.regs xS) hbr hjmp
    (fun _ c pc' ⟨s, hj, h1, h2, h3, h4, hS, hE⟩ => ⟨s, joinSt_goto c pc' hj, h1, h2, h3, h4, hS, hE⟩)
    (fun _ _ ⟨_, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨_, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE])
    (fun _ _ ⟨_, _, _, _, _, _, hS, _⟩ => hS) hBody N
  exact detSeqEx hInit (detMonoEx hLoop (fun _ h => h) (fun _ _ _ ⟨s', hj', hk0, _⟩ =>
    ⟨s', hk0, by simpa [N, Nat.sub_zero, List.take_length] using hj'⟩))
    rfl rfl (by have := loopT_rev_eq linkExtra lks; dsimp only [tB, N]; omega)

/-! ## 6. Top-level segments (`segVn`, `segCh`, `segV1`) and `spqrJoin_det` -/

private theorem segVn_det (o hb0 : Nat) (hb : BlockAt p o (segVn o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (vn? : Option VnData) (hw : 64 ≤ w)
    (hvn : OptAt (VnAt w hb0 hp m0) hp m0 (s slotVnOpt) vn?)
    (hfVn : Fits w (vnExtra vn?))
    (hr : JoinRoom w hp (bs.length + (encOptVn vn?).length)) :
    ∃ g, DetB (spec := spec) w M p o 832 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => ∃ s', KeepScr 3 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encOptVn vn?) c')
      (vnExtra vn?) := by
  have hfh := joinRoom_hfh hr
  have hb' : BlockAt p o (rdScr slotVnOpt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ vnRawLen (o + 6) ++ emitSubHdr 0x0a#8 (o + 195) ++
        rdScr slotCur u1 ++ step0 ++ emitBytesField 0x0a#8 (o + 263) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitI32Field 0x10#8 (o + 391) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitI32Field 0x18#8 (o + 477) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x22#8 (o + 565)) (o + 4))) := by
    unfold segVn at hb; simpa only [List.append_assoc] using hb
  refine jPreRd slotVnOpt hb' hw hfh rfl (fun hb =>
    detMonoEx (jWhenZero (lb := 826) (t := vnExtra vn? - 3) u1 u4 _ hb (v := s slotVnOpt) (P := fun _ => True) hw (by decide) (by decide)
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩)
      (by simp only [List.length_append, step0_length, step1_length, rdScr_length, vnRawLen_length,
            emitSubHdr_length, emitBytesField_length, emitI32Field_length, emitOptParams_length]) rfl
      (fun hs0 => ⟨by cases vn? <;> simp [vnExtra], fun _ hj _ => by
        cases vn? with
        | none => exact ⟨s, keepScr_refl 3 s, by simpa [encOptVn] using hj⟩
        | some _ => exact absurd hs0 (by have := hvn.1; omega)⟩)
      (fun hsne hbB => ⟨?_, by cases vn? with | none => exact absurd hvn hsne | some _ => simp [vnExtra]⟩))
      (fun _ ⟨hj, hu1⟩ => ⟨hj, hu1, trivial⟩) (fun _ _ _ h => h) (by omega)) (ht := by cases vn? <;> simp [vnExtra])
  cases vn? with
  | none => exact absurd hvn hsne
  | some vn =>
    obtain ⟨_, hp_lt, hVn⟩ := hvn; let pVn := m0 (s slotVnOpt)
    obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ := hVn
    let rawL := (encVnRaw vn).length
    have hvn_eq : encOptVn (some vn) = ([0x0a#8] ++ leb (rawL % 2 ^ 64)) ++ encBytesField 0x0a#8 vn.1 ++
        encI32Field 0x10#8 vn.2.1 ++ encI32Field 0x18#8 vn.2.2.1 ++ encOptParams 0x22#8 vn.2.2.2 := by
      simp [encOptVn, encSubMsg, encVnRaw, rawL, List.append_assoc]
    have hvn_len : (encOptVn (some vn)).length = 1 + (leb (rawL % 2 ^ 64)).length + (encBytesField 0x0a#8 vn.1).length +
        (encI32Field 0x10#8 vn.2.1).length + (encI32Field 0x18#8 vn.2.2.1).length + (encOptParams 0x22#8 vn.2.2.2).length := by
      rw [hvn_eq]; simp only [List.length_append, List.length_singleton]
    simp only [List.append_assoc] at hbB
    let bs1 := bs ++ ([0x0a#8] ++ leb (rawL % 2 ^ 64)); let bs2 := bs1 ++ encBytesField 0x0a#8 vn.1
    let bs3 := bs2 ++ encI32Field 0x10#8 vn.2.1; let bs4 := bs3 ++ encI32Field 0x18#8 vn.2.2.1
    refine detMonoEx (t := vnExtra (some vn) - 6) (jPreS0 hbB hp_lt (ht := by simp only [vnExtra]; omega) fun hb => by
      obtain ⟨hbLen, hbR1⟩ := blkSplit (oB := o + 195) hb (by simp)
      refine jSeqKeepP (P1 := fun s1 => s1 slotCur = pVn)
        (vnRawLen_det (o + 6) pVn hb0 hbLen fp hp m0 s q0 bs vn hw
          ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ hfh hfVn)
        (fun s1 hk1 hs1 => ?_) (ht := by simp only [vnExtra]; omega)
      obtain ⟨hbHdr, hbR2⟩ := blkSplit (oB := o + 259) hbR1 (by simp)
      refine jSeq (emitSubHdr_det 0x0a#8 (o + 195) rawL hbHdr fp hp m0 s1 q0 bs hw (joinRoom_mono hr (by omega)))
        (jPreRd slotCur hbR2 hw hfh hs1 (ht := by simp only [vnExtra]; omega) fun hb =>
          jPreS0 hb (by dsimp only [pVn]; omega) (ht := by simp only [vnExtra]; omega) fun hb => by
            obtain ⟨hbB1, hbR3⟩ := blkSplit (oB := o + 384) hb (by simp)
            refine jSeqKeep1 (emitBytesField_det 0x0a#8 (o + 263) (m0 pVn) hb0 hbB1 fp hp m0 s1 q0 bs1 vn.1 hw hAuth
              (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
              (fun s2 hk2 => ?_) (ht := by simp only [vnExtra]; omega)
            have hs2 : s2 slotCur = pVn := by rw [hk2 slotCur (by decide), hs1]
            exact jPreRd slotCur hbR3 hw hfh hs2 (ht := by simp only [vnExtra]; omega) fun hb =>
              jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [vnExtra]; omega) fun hb =>
                jPreS0 hb (by omega) (ht := by simp only [vnExtra]; omega) fun hb => by
                  obtain ⟨hbI1, hbR4⟩ := blkSplit (oB := o + 467) hb (by simp)
                  exact jSeq (emitI32Field_det 0x10#8 (o + 391) (m0 p1) vn.2.1 hbI1 fp hp m0 s2 q0 bs2 hw hDir
                    (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton]; omega)))
                    (jPreRd slotCur hbR4 hw hfh hs2 (ht := by simp only [vnExtra]; omega) fun hb =>
                      jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [vnExtra]; omega) fun hb =>
                        jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [vnExtra]; omega) fun hb =>
                          jPreS0 hb (by omega) (ht := by simp only [vnExtra]; omega) fun hb => by
                            obtain ⟨hbI2, hbR5⟩ := blkSplit (oB := o + 553) hb (by simp)
                            exact jSeq (emitI32Field_det 0x18#8 (o + 477) (m0 p2) vn.2.2.1 hbI2 fp hp m0 s2 q0 bs3 hw hMin
                              (joinRoom_mono hr (by simp only [bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                              (jPreRd slotCur hbR5 hw hfh hs2 (ht := by simp only [vnExtra]; omega) fun hb =>
                                jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [vnExtra]; omega) fun hb =>
                                  jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [vnExtra]; omega) fun hb =>
                                    jPreS1 hb hw hp2 hfh rfl (ht := by simp only [vnExtra]; omega) fun hb =>
                                      detMonoEx (emitOptParams_det 0x22#8 (o + 565) (m0 (p2 + 1)) hb fp hp m0 s2 q0 bs4 vn.2.2.2 hw hCp
                                        (joinRoom_mono hr (by simp only [bs4, bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                                        (fun _ h => h) (fun _ _ _ ⟨s3, hk3, hj⟩ =>
                                          ⟨s3, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2) (keepScr_mono (by decide) hk3)),
                                           by rw [hvn_eq]; simpa [bs4, bs3, bs2, bs1, List.append_assoc] using hj⟩)
                                        (by simp only [vnExtra]; omega))
                              (ht := by simp only [vnExtra]; omega))
                    (ht := by simp only [vnExtra]; omega))
        (ht := by simp only [vnExtra]; omega))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)

private theorem segCh_det (o hb0 : Nat) (hb : BlockAt p o (segCh o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (ch? : Option ChainData) (hw : 64 ≤ w)
    (hch : OptAt (ChainAt w hb0 hp m0) hp m0 (s slotChOpt) ch?)
    (hfCh : Fits w (chExtra ch?))
    (hr : JoinRoom w hp (bs.length + (encOptChain ch?).length)) :
    ∃ g, DetB (spec := spec) w M p o 3205 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => ∃ s', KeepScr 3 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encOptChain ch?) c')
      (chExtra ch?) := by
  have hfh := joinRoom_hfh hr
  have hb' : BlockAt p o (rdScr slotChOpt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ chRawLen (o + 6) ++ emitSubHdr 0x12#8 (o + 600) ++
        rdScr slotCur u1 ++ step0 ++ emitI32Field 0x08#8 (o + 668) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitU64Field 0x10#8 (o + 751) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitLinksLoop (o + 830) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitBytesField 0x22#8 (o + 2714) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitU64Field 0x28#8 (o + 2851) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x32#8 (o + 2938)) (o + 4))) := by
    unfold segCh at hb; simpa only [List.append_assoc] using hb
  refine jPreRd slotChOpt hb' hw hfh rfl (fun hb =>
    detMonoEx (jWhenZero (lb := 3199) (t := chExtra ch? - 3) u1 u4 _ hb (v := s slotChOpt) (P := fun _ => True) hw (by decide) (by decide)
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩)
      (by simp only [List.length_append, step0_length, step1_length, rdScr_length, chRawLen_length,
            emitSubHdr_length, emitI32Field_length, emitU64Field_length, emitLinksLoop_length,
            emitBytesField_length, emitOptParams_length]) rfl
      (fun hs0 => ⟨by cases ch? <;> simp [chExtra], fun _ hj _ => by
        cases ch? with
        | none => exact ⟨s, keepScr_refl 3 s, by simpa [encOptChain] using hj⟩
        | some _ => exact absurd hs0 (by have := hch.1; omega)⟩)
      (fun hsne hbB => ⟨?_, by cases ch? with | none => exact absurd hch hsne | some _ => simp [chExtra]⟩))
      (fun _ ⟨hj, hu1⟩ => ⟨hj, hu1, trivial⟩) (fun _ _ _ h => h) (by omega)) (ht := by cases ch? <;> simp [chExtra])
  cases ch? with
  | none => exact absurd hch hsne
  | some ch =>
    obtain ⟨_, hp_lt, hCh⟩ := hch; let pCh := m0 (s slotChOpt)
    obtain ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ := hCh
    have hf_lks : ∀ j (hj : j < ch.2.2.1.length), Fits w (linkExtra ch.2.2.1[j]) := fun j hj =>
      fits_mono hfCh (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := linkExtra) (List.getElem_mem hj)); simp only [chExtra]; omega)
    let rawL := (encChainRaw ch).length
    have hch_eq : encOptChain (some ch) = ([0x12#8] ++ leb (rawL % 2 ^ 64)) ++ encI32Field 0x08#8 ch.1 ++
        encU64Field 0x10#8 ch.2.1 ++ encLinks ch.2.2.1 ++ encBytesField 0x22#8 ch.2.2.2.1 ++
        encU64Field 0x28#8 ch.2.2.2.2.1 ++ encOptParams 0x32#8 ch.2.2.2.2.2 := by
      simp [encOptChain, encSubMsg, encChainRaw, rawL, List.append_assoc]
    have hch_len : (encOptChain (some ch)).length = 1 + (leb (rawL % 2 ^ 64)).length + (encI32Field 0x08#8 ch.1).length +
        (encU64Field 0x10#8 ch.2.1).length + (encLinks ch.2.2.1).length + (encBytesField 0x22#8 ch.2.2.2.1).length +
        (encU64Field 0x28#8 ch.2.2.2.2.1).length + (encOptParams 0x32#8 ch.2.2.2.2.2).length := by
      rw [hch_eq]; simp only [List.length_append, List.length_singleton]
    simp only [List.append_assoc] at hbB
    let bs1 := bs ++ ([0x12#8] ++ leb (rawL % 2 ^ 64)); let bs2 := bs1 ++ encI32Field 0x08#8 ch.1
    let bs3 := bs2 ++ encU64Field 0x10#8 ch.2.1; let bs4 := bs3 ++ encLinks ch.2.2.1
    let bs5 := bs4 ++ encBytesField 0x22#8 ch.2.2.2.1; let bs6 := bs5 ++ encU64Field 0x28#8 ch.2.2.2.2.1
    refine detMonoEx (t := chExtra (some ch) - 6) (jPreS0 hbB hp_lt (ht := by simp only [chExtra]; omega) fun hb => by
      obtain ⟨hbLen, hbR1⟩ := blkSplit (oB := o + 600) hb (by simp)
      refine jSeqKeepP (P1 := fun s1 => s1 slotCur = pCh)
        (chRawLen_det (o + 6) pCh hb0 hbLen fp hp m0 s q0 bs ch hw
          ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ hfh hfCh)
        (fun s1 hk1 hs1 => ?_) (ht := by simp only [chExtra]; omega)
      obtain ⟨hbHdr, hbR2⟩ := blkSplit (oB := o + 664) hbR1 (by simp)
      refine jSeq (emitSubHdr_det 0x12#8 (o + 600) rawL hbHdr fp hp m0 s1 q0 bs hw (joinRoom_mono hr (by omega)))
        (jPreRd slotCur hbR2 hw hfh hs1 (ht := by simp only [chExtra]; omega) fun hb =>
          jPreS0 hb (by dsimp only [pCh]; omega) (ht := by simp only [chExtra]; omega) fun hb => by
            obtain ⟨hbF1, hbR3⟩ := blkSplit (oB := o + 744) hb (by simp)
            exact jSeq (emitI32Field_det 0x08#8 (o + 668) (m0 pCh) ch.1 hbF1 fp hp m0 s1 q0 bs1 hw hDir
              (joinRoom_mono hr (by simp only [bs1, List.length_append, List.length_singleton]; omega)))
              (jPreRd slotCur hbR3 hw hfh hs1 (ht := by simp only [chExtra]; omega) fun hb =>
                jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [chExtra]; omega) fun hb =>
                  jPreS0 hb (by omega) (ht := by simp only [chExtra]; omega) fun hb => by
                    obtain ⟨hbF2, hbR4⟩ := blkSplit (oB := o + 820) hb (by simp)
                    exact jSeq (emitU64Field_det 0x10#8 (o + 751) (m0 p1) ch.2.1 hbF2 fp hp m0 s1 q0 bs2 hw hCe
                      (joinRoom_mono hr (by simp only [bs2, bs1, List.length_append, List.length_singleton]; omega)))
                      (jPreRd slotCur hbR4 hw hfh hs1 (ht := by simp only [chExtra]; omega) fun hb =>
                        jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [chExtra]; omega) fun hb =>
                          jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [chExtra]; omega) fun hb =>
                            jPreS0 hb (by omega) (ht := by simp only [chExtra]; omega) fun hb => by
                              obtain ⟨hbLk, hbR5⟩ := blkSplit (oB := o + 2701) hb (by simp)
                              refine jSeqKeep1 (emitLinksLoop_det (o + 830) hb0 (m0 p2) hbLk fp hp m0 s1 q0 bs3 ch.2.2.1
                                hw hLks hf_lks (joinRoom_mono hr (by simp only [bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                                (fun s2 hk2 => ?_) (ht := by simp only [chExtra]; omega)
                              have hs2 : s2 slotCur = pCh := by rw [hk2 slotCur (by decide), hs1]
                              exact jPreRd slotCur hbR5 hw hfh hs2 (ht := by simp only [chExtra]; omega) fun hb =>
                                jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [chExtra]; omega) fun hb =>
                                  jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [chExtra]; omega) fun hb =>
                                    jPreS1 hb hw hp2 hfh hm3 (ht := by simp only [chExtra]; omega) fun hb =>
                                      jPreS0 hb (by omega) (ht := by simp only [chExtra]; omega) fun hb => by
                                        obtain ⟨hbNr, hbR6⟩ := blkSplit (oB := o + 2835) hb (by simp)
                                        refine jSeqKeep1 (emitBytesField_det 0x22#8 (o + 2714) (m0 p3) hb0 hbNr fp hp m0 s2 q0 bs4
                                          ch.2.2.2.1 hw hNr (joinRoom_mono hr (by simp only [bs4, bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                                          (fun s3 hk3 => ?_) (ht := by simp only [chExtra]; omega)
                                        have hs3 : s3 slotCur = pCh := by rw [hk3 slotCur (by decide), hs2]
                                        exact jPreRd slotCur hbR6 hw hfh hs3 (ht := by simp only [chExtra]; omega) fun hb =>
                                          jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [chExtra]; omega) fun hb =>
                                            jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [chExtra]; omega) fun hb =>
                                              jPreS1 hb hw hp2 hfh hm3 (ht := by simp only [chExtra]; omega) fun hb =>
                                                jPreS1 hb hw hp3 hfh hm4 (ht := by simp only [chExtra]; omega) fun hb =>
                                                  jPreS0 hb (by omega) (ht := by simp only [chExtra]; omega) fun hb => by
                                                    obtain ⟨hbSe, hbR7⟩ := blkSplit (oB := o + 2920) hb (by simp)
                                                    exact jSeq (emitU64Field_det 0x28#8 (o + 2851) (m0 p4) ch.2.2.2.2.1 hbSe fp hp m0 s3 q0 bs5 hw hSe
                                                      (joinRoom_mono hr (by simp only [bs5, bs4, bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                                                      (jPreRd slotCur hbR7 hw hfh hs3 (ht := by simp only [chExtra]; omega) fun hb =>
                                                        jPreS1 hb hw hp0 hfh hm1 (ht := by simp only [chExtra]; omega) fun hb =>
                                                          jPreS1 hb hw hp1 hfh hm2 (ht := by simp only [chExtra]; omega) fun hb =>
                                                            jPreS1 hb hw hp2 hfh hm3 (ht := by simp only [chExtra]; omega) fun hb =>
                                                              jPreS1 hb hw hp3 hfh hm4 (ht := by simp only [chExtra]; omega) fun hb =>
                                                                jPreS1 hb hw hp4 hfh rfl (ht := by simp only [chExtra]; omega) fun hb =>
                                                                  detMonoEx (emitOptParams_det 0x32#8 (o + 2938) (m0 (p4 + 1)) hb fp hp m0 s3 q0 bs6 ch.2.2.2.2.2 hw hCp
                                                                    (joinRoom_mono hr (by simp only [bs6, bs5, bs4, bs3, bs2, bs1, List.length_append, List.length_singleton]; omega)))
                                                                    (fun _ h => h) (fun _ _ _ ⟨s4, hk4, hj⟩ =>
                                                                      ⟨s4, keepScr_trans hk1 (keepScr_trans (keepScr_mono (by decide) hk2)
                                                                        (keepScr_trans (keepScr_mono (by decide) hk3) (keepScr_mono (by decide) hk4))),
                                                                       by rw [hch_eq]; simpa [bs6, bs5, bs4, bs3, bs2, bs1, List.append_assoc] using hj⟩)
                                                                    (by simp only [chExtra]; omega))
                                                      (ht := by simp only [chExtra]; omega))
                      (ht := by simp only [chExtra]; omega))
              (ht := by simp only [chExtra]; omega))
        (ht := by simp only [chExtra]; omega))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)

private theorem segV1_det (o hb0 : Nat) (hb : BlockAt p o (segV1 o))
    (fp hp : Nat) (m0 : Nat → Nat) (s : Fin 12 → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (v1? : Option (List (BitVec 8))) (hw : 64 ≤ w)
    (hv1 : OptAt (BytesAt w hb0 hp m0) hp m0 (s slotV1Opt) v1?)
    (hr : JoinRoom w hp (bs.length + (encOptV1 v1?).length)) :
    ∃ g, DetB (spec := spec) w M p o 125 (JoinSt w fp hp m0 s q0 bs) g
      (fun _ c' => ∃ s', KeepScr 11 s s' ∧ JoinSt w fp hp m0 s' q0 (bs ++ encOptV1 v1?) c')
      (v1Extra v1?) := by
  have hfh := joinRoom_hfh hr
  have hb' : BlockAt p o (rdScr slotV1Opt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ emitBytesUncond 0x1a#8 (o + 6)) (o + 4))) := by
    unfold segV1 at hb; simpa only [List.append_assoc] using hb
  refine jPreRd slotV1Opt hb' hw hfh rfl (fun hb =>
    detMonoEx (jWhenZero (lb := 119) (t := v1Extra v1? - 3) u1 u4 _ hb (v := s slotV1Opt) (P := fun _ => True) hw (by decide) (by decide)
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun c pc' ⟨s', hk, hj⟩ => ⟨s', hk, joinSt_goto c pc' hj⟩)
      (by simp) rfl
      (fun hs0 => ⟨by cases v1? <;> simp [v1Extra], fun _ hj _ => by
        cases v1? with
        | none => exact ⟨s, keepScr_refl 11 s, by simpa [encOptV1] using hj⟩
        | some _ => exact absurd hs0 (by have := hv1.1; omega)⟩)
      (fun hsne hbB => ⟨?_, by cases v1? with | none => exact absurd hv1 hsne | some _ => simp [v1Extra]⟩))
      (fun _ ⟨hj, hu1⟩ => ⟨hj, hu1, trivial⟩) (fun _ _ _ h => h) (by omega)) (ht := by cases v1? <;> simp [v1Extra])
  cases v1? with
  | none => exact absurd hv1 hsne
  | some v1 =>
    obtain ⟨_, hp_lt, hBytes⟩ := hv1
    exact detMonoEx (t := v1Extra (some v1) - 6) (jPreS0 (by simpa only [Nat.add_assoc] using hbB) hp_lt (ht := by simp only [v1Extra]; omega) fun hb =>
      detMonoEx (emitBytesUncond_det 0x1a#8 (o + 6) (m0 (s slotV1Opt)) hb0 hb fp hp m0 s q0 bs v1 hw hBytes hr)
        (fun _ h => h) (fun _ _ _ h => h) (by simp only [v1Extra]; omega))
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h)

/-- **Deterministic block spec of `spqrJoinFin`.** -/
theorem spqrJoin_det (dst o : Nat) (hb : BlockAt p o (spqrJoinFin w dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (parts : PartsData)
    (L : PartsAt w fp hp hb0 dst m0 parts)
    (hw : 64 ≤ w) (hdst : fp + dst < hb0)
    (hfit : Fits w (hp + spqrJoinExtra parts)) :
    ∃ g, DetB (spec := spec) w M p o 4221 (ProPre fp hp m0 q0 f0) g
      (fun _ c' =>
        c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = (hp + 12) + 1 +
          wordsFor w (9 * ((encJoinRaw parts).take spqrJoinCap).length + 1) ∧
        (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
        c'.data.mem (fp + dst) = hp + 12 ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp + 12)
          (BitCodec.encode ((encJoinRaw parts).take spqrJoinCap)))
      (spqrJoinExtra parts) := by
  have hlen_bnd := encJoinRaw_len_bound L; have hhb : hb0 ≤ hp := L.2.1
  have hr_all : JoinRoom w hp (encJoinRaw parts).length := fits_mono hfit (by omega)
  have hraw_len : (encJoinRaw parts).length =
      (encOptVn parts.2.1).length + (encOptChain parts.2.2).length + (encOptV1 parts.1).length := by
    simp [encJoinRaw]; omega
  unfold spqrJoinFin at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb0', hbR1⟩ := blkSplit (oB := o + 32) hb (by simp)
  obtain ⟨hb1', hbR2⟩ := blkSplit (oB := o + 864) hbR1 (by simp)
  obtain ⟨hb2', hbR3⟩ := blkSplit (oB := o + 4069) hbR2 (by simp)
  obtain ⟨hb3', hb4'⟩ := blkSplit (oB := o + 4194) hbR3 (by simp)
  obtain ⟨s0, _, hV1, hVn, hCh, d0⟩ := openJoin_det (spec := spec) (M := M) dst o hb0' fp hp hb0 m0 q0 f0 parts L hw
    (fits_mono hfit (by simp only [spqrJoinExtra]; omega))
  let bs1 := ([] : List (BitVec 8)) ++ encOptVn parts.2.1
  let bs2 := bs1 ++ encOptChain parts.2.2
  have d01 := detSeqEx ⟨_, d0⟩ (segVn_det (o + 32) hb0 hb1' fp hp m0 s0 q0 [] parts.2.1 hw hVn
    (fits_mono hfit (by simp only [spqrJoinExtra]; omega)) (joinRoom_mono hr_all (by simp; omega)))
  refine jSeqKeep1 d01 (fun s1 hk1 => ?_) (ht := by simp only [spqrJoinExtra]; omega)
  refine jSeqKeep1 (segCh_det (o + 864) hb0 hb2' fp hp m0 s1 q0 bs1 parts.2.2 hw
    (by rw [hk1 slotChOpt (by decide)]; exact hCh) (fits_mono hfit (by simp only [spqrJoinExtra]; omega))
    (joinRoom_mono hr_all (by simp only [bs1, List.nil_append]; omega))) (fun s2 hk2 => ?_)
    (ht := by simp only [spqrJoinExtra]; omega)
  refine jSeqKeep1 (detMonoEx (segV1_det (o + 4069) hb0 hb3' fp hp m0 s2 q0 bs2 parts.1 hw
    (by rw [hk2 slotV1Opt (by decide), hk1 slotV1Opt (by decide)]; exact hV1)
    (joinRoom_mono hr_all (by simp only [bs2, bs1, List.nil_append, List.length_append]; omega)))
    (fun _ h => h) (fun _ _ _ ⟨s3, hk3, hj⟩ => ⟨s3, hk3, by simpa [bs2, bs1, encJoinRaw, List.append_assoc] using hj⟩))
    (fun s3 _ => detMonoEx (closeJoin_det dst (o + 4194) hb4' fp hp hb0 m0 s3 q0 (encJoinRaw parts) hw hdst hhb
      (fits_mono hfit (by omega)) (fits_mono hfit (by have := Nat.div_le_self (9 * (encJoinRaw parts).length) w; omega)))
      (fun _ h => h) (fun _ _ _ h => h) (by simp only [spqrJoinExtra]; omega))
    (ht := by simp only [spqrJoinExtra]; omega)

end JoinState

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin
