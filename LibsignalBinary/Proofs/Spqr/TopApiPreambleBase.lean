/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `spqr::recv` Preamble Pure & Exit Helpers (`TopApiPreambleBase`)

Provides pure LEB128 / `msgPreamble` bridges, `.msgDecode` error exit (`+0x114..+0x120`),
`MsgVecShellOwn` slice-splitting helpers, and post-Loop-2 exit (`+0xfc..+0x110`) for
`TopApiPreamble` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiPreambleBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn Reaches
  ptsTo_append emp_sepConj sepConj_assoc
  sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem MsgPreamble Error MAX_VARINT_BYTES_LEN
  spqrDeps spqrHkdfWith
  decodeVarintLoop decode_varint msg_preamble msgPreamble recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord spqrErrorTag SpqrByteVecOwn
  reaches_forget_ptsTo_4th
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.RelocOwn (ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvBranchCost recvPhysNeed recvSlotsNeed
  cst16_offa0_w128_eq pack_recvResult_err_tag
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvAt418 RecvAt138
  reaches_with_pers reaches_drop_2nd
)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom)

/-! ## 1. Pure `BitVec`, LEB128 (`decodeVarintLoop`), & `msgPreamble` Helpers -/

theorem bit7_eq_true_iff_and80_ne (b : BitVec 8) :
    b.getLsbD 7 = true ↔ b &&& 0x80#8 ≠ 0#8 := by
  revert b; decide

theorem bit7_eq_false_iff_and80_eq (b : BitVec 8) :
    b.getLsbD 7 = false ↔ b &&& 0x80#8 = 0#8 := by
  revert b; decide

theorem mask7_zeroExtend64 (b : BitVec 8) :
    BitVec.setWidth 64 b &&& 0x7f#64 = (b &&& 0x7f#8).zeroExtend 64 := by
  revert b; decide

theorem varint_acc_step_eq (acc : BitVec 64) (b : BitVec 8) {i : Nat} (hi : i < 10) :
    ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc =
      acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)) := by
  have hmod : (BitVec.ofNat 64 (7 * i)).toNat % 64 = 7 * i := by
    rw [BitVec.toNat_ofNat]; omega
  dsimp only [BitVec.zeroExtend]
  rw [mask7_zeroExtend64, hmod, BitVec.or_comm]

theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv64_ofNat_add {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    omega
  · rintro rfl; rfl

theorem csel_min10_eq {n : Nat} (hn : n < 2 ^ 64) :
    (if !(BitVec.ofNat 64 n ≥ 10#64) then BitVec.ofNat 64 n else 10#64) =
      BitVec.ofNat 64 (min 10 n) := by
  by_cases h : n < 10
  · have hge : ¬ (BitVec.ofNat 64 n ≥ 10#64) := by
      simp [BitVec.le_def, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = n := by omega
    simp [hge, hmin]
  · have hge : BitVec.ofNat 64 n ≥ 10#64 := by
      simp [BitVec.le_def, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = 10 := by omega
    simp [hge, hmin]

theorem lsr32_ubfm_eq (v : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then v >>> 32
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then v.sshiftRight 32
     else v >>> 32 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = v >>> 32 := rfl

theorem lsr32_eq_zero_iff (v : BitVec 64) :
    (v >>> 32 = 0#64) ↔ v.toNat < 2 ^ 32 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at ht
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

theorem mvn_add_rem {k total rem : Nat} (htot : total = 1 + k + rem)
    (hlt : total < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 k) + BitVec.ofNat 64 total = BitVec.ofNat 64 rem := by
  subst htot
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem decodeVarint_done_of_bit7_false {slice0 vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = false) :
    decode_varint slice0 =
      .ok (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i)), vtail) := by
  have hand : b &&& 0x80#8 = 0#8 := (bit7_eq_false_iff_and80_eq b).mp hb
  unfold decode_varint
  rw [hinv]
  simp [decodeVarintLoop, hand]

theorem decodeVarint_err_of_bit7_true_at_max {slice0 vpref vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hslice : slice0 = vpref ++ (b :: vtail))
    (hvpref : vpref.length = i)
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = true)
    (hmax : i + 1 = min 10 slice0.length) :
    decode_varint slice0 = .error .msgDecode := by
  have hand : b &&& 0x80#8 ≠ 0#8 := (bit7_eq_true_iff_and80_ne b).mp hb
  have hlen : slice0.length = i + 1 + vtail.length := by
    rw [hslice, List.length_append, hvpref, List.length_cons]; omega
  unfold decode_varint
  rw [hinv]
  dsimp only [decodeVarintLoop, MAX_VARINT_BYTES_LEN]
  by_cases hi10 : i + 1 = 10
  · simp [hand, hi10]
  · have hvtail0 : vtail.length = 0 := by omega
    cases vtail with
    | nil => simp [hand, hi10, decodeVarintLoop]
    | cons _ _ => simp at hvtail0

theorem decodeVarintLoop_step_of_bit7_true_lt {slice0 vtail : List (BitVec 8)}
    {i : Nat} {acc : BitVec 64} {b : BitVec 8}
    (hinv : decodeVarintLoop 0 0#64 slice0 = decodeVarintLoop i acc (b :: vtail))
    (hb : b.getLsbD 7 = true)
    (hlt : i + 1 < 10) :
    decodeVarintLoop 0 0#64 slice0 =
      decodeVarintLoop (i + 1)
        (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))) vtail := by
  have hand : b &&& 0x80#8 ≠ 0#8 := (bit7_eq_true_iff_and80_ne b).mp hb
  have hne10 : i + 1 ≠ MAX_VARINT_BYTES_LEN := by dsimp [MAX_VARINT_BYTES_LEN]; omega
  rw [hinv]
  simp only [decodeVarintLoop, hand, hne10, ↓reduceIte]

theorem msgPreamble_err_of_epoch_err {version : BitVec 8} {rest1 : List (BitVec 8)}
    (herr : decode_varint rest1 = .error .msgDecode) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, herr]

theorem msgPreamble_err_of_epoch_zero {version : BitVec 8}
    {rest1 rest2 : List (BitVec 8)}
    (hepoch : decode_varint rest1 = .ok (0#64, rest2)) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch]

theorem msgPreamble_err_of_index_err {version : BitVec 8}
    {rest1 rest2 : List (BitVec 8)} {epoch : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (herr : decode_varint rest2 = .error .msgDecode) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, herr]

theorem msgPreamble_err_of_index_ge32 {version : BitVec 8}
    {rest1 rest2 rest3 : List (BitVec 8)} {epoch index64 : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (hidx : decode_varint rest2 = .ok (index64, rest3))
    (hnlt : ¬ (index64.toNat < 2 ^ 32)) :
    msgPreamble (version :: rest1) = .error .msgDecode := by
  have hnlt' : ¬ (index64.toNat < 4294967296) := hnlt
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, hidx, hnlt']

theorem msgPreamble_ok_of_index_lt32 {version : BitVec 8}
    {rest1 rest2 rest3 : List (BitVec 8)} {epoch index64 : BitVec 64}
    (hepoch : decode_varint rest1 = .ok (epoch, rest2))
    (hnz : epoch ≠ 0#64)
    (hidx : decode_varint rest2 = .ok (index64, rest3))
    (hlt : index64.toNat < 2 ^ 32) :
    msgPreamble (version :: rest1) =
      .ok { version := version, epoch := epoch,
            index := index64.setWidth 32, remaining := rest3 } := by
  have hlt' : index64.toNat < 4294967296 := hlt
  simp [msgPreamble, msg_preamble, Bind.bind, Except.bind, hepoch, hnz, hidx, hlt']

private theorem recv_of_msgPreamble_err (F : ShaCompress) (K : MlKem)
    (stateBs msgBs : List (BitVec 8))
    (hmp : msgPreamble msgBs = .error .msgDecode) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs = .error (.err .msgDecode) := by
  unfold recv
  rw [hmp]
  rfl

private theorem recvPhysNeed_of_msgPreamble_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stateBs msgBs : List (BitVec 8))
    (hmp : msgPreamble msgBs = .error .msgDecode) :
    recvPhysNeed d stateBs msgBs = 0 := by
  unfold recvPhysNeed recvBranchCost
  rw [hmp]

private theorem recvSlotsNeed_of_msgPreamble_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (stateBs msgBs : List (BitVec 8))
    (hmp : msgPreamble msgBs = .error .msgDecode) :
    recvSlotsNeed d stateBs msgBs = 0 := by
  unfold recvSlotsNeed recvBranchCost
  rw [hmp]

/-! ## 2. Error Exit `+0x114..+0x120` (`msgPreamble e.msgBs = .error .msgDecode`) -/

private theorem reaches_materialize_6th {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C D E rest : SepProp} (addr : BitVec 64) (len : Nat)
    {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ptsToUninit addr len ∗ rest) post := by
  refine Reaches.mono_pre
    (by sep_perm :
      (A ∗ B ∗ C ∗ D ∗ E ∗ ptsToUninit addr len ∗ rest) ⊢
      (ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ rest)))
    (Reaches.materialize_uninit addr len fun bs hlen => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk bs hlen)

private theorem reaches_materialize_7th {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C D E F0 rest : SepProp} (addr : BitVec 64) (len : Nat)
    {post : BitVec 64 → SepProp}
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F0 ∗ ptsTo addr .full bs ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F0 ∗ ptsToUninit addr len ∗ rest) post := by
  refine Reaches.mono_pre
    (by sep_perm :
      (A ∗ B ∗ C ∗ D ∗ E ∗ F0 ∗ ptsToUninit addr len ∗ rest) ⊢
      (ptsToUninit addr len ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F0 ∗ rest)))
    (Reaches.materialize_uninit addr len fun bs hlen => ?_)
  exact Reaches.mono_pre (by sep_perm) (hk bs hlen)

private theorem leBytes64_two_split :
    leBytes64 2#64 = [spqrErrorTag .msgDecode] ++ List.replicate 7 0#8 := by
  decide

private theorem pack_sret_msgDecode {block : BitVec 64 → Nat → SepProp}
    (sretPtr : BitVec 64) (mid16 resTail : List (BitVec 8))
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hmid16 : mid16.length = 16)
    (hresTail : resTail.length = 16) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_offa0Atom.bytes 0)) ∗
      ptsTo (sretPtr + 0x10#64) .full mid16 ∗
      ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
    RecvResultOwn block sretPtr .full (.error (.err .msgDecode)) := by
  rw [cst16_offa0_w128_eq, ← ptsToU64_pair_eq sretPtr vecNoneNicheWord 2#64]
  have hsplit8 :
      ptsToU64 (sretPtr + 8#64) .full 2#64 =
      (ptsToU8 (sretPtr + 8#64) .full (spqrErrorTag .msgDecode) ∗
        ptsTo (sretPtr + 9#64) .full (List.replicate 7 0#8)) := by
    unfold ptsToU64 ptsToU8
    rw [leBytes64_two_split, ptsTo_append (by decide)]
    have ha9' : (sretPtr + 8#64) + BitVec.ofNat 64 [spqrErrorTag .msgDecode].length =
        sretPtr + 9#64 := by
      simp [BitVec.add_assoc]
    rw [ha9']
  rw [hsplit8]
  have ha10 : sretPtr + 0x10#64 = (sretPtr + 9#64) + 7#64 := by
    rw [BitVec.add_assoc]; rfl
  have hjoin23 :
      (ptsTo (sretPtr + 9#64) .full (List.replicate 7 0#8) ∗
        ptsTo (sretPtr + 0x10#64) .full mid16) =
      ptsTo (sretPtr + 9#64) .full (List.replicate 7 0#8 ++ mid16) := by
    rw [ha10]
    have hsum : (List.replicate 7 (0#8)).length + mid16.length ≤ 2 ^ 64 := by
      simp [hmid16]
    have hap := (ptsTo_append (addr := sretPtr + 9#64) (dq := .full)
      (bs1 := List.replicate 7 0#8) (bs2 := mid16) hsum).symm
    simpa using hap
  simp only [sepConj_assoc]
  sep_rw [hjoin23]
  refine Entails.trans (by sep_perm)
    (pack_recvResult_err_tag block sretPtr .msgDecode (List.replicate 7 0#8 ++ mid16) resTail
      hsret_bnd (by simp [hmid16]) hresTail trivial)

theorem recv_at_114 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (cur : MachineRegs)
    (hmp : msgPreamble e.msgBs = .error .msgDecode)
    (hsp : cur.sp = e.spF)
    (hx19 : cur.x19 = e.sretPtr)
    (hsimd : SimdD8To15Eq e.rb cur) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x114#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hsret_nz := e.hsret_nz
  have hsret_al := e.hsret_al
  have hsret_bnd := e.hsret_bnd
  rw [ptsToUninit_split2 e.sretPtr 16 32 (by decide),
      ptsToUninit_split2 (e.sretPtr + 16#64) 16 16 (by decide)]
  have ha20 : (e.sretPtr + 16#64) + 16#64 = e.sretPtr + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha20]
  simp only [sepConj_assoc]
  refine reaches_materialize_6th (e.sretPtr + 0x10#64) 16 fun mid16 hmid16 => ?_
  refine reaches_materialize_7th (e.sretPtr + 0x20#64) 16 fun resTail hresTail => ?_
  refine reaches_with_pers (Entails.trans e.hro_a0 (roDataAtomLoaded_ptsTo_bounds)) ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ (⌜(pl.atomAddr cst16_offa0Atom.id).toNat % (Nat.max cst16_offa0Atom.align 1) = 0 ∧
        (pl.atomAddr cst16_offa0Atom.id).toNat + cst16_offa0Atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes) ∗
      (regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 16 ∗
        ptsTo (e.sretPtr + 0x10#64) .full mid16 ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)) ⊢
    (⌜(pl.atomAddr cst16_offa0Atom.id).toNat % (Nat.max cst16_offa0Atom.align 1) = 0 ∧
        (pl.atomAddr cst16_offa0Atom.id).toNat + cst16_offa0Atom.size ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn cur ∗
        ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes ∗
        RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 16 ∗
        ptsTo (e.sretPtr + 0x10#64) .full mid16 ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)))
    (Reaches.pure_left fun ⟨hro_al, hro_bnd⟩ => ?_)
  have hro_al16 : (pl.atomAddr cst16_offa0Atom.id).toNat % 16 = 0 := by
    simpa [show Nat.max cst16_offa0Atom.align 1 = 16 by decide] using hro_al
  have hro_bnd16 : (pl.atomAddr cst16_offa0Atom.id).toNat + 16 ≤ 2 ^ 48 := by
    simpa [show cst16_offa0Atom.size = 16 by decide] using hro_bnd
  conv => arg 3; arg 2; arg 1; rw [show cur = { cur with x19 := e.sretPtr, sp := e.spF } by
    cases cur; dsimp at hx19 hsp; subst hx19 hsp; rfl]
  sym_steps to 0x418
  sym_bind_regs cur418
  have hpack := pack_sret_msgDecode (block := m.Block) e.sretPtr mid16 resTail hsret_bnd hmid16 hresTail
  have hk418 : RecvAt418 e cur418 e.physAvail e.slotsAvail := h418 cur418 e.physAvail e.slotsAvail
  dsimp only [RecvAt418] at hk418
  rw [recvPhysNeed_of_msgPreamble_err d e.stateBs e.msgBs hmp,
      recvSlotsNeed_of_msgPreamble_err d e.stateBs e.msgBs hmp,
      recv_of_msgPreamble_err F K e.stateBs e.msgBs hmp] at hk418
  have hsimd418 : SimdD8To15Eq e.rb cur418 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [cur418]
    · exact hsimd.d8_eq
    · exact hsimd.d9_eq
    · exact hsimd.d10_eq
    · exact hsimd.d11_eq
    · exact hsimd.d12_eq
    · exact hsimd.d13_eq
    · exact hsimd.d14_eq
    · exact hsimd.d15_eq
  have hk418' := hk418 rfl hsimd418 (by omega) (by omega)
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes ∗
      (regsOwn cur418 ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗
        (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE cst16_offa0Atom.bytes 0)) ∗
          ptsTo (e.sretPtr + 0x10#64) .full mid16 ∗
          ptsTo (e.sretPtr + 0x20#64) .full resTail) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre))) ?_
  refine reaches_drop_2nd ?_
  sep_rw [hpack]
  exact Reaches.mono_pre (by sep_perm) hk418'

/-! ## 3. `MsgVecShellOwn` & Byte-Slice Step / Repack Helpers -/

@[expose] def MsgVecShellOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (msgVecPtr bufPtr : BitVec 64)
    (dqMsg : Dfrac) (cap msgLen : Nat) : SepProp :=
  ptsToU64 msgVecPtr dqMsg (BitVec.ofNat 64 cap) ∗
  ptsToU64 (msgVecPtr + 8#64) dqMsg bufPtr ∗
  ptsToU64 (msgVecPtr + 16#64) dqMsg (BitVec.ofNat 64 msgLen) ∗
  if dqMsg = .full then
    ptsToUninit (bufPtr + BitVec.ofNat 64 msgLen) (cap - msgLen) ∗ m.Block bufPtr cap
  else emp

theorem ptsTo_reunite {bufPtr : BitVec 64} (dq : Dfrac)
    {bs pref rem : List (BitVec 8)} {count : Nat}
    (hbs : bs = pref ++ rem) (hpref : pref.length = count)
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo bufPtr dq pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq rem) =
      ptsTo bufPtr dq bs := by
  subst hbs hpref
  have hsum : pref.length + rem.length ≤ 2 ^ 64 := by
    rw [List.length_append] at hbnd; omega
  exact (ptsTo_append (addr := bufPtr) (dq := dq) (bs1 := pref) (bs2 := rem) hsum).symm

theorem ptsTo_step_byte {bufPtr : BitVec 64} (dq : Dfrac)
    {bs pref rest' : List (BitVec 8)} {b : BitVec 8} {count : Nat}
    (hbs : bs = pref ++ (b :: rest')) (hpref : pref.length = count)
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo bufPtr dq pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: rest')) =
      (ptsTo bufPtr dq (pref ++ [b]) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (count + 1)) dq rest') := by
  have h1 := ptsTo_reunite dq hbs hpref hbnd
  have hbs' : bs = (pref ++ [b]) ++ rest' := by rw [hbs, List.append_assoc]; rfl
  have hpref' : (pref ++ [b]).length = count + 1 := by simp [hpref]
  have h2 := ptsTo_reunite dq hbs' hpref' hbnd
  rw [h1, ← h2]

theorem reaches_step_loop_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Rg A1 A2 A3 A4 Rest : SepProp}
    {bufPtr : BitVec 64} (dq : Dfrac) {bs pref vtail : List (BitVec 8)}
    {b : BitVec 8} {count count' : Nat} {post : BitVec 64 → SepProp}
    (hbs : bs = pref ++ (b :: vtail)) (hpref : pref.length = count)
    (hcnt : count + 1 = count')
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc
      (C ∗ Rg ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗
        ptsTo bufPtr dq (pref ++ [b]) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 count') dq vtail ∗ Rest) post) :
    Reaches onExit pc
      (C ∗ Rg ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail) ∗
        A1 ∗ A2 ∗ A3 ∗ A4 ∗ ptsTo bufPtr dq pref ∗ Rest) post := by
  subst hcnt
  refine Reaches.mono_pre (by sep_perm :
    (C ∗ Rg ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail) ∗
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ ptsTo bufPtr dq pref ∗ Rest) ⊢
    ((ptsTo bufPtr dq pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dq (b :: vtail)) ∗
      (C ∗ Rg ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ Rest))) ?_
  rw [ptsTo_step_byte dq hbs hpref hbnd]
  exact Reaches.mono_pre (by sep_perm) hk

theorem pack_msgVec_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (msgVecPtr bufPtr : BitVec 64)
    (dqMsg : Dfrac) (msgBs : List (BitVec 8)) (cap : Nat)
    (hhdr : msgVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_pos : cap ≠ 0)
    (hlen_le : msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63)
    (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo bufPtr dqMsg msgBs ∗
      MsgVecShellOwn m msgVecPtr bufPtr dqMsg cap msgBs.length) ⊢
    SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs := by
  unfold SpqrByteVecOwn MsgVecShellOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hcap_pos, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hhdr, hlen_le, hcap_lt, hbuf_nz, hbuf_bnd⟩ ?_
  sep_perm

theorem pack_msgVec_split {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (msgVecPtr bufPtr : BitVec 64)
    (dqMsg : Dfrac) (msgBs pref suff : List (BitVec 8)) (cap count : Nat)
    (hbs : msgBs = pref ++ suff)
    (hpref : pref.length = count)
    (hhdr : msgVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_pos : cap ≠ 0)
    (hlen_le : msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63)
    (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo (bufPtr + BitVec.ofNat 64 count) dqMsg suff ∗
      (ptsTo bufPtr dqMsg pref ∗
        MsgVecShellOwn m msgVecPtr bufPtr dqMsg cap msgBs.length)) ⊢
    SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs := by
  have hbnd_bs : bufPtr.toNat + msgBs.length ≤ 2 ^ 64 := by omega
  have hre := ptsTo_reunite dqMsg hbs hpref hbnd_bs
  refine Entails.trans (by sep_perm :
    (ptsTo (bufPtr + BitVec.ofNat 64 count) dqMsg suff ∗
      (ptsTo bufPtr dqMsg pref ∗
        MsgVecShellOwn m msgVecPtr bufPtr dqMsg cap msgBs.length)) ⊢
    ((ptsTo bufPtr dqMsg pref ∗ ptsTo (bufPtr + BitVec.ofNat 64 count) dqMsg suff) ∗
      MsgVecShellOwn m msgVecPtr bufPtr dqMsg cap msgBs.length)) ?_
  rw [hre]
  exact pack_msgVec_full m msgVecPtr bufPtr dqMsg msgBs cap
    hhdr hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd

theorem recv_err_with_split {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (cur : MachineRegs) (bufPtr : BitVec 64) (cap count : Nat)
    (pref suff : List (BitVec 8))
    (hbs : e.msgBs = pref ++ suff) (hpref : pref.length = count)
    (hcap_pos : cap ≠ 0) (hlen_le : e.msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hmp : msgPreamble e.msgBs = .error .msgDecode)
    (hsp : cur.sp = e.spF) (hx19 : cur.x19 = e.sretPtr)
    (hsimd : SimdD8To15Eq e.rb cur) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x114#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        ptsTo bufPtr e.dqMsg pref ∗
        ptsTo (bufPtr + BitVec.ofNat 64 count) e.dqMsg suff ∗
        MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
      e.exitPost := by
  have hpack := pack_msgVec_split m e.msgVecPtr bufPtr e.dqMsg e.msgBs pref suff cap count
    hbs hpref e.hmsg_bnd hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      (ptsTo (bufPtr + BitVec.ofNat 64 count) e.dqMsg suff ∗
        (ptsTo bufPtr e.dqMsg pref ∗
          MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length)) ∗
      m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)) ?_
  sep_rw [hpack]
  exact Reaches.mono_pre (by sep_perm) (recv_at_114 m d e h418 cur hmp hsp hx19 hsimd)

theorem forget_probe_and_merge (spF : BitVec 64)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit spF 0x1320 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ ptsTo (spF + 800#64) .full (leBytes64 0#64) ∗
        (ptsToUninit spF 800 ∗ ptsToUninit (spF + 808#64) 4088 ∗ rest)) post := by
  refine reaches_forget_ptsTo_4th (spF + 800#64) 8 (by simp [leBytes64]) ?_
  have hm1 : (ptsToUninit (spF + 800#64) 8 ∗ ptsToUninit (spF + 808#64) 4088) =
      ptsToUninit (spF + 800#64) 4096 := by
    have ha808 : (spF + 800#64) + 8#64 = spF + 808#64 := by rw [BitVec.add_assoc]; rfl
    rw [← ha808, ← ptsToUninit_split2 (spF + 800#64) 8 4088 (by decide)]
  have hm2 : (ptsToUninit spF 800 ∗ ptsToUninit (spF + 800#64) 4096) =
      ptsToUninit spF 0x1320 :=
    (ptsToUninit_split2 spF 800 4096 (by decide)).symm
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ ptsToUninit (spF + 800#64) 8 ∗
      (ptsToUninit spF 800 ∗ ptsToUninit (spF + 808#64) 4088 ∗ rest)) ⊢
    (A ∗ B ∗ C ∗ (ptsToUninit spF 800 ∗
      (ptsToUninit (spF + 800#64) 8 ∗ ptsToUninit (spF + 808#64) 4088)) ∗ rest)) ?_
  rw [hm1, hm2]
  exact hk

/-! ## 4. Post-Loop-2 Exit `+0xfc..+0x110` (`recv_at_fc`) -/

theorem recv_at_fc {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h138 : ∀ cur mp remPtr msgRest, RecvAt138 e cur mp remPtr msgRest)
    (cur : MachineRegs) (bufPtr : BitVec 64) (cap kTotal : Nat)
    (version : BitVec 8) (rest1 rest2 prefAll rest3 : List (BitVec 8))
    (epoch index64 : BitVec 64)
    (hms_eq : e.msgBs = version :: rest1)
    (hepoch_dec : decode_varint rest1 = .ok (epoch, rest2))
    (hepoch_nz : epoch ≠ 0#64)
    (hidx_dec : decode_varint rest2 = .ok (index64, rest3))
    (hbs : e.msgBs = prefAll ++ rest3)
    (hpref : prefAll.length = 1 + kTotal)
    (hcap_pos : cap ≠ 0) (hlen_le : e.msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx0 : cur.x0 = e.stateVecPtr) (hx19 : cur.x19 = e.sretPtr)
    (hx8 : cur.x8 = bufPtr + 1#64)
    (hx9 : cur.x9 = BitVec.ofNat 64 e.msgBs.length)
    (hx10 : cur.x10 = BitVec.ofNat 64 kTotal)
    (hx21 : cur.x21 = index64) (hx22 : cur.x22 = epoch)
    (hx25 : BitVec.truncate 32 cur.x25 = BitVec.zeroExtend 32 version)
    (hsimd : SimdD8To15Eq e.rb cur) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xfc#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        ptsTo bufPtr e.dqMsg prefAll ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (1 + kTotal)) e.dqMsg rest3 ∗
        MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hmsg_lt64 : e.msgBs.length < 2 ^ 64 := Nat.lt_trans e.hmsg_lt61 (by decide)
  conv => arg 3; arg 2; arg 1; rw [show cur = { cur with
      sp := e.spF, x29 := e.fp, x0 := e.stateVecPtr, x19 := e.sretPtr,
      x8 := bufPtr + 1#64, x9 := BitVec.ofNat 64 e.msgBs.length,
      x10 := BitVec.ofNat 64 kTotal, x21 := index64, x22 := epoch } by
    cases cur; dsimp at hsp hx29 hx0 hx19 hx8 hx9 hx10 hx21 hx22
    subst hsp hx29 hx0 hx19 hx8 hx9 hx10 hx21 hx22; rfl]
  sym_step
  sym_branch hbr_hi32
  · rw [lsr32_ubfm_eq] at hbr_hi32
    have hne0 : index64 >>> 32 ≠ 0#64 := by simpa [bne_iff_ne] using hbr_hi32
    have hnlt32 : ¬ (index64.toNat < 2 ^ 32) := fun h => hne0 ((lsr32_eq_zero_iff index64).mpr h)
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hms_eq]
      exact msgPreamble_err_of_index_ge32 hepoch_dec hepoch_nz hidx_dec hnlt32
    sym_bind_regs curErr
    exact recv_err_with_split m d e h418 curErr bufPtr cap (1 + kTotal) prefAll rest3
      hbs hpref hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd hmp rfl rfl
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  · rw [lsr32_ubfm_eq] at hbr_hi32
    have heq0 : index64 >>> 32 = 0#64 := by simpa [bne_eq_false_iff_eq] using hbr_hi32
    have hlt32 : index64.toNat < 2 ^ 32 := (lsr32_eq_zero_iff index64).mp heq0
    have hmp : msgPreamble e.msgBs =
        .ok { version := version, epoch := epoch,
              index := index64.setWidth 32, remaining := rest3 } := by
      rw [hms_eq]
      exact msgPreamble_ok_of_index_lt32 hepoch_dec hepoch_nz hidx_dec hlt32
    sym_steps to 0x138
    sym_bind_regs cur138
    have htot_eq : e.msgBs.length = 1 + kTotal + rest3.length := by
      rw [hbs, List.length_append, hpref]
    have hx23_eq : ~~~(BitVec.ofNat 64 kTotal) + BitVec.ofNat 64 e.msgBs.length =
        BitVec.ofNat 64 rest3.length :=
      mvn_add_rem htot_eq hmsg_lt64
    have hrem_lt61 : rest3.length < 2 ^ 61 := by
      have := e.hmsg_lt61; omega
    have hrem_ptr_ok :
        rest3 ≠ [] →
          bufPtr + BitVec.ofNat 64 (1 + kTotal) ≠ 0#64 ∧
          (bufPtr + BitVec.ofNat 64 (1 + kTotal)).toNat + rest3.length ≤ 2 ^ 64 := by
      intro hne
      have hrpos : 1 ≤ rest3.length := by
        cases rest3 with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hkt_lt : 1 + kTotal < 2 ^ 64 := by omega
      have hadd_toNat :
          (bufPtr + BitVec.ofNat 64 (1 + kTotal)).toNat = bufPtr.toNat + (1 + kTotal) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkt_lt,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_⟩
      · intro hz
        have hz' := congrArg BitVec.toNat hz
        rw [hadd_toNat, BitVec.toNat_ofNat] at hz'
        omega
      · omega
    let mp : MsgPreamble :=
      { version := version, epoch := epoch,
        index := index64.setWidth 32, remaining := rest3 }
    let remPtr : BitVec 64 := bufPtr + BitVec.ofNat 64 (1 + kTotal)
    let msgRest : SepProp :=
      ptsTo bufPtr e.dqMsg prefAll ∗
      MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length
    have hrepack := pack_msgVec_split m e.msgVecPtr bufPtr e.dqMsg e.msgBs prefAll rest3
      cap (1 + kTotal) hbs hpref e.hmsg_bnd hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
    have hk138 := h138 cur138 mp remPtr msgRest hmp rfl rfl rfl rfl rfl
      rfl hx25 rfl hx23_eq
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
      hrem_lt61 hrem_ptr_ok hrepack
    exact Reaches.mono_pre (by dsimp [remPtr, msgRest, mp]; sep_perm) hk138

end LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
