/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase

/-!
# SPQR v1.6.0 `spqr::recv` Prologue & Message Preamble Verification (`TopApiPreamble`)

Verifies `spqrRecvAtom` (`+0x00..+0x138`) from function entry through stack-probe prologue,
LEB128 `msg_preamble` parsing, and `.msgDecode` error exit in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiPreamble

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append emp_sepConj sepConj_assoc
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem MsgPreamble
  decodeVarintLoop decode_varint msgPreamble
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq ofNat64_ne_zero_of_pos)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvAt418 RecvAt138)
open LibsignalBinary.Proofs.Spqr.TopApiPreambleBase (
  varint_acc_step_eq bv64_ofNat_sub bv64_ofNat_add bv64_ofNat_eq_iff
  decodeVarint_done_of_bit7_false decodeVarint_err_of_bit7_true_at_max
  decodeVarintLoop_step_of_bit7_true_lt
  msgPreamble_err_of_epoch_err msgPreamble_err_of_epoch_zero msgPreamble_err_of_index_err
  recv_at_114 MsgVecShellOwn reaches_step_loop_byte pack_msgVec_full
  recv_err_with_split forget_probe_and_merge recv_at_fc
)

/-! ## 1. Local Branch & `CSEL` Normalization Helpers -/

private theorem sxtb_bit31_eq (b : BitVec 8) :
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
        (if b.getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))).getLsbD 31 =
    b.getLsbD 7 := by
  revert b; decide

private theorem csel_lo_min10_eq {n : Nat} (hn : n < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 n < 10#64) = true then BitVec.ofNat 64 n else 10#64) =
      BitVec.ofNat 64 (min 10 n) := by
  by_cases h : n < 10
  · have hlt : BitVec.ofNat 64 n < 10#64 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = n := by omega
    simp [hlt, hmin]
  · have hnlt : ¬ (BitVec.ofNat 64 n < 10#64) := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hmin : min 10 n = 10 := by omega
    simp [hnlt, hmin]

private theorem bv64_ge_iff_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≥ BitVec.ofNat 64 b) ↔ b ≤ a := by
  change (BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a) ↔ b ≤ a
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat_eq {a b c : Nat} (h : a + b = c) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  subst h; exact bv64_ofNat_add

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  revert b; decide

private theorem reaches_unpack_msgVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {A1 A2 A3 A4 A5 A6 Rest : SepProp}
    (m : MallocngIface onExit pl) (msgVecPtr : BitVec 64)
    (dqMsg : Dfrac) (msgBs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      msgVecPtr.toNat + 24 ≤ 2 ^ 64 →
      msgBs.length ≤ cap →
      cap < 2 ^ 63 →
      bufPtr ≠ 0#64 →
      bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗
          ptsToU64 msgVecPtr dqMsg (BitVec.ofNat 64 cap) ∗
          ptsToU64 (msgVecPtr + 8#64) dqMsg bufPtr ∗
          ptsToU64 (msgVecPtr + 16#64) dqMsg (BitVec.ofNat 64 msgBs.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr dqMsg msgBs ∗
             if dqMsg = .full then
               ptsToUninit (bufPtr + BitVec.ofNat 64 msgBs.length) (cap - msgBs.length) ∗
                 m.Block bufPtr cap
             else emp) ∗
          Rest) post) :
    Reaches onExit pc
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗
        SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗ Rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗
      SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗ Rest) ⊢
    (SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ Rest))) ?_
  unfold SpqrByteVecOwn
  refine Reaches.mono_pre (by
    simp only [sepExists_sepConj_left]
    exact Entails.rfl) ?_
  apply Reaches.exists_left; intro cap
  apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hb1, hb2, hb3, hb4, hb5⟩ => ?_
  exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr hb1 hb2 hb3 hb4 hb5)

/-! ## 2. Loop 2 (`+0xc0..+0xf8`) & Post-Loop 1 (`+0x90..+0xbc`) -/

private theorem recv_loop2_at_c0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h138 : ∀ cur mp remPtr msgRest, RecvAt138 e cur mp remPtr msgRest)
    (bufPtr : BitVec 64) (cap k1 : Nat)
    (version : BitVec 8) (rest1 rest2 : List (BitVec 8))
    (epoch : BitVec 64)
    (hms_eq : e.msgBs = version :: rest1)
    (hepoch_dec : decode_varint rest1 = .ok (epoch, rest2))
    (hepoch_nz : epoch ≠ 0#64)
    (hk1_pos : 1 ≤ k1)
    (hms_len_k1 : e.msgBs.length = 1 + k1 + rest2.length)
    (hcap_pos : cap ≠ 0) (hlen_le : e.msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ∀ (fuel j : Nat) (acc : BitVec 64) (prefAll vpref2 vsuff2 : List (BitVec 8))
      (cur : MachineRegs),
      min 10 rest2.length - j = fuel →
      j < min 10 rest2.length →
      e.msgBs = prefAll ++ vsuff2 →
      prefAll.length = 1 + k1 + j →
      rest2 = vpref2 ++ vsuff2 →
      vpref2.length = j →
      decodeVarintLoop 0 0#64 rest2 = decodeVarintLoop j acc vsuff2 →
      cur.sp = e.spF → cur.x29 = e.fp →
      cur.x0 = e.stateVecPtr → cur.x19 = e.sretPtr →
      cur.x8 = bufPtr + 1#64 →
      cur.x9 = BitVec.ofNat 64 e.msgBs.length →
      cur.x10 = BitVec.ofNat 64 (k1 + j) →
      cur.x11 = BitVec.ofNat 64 (7 * j) →
      cur.x12 = BitVec.ofNat 64 (k1 - 1 + j) →
      cur.x13 = BitVec.ofNat 64 (min 10 rest2.length) →
      cur.x14 = BitVec.ofNat 64 (e.msgBs.length - 2) →
      cur.x15 = BitVec.ofNat 64 (j + 1) →
      cur.x21 = acc → cur.x22 = epoch →
      BitVec.truncate 32 cur.x25 = BitVec.zeroExtend 32 version →
      SimdD8To15Eq e.rb cur →
      Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xc0#64)
        (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
          ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
          SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
          ptsTo bufPtr e.dqMsg prefAll ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (1 + k1 + j)) e.dqMsg vsuff2 ∗
          MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length ∗
          m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
        e.exitPost := by
  intro fuel
  induction fuel with
  | zero =>
    intro j _ _ _ _ _ hfuel hj_lt
    exfalso; omega
  | succ fuel ih =>
    intro j acc prefAll vpref2 vsuff2 cur
      hfuel hj_lt hbs hprefAll hr2 hvpref2 hinv2
      hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
      hx21 hx22 hx25 hsimd
    have hcode := e.hcode
    have hmsg_lt64 : e.msgBs.length < 2 ^ 64 := Nat.lt_trans e.hmsg_lt61 (by decide)
    have hj_lt10 : j < 10 := by omega
    have hj_lt_r2 : j < rest2.length := by omega
    cases vsuff2 with
    | nil =>
      exfalso
      have : rest2.length = j := by rw [hr2, List.append_nil, hvpref2]
      omega
    | cons b vtail =>
      have hne_panic : BitVec.ofNat 64 (e.msgBs.length - 2) ≠ BitVec.ofNat 64 (k1 - 1 + j) := by
        intro heq
        have h1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp heq
        omega
      have haddr_c8 : 1 + k1 + j = 1 + (k1 + j) := by omega
      have hbnd_bs : bufPtr.toNat + e.msgBs.length ≤ 2 ^ 64 := by omega
      conv => arg 3; arg 2; arg 1; rw [show cur = { cur with
          sp := e.spF, x29 := e.fp, x0 := e.stateVecPtr, x19 := e.sretPtr,
          x8 := bufPtr + 1#64, x9 := BitVec.ofNat 64 e.msgBs.length,
          x10 := BitVec.ofNat 64 (k1 + j), x11 := BitVec.ofNat 64 (7 * j),
          x12 := BitVec.ofNat 64 (k1 - 1 + j), x13 := BitVec.ofNat 64 (min 10 rest2.length),
          x14 := BitVec.ofNat 64 (e.msgBs.length - 2), x15 := BitVec.ofNat 64 (j + 1),
          x21 := acc, x22 := epoch } by
        cases cur
        dsimp at hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx21 hx22
        subst hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx21 hx22
        rfl]
      sym_step
      sym_branch hbr_panic
      · exfalso
        exact hne_panic (by simpa [beq_iff_eq] using hbr_panic)
      · rw [haddr_c8]
        sym_steps
        rw [← haddr_c8]
        refine reaches_step_loop_byte e.dqMsg hbs hprefAll
          (count' := 1 + (k1 + (j + 1))) (by omega) hbnd_bs ?_
        have hbs' : e.msgBs = (prefAll ++ [b]) ++ vtail := by
          rw [hbs, List.append_assoc]; rfl
        have hprefAll' : (prefAll ++ [b]).length = 1 + (k1 + (j + 1)) := by
          rw [List.length_append, hprefAll, List.length_singleton]; omega
        let acc' : BitVec 64 := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * j))
        sym_branch hbr_hs
        · have hj_max : j + 1 = min 10 rest2.length := by
            have hge : BitVec.ofNat 64 (j + 1) ≥ BitVec.ofNat 64 (min 10 rest2.length) := by
              simpa using hbr_hs
            have hle := (bv64_ge_iff_le (by omega) (by omega)).mp hge
            omega
          sym_branch hbr_b7
          · rw [sxtb_bit31_eq] at hbr_b7
            have herr2 := decodeVarint_err_of_bit7_true_at_max hr2 hvpref2 hinv2 hbr_b7 hj_max
            have hmp : msgPreamble e.msgBs = .error .msgDecode := by
              rw [hms_eq]
              exact msgPreamble_err_of_index_err hepoch_dec hepoch_nz herr2
            sym_bind_regs curErr
            exact recv_err_with_split m d e h418 curErr bufPtr cap (1 + (k1 + (j + 1)))
              (prefAll ++ [b]) vtail hbs' hprefAll' hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
              hmp rfl rfl
              ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
                hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
          · rw [sxtb_bit31_eq] at hbr_b7
            have hok2 := decodeVarint_done_of_bit7_false hinv2 hbr_b7
            sym_bind_regs curFc
            exact recv_at_fc m d e h418 h138 curFc bufPtr cap (k1 + (j + 1))
              version rest1 rest2 (prefAll ++ [b]) vtail epoch acc'
              hms_eq hepoch_dec hepoch_nz hok2 hbs' hprefAll'
              hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
              rfl rfl rfl rfl rfl rfl
              (by dsimp [curFc]; exact bv64_add_ofNat_eq (by omega))
              (by dsimp [curFc, acc']; exact varint_acc_step_eq acc b hj_lt10)
              rfl hx25
              ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
                hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        · have hj_lt_max : j + 1 < min 10 rest2.length := by
            have hnge : ¬ (BitVec.ofNat 64 (j + 1) ≥ BitVec.ofNat 64 (min 10 rest2.length)) := by
              simpa using hbr_hs
            have hnle : ¬ (min 10 rest2.length ≤ j + 1) :=
              fun h => hnge ((bv64_ge_iff_le (by omega) (by omega)).mpr h)
            omega
          sym_steps
          sym_branch hbr_loop
          · rw [sxtb_bit31_eq] at hbr_loop
            have hinv2' := decodeVarintLoop_step_of_bit7_true_lt hinv2 hbr_loop (by omega)
            have hr2' : rest2 = (vpref2 ++ [b]) ++ vtail := by
              rw [hr2, List.append_assoc]; rfl
            have hvpref2' : (vpref2 ++ [b]).length = j + 1 := by simp [hvpref2]
            sym_bind_regs curNext
            have hcnt_eq : 1 + (k1 + (j + 1)) = 1 + k1 + (j + 1) := by omega
            rw [hcnt_eq]
            exact ih (j + 1) acc' (prefAll ++ [b]) (vpref2 ++ [b]) vtail curNext
              (by omega) hj_lt_max hbs' (by omega) hr2' hvpref2' hinv2'
              rfl rfl rfl rfl rfl rfl
              (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
              (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
              (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
              rfl rfl
              (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
              (by dsimp [curNext, acc']; exact varint_acc_step_eq acc b hj_lt10)
              rfl hx25
              ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
                hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
          · sym_step
            rw [sxtb_bit31_eq] at hbr_loop
            have hok2 := decodeVarint_done_of_bit7_false hinv2 hbr_loop
            sym_bind_regs curFc
            exact recv_at_fc m d e h418 h138 curFc bufPtr cap (k1 + (j + 1))
              version rest1 rest2 (prefAll ++ [b]) vtail epoch acc'
              hms_eq hepoch_dec hepoch_nz hok2 hbs' hprefAll'
              hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
              rfl rfl rfl rfl rfl rfl
              (by dsimp [curFc]; exact bv64_add_ofNat_eq (by omega))
              (by dsimp [curFc, acc']; exact varint_acc_step_eq acc b hj_lt10)
              rfl hx25
              ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
                hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩

private theorem recv_after_loop1_at_90 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h138 : ∀ cur mp remPtr msgRest, RecvAt138 e cur mp remPtr msgRest)
    (cur : MachineRegs) (bufPtr : BitVec 64) (cap k1 : Nat)
    (version : BitVec 8) (rest1 pref1All rest2 : List (BitVec 8))
    (epoch : BitVec 64)
    (hms_eq : e.msgBs = version :: rest1)
    (hepoch_dec : decode_varint rest1 = .ok (epoch, rest2))
    (hk1_pos : 1 ≤ k1)
    (hbs : e.msgBs = pref1All ++ rest2)
    (hpref1 : pref1All.length = 1 + k1)
    (hcap_pos : cap ≠ 0) (hlen_le : e.msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hsp : cur.sp = e.spF) (hx29 : cur.x29 = e.fp)
    (hx0 : cur.x0 = e.stateVecPtr) (hx19 : cur.x19 = e.sretPtr)
    (hx8 : cur.x8 = bufPtr + 1#64)
    (hx9 : cur.x9 = BitVec.ofNat 64 e.msgBs.length)
    (hx13 : cur.x13 = BitVec.ofNat 64 (1 + k1))
    (hx22 : cur.x22 = epoch)
    (hx25 : BitVec.truncate 32 cur.x25 = BitVec.zeroExtend 32 version)
    (hsimd : SimdD8To15Eq e.rb cur) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x90#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        ptsTo bufPtr e.dqMsg pref1All ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (1 + k1)) e.dqMsg rest2 ∗
        MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hmsg_lt64 : e.msgBs.length < 2 ^ 64 := Nat.lt_trans e.hmsg_lt61 (by decide)
  have hms_len_k1 : e.msgBs.length = 1 + k1 + rest2.length := by
    rw [hbs, List.length_append, hpref1]
  conv => arg 3; arg 2; arg 1; rw [show cur = { cur with
      sp := e.spF, x29 := e.fp, x0 := e.stateVecPtr, x19 := e.sretPtr,
      x8 := bufPtr + 1#64, x9 := BitVec.ofNat 64 e.msgBs.length,
      x13 := BitVec.ofNat 64 (1 + k1), x22 := epoch } by
    cases cur; dsimp at hsp hx29 hx0 hx19 hx8 hx9 hx13 hx22
    subst hsp hx29 hx0 hx19 hx8 hx9 hx13 hx22; rfl]
  sym_branch hbr_ep0
  · have hep0 : epoch = 0#64 := by simpa [beq_iff_eq] using hbr_ep0
    subst hep0
    have hmp : msgPreamble e.msgBs = .error .msgDecode := by
      rw [hms_eq]
      exact msgPreamble_err_of_epoch_zero hepoch_dec
    sym_bind_regs curErr
    exact recv_err_with_split m d e h418 curErr bufPtr cap (1 + k1) pref1All rest2
      hbs hpref1 hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd hmp rfl rfl
      ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  · have hepoch_nz : epoch ≠ 0#64 := by simpa [beq_eq_false_iff_ne] using hbr_ep0
    sym_step
    sym_branch hbr_ls
    · have hr2_zero : rest2.length = 0 := by
        have h1 : BitVec.ofNat 64 e.msgBs.length ≤ BitVec.ofNat 64 (1 + k1) := by
          simpa using hbr_ls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
        omega
      cases rest2 with
      | cons _ _ => simp at hr2_zero
      | nil =>
        have hmp : msgPreamble e.msgBs = .error .msgDecode := by
          rw [hms_eq]
          exact msgPreamble_err_of_index_err hepoch_dec hepoch_nz rfl
        sym_bind_regs curErr
        exact recv_err_with_split m d e h418 curErr bufPtr cap (1 + k1) pref1All []
          hbs hpref1 hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd hmp rfl rfl
          ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
            hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    · have hr2_pos : 1 ≤ rest2.length := by
        have h1 : ¬ (BitVec.ofNat 64 e.msgBs.length ≤ BitVec.ofNat 64 (1 + k1)) := by
          simpa using hbr_ls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
        omega
      sym_steps to 0xc0
      sym_bind_regs curC0
      have hx14_sub :
          BitVec.ofNat 64 e.msgBs.length - BitVec.ofNat 64 (1 + k1) =
            BitVec.ofNat 64 rest2.length := by
        rw [bv64_ofNat_sub (by omega) hmsg_lt64]
        congr 1; omega
      exact recv_loop2_at_c0 m d e h418 h138 bufPtr cap k1 version rest1 rest2 epoch
        hms_eq hepoch_dec hepoch_nz hk1_pos hms_len_k1
        hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
        (min 10 rest2.length) 0 0#64 pref1All [] rest2 curC0
        (by omega) (by omega) hbs (by omega) rfl rfl rfl
        rfl rfl rfl rfl rfl rfl
        (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega)
        rfl
        (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) (by omega)]; congr 1; omega)
        (by dsimp [curC0]; rw [hx14_sub]; exact csel_lo_min10_eq (by omega))
        (by dsimp [curC0]; rw [bv64_ofNat_sub (by omega) hmsg_lt64])
        rfl rfl rfl hx25
        ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
          hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩

/-! ## 3. Loop 1 (`+0x60..+0x8c`) & Entry / Prologue (`+0x00..+0x5c`) -/

private theorem recv_loop1_at_60 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h138 : ∀ cur mp remPtr msgRest, RecvAt138 e cur mp remPtr msgRest)
    (bufPtr : BitVec 64) (cap : Nat)
    (version : BitVec 8) (rest1 : List (BitVec 8))
    (hms_eq : e.msgBs = version :: rest1)
    (hcap_pos : cap ≠ 0) (hlen_le : e.msgBs.length ≤ cap)
    (hcap_lt : cap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ∀ (fuel i : Nat) (acc : BitVec 64) (prefAll vpref1 vsuff1 : List (BitVec 8))
      (cur : MachineRegs),
      min 10 rest1.length - i = fuel →
      i < min 10 rest1.length →
      e.msgBs = prefAll ++ vsuff1 →
      prefAll.length = 1 + i →
      rest1 = vpref1 ++ vsuff1 →
      vpref1.length = i →
      decodeVarintLoop 0 0#64 rest1 = decodeVarintLoop i acc vsuff1 →
      cur.sp = e.spF → cur.x29 = e.fp →
      cur.x0 = e.stateVecPtr → cur.x19 = e.sretPtr →
      cur.x8 = bufPtr + 1#64 →
      cur.x9 = BitVec.ofNat 64 e.msgBs.length →
      cur.x10 = BitVec.ofNat 64 (7 * i) →
      cur.x11 = bufPtr →
      cur.x12 = BitVec.ofNat 64 (min 10 rest1.length) →
      cur.x14 = BitVec.ofNat 64 (1 + i) →
      cur.x22 = acc →
      BitVec.truncate 32 cur.x25 = BitVec.zeroExtend 32 version →
      SimdD8To15Eq e.rb cur →
      Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x60#64)
        (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
          ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
          SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
          ptsTo bufPtr e.dqMsg prefAll ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (1 + i)) e.dqMsg vsuff1 ∗
          MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap e.msgBs.length ∗
          m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
        e.exitPost := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ _ _ _ _ hfuel hi_lt
    exfalso; omega
  | succ fuel ih =>
    intro i acc prefAll vpref1 vsuff1 cur
      hfuel hi_lt hbs hprefAll hr1 hvpref1 hinv1
      hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx14 hx22 hx25 hsimd
    have hcode := e.hcode
    have hi_lt10 : i < 10 := by omega
    cases vsuff1 with
    | nil =>
      exfalso
      have : rest1.length = i := by rw [hr1, List.append_nil, hvpref1]
      omega
    | cons b vtail =>
      have hbnd_bs : bufPtr.toNat + e.msgBs.length ≤ 2 ^ 64 := by omega
      conv => arg 3; arg 2; arg 1; rw [show cur = { cur with
          sp := e.spF, x29 := e.fp, x0 := e.stateVecPtr, x19 := e.sretPtr,
          x8 := bufPtr + 1#64, x9 := BitVec.ofNat 64 e.msgBs.length,
          x10 := BitVec.ofNat 64 (7 * i), x11 := bufPtr,
          x12 := BitVec.ofNat 64 (min 10 rest1.length),
          x14 := BitVec.ofNat 64 (1 + i), x22 := acc } by
        cases cur
        dsimp at hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx14 hx22
        subst hsp hx29 hx0 hx19 hx8 hx9 hx10 hx11 hx12 hx14 hx22
        rfl]
      sym_steps
      refine reaches_step_loop_byte e.dqMsg hbs hprefAll
        (count' := 1 + (i + 1)) (by omega) hbnd_bs ?_
      have hbs' : e.msgBs = (prefAll ++ [b]) ++ vtail := by
        rw [hbs, List.append_assoc]; rfl
      have hprefAll' : (prefAll ++ [b]).length = 1 + (i + 1) := by
        rw [List.length_append, hprefAll, List.length_singleton]; omega
      let acc' : BitVec 64 := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
      sym_branch hbr_hs
      · have hi_max : i + 1 = min 10 rest1.length := by
          have hge : BitVec.ofNat 64 (1 + i) ≥ BitVec.ofNat 64 (min 10 rest1.length) := by
            simpa using hbr_hs
          have hle := (bv64_ge_iff_le (by omega) (by omega)).mp hge
          omega
        sym_branch hbr_b7
        · rw [sxtb_bit31_eq] at hbr_b7
          have herr1 := decodeVarint_err_of_bit7_true_at_max hr1 hvpref1 hinv1 hbr_b7 hi_max
          have hmp : msgPreamble e.msgBs = .error .msgDecode := by
            rw [hms_eq]
            exact msgPreamble_err_of_epoch_err herr1
          sym_bind_regs curErr
          exact recv_err_with_split m d e h418 curErr bufPtr cap (1 + (i + 1))
            (prefAll ++ [b]) vtail hbs' hprefAll' hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
            hmp rfl rfl
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
              hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        · rw [sxtb_bit31_eq] at hbr_b7
          have hok1 := decodeVarint_done_of_bit7_false hinv1 hbr_b7
          sym_bind_regs cur90
          exact recv_after_loop1_at_90 m d e h418 h138 cur90 bufPtr cap (i + 1)
            version rest1 (prefAll ++ [b]) vtail acc'
            hms_eq hok1 (by omega) hbs' hprefAll'
            hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
            rfl rfl rfl rfl rfl rfl
            (by dsimp [cur90]; exact bv64_add_ofNat_eq (by omega))
            (by dsimp [cur90, acc']; exact varint_acc_step_eq acc b hi_lt10)
            hx25
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
              hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
      · have hi_lt_max : i + 1 < min 10 rest1.length := by
          have hnge : ¬ (BitVec.ofNat 64 (1 + i) ≥ BitVec.ofNat 64 (min 10 rest1.length)) := by
            simpa using hbr_hs
          have hnle : ¬ (min 10 rest1.length ≤ 1 + i) :=
            fun h => hnge ((bv64_ge_iff_le (by omega) (by omega)).mpr h)
          omega
        sym_steps
        sym_branch hbr_loop
        · rw [sxtb_bit31_eq] at hbr_loop
          have hinv1' := decodeVarintLoop_step_of_bit7_true_lt hinv1 hbr_loop (by omega)
          have hr1' : rest1 = (vpref1 ++ [b]) ++ vtail := by
            rw [hr1, List.append_assoc]; rfl
          have hvpref1' : (vpref1 ++ [b]).length = i + 1 := by simp [hvpref1]
          sym_bind_regs curNext
          exact ih (i + 1) acc' (prefAll ++ [b]) (vpref1 ++ [b]) vtail curNext
            (by omega) hi_lt_max hbs' hprefAll' hr1' hvpref1' hinv1'
            rfl rfl rfl rfl rfl rfl
            (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
            rfl rfl
            (by dsimp [curNext]; exact bv64_add_ofNat_eq (by omega))
            (by dsimp [curNext, acc']; exact varint_acc_step_eq acc b hi_lt10)
            hx25
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
              hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
        · sym_step
          rw [sxtb_bit31_eq] at hbr_loop
          have hok1 := decodeVarint_done_of_bit7_false hinv1 hbr_loop
          sym_bind_regs cur90
          exact recv_after_loop1_at_90 m d e h418 h138 cur90 bufPtr cap (i + 1)
            version rest1 (prefAll ++ [b]) vtail acc'
            hms_eq hok1 (by omega) hbs' hprefAll'
            hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
            rfl rfl rfl rfl rfl rfl
            (by dsimp [cur90]; exact bv64_add_ofNat_eq (by omega))
            (by dsimp [cur90, acc']; exact varint_acc_step_eq acc b hi_lt10)
            hx25
            ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
              hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩

set_option maxHeartbeats 400000 in
/-- Verifies `spqrRecvAtom` (`spqr::recv`, `+0x00..+0x138`) from function entry through
stack-probe prologue, LEB128 `msg_preamble` parsing, and `.msgDecode` error exit. -/
theorem recv_from_entry {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h138 : ∀ cur mp remPtr msgRest, RecvAt138 e cur mp remPtr msgRest) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id)
      (ctx ∗ regsOwn e.rb ∗ StackBelow e.rb.sp (recvStackNeed d) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hsp := e.hsp
  have hsp_bound := e.hsp_bound
  have hmsg_nz := e.hmsg_nz
  have hmsg_al := e.hmsg_al
  have hmsg_bnd := e.hmsg_bnd
  have hx0 := e.hx0
  have hx1 := e.hx1
  have hx8 := e.hx8
  dsimp only [recvStackNeed]
  sym_stack_alloc 0x1380
  sym_steps to 0x28
  have hprobe_addr : e.rb.sp - 96#64 - 4096#64 = e.spF + 800#64 := by
    dsimp [RecvEnv.spF]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_4912 : (e.rb.sp - 4992#64) + 4912#64 = e.rb.sp - 80#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_s64 : (e.rb.sp - 80#64) + 16#64 = e.rb.sp - 64#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_s48 : (e.rb.sp - 64#64) + 16#64 = e.rb.sp - 48#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_s32 : (e.rb.sp - 48#64) + 16#64 = e.rb.sp - 32#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_s16 : (e.rb.sp - 32#64) + 16#64 = e.rb.sp - 16#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_808 : (e.rb.sp - 4992#64) + 808#64 = e.spF + 808#64 := rfl
  simp only [hprobe_addr, hsp_4912, hsp_s64, hsp_s48, hsp_s32, hsp_s16, hsp_808]
  sym_bind_regs cur28
  refine Reaches.mono_pre (by
    unfold RecvFrameSavedOwn recvStackNeed
    dsimp [RecvEnv.spF]
    sep_perm :
    _ ⊢ (ctx ∗ regsOwn cur28 ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      ptsTo (e.spF + 800#64) .full (leBytes64 0#64) ∗
      (ptsToUninit e.spF 800 ∗ ptsToUninit (e.spF + 808#64) 4088 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre))) ?_
  refine forget_probe_and_merge e.spF ?_
  refine reaches_unpack_msgVec m e.msgVecPtr e.dqMsg e.msgBs
    fun cap bufPtr _ hlen_le hcap_lt hbuf_nz hbuf_bnd => ?_
  conv => arg 3; arg 2; arg 1; rw [show cur28 = { cur28 with
      x0 := e.stateVecPtr, x1 := e.msgVecPtr, x8 := e.sretPtr } by
    dsimp [cur28]; rw [hx0, hx1, hx8]]
  sym_steps
  cases hms : e.msgBs with
  | nil =>
    rw [hms] at hlen_le
    simp only [List.length_nil] at hlen_le ⊢
    sym_steps to 0x138
    sym_bind_regs cur138
    let mp0 : MsgPreamble := { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] }
    let msgRest0 : SepProp := SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg []
    have hmp0 : msgPreamble e.msgBs = .ok mp0 := by rw [hms]; rfl
    have hrepack_orig :
        (ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg bufPtr ∗
          ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg 0#64 ∗
          (if cap = 0 then emp
           else ptsTo bufPtr e.dqMsg [] ∗
             if e.dqMsg = .full then
               ptsToUninit (bufPtr + 0#64) (cap - 0) ∗ m.Block bufPtr cap
             else emp)) ⊢
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg [] := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hmsg_bnd, by simp, hcap_lt, hbuf_nz, hbuf_bnd⟩ ?_
      sep_perm
    have hrepack138 :
        (ptsTo 1#64 e.dqMsg mp0.remaining ∗ msgRest0) ⊢
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs := by
      dsimp [mp0, msgRest0]
      rw [hms, ptsTo_nil, emp_sepConj]
      exact Entails.rfl
    have hk138 := h138 cur138 mp0 1#64 msgRest0 hmp0
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by decide) (fun h => absurd rfl h) hrepack138
    refine Reaches.mono_pre (by sep_perm :
      _ ⊢ (ctx ∗ regsOwn cur138 ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        (ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg bufPtr ∗
          ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg 0#64 ∗
          (if cap = 0 then emp
           else ptsTo bufPtr e.dqMsg [] ∗
             if e.dqMsg = .full then
               ptsToUninit (bufPtr + 0#64) (cap - 0) ∗ m.Block bufPtr cap
             else emp)) ∗
        m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)) ?_
    sep_rw [hrepack_orig]
    refine Reaches.mono_pre ?_ hk138
    dsimp [mp0, msgRest0]
    rw [ptsTo_nil]
    sep_perm
  | cons version rest1 =>
    have hmsg_lt64 : (version :: rest1).length < 2 ^ 64 := by
      have := e.hmsg_lt61; rw [hms] at this; exact Nat.lt_trans this (by decide)
    have hr1_lt64 : rest1.length + 1 < 2 ^ 64 := by
      simpa [List.length_cons] using hmsg_lt64
    have hcap_pos : cap ≠ 0 := by rw [hms] at hlen_le; simp only [List.length_cons] at hlen_le; omega
    simp only [hcap_pos, ↓reduceIte]
    sym_branch hbr_empty
    · exfalso
      exact ofNat64_ne_zero_of_pos (by simp) hmsg_lt64 (by simpa [beq_iff_eq] using hbr_empty)
    · sym_step
      sym_branch hbr_len1
      · have hr1_nil : rest1 = [] := by
          have heq1 : BitVec.ofNat 64 (rest1.length + 1) = 1#64 := by
            simpa [beq_iff_eq] using hbr_len1
          have h1 := (bv64_ofNat_eq_iff hr1_lt64 (by decide)).mp heq1
          cases rest1 with
          | nil => rfl
          | cons _ _ => simp at h1
        subst hr1_nil
        have hmp1 : msgPreamble e.msgBs = .error .msgDecode := by rw [hms]; rfl
        sym_bind_regs curErr
        have hpack1 := pack_msgVec_full m e.msgVecPtr bufPtr e.dqMsg [version] cap
          hmsg_bnd hcap_pos (by simpa [hms] using hlen_le) hcap_lt hbuf_nz hbuf_bnd
        have hkErr := recv_at_114 m d e h418 curErr hmp1
          rfl rfl
          (by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        rw [hms] at hkErr
        refine Reaches.mono_pre (by
          unfold MsgVecShellOwn
          sep_perm :
          _ ⊢ (ctx ∗ regsOwn curErr ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
            ptsToUninit e.spF 0x1320 ∗ ptsToUninit e.sretPtr 0x30 ∗
            SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
            (ptsTo bufPtr e.dqMsg [version] ∗
              MsgVecShellOwn m e.msgVecPtr bufPtr e.dqMsg cap [version].length) ∗
            m.Heap e.physAvail e.slotsAvail ∗ e.extraPre)) ?_
        sep_rw [hpack1]
        exact Reaches.mono_pre (by sep_perm) hkErr
      · have hr1_pos : 1 ≤ rest1.length := by
          have hne1 : BitVec.ofNat 64 (rest1.length + 1) ≠ 1#64 := by
            simpa [beq_eq_false_iff_ne] using hbr_len1
          cases rest1 with
          | nil => exact absurd rfl hne1
          | cons _ _ => simp
        sym_steps to 0x60
        sym_bind_regs cur60
        have hsplit0 :
            ptsTo bufPtr e.dqMsg (version :: rest1) =
            (ptsTo bufPtr e.dqMsg [version] ∗ ptsTo (bufPtr + 1#64) e.dqMsg rest1) := by
          have hsum : ([version] : List (BitVec 8)).length + rest1.length ≤ 2 ^ 64 := by
            simp; omega
          have hap := (ptsTo_append (addr := bufPtr) (dq := e.dqMsg)
            (bs1 := [version]) (bs2 := rest1) hsum)
          simpa using hap
        rw [hsplit0]
        have hx8_sub :
            BitVec.ofNat 64 (rest1.length + 1) - 1#64 = BitVec.ofNat 64 rest1.length := by
          rw [bv64_ofNat_sub (by omega) hr1_lt64]; simp
        have hcall := recv_loop1_at_60 m d e h418 h138 bufPtr cap version rest1
          hms hcap_pos hlen_le hcap_lt hbuf_nz hbuf_bnd
          (min 10 rest1.length) 0 0#64 [version] [] rest1 cur60
          (by omega) (by omega) hms rfl rfl rfl rfl
          rfl rfl rfl rfl rfl
          (by dsimp [cur60]; rw [hms]; rfl)
          rfl rfl
          (by dsimp [cur60]; rw [hx8_sub]; exact csel_lo_min10_eq (by omega))
          rfl rfl
          (by dsimp [cur60]; exact trunc32_zext64_u8 version)
          (by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        rw [hms] at hcall
        refine Reaches.mono_pre ?_ hcall
        unfold MsgVecShellOwn
        sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiPreamble
