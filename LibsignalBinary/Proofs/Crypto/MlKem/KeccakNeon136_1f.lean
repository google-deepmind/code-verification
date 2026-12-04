/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fPost

/-!
# Dual-Lane NEON `keccak2<136, 0x1f>` (`SHAKE-256`) Outer Sponge Proof (`KeccakNeon136_1f`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts (`keccak2_136_1f_atom_ok` and
`keccak2_136_1f_single_atom_ok`) for `keccak2_136_1fAtom` (`outLen ∈ {32, 128}`,
`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1f

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac AbiCallOk SepProp SepPersistent Reaches MachineRegs
  regsOwn StackBelow ptsTo ptsToUninit ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  keccakZeroState shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccak2_136_1fAtom keccakRcAtom
  KeccakNeonPlacement KeccakNeonLoadedCtx packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  umulh_lsr7_eq_div136 add_lsl4_lsl3_eq_mul136 keccakLastBlock
  keccakAbsorbPrefix keccakAbsorbPrefix_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  zero_pad136_merge replicate_split_at single_of_dual_136_1f
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 (
  ptsTo_keccakSlicePairBytes padPreLast pad0_split_last pad0_merge_last
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post (
  sp_slot_bound pad_pre_strb_off pad_after_strb_merge_off truncate8_orr64_0x80
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop (
  ptsTo_zero_eq_packDualState keccak2_136_1f_block_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fPost (
  keccak2_136_1f_post_pad
)

/-! ## 1. Arithmetic & Input-Tail Slice Helpers -/

theorem fp_1040_eq (sp : BitVec 64) :
    (sp - 0xa0#64) + 0x40#64 = (sp - 1040#64) + 0x3b0#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem sp_sub_0xa0_0x370_eq (sp : BitVec 64) :
    (sp - 0xa0#64) - 0x370#64 = sp - 1040#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem sp0_944_sub_208 (sp0 : BitVec 64) :
    (sp0 + 944#64) - 208#64 = sp0 + 0x2e0#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem umulh_lsr7_magic128_eq_div136 {len : Nat} (hlen : len < 2 ^ 32) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * 0xf0f0f0f0f0f0f0f1#128) >>> 64).truncate 64) >>> 7) =
      BitVec.ofNat 64 (len / 136) := by
  have hc : (0xf0f0f0f0f0f0f0f1#128 : BitVec 128) = (0xf0f0f0f0f0f0f0f1#64).zeroExtend 128 := by decide
  rw [hc]
  exact umulh_lsr7_eq_div136 hlen

theorem lt136_of_blo_true {len : Nat} (hlen : len < 2 ^ 32)
    (hbr : decide (BitVec.ofNat 64 len < 0x88#64) = true) : len < 136 := by
  have hlt := of_decide_eq_true hbr
  have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
  exact hlt

theorem ge136_of_blo_false {len : Nat} (hlen : len < 2 ^ 32)
    (hbr : decide (BitVec.ofNat 64 len < 0x88#64) = false) : 136 ≤ len := by
  have hnlt := of_decide_eq_false hbr
  have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
  change ¬ (BitVec.ofNat 64 len).toNat < 136 at hnlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnlt
  omega

theorem not_bhi_self (x : BitVec 64) (hbr : decide (x < x) = true) : False :=
  BitVec.lt_irrefl x (of_decide_eq_true hbr)

theorem bv64_sub_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hle

theorem ptsTo_split_drop (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8))
    (off : Nat) (hle : off ≤ msg.length) (hbnd : p.toNat + msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take off) ∗ ptsTo (p + BitVec.ofNat 64 off) dq (msg.drop off)) := by
  have heq : msg = msg.take off ++ msg.drop off := (List.take_append_drop off msg).symm
  have hlen1 : (msg.take off).length = off := List.length_take_of_le hle
  have hlen2 : (msg.drop off).length = msg.length - off := List.length_drop
  conv => lhs; rw [heq]
  rw [ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]

/-! ## 2. Padding, Final Block, & Full `keccak2<136, 0x1f>` Sponge Proof -/

private def Keccak136_1fCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_136_1fAtom pl ∗
  CodeAtomLoaded loadBlock136Atom pl ∗
  CodeAtomLoaded squeeze2_136Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak136_1fCtx (pl : LinkPlacement) :
    SepPersistent (Keccak136_1fCtx pl) := by
  unfold Keccak136_1fCtx; infer_instance

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_pad_and_run {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_pad : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad0_bnd : (sp0 + 0x250#64).toNat + 136 ≤ 2 ^ 64)
    (hpad1_bnd : (sp0 + 0x2e0#64).toNat + 136 ≤ 2 ^ 64)
    (hsp : r_pad.sp = sp0)
    (hx29 : r_pad.x29 = sp0 + 0x3b0#64)
    (hx27 : r_pad.x27 = pl.atomAddr keccakRcAtom.id)
    (hx25 : r_pad.x25 = BitVec.ofNat 64 (msg0.length / 136))
    (hx24 : r_pad.x24 = desc)
    (hx23 : r_pad.x23 = BitVec.ofNat 64 msg0.length)
    (hx22 : r_pad.x22 = out0)
    (hx21 : r_pad.x21 = out1)
    (hx20 : r_pad.x20 = BitVec.ofNat 64 outLen)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          CodeAtomLoaded squeeze2_136Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗
          ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗
          ptsToUninit (sp0 + 0x2e0#64) 136 ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x434#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded loadBlock136Atom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗
        CodeAtomLoaded memcpyAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_pad ∗
        StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
        ptsToUninit (sp0 + 0x250#64) 32 ∗
        ptsToUninit (sp0 + 0x270#64) 32 ∗
        ptsToUninit (sp0 + 0x290#64) 32 ∗
        ptsToUninit (sp0 + 0x2b0#64) 32 ∗
        ptsToUninit (sp0 + 0x2d0#64) 8 ∗
        ptsToUninit (sp0 + 0x2e0#64) 32 ∗
        ptsToUninit (sp0 + 0x300#64) 32 ∗
        ptsToUninit (sp0 + 0x320#64) 32 ∗
        ptsToUninit (sp0 + 0x340#64) 32 ∗
        ptsToUninit (sp0 + 0x360#64) 8 ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsToUninit out0 outLen ∗
        ptsToUninit out1 outLen ∗ R)
      post := by
  have hsym_mc := hpl.sym_memcpy
  have hven_mc0 := hpl.ven_k88_1f_mc0
  have hven_mc1 := hpl.ven_k88_1f_mc1
  set q := msg0.length / 136
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : q * 136 ≤ msg0.length := by omega
  have hle1 : q * 136 ≤ msg1.length := by omega
  set rem0 := msg0.drop (q * 136)
  set rem1 := msg1.drop (q * 136)
  have hrem0_len : rem0.length = msg0.length - q * 136 := List.length_drop
  have hrem1_len : rem1.length = msg1.length - q * 136 := List.length_drop
  have hmod0 : msg0.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have hrem0_lt : rem0.length < 136 := by omega
  have hrem1_lt : rem1.length < 136 := by omega
  have hrem_len_eq : rem0.length = rem1.length := by omega
  have hrem0_bv : (BitVec.ofNat 64 rem0.length).toNat = rem0.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hrem0_lt (by decide))
  have _hmc0_dst : (sp0 + 0x250#64).toNat + (BitVec.ofNat 64 rem0.length).toNat ≤ 2 ^ 64 := by omega
  have _hmc0_src : (p0 + BitVec.ofNat 64 (q * 136)).toNat + (BitVec.ofNat 64 rem0.length).toNat ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos rem0.length with hz | hpos
    · rw [hrem0_bv, hz, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
      have hadd : (p0 + BitVec.ofNat 64 (q * 136)).toNat = p0.toNat + q * 136 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have _hmc1_dst : (sp0 + 0x2e0#64).toNat + (BitVec.ofNat 64 rem1.length).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrem1_lt (by decide))]; omega
  have _hmc1_src : (p1 + BitVec.ofNat 64 (q * 136)).toNat + (BitVec.ofNat 64 rem1.length).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrem1_lt (by decide)), ← hrem_len_eq]
    rcases Nat.eq_zero_or_pos rem0.length with hz | hpos
    · rw [hz, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · have hpow : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
      have hadd : (p1 + BitVec.ofNat 64 (q * 136)).toNat = p1.toNat + q * 136 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  cases r_pad with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x20 r_x21 r_x22 r_x23 r_x24 r_x25 _ r_x27 _ r_x29 _ r_sp _ _ _ =>
  dsimp only at hsp hx29 hx27 hx25 hx24 hx23 hx22 hx21 hx20
  subst r_sp r_x29 r_x27 r_x25 r_x24 r_x23 r_x22 r_x21 r_x20
  sep_rw [ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length]
  mlkem_chunk_steps (latch := false) to 0x46c
  have hmul_q : ((BitVec.ofNat 64 q + (BitVec.ofNat 64 q <<< 4)) <<< 3) = BitVec.ofNat 64 (q * 136) := by
    rw [add_lsl4_lsl3_eq_mul136 q, Nat.mul_comm]
  have hsub_q : BitVec.ofNat 64 msg0.length - BitVec.ofNat 64 (q * 136) = BitVec.ofNat 64 rem0.length := by
    rw [bv64_sub_of_le hle0 hlt32, ← hrem0_len]
  simp (config := { zetaDelta := true }) only [hmul_q, hsub_q]
  sep_rw [zero_pad136_merge (sp0 + 0x250#64) hpad0_bnd,
    replicate_split_at (sp0 + 0x250#64) (Nat.le_of_lt hrem0_lt) hpad0_bnd,
    ptsTo_split_drop p0 dq0 msg0 (q * 136) hle0 hp0_bnd]
  sym_call (memcpy_sym_ok dq0 (List.replicate rem0.length 0#8) rem0 hsym_mc)
  sep_rw [← ptsTo_split_drop p0 dq0 msg0 (q * 136) hle0 hp0_bnd,
    pad_pre_strb_off sp0 0x250 hrem0_lt hpad0_bnd]
  mlkem_chunk_steps (latch := false) to 0x47c
  have h1f_red : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (0x1f#64 : BitVec 64))) = 0x1f#8 := rfl
  simp only [h1f_red]
  sep_rw [pad_after_strb_merge_off sp0 0x250 0x1f#8 rem0 hrem0_lt hpad0_bnd,
    pad0_split_last (sp0 + 0x250#64) (by decide) 0x1f#8 rem0 hrem0_lt hpad0_bnd]
  simp only [Carbon.atomAddr_add_off_add]
  mlkem_chunk_steps (latch := false) to 0x4a4
  sym_branch hbhi
  · rw [hlen_eq] at hbhi; exact False.elim (not_bhi_self _ hbhi)
  mlkem_chunk_steps (latch := false) to 0x4bc
  simp (config := { zetaDelta := true }) only [sp0_944_sub_208, hrem_len_eq]
  sep_rw [zero_pad136_merge (sp0 + 0x2e0#64) hpad1_bnd,
    replicate_split_at (sp0 + 0x2e0#64) (Nat.le_of_lt hrem1_lt) hpad1_bnd,
    ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 hp1_bnd]
  sym_call (memcpy_sym_ok dq1 (List.replicate rem1.length 0#8) rem1 hsym_mc)
  sep_rw [← ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 hp1_bnd,
    pad_pre_strb_off sp0 0x2e0 hrem1_lt hpad1_bnd]
  mlkem_chunk_steps (latch := false) to 0x4c4
  simp only [h1f_red, truncate8_orr64_0x80]
  have hpad0_fin := pad0_merge_last (sp0 + 0x250#64) (by decide)
    (by decide : (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8) msg0 hpad0_bnd
  simp only [Nat.reduceSub, Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hpad0_fin
  sep_rw [hpad0_fin, pad_after_strb_merge_off sp0 0x2e0 0x1f#8 rem1 hrem1_lt hpad1_bnd]
  rw [show rem1 = msg1.drop ((msg1.length / 136) * 136) by simp [rem1, hq_eq]]
  have hfront_post : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
        ptsTo (sp0 + 0x250#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
        ptsTo (sp0 + 0x2e0#64) .full
          (padPreLast 136 0x1f#8 (msg1.drop ((msg1.length / 136) * 136))) ∗
        ptsToUninit out0 outLen ∗
        ptsToUninit out1 outLen) =
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
        ptsTo (sp0 + 0x250#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
        ptsTo (sp0 + 0x2e0#64) .full
          (padPreLast 136 0x1f#8 (msg1.drop ((msg1.length / 136) * 136))) ∗
        ptsToUninit out0 outLen ∗
        ptsToUninit out1 outLen) := fun _ => rfl
  sep_rw [hfront_post]
  refine keccak2_136_1f_post_pad hpl onExit outLen sp0 out0 out1 msg0 msg1 _ _ _
    hout hsp0_align hpad1_bnd rfl rfl rfl rfl rfl rfl rfl ?_
  intro r_ep hr_ep_sp
  sep_rw [← ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length]
  refine Reaches.mono_pre ?_ (hcont r_ep hr_ep_sp)
  sep_frame

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_body {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_b : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad0_bnd : (sp0 + 0x250#64).toNat + 136 ≤ 2 ^ 64)
    (hpad1_bnd : (sp0 + 0x2e0#64).toNat + 136 ≤ 2 ^ 64)
    (hsp : r_b.sp = sp0)
    (hx29 : r_b.x29 = sp0 + 0x3b0#64)
    (hx0 : r_b.x0 = desc)
    (hx1 : r_b.x1 = out0)
    (hx2 : r_b.x2 = BitVec.ofNat 64 outLen)
    (hx3 : r_b.x3 = out1)
    (hx4 : r_b.x4 = BitVec.ofNat 64 outLen)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          CodeAtomLoaded squeeze2_136Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗
          ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗
          ptsToUninit (sp0 + 0x2e0#64) 136 ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x30#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded loadBlock136Atom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗
        CodeAtomLoaded memcpyAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_b ∗
        StackBelow sp0 96 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsToUninit (sp0 + 0xc0#64) 16 ∗
        ptsToUninit (sp0 + 0xd0#64) 32 ∗
        ptsToUninit (sp0 + 0xf0#64) 32 ∗
        ptsToUninit (sp0 + 0x110#64) 32 ∗
        ptsToUninit (sp0 + 0x130#64) 32 ∗
        ptsToUninit (sp0 + 0x150#64) 32 ∗
        ptsToUninit (sp0 + 0x170#64) 32 ∗
        ptsToUninit (sp0 + 0x190#64) 32 ∗
        ptsToUninit (sp0 + 0x1b0#64) 32 ∗
        ptsToUninit (sp0 + 0x1d0#64) 32 ∗
        ptsToUninit (sp0 + 0x1f0#64) 32 ∗
        ptsToUninit (sp0 + 0x210#64) 32 ∗
        ptsToUninit (sp0 + 0x230#64) 32 ∗
        ptsToUninit (sp0 + 0x250#64) 32 ∗
        ptsToUninit (sp0 + 0x270#64) 32 ∗
        ptsToUninit (sp0 + 0x290#64) 32 ∗
        ptsToUninit (sp0 + 0x2b0#64) 32 ∗
        ptsToUninit (sp0 + 0x2d0#64) 8 ∗
        ptsToUninit (sp0 + 0x2e0#64) 32 ∗
        ptsToUninit (sp0 + 0x300#64) 32 ∗
        ptsToUninit (sp0 + 0x320#64) 32 ∗
        ptsToUninit (sp0 + 0x340#64) 32 ∗
        ptsToUninit (sp0 + 0x360#64) 8 ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsToUninit out0 outLen ∗
        ptsToUninit out1 outLen ∗ R)
      post := by
  cases r_b with
  | mk r_x0 r_x1 r_x2 r_x3 r_x4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x29 _ r_sp _ _ _ =>
  dsimp only at hsp hx29 hx0 hx1 hx2 hx3 hx4
  subst r_sp r_x29 r_x0 r_x1 r_x2 r_x3 r_x4
  sep_rw [ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length]
  mlkem_chunk_steps (latch := false) to 0x9c
  simp (config := { zetaDelta := true }) only [umulh_lsr7_magic128_eq_div136 hlt32]
  have hz_st := ptsTo_zero_eq_packDualState (sp0 + 0xc0#64)
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hz_st
  sep_rw [hz_st, ← ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length]
  sym_branch hblo
  · have hlt136 : msg0.length < 136 := lt136_of_blo_true hlt32 hblo
    have hq0 : msg0.length / 136 = 0 := Nat.div_eq_of_lt hlt136
    have hq1 : msg1.length / 136 = 0 := Nat.div_eq_of_lt (hlen_eq ▸ hlt136)
    have hst_eq :
        packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) := by
      rw [hq0, hq1, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]
    rw [hst_eq]
    have hfront0 : ∀ (r_cur : MachineRegs),
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ regsOwn r_cur) =
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ regsOwn r_cur) := fun _ => rfl
    sep_rw [hfront0]
    try simp only [Carbon.sepConj_assoc]
    have hgo0 : ∀ (r_cur : MachineRegs) (R_tail : SepProp),
        r_cur.sp = sp0 → r_cur.x29 = sp0 + 0x3b0#64 →
        r_cur.x27 = pl.atomAddr keccakRcAtom.id →
        r_cur.x25 = BitVec.ofNat 64 (msg0.length / 136) →
        r_cur.x24 = desc →
        r_cur.x23 = BitVec.ofNat 64 msg0.length →
        r_cur.x22 = out0 → r_cur.x21 = out1 → r_cur.x20 = BitVec.ofNat 64 outLen →
        ((CodeAtomLoaded keccak2_136_1fAtom pl ∗ regsOwn r_cur ∗ R_tail) ⊢
          (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded loadBlock136Atom pl ∗
            CodeAtomLoaded squeeze2_136Atom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
            RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ StackBelow sp0 96 ∗
            ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
            ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
            ptsTo (sp0 + 0xc0#64) .full
              (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
                (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
            ptsToUninit (sp0 + 0x250#64) 32 ∗ ptsToUninit (sp0 + 0x270#64) 32 ∗
            ptsToUninit (sp0 + 0x290#64) 32 ∗ ptsToUninit (sp0 + 0x2b0#64) 32 ∗ ptsToUninit (sp0 + 0x2d0#64) 8 ∗
            ptsToUninit (sp0 + 0x2e0#64) 32 ∗ ptsToUninit (sp0 + 0x300#64) 32 ∗
            ptsToUninit (sp0 + 0x320#64) 32 ∗ ptsToUninit (sp0 + 0x340#64) 32 ∗ ptsToUninit (sp0 + 0x360#64) 8 ∗
            ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
            ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen ∗ R)) →
        Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x434#64)
          (CodeAtomLoaded keccak2_136_1fAtom pl ∗ regsOwn r_cur ∗ R_tail) post := by
      intro r_cur R_tail h1 h2 h3 h4 h5 h6 h7 h8 h9 hm
      exact Reaches.mono_pre hm
        (keccak2_136_1f_pad_and_run hpl onExit outLen dqDesc dq0 dq1 sp0 desc p0 p1 out0 out1
          msg0 msg1 r_cur R post hout hsp0_align hlen_eq hlt32 hp0_bnd hp1_bnd hpad0_bnd hpad1_bnd
          h1 h2 h3 h4 h5 h6 h7 h8 h9 hcont)
    refine hgo0 _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    sep_frame
  · have hge136 : 136 ≤ msg0.length := ge136_of_blo_false hlt32 hblo
    have hk_pos : 0 < msg0.length / 136 := Nat.div_pos hge136 (by decide)
    mlkem_chunk_steps (latch := false) to 0xa4
    have hst0_eq :
        packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) := by
      rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]
    rw [hst0_eq]
    have hfront_loop : ∀ (r_cur : MachineRegs),
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 96 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0)) ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1) =
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 96 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0)) ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1) := fun _ => rfl
    sep_rw [hfront_loop]
    refine keccak2_136_1f_block_loop hpl onExit dqDesc dq0 dq1 sp0 desc p0 p1 out0 out1
      (BitVec.ofNat 64 outLen) msg0 msg1 0 hk_pos _ _ post hsp0_align hlen_eq hlt32 hp0_bnd hp1_bnd
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro r_end he_sp he_x29 he_x27 he_x25 he_x24 he_x23 he_x22 he_x21 he_x20
    have hq_eq : msg0.length / 136 = msg1.length / 136 := congrArg (· / 136) hlen_eq
    conv => arg 3; rw [show keccakAbsorbPrefix 17 msg1 (msg0.length / 136) =
      keccakAbsorbPrefix 17 msg1 (msg1.length / 136) by rw [hq_eq]]
    have hfront_pad : ∀ (r_cur : MachineRegs),
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          CodeAtomLoaded squeeze2_136Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 96 ∗
          ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
              (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
          ptsToUninit (sp0 + 0x250#64) 32 ∗
          ptsToUninit (sp0 + 0x270#64) 32 ∗
          ptsToUninit (sp0 + 0x290#64) 32 ∗
          ptsToUninit (sp0 + 0x2b0#64) 32 ∗
          ptsToUninit (sp0 + 0x2d0#64) 8 ∗
          ptsToUninit (sp0 + 0x2e0#64) 32 ∗
          ptsToUninit (sp0 + 0x300#64) 32 ∗
          ptsToUninit (sp0 + 0x320#64) 32 ∗
          ptsToUninit (sp0 + 0x340#64) 32 ∗
          ptsToUninit (sp0 + 0x360#64) 8 ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsToUninit out0 outLen ∗
          ptsToUninit out1 outLen) =
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          CodeAtomLoaded squeeze2_136Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 96 ∗
          ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
              (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
          ptsToUninit (sp0 + 0x250#64) 32 ∗
          ptsToUninit (sp0 + 0x270#64) 32 ∗
          ptsToUninit (sp0 + 0x290#64) 32 ∗
          ptsToUninit (sp0 + 0x2b0#64) 32 ∗
          ptsToUninit (sp0 + 0x2d0#64) 8 ∗
          ptsToUninit (sp0 + 0x2e0#64) 32 ∗
          ptsToUninit (sp0 + 0x300#64) 32 ∗
          ptsToUninit (sp0 + 0x320#64) 32 ∗
          ptsToUninit (sp0 + 0x340#64) 32 ∗
          ptsToUninit (sp0 + 0x360#64) 8 ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsToUninit out0 outLen ∗
          ptsToUninit out1 outLen) := fun _ => rfl
    sep_rw [hfront_pad]
    refine keccak2_136_1f_pad_and_run hpl onExit outLen dqDesc dq0 dq1 sp0 desc p0 p1 out0 out1
      msg0 msg1 r_end _ post hout hsp0_align hlen_eq hlt32 hp0_bnd hp1_bnd hpad0_bnd hpad1_bnd
      he_sp he_x29 he_x27 he_x25 he_x24 he_x23 he_x22 he_x21 he_x20 ?_
    intro r_ep hr_ep_sp
    refine Reaches.mono_pre ?_ (hcont r_ep hr_ep_sp)
    sep_frame

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_core {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (Keccak136_1fCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [keccak2_136_1fSpec, Keccak136_1fCtx]
  apply Reaches.assert_pure
    (φ := (outLen = 32 ∨ outLen = 128) ∧
      rb.x2 = BitVec.ofNat 64 outLen ∧ rb.x4 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hout, hx2, hx4, hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
  sym_stack_alloc 1040
  have hsp0_align : (rb.sp - 1040#64).toNat % 16 = 0 := by
    have hsub : (rb.sp - 1040#64).toNat = rb.sp.toNat - 1040 := by
      rw [BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]; omega
    omega
  have hpad0_bnd : ((rb.sp - 1040#64) + 0x250#64).toNat + 136 ≤ 2 ^ 64 :=
    sp_slot_bound (by omega) (by decide) (show 0x250 + 136 ≤ 1040 by decide)
  have hpad1_bnd : ((rb.sp - 1040#64) + 0x2e0#64).toNat + 136 ≤ 2 ^ 64 :=
    sp_slot_bound (by omega) (by decide) (show 0x2e0 + 136 ≤ 1040 by decide)
  stack_frame split (rb.sp - 1040#64)
    [8, 8, 128, 48,
     16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
     32, 32, 32, 32, 8, 8,
     32, 32, 32, 32, 8, 8,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  mlkem_chunk_steps (latch := false) to 0x30
  simp only [sp_sub_0xa0_0x370_eq rb.sp, fp_1040_eq rb.sp]
  generalize hsp0_def : rb.sp - 1040#64 = sp0 at hsp0_align hpad0_bnd hpad1_bnd ⊢
  refine Reaches.mono_pre ?_
    (keccak2_136_1f_body hpl onExit outLen dqDesc dq0 dq1 sp0 rb.x0 p0 p1 rb.x1 rb.x3
      msg0 msg1 { rb with x29 := sp0 + 0x3b0#64, sp := sp0 }
      (ptsToUninit sp0 8 ∗
       ptsTo (sp0 + 0x400#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
       ptsTo (sp0 + 0x3f0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo (sp0 + 0x3e0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo (sp0 + 0x3d0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo (sp0 + 0x3c0#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
       ptsTo (sp0 + 0x3b0#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (sp0 + 0x3a0#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v9) ++ leBytes64 (BitVec.truncate 64 rb.simd.v8)) ∗
       ptsTo (sp0 + 0x390#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v11) ++ leBytes64 (BitVec.truncate 64 rb.simd.v10)) ∗
       ptsTo (sp0 + 0x380#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v13) ++ leBytes64 (BitVec.truncate 64 rb.simd.v12)) ∗
       ptsTo (sp0 + 0x370#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v15) ++ leBytes64 (BitVec.truncate 64 rb.simd.v14)) ∗
       ptsToUninit (sp0 + 0x368#64) 8 ∗
       ptsToUninit (sp0 + 0x2d8#64) 8)
      _ hout hsp0_align hlen_eq hlt32 hp0_bnd hp1_bnd hpad0_bnd hpad1_bnd
      rfl rfl rfl rfl hx2 rfl hx4 ?_)
  · sep_cancel
  · intro r_ep hr_ep_sp
    cases r_ep with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_ep_sp _ _ _ =>
    dsimp only at hr_ep_sp
    subst r_ep_sp hsp0_def
    mlkem_chunk_steps to 0x94c
    sym_stack_free
    sym_ret

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by unfold KeccakNeonLoadedCtx Keccak136_1fCtx; sep_cancel)
    (keccak2_136_1f_core hpl onExit outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
theorem keccak2_136_1f_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) :=
  single_of_dual_136_1f (keccak2_136_1f_atom_ok hpl onExit outLen dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1f
