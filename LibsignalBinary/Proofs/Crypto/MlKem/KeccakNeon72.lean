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

/-!
# Dual-Lane NEON `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B Inputs) Proof (`KeccakNeon72`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts (`keccak2_72_06_atom_ok` and
`keccak2_72_06_single_atom_ok`) for `keccak2_72_06Atom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac AbiCallOk SepProp SepPersistent Reaches MachineRegs
  regsOwn StackBelow ptsTo ptsToUninit
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccakRcAtom KeccakNeonPlacement KeccakNeonLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  umulh_lsr6_eq_zero_of_lt72 keccakLastBlock
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  zero_pad72_merge replicate_split_at single_of_dual_72_06
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 (
  ptsTo_keccakSlicePairBytes padPreLast pad0_split_last pad0_merge_last
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post (
  sp_slot_bound pad_pre_strb_off pad_after_strb_merge_off drop_lt72_eq
  truncate8_orr64_0x80 zeroScratch72 keccak2_72_06_post_pad
)

private theorem fp_720_eq (sp : BitVec 64) :
    (sp - 0xa0#64) + 0x40#64 = (sp - 720#64) + 0x270#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem sp_sub_0xa0_0x230_eq (sp : BitVec 64) :
    (sp - 0xa0#64) - 0x230#64 = sp - 720#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem sp0_624_sub_224 (sp0 : BitVec 64) :
    (sp0 + 624#64) - 224#64 = sp0 + 0x190#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem sp0_624_sub_144 (sp0 : BitVec 64) :
    (sp0 + 624#64) - 144#64 = sp0 + 0x1e0#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem bv64_zero_mul72 : ((0#64 : BitVec 64) + (0#64 <<< 3)) <<< 3 = 0#64 := rfl

private theorem not_blo_false_of_lt72 {len : Nat} (hlen : len < 72)
    (hbr : decide (BitVec.ofNat 64 len < 0x48#64) = false) : False := by
  have hnlt : ¬ (BitVec.ofNat 64 len < 0x48#64) := of_decide_eq_false hbr
  apply hnlt
  have hpow : (72 : Nat) < 2 ^ 64 := by decide
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hlen

private theorem not_bhi_self (x : BitVec 64) (hbr : decide (x < x) = true) : False :=
  BitVec.lt_irrefl x (of_decide_eq_true hbr)

private theorem umulh_lsr6_magic128_eq_zero {len : Nat} (hlen : len < 72) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * 0xe38e38e38e38e38f#128) >>> 64).truncate 64) >>> 6) =
      0#64 := by
  have hc : (0xe38e38e38e38e38f#128 : BitVec 128) = (0xe38e38e38e38e38f#64).zeroExtend 128 := by decide
  rw [hc]
  exact umulh_lsr6_eq_zero_of_lt72 hlen

private def Keccak72Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_72_06Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak72Ctx (pl : LinkPlacement) :
    SepPersistent (Keccak72Ctx pl) := by
  unfold Keccak72Ctx; infer_instance

set_option maxHeartbeats 400000 in
private theorem keccak2_72_06_pad_and_run {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_pad : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt72 : msg0.length < 72) (hlt72_1 : msg1.length < 72)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad0_bnd : (sp0 + 0x190#64).toNat + 72 ≤ 2 ^ 64)
    (hpad1_bnd : (sp0 + 0x1e0#64).toNat + 72 ≤ 2 ^ 64)
    (hsp : r_pad.sp = sp0)
    (hx0 : r_pad.x0 = sp0 + 0x190#64)
    (hx1 : r_pad.x1 = p0)
    (hx2 : r_pad.x2 = BitVec.ofNat 64 msg0.length)
    (hx19 : r_pad.x19 = out1)
    (hx20 : r_pad.x20 = out0)
    (hx21 : r_pad.x21 = BitVec.ofNat 64 msg0.length)
    (hx22 : r_pad.x22 = desc)
    (hx23 : r_pad.x23 = 0#64)
    (hx24 : r_pad.x24 = BitVec.ofNat 64 msg0.length)
    (hx25 : r_pad.x25 = pl.atomAddr keccakRcAtom.id)
    (hx27 : r_pad.x27 = sp0 + 0x190#64)
    (hx29 : r_pad.x29 = sp0 + 0x270#64)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0xa30#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          StackBelow sp0 0 ∗
          ptsTo out0 .full (sha3_512List msg0) ∗
          ptsTo out1 .full (sha3_512List msg1) ∗
          ptsToUninit sp0 400 ∗
          ptsToUninit (sp0 + 0x190#64) 72 ∗
          ptsToUninit (sp0 + 0x1e0#64) 72 ∗
          ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
          ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x5b4#64)
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        CodeAtomLoaded memcpyAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_pad ∗
        StackBelow sp0 0 ∗
        zeroScratch72 sp0 ∗
        ptsTo (sp0 + 0x190#64) .full (List.replicate 72 0#8) ∗
        ptsToUninit (sp0 + 0x1e0#64) 32 ∗
        ptsToUninit (sp0 + 0x200#64) 32 ∗
        ptsToUninit (sp0 + 0x220#64) 8 ∗
        ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
        ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64 ∗ R)
      post := by
  have hsym_mc := hpl.sym_memcpy
  have hven_mc0 := hpl.ven_k48_06_mc0
  have hven_mc1 := hpl.ven_k48_06_mc1
  have hlen0_bv : (BitVec.ofNat 64 msg0.length).toNat = msg0.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlt72 (by decide))
  have hlen1_bv : (BitVec.ofNat 64 msg1.length).toNat = msg1.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlt72_1 (by decide))
  have _hmc0_dst : (sp0 + 0x190#64).toNat + (BitVec.ofNat 64 msg0.length).toNat ≤ 2 ^ 64 := by omega
  have _hmc0_src : p0.toNat + (BitVec.ofNat 64 msg0.length).toNat ≤ 2 ^ 64 := by omega
  have _hmc1_dst : (sp0 + 0x1e0#64).toNat + (BitVec.ofNat 64 msg1.length).toNat ≤ 2 ^ 64 := by omega
  have _hmc1_src : p1.toNat + (BitVec.ofNat 64 msg1.length).toNat ≤ 2 ^ 64 := by omega
  cases r_pad with
  | mk r_x0 r_x1 r_x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 r_x19 r_x20 r_x21 r_x22 r_x23 r_x24 r_x25 x26 r_x27 x28 r_x29 x30 r_sp pst fpsr simd =>
  dsimp only at hsp hx0 hx1 hx2 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hx29
  subst r_sp r_x0 r_x1 r_x2 r_x19 r_x20 r_x21 r_x22 r_x23 r_x24 r_x25 r_x27 r_x29
  sep_rw [replicate_split_at (sp0 + 0x190#64) (Nat.le_of_lt hlt72) hpad0_bnd]
  sym_call (memcpy_sym_ok dq0 (List.replicate msg0.length 0#8) msg0 hsym_mc)
  sep_rw [pad_pre_strb_off sp0 0x190 hlt72 hpad0_bnd]
  mlkem_chunk_steps (latch := false) to 0x5c4
  have h6_red : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (6#64 : BitVec 64))) = 0x06#8 := rfl
  simp only [h6_red]
  sep_rw [pad_after_strb_merge_off sp0 0x190 0x06#8 msg0 hlt72 hpad0_bnd,
    pad0_split_last (sp0 + 0x190#64) (by decide) 0x06#8 msg0 hlt72 hpad0_bnd]
  simp only [Carbon.atomAddr_add_off_add]
  mlkem_chunk_steps (latch := false) to 0x5e4
  sym_branch hbhi
  · rw [hlen_eq] at hbhi; exact False.elim (not_bhi_self _ hbhi)
  mlkem_chunk_steps (latch := false) to 0x5fc
  simp (config := { zetaDelta := true }) only [sp0_624_sub_144, hlen_eq]
  sep_rw [zero_pad72_merge (sp0 + 0x1e0#64) hpad1_bnd,
    replicate_split_at (sp0 + 0x1e0#64) (Nat.le_of_lt hlt72_1) hpad1_bnd]
  sym_call (memcpy_sym_ok dq1 (List.replicate msg1.length 0#8) msg1 hsym_mc)
  sep_rw [pad_pre_strb_off sp0 0x1e0 hlt72_1 hpad1_bnd]
  mlkem_chunk_steps (latch := false) to 0x604
  simp only [h6_red, truncate8_orr64_0x80]
  have hpad0_fin := pad0_merge_last (sp0 + 0x190#64) (by decide)
    (by decide : (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8) msg0 hpad0_bnd
  rw [drop_lt72_eq hlt72] at hpad0_fin
  simp only [Nat.reduceSub, Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hpad0_fin
  sep_rw [hpad0_fin, pad_after_strb_merge_off sp0 0x1e0 0x06#8 msg1 hlt72_1 hpad1_bnd]
  have hfront_mid : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur) =
        (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur) := fun _ => rfl
  sep_rw [hfront_mid]
  have hgo : ∀ (r_cur : MachineRegs) (R_tail : SepProp),
      r_cur.sp = sp0 → r_cur.x29 = sp0 + 0x270#64 →
      r_cur.x25 = pl.atomAddr keccakRcAtom.id →
      r_cur.x21 = sp0 + 0x1e0#64 → r_cur.x20 = out0 → r_cur.x19 = out1 →
      ((CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur ∗ R_tail) ⊢
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          zeroScratch72 sp0 ∗
          ptsTo (sp0 + 0x190#64) .full (keccakLastBlock 72 0x06#8 msg0) ∗
          ptsTo (sp0 + 0x1e0#64) .full (padPreLast 72 0x06#8 msg1) ∗
          ptsToUninit out0 64 ∗
          ptsToUninit out1 64 ∗
          (CodeAtomLoaded memcpyAtom pl ∗
           StackBelow sp0 0 ∗
           ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
           ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
           ptsTo p0 dq0 msg0 ∗
           ptsTo p1 dq1 msg1 ∗ R))) →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x604#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur ∗ R_tail) post := by
    intro r_cur R_tail h1 h2 h3 h4 h5 h6 hm
    refine Reaches.mono_pre hm
      (keccak2_72_06_post_pad onExit sp0 out0 out1 msg0 msg1 r_cur _ post
        hsp0_align hlt72 hlt72_1 hpad1_bnd h1 h2 h3 h4 h5 h6 ?_)
    intro r_ep hr_ep_sp
    refine Reaches.mono_pre ?_ (hcont r_ep hr_ep_sp)
    sep_frame
  refine hgo _ _ rfl rfl rfl rfl rfl rfl ?_
  sep_frame

set_option maxHeartbeats 400000 in
private theorem keccak2_72_06_body {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_b : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt72 : msg0.length < 72) (hlt72_1 : msg1.length < 72)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad0_bnd : (sp0 + 0x190#64).toNat + 72 ≤ 2 ^ 64)
    (hpad1_bnd : (sp0 + 0x1e0#64).toNat + 72 ≤ 2 ^ 64)
    (hsp : r_b.sp = sp0)
    (hx29 : r_b.x29 = sp0 + 0x270#64)
    (hx0 : r_b.x0 = desc)
    (hx1 : r_b.x1 = out0)
    (hx2 : r_b.x2 = out1)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0xa30#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          StackBelow sp0 0 ∗
          ptsTo out0 .full (sha3_512List msg0) ∗
          ptsTo out1 .full (sha3_512List msg1) ∗
          ptsToUninit sp0 400 ∗
          ptsToUninit (sp0 + 0x190#64) 72 ∗
          ptsToUninit (sp0 + 0x1e0#64) 72 ∗
          ptsTo desc dqDesc (leBytes64 p0) ∗
          ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg0.length)) ∗
          ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
          ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x30#64)
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        CodeAtomLoaded memcpyAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_b ∗
        StackBelow sp0 0 ∗
        ptsToUninit sp0 32 ∗
        ptsToUninit (sp0 + 0x20#64) 16 ∗
        ptsToUninit (sp0 + 0x30#64) 32 ∗
        ptsToUninit (sp0 + 0x50#64) 32 ∗
        ptsToUninit (sp0 + 0x70#64) 32 ∗
        ptsToUninit (sp0 + 0x90#64) 32 ∗
        ptsToUninit (sp0 + 0xb0#64) 16 ∗
        ptsToUninit (sp0 + 0xc0#64) 16 ∗
        ptsToUninit (sp0 + 0xd0#64) 16 ∗
        ptsToUninit (sp0 + 0xe0#64) 16 ∗
        ptsToUninit (sp0 + 0xf0#64) 16 ∗
        ptsToUninit (sp0 + 0x100#64) 32 ∗
        ptsToUninit (sp0 + 0x120#64) 16 ∗
        ptsToUninit (sp0 + 0x130#64) 16 ∗
        ptsToUninit (sp0 + 0x140#64) 32 ∗
        ptsToUninit (sp0 + 0x160#64) 16 ∗
        ptsToUninit (sp0 + 0x170#64) 16 ∗
        ptsToUninit (sp0 + 0x180#64) 16 ∗
        ptsToUninit (sp0 + 0x190#64) 32 ∗
        ptsToUninit (sp0 + 0x1b0#64) 32 ∗
        ptsToUninit (sp0 + 0x1d0#64) 8 ∗
        ptsToUninit (sp0 + 0x1e0#64) 32 ∗
        ptsToUninit (sp0 + 0x200#64) 32 ∗
        ptsToUninit (sp0 + 0x220#64) 8 ∗
        ptsTo desc dqDesc (leBytes64 p0) ∗
        ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg0.length)) ∗
        ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
        ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64 ∗ R)
      post := by
  cases r_b with
  | mk r_x0 r_x1 r_x2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x29 _ r_sp _ _ _ =>
  dsimp only at hsp hx29 hx0 hx1 hx2
  subst r_sp r_x29 r_x0 r_x1 r_x2
  mlkem_chunk_steps (latch := false) to 0x68
  mlkem_chunk_steps (latch := false) to 0xcc
  sym_branch hblo
  swap
  · exact False.elim (not_blo_false_of_lt72 hlt72 hblo)
  mlkem_chunk_steps (latch := false) to 0x5b4
  simp (config := { zetaDelta := true }) only [
    umulh_lsr6_magic128_eq_zero hlt72,
    bv64_zero_mul72, sp0_624_sub_224, BitVec.add_zero, BitVec.sub_zero]
  have hfold_zero :
      (ptsTo sp0 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x20#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x90#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0xb0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0xc0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0xd0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0xf0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x100#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x120#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x130#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x160#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x170#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x180#64) .full (leBytes128 0#128)) = zeroScratch72 sp0 := rfl
  sep_rw [hfold_zero, zero_pad72_merge (sp0 + 0x190#64) hpad0_bnd]
  have hfront_pad : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur) =
        (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur) := fun _ => rfl
  sep_rw [hfront_pad]
  have hgo : ∀ (r_cur : MachineRegs) (R_tail : SepProp),
      r_cur.sp = sp0 → r_cur.x0 = sp0 + 0x190#64 → r_cur.x1 = p0 →
      r_cur.x2 = BitVec.ofNat 64 msg0.length → r_cur.x19 = out1 → r_cur.x20 = out0 →
      r_cur.x21 = BitVec.ofNat 64 msg0.length → r_cur.x22 = desc → r_cur.x23 = 0#64 →
      r_cur.x24 = BitVec.ofNat 64 msg0.length → r_cur.x25 = pl.atomAddr keccakRcAtom.id →
      r_cur.x27 = sp0 + 0x190#64 → r_cur.x29 = sp0 + 0x270#64 →
      ((CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur ∗ R_tail) ⊢
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          CodeAtomLoaded memcpyAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 0 ∗
          zeroScratch72 sp0 ∗
          ptsTo (sp0 + 0x190#64) .full (List.replicate 72 0#8) ∗
          ptsToUninit (sp0 + 0x1e0#64) 32 ∗
          ptsToUninit (sp0 + 0x200#64) 32 ∗
          ptsToUninit (sp0 + 0x220#64) 8 ∗
          ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
          ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗
          ptsToUninit out0 64 ∗
          ptsToUninit out1 64 ∗
          (ptsTo desc dqDesc (leBytes64 p0) ∗
           ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg0.length)) ∗ R))) →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x5b4#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗ regsOwn r_cur ∗ R_tail) post := by
    intro r_cur R_tail h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm
    refine Reaches.mono_pre hm
      (keccak2_72_06_pad_and_run hpl onExit dqDesc dq0 dq1 sp0 desc p0 p1 out0 out1
        msg0 msg1 r_cur _ post hsp0_align hlen_eq hlt72 hlt72_1 hp0_bnd hp1_bnd hpad0_bnd hpad1_bnd
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ?_)
    intro r_ep hr_ep_sp
    refine Reaches.mono_pre ?_ (hcont r_ep hr_ep_sp)
    sep_frame
  refine hgo _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  sep_frame

set_option maxHeartbeats 400000 in
private theorem keccak2_72_06_core {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (Keccak72Ctx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [keccak2_72_06Spec, Keccak72Ctx]
  apply Reaches.assert_pure
    (φ := msg0.length = msg1.length ∧ msg0.length < 72 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen_eq, hlt72, hp0_bnd, hp1_bnd⟩
  have hlt72_1 : msg1.length < 72 := hlen_eq ▸ hlt72
  sym_stack_alloc 720
  have hsp0_align : (rb.sp - 720#64).toNat % 16 = 0 := by
    have hsub : (rb.sp - 720#64).toNat = rb.sp.toNat - 720 := by
      rw [BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]; omega
    omega
  have hpad0_bnd : ((rb.sp - 720#64) + 0x190#64).toNat + 72 ≤ 2 ^ 64 :=
    sp_slot_bound (by omega) (by decide) (show 0x190 + 72 ≤ 720 by decide)
  have hpad1_bnd : ((rb.sp - 720#64) + 0x1e0#64).toNat + 72 ≤ 2 ^ 64 :=
    sp_slot_bound (by omega) (by decide) (show 0x1e0 + 72 ≤ 720 by decide)
  sep_rw [ptsTo_keccakSlicePairBytes rb.x0 dqDesc p0 msg0.length p1 msg1.length]
  stack_frame split (rb.sp - 720#64)
    [32, 16, 32, 32, 32, 32, 16, 16, 16, 16, 16, 32, 16, 16, 32, 16, 16, 16,
     32, 32, 8, 8, 32, 32, 8, 8,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  mlkem_chunk_steps (latch := false) to 0x30
  simp only [sp_sub_0xa0_0x230_eq rb.sp, fp_720_eq rb.sp]
  generalize hsp0_def : rb.sp - 720#64 = sp0 at hsp0_align hpad0_bnd hpad1_bnd ⊢
  refine Reaches.mono_pre ?_
    (keccak2_72_06_body hpl onExit dqDesc dq0 dq1 sp0 rb.x0 p0 p1 rb.x1 rb.x2
      msg0 msg1 { rb with x29 := sp0 + 0x270#64, sp := sp0 }
      (ptsTo (sp0 + 704#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
       ptsTo (sp0 + 688#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo (sp0 + 672#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo (sp0 + 656#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo (sp0 + 640#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
       ptsTo (sp0 + 624#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (sp0 + 608#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v9) ++ leBytes64 (BitVec.truncate 64 rb.simd.v8)) ∗
       ptsTo (sp0 + 592#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v11) ++ leBytes64 (BitVec.truncate 64 rb.simd.v10)) ∗
       ptsTo (sp0 + 576#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v13) ++ leBytes64 (BitVec.truncate 64 rb.simd.v12)) ∗
       ptsTo (sp0 + 560#64) .full
         (leBytes64 (BitVec.truncate 64 rb.simd.v15) ++ leBytes64 (BitVec.truncate 64 rb.simd.v14)) ∗
       ptsToUninit (sp0 + 552#64) 8 ∗
       ptsToUninit (sp0 + 472#64) 8)
      _ hsp0_align hlen_eq hlt72 hlt72_1 hp0_bnd hp1_bnd hpad0_bnd hpad1_bnd
      rfl rfl rfl rfl rfl ?_)
  · sep_cancel
  · intro r_ep hr_ep_sp
    sep_rw [← ptsTo_keccakSlicePairBytes rb.x0 dqDesc p0 msg0.length p1 msg1.length]
    cases r_ep with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_ep_sp _ _ _ =>
    dsimp only at hr_ep_sp
    subst r_ep_sp hsp0_def
    mlkem_chunk_steps to 0xa5c
    sym_stack_free
    sym_ret

/-- Dual-buffer `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-B inputs). -/
theorem keccak2_72_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by unfold KeccakNeonLoadedCtx Keccak72Ctx; sep_cancel)
    (keccak2_72_06_core hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<72, 0x06>` (`SHA3-512`). -/
theorem keccak2_72_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac)
    (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_72_06 (keccak2_72_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
