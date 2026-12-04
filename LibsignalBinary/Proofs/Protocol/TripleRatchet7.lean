/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet6 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.TripleRatchet6b
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `OutgoingTripleRatchet::from_session_state` `remote_identity_key` Seam & Stack Collapse (`Protocol.TripleRatchet7`, `P118`)

Proves `otr_remote_some_2d8` (`+0x2d8 .. +0x388`) and stack-collapse helpers for `P118`
(`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet7

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain OutgoingTripleRatchet)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag
  ProtoSessionData SessionStructureOwn PublicKeyAt IdentityKeyAt OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64 w64_off8
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30
  drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (RemoteIkExactResultOwn
  OtrSavedStack reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_zext8 le32_clamp_hi
  pack_lk0_6 pack_lk7_14 list_len14_expand join_ptsTo_u8_u8_tail OtrSpillStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (OtrStack388)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6b (otr_some_assemble_388)

attribute [local simp]
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30

@[expose] def sessionStateRemoteIkSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key"

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

/-! ## 1. Post-`remote_identity_key` `.ok (some remoteIk)` Seam (`+0x2d8 .. +0x388`) -/

set_option maxHeartbeats 240000 in
private theorem step_2d8_to_324 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64)
    (rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
     rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (pad14 : List (BitVec 8)) (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hpad14 : pad14.length = 14)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x120#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ (r324 : MachineRegs) (addr9 : BitVec 64) (tail32 : List (BitVec 8)),
      tail32.length = 32 →
      r324.sp = sp → r324.x29 = sp + 0x120#64 →
      r324.x19 = rb.x19 → r324.x20 = rb.x20 → r324.x21 = rb.x21 → r324.x22 = rb.x22 →
      r324.x23 = rb.x23 → r324.x24 = rb.x24 → r324.x25 = rb.x25 → r324.x26 = rb.x26 →
      r324.x27 = rb.x27 → r324.x28 = rb.x28 →
      leBytes64 r324.x10 = [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] →
      leBytes64 r324.x12 = [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] →
      SimdCsEq rb0 r324 →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x324#64)
        (ctx ∗ regsOwn r324 ∗
          ptsTo (sp + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0xc8#64) .full [rk30, rk31] ∗
          ptsTo (sp + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (sp + 0xd4#64) .full [rk4, rk5] ∗
          ptsTo (sp + 0xe8#64) .full
            (leBytes64 (speTagBaseWord + BitVec.ofNat 64 20) ++ leBytes64 addr9) ∗
          ptsTo (sp + 0xf8#64) .full tail32 ∗
          dead) post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x2d8#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0xc0#64) 8 ∗ ptsToUninit (sp + 0xc8#64) 2 ∗
        ptsToUninit (sp + 0xd0#64) 4 ∗ ptsToUninit (sp + 0xd4#64) 2 ∗
        ptsTo (sp + 0xe8#64) .full
          ([0#8, 1#8, rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13,
            rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27,
            rk28, rk29, rk30, rk31] ++ pad14) ∗
        dead) post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x120#64 } := by
    cases rb; dsimp only at e_sp e_29 ⊢; rw [e_sp, e_29]
  rw [hr]
  rcases list_len14_expand hpad14 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hp14⟩
  rw [hp14]
  dsimp only [List.cons_append, List.nil_append]
  have hoff :
      sp + 0x120#64 - 0x60#64 = sp + 0xc0#64 ∧
      sp + 0x120#64 - 0x58#64 = sp + 0xc8#64 ∧
      sp + 0x120#64 - 0x50#64 = sp + 0xd0#64 ∧
      sp + 0x120#64 - 0x4c#64 = sp + 0xd4#64 ∧
      sp + 0x120#64 - 0x38#64 = sp + 0xe8#64 :=
    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  sym_chunk_steps (latch := false) to 0x308
  conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3; dsimp only [Carbon.Pure.writeSlice, leBytes64, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  sym_steps to 0x31c
  refine reaches_forget_ptsTo (sp + 0xe8#64) 48 (by sep_frame; exact Entails.rfl)
    (by simp) ?_
  rw [ptsToUninit_add (addr := sp + 0xe8#64) (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (sp + 0xf8#64) 32 (by sep_frame; exact Entails.rfl)
    fun tail32 htail32 => ?_
  sym_step
  sym_branch _htbz
  have htag20_eq : (0x8000000000000014#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 20 := rfl
  rw [htag20_eq]
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  simp only [w64_off8, le64_w64, le32_w32, le16_w16, trunc16_zext64]
  sym_bind_regs r324
  refine Reaches.mono_pre ?_ (hk r324 r324.x9 tail32 htail32
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by dsimp only [r324, Carbon.Pure.readSlice, List.drop, List.take]; rw [le64_w64])
    (by dsimp only [r324, Carbon.Pure.readSlice, List.drop, List.take]; rw [le64_w64])
    (simdCsEq_v8_15 hsimd))
  sep_frame

set_option maxHeartbeats 240000 in
private theorem step_324_to_388 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64) (reqStack : Nat) (sk0 sk31 : BitVec 8)
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 : BitVec 8)
    (ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 : BitVec 8)
    (rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15 rk16 rk17 rk18 rk19 rk20 rk21 : BitVec 8)
    (addr9 : BitVec 64) (tail32 : List (BitVec 8)) (dead : SepProp)
    (rb0 r324 : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (htail32 : tail32.length = 32)
    (hsp_al : sp.toNat % 16 = 0) (heb48 : (sp + 0xe8#64).toNat + 48 ≤ 2 ^ 64)
    (hstack32 : 32 ≤ reqStack - 384)
    (e_sp : r324.sp = sp) (e_29 : r324.x29 = sp + 0x120#64)
    (e_21 : r324.x21 = BitVec.zeroExtend 64 sk31)
    (e_22 : r324.x22 = BitVec.zeroExtend 64 sk0)
    (hx10 : leBytes64 r324.x10 = [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13])
    (hx12 : leBytes64 r324.x12 = [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21])
    (hsimd : SimdCsEq rb0 r324)
    (hk : ∀ r388 : MachineRegs,
      r388.sp = sp → r388.x29 = sp + 0x120#64 →
      r388.x19 = r324.x19 → r388.x20 = r324.x20 →
      r388.x21 = (word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] 0) >>> 40 →
      r388.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sk0) &&& 0xfffffff8#32) →
      r388.x23 = r324.x23 → r388.x24 = r324.x24 →
      r388.x25 = r324.x25 >>> 40 →
      r388.x26 = r324.x26 → r388.x27 = r324.x27 → r388.x28 = r324.x28 →
      SimdCsEq rb0 r388 →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x388#64)
        (ctx ∗ regsOwn r388 ∗ StackBelow sp (reqStack - 384) ∗
          ptsTo (sp + 0x08#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
          ptsToUninit (sp + 0x0c#64) 4 ∗
          ptsTo (sp + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (sp + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
          ptsTo (sp + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
          ptsTo (sp + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
          ptsTo (sp + 0x30#64) .full
            [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
          ptsTo (sp + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
          ptsToUninit (sp + 0xe8#64) 48 ∗
          dead) post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x324#64)
      (ctx ∗ regsOwn r324 ∗ StackBelow sp (reqStack - 384) ∗
        ptsTo (sp + 0x08#64) .full [lk9, lk10, lk11, lk12, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x20#64) .full [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x28#64) .full [lk4, lk5, 0#8, 0#8] ∗
        ptsToUninit (sp + 0x2c#64) 4 ∗
        ptsTo (sp + 0x30#64) .full [lk6, 0#8, 0#8, 0#8] ∗
        ptsToUninit (sp + 0x34#64) 4 ∗
        ptsTo (sp + 0x38#64) .full [lk8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
        ptsTo (sp + 0xe8#64) .full
          (leBytes64 (speTagBaseWord + BitVec.ofNat 64 20) ++ leBytes64 addr9) ∗
        ptsTo (sp + 0xf8#64) .full tail32 ∗
        dead) post := by
  have hv384 := hpl.no_veneers otrFromSessionStateAtom.id 0x384
  have hr : r324 =
      { r324 with sp := sp, x29 := sp + 0x120#64, x21 := BitVec.zeroExtend 64 sk31,
                  x22 := BitVec.zeroExtend 64 sk0 } := by
    cases r324; dsimp only at e_sp e_29 e_21 e_22 ⊢; rw [e_sp, e_29, e_21, e_22]
  rw [hr]
  sym_steps to 0x334
  forget_ptsTo_merge (sp + 0x30#64) (sp + 0x34#64) 4 4
  forget_ptsTo_merge (sp + 0x28#64) (sp + 0x2c#64) 4 4
  refine reaches_forget_ptsTo (sp + 0x08#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp) ?_
  rw [ptsToUninit_add (addr := sp + 0x08#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x364
  refine reaches_forget_ptsTo (sp + 0x38#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp) ?_
  sym_steps to 0x370
  forget_ptsTo_merge (sp + 0x20#64) (sp + 0x28#64) 8 8
  sym_steps to 0x384
  have hsub38 : sp + 0x120#64 - 0x38#64 = sp + 0xe8#64 := by bv_omega
  rw [hsub38]
  sym_bind_regs rPreDrop
  have hsPreDrop : SimdCsEq rb0 rPreDrop := simdCsEq_v8_15 hsimd
  have hjoin_spe :
      (ptsTo (sp + 0xe8#64) .full
          (leBytes64 (speTagBaseWord + BitVec.ofNat 64 20) ++ leBytes64 addr9) ∗
        ptsTo (sp + 0xf8#64) .full tail32) =
      (ptsToU64 (sp + 0xe8#64) .full (speTagBaseWord + BitVec.ofNat 64 20) ∗
        ptsTo (sp + 0xf0#64) .full (leBytes64 addr9 ++ tail32)) := by
    have hp1 := (ptsToU64_pair_eq (sp + 0xe8#64)
      (speTagBaseWord + BitVec.ofNat 64 20) addr9).symm
    rw [show (sp + 0xe8#64) + 8#64 = sp + 0xf0#64 by bv_omega] at hp1
    dsimp only [ptsToU64] at hp1 ⊢
    have hp2 := (ptsTo_append (addr := sp + 0xf0#64) (dq := .full)
      (bs1 := leBytes64 addr9) (bs2 := tail32) (by simp [htail32])).symm
    rw [show (leBytes64 addr9).length = 8 by simp,
      show (sp + 0xf0#64) + BitVec.ofNat 64 8 = sp + 0xf8#64 by bv_omega] at hp2
    rw [hp1, sepConj_assoc, hp2]
  sep_rw [Entails.of_eq hjoin_spe]
  have htag20_le : 20 ≤ 27 := by decide
  have htag20_cp : isSpeCopyTag 20 = true := by decide
  have hpl40 : (leBytes64 addr9 ++ tail32).length = 40 := by simp [htail32]
  sym_call (drop_glue_spe_copy_le27_atom_ok (sp + 0xe8#64) 20 (leBytes64 addr9 ++ tail32) hdrop)
  have hcs_dr := ‹CalleeSavedPreserved _ _›
  have hsimd1 := simdCsEq_step hsPreDrop hcs_dr
  have hsplit_20 : ∀ a b : BitVec 64,
      ptsTo (sp + 0x20#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo (sp + 0x20#64) .full (leBytes64 a) ∗
        ptsTo (sp + 0x28#64) .full (leBytes64 b)) := fun a b => by
    have hp := ptsTo_append (addr := sp + 0x20#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
    rwa [show (leBytes64 a).length = 8 from rfl,
      show (sp + 0x20#64) + BitVec.ofNat 64 8 = sp + 0x28#64 by bv_omega] at hp
  have hjoin_30 : ∀ a b : BitVec 64,
      (ptsTo (sp + 0x30#64) .full (leBytes64 a) ∗
        ptsTo (sp + 0x38#64) .full (leBytes64 b)) =
      ptsTo (sp + 0x30#64) .full (leBytes64 a ++ leBytes64 b) := fun a b => by
    have hp := (ptsTo_append (addr := sp + 0x30#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)).symm
    rwa [show (leBytes64 a).length = 8 from rfl,
      show (sp + 0x30#64) + BitVec.ofNat 64 8 = sp + 0x38#64 by bv_omega] at hp
  rw [hsplit_20]
  sep_rw [Entails.of_eq (hjoin_30 r324.x10 r324.x12)]
  rw [show leBytes64 r324.x10 = [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] from hx10,
      show leBytes64 r324.x12 = [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] from hx12]
  have hcl_hi : ∀ b : BitVec 8,
      leBytes32 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
          BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1))) =
      [(b &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] := fun b => by
    rw [← le32_clamp_hi b]; refine congrArg leBytes32 ?_; bv_omega
  have htrunc_or : ∀ a b : BitVec 32,
      BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b) = a ||| b :=
    fun a b => by
      rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_or, ← BitVec.truncate_eq_setWidth,
        ← BitVec.truncate_eq_setWidth, trunc32_zext64, trunc32_zext64]
  have hpack06 :
      leBytes64 (word64OfBytesLE [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] 0 |||
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (word32OfBytesLE [lk4, lk5, 0#8, 0#8] 0) |||
              BitVec.zeroExtend 64 (word32OfBytesLE [lk6, 0#8, 0#8, 0#8] 0 <<< 16))) <<< 32)) =
      [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] := by
    rw [htrunc_or, pack_lk0_6]
  simp only [hpack06, pack_lk7_14, hcl_hi, List.cons_append, List.nil_append]
  sym_bind_regs r388
  refine Reaches.mono_pre ?_ (hk r388 rfl rfl rfl rfl rfl
    (by
      dsimp only [r388]
      refine congrArg (BitVec.zeroExtend 64) ?_
      simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_and]
      rfl)
    rfl rfl rfl rfl rfl rfl hsimd1)
  sep_frame

set_option maxHeartbeats 240000 in
theorem otr_remote_some_2d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (srPk localPk : PublicKey) (remoteIk : IdentityKey)
    (skBytes ckBytes : List (BitVec 8)) (ckIdx : BitVec 32) (verByte pad9f : BitVec 8)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + 32 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_21 : rb.x21 = BitVec.zeroExtend 64 (skBytes.getD 31 0#8))
    (e_22 : rb.x22 = BitVec.zeroExtend 64 (skBytes.getD 0 0#8))
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (e_25 : rb.x25 = word64OfBytesLE (ckBytes.drop 7) 0)
    (e_26 : rb.x26 = word64OfBytesLE (skBytes.drop 7) 0)
    (e_27 : rb.x27 = word64OfBytesLE (skBytes.drop 15) 0)
    (e_28 : rb.x28 = word64OfBytesLE (skBytes.drop 23) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    let otr : OutgoingTripleRatchet (List (BitVec 8)) :=
      ⟨sc.ratchetKey, sc.chainKey, sdAfter.previousCounter, pqBs, verByte, ⟨localPk⟩, remoteIk⟩
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x2d8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        OtrSpillStack (rb0.sp - 384#64) srPk.bytes.toList skBytes localPk.bytes.toList ckBytes
          pqBuf pqBs.length pqCap ckIdx verByte pad9f ∗
        RemoteIkExactResultOwn pl (rb0.sp - 384#64 + 0xe8#64) .full (.ok (some remoteIk)) ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.ok otr) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sc otr
  let sp := rb0.sp - 384#64
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
     sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
  rcases list_len32_expand hsk32 with
    ⟨sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
     sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, hsk_eq⟩
  rcases list_len32_expand localPk.bytes.toList_length with
    ⟨lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
     lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31, hlk_eq⟩
  rcases list_len32_expand hck32 with
    ⟨ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
     ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31, hck_eq⟩
  rcases list_len32_expand remoteIk.publicKey.bytes.toList_length with
    ⟨rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
     rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31, hrk_eq⟩
  rw [hsr_eq, hsk_eq, hlk_eq, hck_eq]
  dsimp only [OtrSpillStack, List.drop, List.take, List.cons_append, List.nil_append,
    RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad22, hb56, hpad22, _hb32⟩
  rw [hrk_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hc0_split : ptsToUninit (sp + 0xc0#64) 24 =
      (ptsToUninit (sp + 0xc0#64) 8 ∗ ptsToUninit (sp + 0xc8#64) 2 ∗
        ptsToUninit (sp + 0xca#64) 6 ∗ ptsToUninit (sp + 0xd0#64) 4 ∗
        ptsToUninit (sp + 0xd4#64) 2 ∗ ptsToUninit (sp + 0xd6#64) 2) := by
    rw [ptsToUninit_add (addr := sp + 0xc0#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0xc0#64 + 8#64) (m := 2) (n := 14) (by decide),
        ptsToUninit_add (addr := sp + 0xc0#64 + 8#64 + 2#64) (m := 6) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 0xc0#64 + 8#64 + 2#64 + 6#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := sp + 0xc0#64 + 8#64 + 2#64 + 6#64 + 4#64) (m := 2) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpad_split : ptsTo (sp + 0x10a#64) .full pad22 =
      (ptsTo (sp + 0x10a#64) .full (pad22.take 14) ∗
        ptsTo (sp + 0x118#64) .full (pad22.drop 14)) := by
    conv => lhs; rw [← List.take_append_drop 14 pad22]
    rw [ptsTo_append (by simp [hpad22])]
    have hl14 : (pad22.take 14).length = 14 := by simp [hpad22]
    rw [hl14, show (sp + 0x10a#64) + BitVec.ofNat 64 14 = sp + 0x118#64 by bv_omega]
  have hjoin48 :
      (ptsToU8 (sp + 0xe8#64) .full 0#8 ∗
        ptsToU8 (sp + 0xe9#64) .full 1#8 ∗
        ptsTo (sp + 0xea#64) .full
          [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
           rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] ∗
        ptsTo (sp + 0x10a#64) .full (pad22.take 14)) =
      ptsTo (sp + 0xe8#64) .full
        ([0#8, 1#8, rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13,
          rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29,
          rk30, rk31] ++ pad22.take 14) := by
    have hl14 : (pad22.take 14).length = 14 := by simp [hpad22]
    have h1 := (ptsTo_append (addr := sp + 0xea#64) (dq := .full)
      (bs1 := [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31])
      (bs2 := pad22.take 14) (by simp [hl14])).symm
    rw [show ([rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] :
        List (BitVec 8)).length = 32 from rfl,
      show (sp + 0xea#64) + BitVec.ofNat 64 32 = sp + 0x10a#64 by bv_omega] at h1
    have h0 := join_ptsTo_u8_u8_tail (sp + 0xe8#64) 0#8 1#8
      ([rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] ++
        pad22.take 14) (by dsimp only [sp] at hb56 ⊢; simp [hl14]; bv_omega)
    rw [show (sp + 0xe8#64) + 1#64 = sp + 0xe9#64 by bv_omega,
      show (sp + 0xe8#64) + 2#64 = sp + 0xea#64 by bv_omega] at h0
    rw [h1, h0]; rfl
  rw [show rb0.sp - 384#64 = sp from rfl] at *
  rw [hc0_split, hpad_split]
  sep_rw [Entails.of_eq hjoin48]
  let deadCommon : SepProp :=
    ptsToUninit sp 8 ∗
    ptsTo (sp + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
    ptsTo (sp + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
    ptsTo (sp + 0x50#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] ∗
    ptsToUninit (sp + 0x58#64) 4 ∗
    ptsTo (sp + 0x5c#64) .full [ck0, ck1, ck2, ck3] ∗
    ptsTo (sp + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x64#64) .full (leBytes32 ckIdx) ∗
    ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
    ptsTo (sp + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗
    ptsTo (sp + 0x84#64) .full [sk5, sk6] ∗
    ptsToUninit (sp + 0x86#64) 2 ∗
    ptsTo (sp + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗
    ptsTo (sp + 0x90#64) .full [sr31] ∗
    ptsToUninit (sp + 0x91#64) 7 ∗
    ptsTo (sp + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
    ptsTo (sp + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
    ptsTo (sp + 0xa8#64) .full [lk31] ∗
    ptsToUninit (sp + 0xa9#64) 7 ∗
    ptsToUninit (sp + 0xb0#64) 16 ∗
    ptsToUninit (sp + 0xca#64) 6 ∗
    ptsToUninit (sp + 0xd6#64) 2 ∗
    ptsTo (sp + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗
    ptsTo (sp + 0xe0#64) .full [ck31] ∗
    ptsToUninit (sp + 0xe1#64) 7 ∗
    ptsTo (sp + 0x118#64) .full (pad22.drop 14) ∗
    OtrSavedStack sp rb0 ∗
    ptsToUninit rb0.x8 200 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  let deadA : SepProp :=
    StackBelow sp (reqStack - 384) ∗
    ptsTo (sp + 0x08#64) .full [lk9, lk10, lk11, lk12, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x20#64) .full [lk0, lk1, lk2, lk3, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x28#64) .full [lk4, lk5, 0#8, 0#8] ∗
    ptsToUninit (sp + 0x2c#64) 4 ∗
    ptsTo (sp + 0x30#64) .full [lk6, 0#8, 0#8, 0#8] ∗
    ptsToUninit (sp + 0x34#64) 4 ∗
    ptsTo (sp + 0x38#64) .full [lk8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
    deadCommon
  refine Reaches.mono_pre (by dsimp only [deadA, deadCommon]; sep_frame)
    (step_2d8_to_324 sp rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      (pad22.take 14) deadA rb0 rb hcode (by simp [hpad22]) e_sp e_29 hsimd
      fun r324 addr9 tail32 htail32 a_sp a_29 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 a_27 a_28
          hx10 hx12 hsimdA => ?_)
  let deadB : SepProp :=
    ptsTo (sp + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
    ptsTo (sp + 0xc8#64) .full [rk30, rk31] ∗
    ptsTo (sp + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗
    ptsTo (sp + 0xd4#64) .full [rk4, rk5] ∗
    deadCommon
  refine Reaches.mono_pre (by dsimp only [deadA, deadB]; sep_frame)
    (step_324_to_388 sp reqStack sk0 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
      ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22
      rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15 rk16 rk17 rk18 rk19 rk20 rk21
      addr9 tail32 deadB rb0 r324 hpl hcode hdrop htail32
      (by dsimp only [sp]; bv_omega) (by dsimp only [sp] at hb56 ⊢; bv_omega) (by omega)
      a_sp a_29
      (by rw [a_21, e_21, hsk_eq]; rfl)
      (by rw [a_22, e_22, hsk_eq]; rfl)
      hx10 hx12 hsimdA
      fun r388 b_sp b_29 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26 b_27 b_28 hsimdB => ?_)
  dsimp only [deadB, deadCommon]
  have hst388 : OtrStack388 sp srPk.bytes.toList skBytes localPk.bytes.toList ckBytes
      remoteIk.publicKey.bytes.toList (pad22.drop 14) pqBuf pqBs.length pqCap ckIdx verByte pad9f =
      OtrStack388 sp
        [sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
         sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31]
        [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
         sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31]
        [lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
         lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31]
        [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
         ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31]
        [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
         rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31]
        (pad22.drop 14) pqBuf pqBs.length pqCap ckIdx verByte pad9f := by
    rw [hsr_eq, hsk_eq, hlk_eq, hck_eq, hrk_eq]
  refine Reaches.mono_pre ?_
    (otr_some_assemble_388 m sdAfter srPk localPk remoteIk skBytes ckBytes (pad22.drop 14)
      ckIdx verByte pad9f pqCap pqBuf pqBs reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 r388 hcode hsret_al hsret200 hsk32 hck32 (by simp [hpad22])
      hpqLe hpq63 hpqNe hpqBnd hsp_al hsp_bound (by omega)
      b_sp b_29 (by rw [b_19, a_19, e_19]) (by rw [b_20, a_20, e_20])
      (by rw [b_21, hck_eq]; rfl)
      (by rw [b_22, hsk_eq]; rfl)
      (by rw [b_23, a_23, e_23])
      (by rw [b_24, a_24, e_24])
      (by rw [b_25, a_25, e_25])
      (by rw [b_26, a_26, e_26])
      (by rw [b_27, a_27, e_27])
      (by rw [b_28, a_28, e_28])
      hsimdB)
  rw [show rb0.sp - 384#64 = sp from rfl, hst388]
  dsimp only [OtrStack388, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.cons_append, List.nil_append]
  sep_frame

/-! ## 2. Post-Take Stack Predicate & Error-Path Uninit Collapse -/

@[expose] def OtrPostTakeStack (sp : BitVec 64) (sr sk ck : List (BitVec 8))
    (pad9f : BitVec 8) : SepProp :=
  ptsToUninit sp 128 ∗
  ptsTo (sp + 0x80#64) .full (sk.drop 1 |>.take 4) ∗
  ptsTo (sp + 0x84#64) .full (sk.drop 5 |>.take 2) ∗
  ptsToUninit (sp + 0x86#64) 2 ∗
  ptsTo (sp + 0x88#64) .full (sr.drop 23 |>.take 8) ∗
  ptsTo (sp + 0x90#64) .full (sr.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0x91#64) 7 ∗
  ptsTo (sp + 0x98#64) .full ((sr.take 7) ++ [pad9f]) ∗
  ptsToUninit (sp + 0xa0#64) 56 ∗
  ptsTo (sp + 0xd8#64) .full (ck.drop 23 |>.take 8) ∗
  ptsTo (sp + 0xe0#64) .full (ck.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0xe1#64) 7 ∗
  ptsToUninit (sp + 0xe8#64) 56

theorem leBytes32_of_lt_256 {ver : BitVec 32} (hv : ver.toNat < 256) :
    leBytes32 ver = [BitVec.ofNat 8 ver.toNat, 0#8, 0#8, 0#8] := by
  have hveq : ver = BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 ver.toNat)) := by
    bv_omega
  conv => lhs; rw [hveq]
  exact le32_zext8 (BitVec.ofNat 8 ver.toNat)

theorem collapse_post_take_stack_err (sp : BitVec 64)
    (sr sk ck : List (BitVec 8)) (pqBuf : BitVec 64) (pqLen pqCap : Nat)
    (ckIdx : BitVec 32) (verByte pad9f : BitVec 8)
    (hsr : sr.length = 32) (hsk : sk.length = 32) (hck : ck.length = 32) :
    (ptsToUninit sp 72 ∗
      ptsTo (sp + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
      ptsTo (sp + 0x50#64) .full (ck.drop 4 |>.take 8) ∗
      ptsToUninit (sp + 0x58#64) 4 ∗
      ptsTo (sp + 0x5c#64) .full (ck.take 4) ∗
      ptsTo (sp + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
      ptsTo (sp + 0x64#64) .full (leBytes32 ckIdx) ∗
      ptsTo (sp + 0x68#64) .full (ck.drop 15 |>.take 8) ∗
      ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
      ptsTo (sp + 0x80#64) .full (sk.drop 1 |>.take 4) ∗
      ptsTo (sp + 0x84#64) .full (sk.drop 5 |>.take 2) ∗
      ptsToUninit (sp + 0x86#64) 2 ∗
      ptsTo (sp + 0x88#64) .full (sr.drop 23 |>.take 8) ∗
      ptsTo (sp + 0x90#64) .full (sr.drop 31 |>.take 1) ∗
      ptsToUninit (sp + 0x91#64) 7 ∗
      ptsTo (sp + 0x98#64) .full ((sr.take 7) ++ [pad9f]) ∗
      ptsToUninit (sp + 0xa0#64) 56 ∗
      ptsTo (sp + 0xd8#64) .full (ck.drop 23 |>.take 8) ∗
      ptsTo (sp + 0xe0#64) .full (ck.drop 31 |>.take 1) ∗
      ptsToUninit (sp + 0xe1#64) 7) ⊢
    |==> (ptsToUninit sp 112 ∗
      ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
      ptsToUninit (sp + 0x80#64) 104) := by
  have u48 := Carbon.ptsTo_uninit_of_full (sp + 0x48#64) (leBytes64 (BitVec.ofNat 64 pqLen))
  have u50 := Carbon.ptsTo_uninit_of_full (sp + 0x50#64) (ck.drop 4 |>.take 8)
  have u5c := Carbon.ptsTo_uninit_of_full (sp + 0x5c#64) (ck.take 4)
  have u60 := Carbon.ptsTo_uninit_of_full (sp + 0x60#64) [verByte, 0#8, 0#8, 0#8]
  have u64 := Carbon.ptsTo_uninit_of_full (sp + 0x64#64) (leBytes32 ckIdx)
  have u68 := Carbon.ptsTo_uninit_of_full (sp + 0x68#64) (ck.drop 15 |>.take 8)
  have u80 := Carbon.ptsTo_uninit_of_full (sp + 0x80#64) (sk.drop 1 |>.take 4)
  have u84 := Carbon.ptsTo_uninit_of_full (sp + 0x84#64) (sk.drop 5 |>.take 2)
  have u88 := Carbon.ptsTo_uninit_of_full (sp + 0x88#64) (sr.drop 23 |>.take 8)
  have u90 := Carbon.ptsTo_uninit_of_full (sp + 0x90#64) (sr.drop 31 |>.take 1)
  have u98 := Carbon.ptsTo_uninit_of_full (sp + 0x98#64) ((sr.take 7) ++ [pad9f])
  have ud8 := Carbon.ptsTo_uninit_of_full (sp + 0xd8#64) (ck.drop 23 |>.take 8)
  have ue0 := Carbon.ptsTo_uninit_of_full (sp + 0xe0#64) (ck.drop 31 |>.take 1)
  sep_rw [u48]; sep_rw [u50]; sep_rw [u5c]; sep_rw [u60]; sep_rw [u64]; sep_rw [u68]
  sep_rw [u80]; sep_rw [u84]; sep_rw [u88]; sep_rw [u90]; sep_rw [u98]; sep_rw [ud8]; sep_rw [ue0]
  simp only [List.length_take, List.length_drop, List.length_append, List.length_cons,
    List.length_nil, hsr, hsk, hck, show (leBytes64 (BitVec.ofNat 64 pqLen)).length = 8 from rfl,
    show (leBytes32 ckIdx).length = 4 from rfl, Nat.min_eq_left (by omega : 4 ≤ 32),
    Nat.min_eq_left (by omega : 8 ≤ 28), Nat.min_eq_left (by omega : 8 ≤ 17),
    Nat.min_eq_left (by omega : 4 ≤ 31), Nat.min_eq_left (by omega : 2 ≤ 27),
    Nat.min_eq_left (by omega : 8 ≤ 9), Nat.min_eq_left (by omega : 1 ≤ 1),
    Nat.min_eq_left (by omega : 7 ≤ 32)]
  have hj112 : ptsToUninit sp 112 =
      (ptsToUninit sp 72 ∗ ptsToUninit (sp + 0x48#64) 8 ∗ ptsToUninit (sp + 0x50#64) 8 ∗
        ptsToUninit (sp + 0x58#64) 4 ∗ ptsToUninit (sp + 0x5c#64) 4 ∗
        ptsToUninit (sp + 0x60#64) 4 ∗ ptsToUninit (sp + 0x64#64) 4 ∗
        ptsToUninit (sp + 0x68#64) 8) := by
    rw [ptsToUninit_add (addr := sp) (m := 72) (n := 40) (by decide),
        ptsToUninit_add (addr := sp + 72#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := sp + 72#64 + 8#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 72#64 + 8#64 + 8#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := sp + 72#64 + 8#64 + 8#64 + 4#64) (m := 4) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 72#64 + 8#64 + 8#64 + 4#64 + 4#64) (m := 4) (n := 12) (by decide),
        ptsToUninit_add (addr := sp + 72#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hj104 : ptsToUninit (sp + 0x80#64) 104 =
      (ptsToUninit (sp + 0x80#64) 4 ∗ ptsToUninit (sp + 0x84#64) 2 ∗
        ptsToUninit (sp + 0x86#64) 2 ∗ ptsToUninit (sp + 0x88#64) 8 ∗
        ptsToUninit (sp + 0x90#64) 1 ∗ ptsToUninit (sp + 0x91#64) 7 ∗
        ptsToUninit (sp + 0x98#64) 8 ∗ ptsToUninit (sp + 0xa0#64) 56 ∗
        ptsToUninit (sp + 0xd8#64) 8 ∗ ptsToUninit (sp + 0xe0#64) 1 ∗
        ptsToUninit (sp + 0xe1#64) 7) := by
    rw [ptsToUninit_add (addr := sp + 0x80#64) (m := 4) (n := 100) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64) (m := 2) (n := 98) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64) (m := 2) (n := 96) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64) (m := 8) (n := 88) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64) (m := 1) (n := 87) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64) (m := 7) (n := 80) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64) (m := 8) (n := 72) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64) (m := 56) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 56#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 56#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hj112, hj104]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_frame

theorem collapse_spill_stack (sp : BitVec 64)
    (sr sk lk ck : List (BitVec 8)) (pqBuf : BitVec 64) (pqLen pqCap : Nat)
    (ckIdx : BitVec 32) (verByte pad9f : BitVec 8)
    (hsr : sr.length = 32) (hsk : sk.length = 32) (hlk : lk.length = 32) (hck : ck.length = 32) :
    OtrSpillStack sp sr sk lk ck pqBuf pqLen pqCap ckIdx verByte pad9f ⊢
      |==> (ptsToUninit sp 112 ∗
        ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsToUninit (sp + 0x80#64) 104) := by
  dsimp only [OtrSpillStack]
  have u08 := Carbon.ptsTo_uninit_of_full (sp + 0x08#64) ((lk.drop 9 |>.take 4) ++ [0#8, 0#8, 0#8, 0#8])
  have u10 := Carbon.ptsTo_uninit_of_full (sp + 0x10#64) ((lk.drop 13 |>.take 2) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8])
  have u18 := Carbon.ptsTo_uninit_of_full (sp + 0x18#64) ((lk.drop 7 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8])
  have u20 := Carbon.ptsTo_uninit_of_full (sp + 0x20#64) ((lk.take 4) ++ [0#8, 0#8, 0#8, 0#8])
  have u28 := Carbon.ptsTo_uninit_of_full (sp + 0x28#64) ((lk.drop 4 |>.take 2) ++ [0#8, 0#8])
  have u30 := Carbon.ptsTo_uninit_of_full (sp + 0x30#64) ((lk.drop 6 |>.take 1) ++ [0#8, 0#8, 0#8])
  have u38 := Carbon.ptsTo_uninit_of_full (sp + 0x38#64) ((lk.drop 8 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8])
  have u40 := Carbon.ptsTo_uninit_of_full (sp + 0x40#64) (lk.drop 15 |>.take 8)
  have u48 := Carbon.ptsTo_uninit_of_full (sp + 0x48#64) (leBytes64 (BitVec.ofNat 64 pqLen))
  have u50 := Carbon.ptsTo_uninit_of_full (sp + 0x50#64) (ck.drop 4 |>.take 8)
  have u5c := Carbon.ptsTo_uninit_of_full (sp + 0x5c#64) (ck.take 4)
  have u60 := Carbon.ptsTo_uninit_of_full (sp + 0x60#64) [verByte, 0#8, 0#8, 0#8]
  have u64 := Carbon.ptsTo_uninit_of_full (sp + 0x64#64) (leBytes32 ckIdx)
  have u68 := Carbon.ptsTo_uninit_of_full (sp + 0x68#64) (ck.drop 15 |>.take 8)
  have u80 := Carbon.ptsTo_uninit_of_full (sp + 0x80#64) (sk.drop 1 |>.take 4)
  have u84 := Carbon.ptsTo_uninit_of_full (sp + 0x84#64) (sk.drop 5 |>.take 2)
  have u88 := Carbon.ptsTo_uninit_of_full (sp + 0x88#64) (sr.drop 23 |>.take 8)
  have u90 := Carbon.ptsTo_uninit_of_full (sp + 0x90#64) (sr.drop 31 |>.take 1)
  have u98 := Carbon.ptsTo_uninit_of_full (sp + 0x98#64) ((sr.take 7) ++ [pad9f])
  have ua0 := Carbon.ptsTo_uninit_of_full (sp + 0xa0#64) (lk.drop 23 |>.take 8)
  have ua8 := Carbon.ptsTo_uninit_of_full (sp + 0xa8#64) (lk.drop 31 |>.take 1)
  have ud8 := Carbon.ptsTo_uninit_of_full (sp + 0xd8#64) (ck.drop 23 |>.take 8)
  have ue0 := Carbon.ptsTo_uninit_of_full (sp + 0xe0#64) (ck.drop 31 |>.take 1)
  sep_rw [u08]; sep_rw [u10]; sep_rw [u18]; sep_rw [u20]; sep_rw [u28]; sep_rw [u30]; sep_rw [u38]; sep_rw [u40]
  sep_rw [u48]; sep_rw [u50]; sep_rw [u5c]; sep_rw [u60]; sep_rw [u64]; sep_rw [u68]
  sep_rw [u80]; sep_rw [u84]; sep_rw [u88]; sep_rw [u90]; sep_rw [u98]; sep_rw [ua0]; sep_rw [ua8]
  sep_rw [ud8]; sep_rw [ue0]
  have l08 : ((lk.drop 9 |>.take 4) ++ [0#8, 0#8, 0#8, 0#8]).length = 8 := by simp [hlk]
  have l10 : ((lk.drop 13 |>.take 2) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]).length = 8 := by simp [hlk]
  have l18 : ((lk.drop 7 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]).length = 8 := by simp [hlk]
  have l20 : ((lk.take 4) ++ [0#8, 0#8, 0#8, 0#8]).length = 8 := by simp [hlk]
  have l28 : ((lk.drop 4 |>.take 2) ++ [0#8, 0#8]).length = 4 := by simp [hlk]
  have l30 : ((lk.drop 6 |>.take 1) ++ [0#8, 0#8, 0#8]).length = 4 := by simp [hlk]
  have l38 : ((lk.drop 8 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]).length = 8 := by simp [hlk]
  have l40 : (lk.drop 15 |>.take 8).length = 8 := by simp [hlk]
  have l50 : (ck.drop 4 |>.take 8).length = 8 := by simp [hck]
  have l5c : (ck.take 4).length = 4 := by simp [hck]
  have l68 : (ck.drop 15 |>.take 8).length = 8 := by simp [hck]
  have l80 : (sk.drop 1 |>.take 4).length = 4 := by simp [hsk]
  have l84 : (sk.drop 5 |>.take 2).length = 2 := by simp [hsk]
  have l88 : (sr.drop 23 |>.take 8).length = 8 := by simp [hsr]
  have l90 : (sr.drop 31 |>.take 1).length = 1 := by simp [hsr]
  have l98 : ((sr.take 7) ++ [pad9f]).length = 8 := by simp [hsr]
  have la0 : (lk.drop 23 |>.take 8).length = 8 := by simp [hlk]
  have la8 : (lk.drop 31 |>.take 1).length = 1 := by simp [hlk]
  have ld8 : (ck.drop 23 |>.take 8).length = 8 := by simp [hck]
  have le0 : (ck.drop 31 |>.take 1).length = 1 := by simp [hck]
  rw [l08, l10, l18, l20, l28, l30, l38, l40, l50, l5c, l68, l80, l84, l88, l90, l98, la0, la8, ld8, le0,
    show (leBytes64 (BitVec.ofNat 64 pqLen)).length = 8 from rfl,
    show ([verByte, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
    show (leBytes32 ckIdx).length = 4 from rfl]
  have hj112 : ptsToUninit sp 112 =
      (ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x08#64) 8 ∗ ptsToUninit (sp + 0x10#64) 8 ∗
        ptsToUninit (sp + 0x18#64) 8 ∗ ptsToUninit (sp + 0x20#64) 8 ∗
        ptsToUninit (sp + 0x28#64) 4 ∗ ptsToUninit (sp + 0x2c#64) 4 ∗
        ptsToUninit (sp + 0x30#64) 4 ∗ ptsToUninit (sp + 0x34#64) 4 ∗
        ptsToUninit (sp + 0x38#64) 8 ∗ ptsToUninit (sp + 0x40#64) 8 ∗
        ptsToUninit (sp + 0x48#64) 8 ∗ ptsToUninit (sp + 0x50#64) 8 ∗
        ptsToUninit (sp + 0x58#64) 4 ∗ ptsToUninit (sp + 0x5c#64) 4 ∗
        ptsToUninit (sp + 0x60#64) 4 ∗ ptsToUninit (sp + 0x64#64) 4 ∗
        ptsToUninit (sp + 0x68#64) 8) := by
    rw [ptsToUninit_add (addr := sp) (m := 8) (n := 104) (by decide),
        ptsToUninit_add (addr := sp + 8#64) (m := 8) (n := 96) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64) (m := 8) (n := 88) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64) (m := 8) (n := 80) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 72) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 68) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64) (m := 4) (n := 64) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64) (m := 4) (n := 60) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 56) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64) (m := 4) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64) (m := 4) (n := 12) (by decide),
        ptsToUninit_add (addr := sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hj104 : ptsToUninit (sp + 0x80#64) 104 =
      (ptsToUninit (sp + 0x80#64) 4 ∗ ptsToUninit (sp + 0x84#64) 2 ∗
        ptsToUninit (sp + 0x86#64) 2 ∗ ptsToUninit (sp + 0x88#64) 8 ∗
        ptsToUninit (sp + 0x90#64) 1 ∗ ptsToUninit (sp + 0x91#64) 7 ∗
        ptsToUninit (sp + 0x98#64) 8 ∗ ptsToUninit (sp + 0xa0#64) 8 ∗
        ptsToUninit (sp + 0xa8#64) 1 ∗ ptsToUninit (sp + 0xa9#64) 7 ∗
        ptsToUninit (sp + 0xb0#64) 16 ∗ ptsToUninit (sp + 0xc0#64) 24 ∗
        ptsToUninit (sp + 0xd8#64) 8 ∗ ptsToUninit (sp + 0xe0#64) 1 ∗
        ptsToUninit (sp + 0xe1#64) 7) := by
    rw [ptsToUninit_add (addr := sp + 0x80#64) (m := 4) (n := 100) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64) (m := 2) (n := 98) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64) (m := 2) (n := 96) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64) (m := 8) (n := 88) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64) (m := 1) (n := 87) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64) (m := 7) (n := 80) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64) (m := 8) (n := 72) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64) (m := 8) (n := 64) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64) (m := 1) (n := 63) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64 + 1#64) (m := 7) (n := 56) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64 + 1#64 + 7#64) (m := 16) (n := 40) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64 + 1#64 + 7#64 + 16#64) (m := 24) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64 + 1#64 + 7#64 + 16#64 + 24#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 0x80#64 + 4#64 + 2#64 + 2#64 + 8#64 + 1#64 + 7#64 + 8#64 + 8#64 + 1#64 + 7#64 + 16#64 + 24#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hj112, hj104]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_frame

end LibsignalBinary.Proofs.Protocol.TripleRatchet7
