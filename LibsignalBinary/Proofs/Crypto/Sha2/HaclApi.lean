/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.HaclSha256UpdateLastDecomp
meta import ProofLib.SymExec.Stepper
meta import GeneratedLean.CryptoAtoms

/-! # Verification of `sha256_update_last` & `hash_256` (`Crypto.Sha2.HaclApi`)
Completes the 6-function `libcrux_sha2::hacl` SHA-256 verification suite (`LibsignalBinary`). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclApi

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit Entails
  ptsTo_append ptsTo_uninit_of_full sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpySpec memcpySpec_frameX16 memcpySpec_frameX30 memcpy_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  libcrux_sha2_cst16_offe0Atom libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  chunks64_take_succ_blocks sha256With_length haclPadTail haclUpdateLastState
  haclPadTail_length_lt56 haclPadTail_length_ge56 haclHash256Pure_eq_sha256With
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate (
  haclSha256UpdateSpec haclSha256UpdateSpec_frameX16 haclSha256UpdateSpec_frameX30 hacl_sha256_update_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  haclSha256UpdateLastSym haclHash256Sym HaclSha256Placement HaclSha256LoadedCtx
  with_roData_ptsTo reaches_pure_4th not_bls64_of_ge
  ubfm_beq_self setWidth32_64 ubfm32_lsr_eq word64_readSlice_pair_lo word64_readSlice_pair_hi
  simdRev32_128 bytes32_chunks2 shaStateBytes_rev32_pair_eq leBytes64_rev64_eq_toBEBytes_8
  lsr6_zext32_of_lt32 add64_lsr6_eq pos_div64_beq_zero_false
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)

attribute [local simp]
  haclSha256UpdateSpec_frameX16 haclSha256UpdateSpec_frameX30
  memcpySpec_frameX16 memcpySpec_frameX30

local macro "step_bls_gt" hx:term : tactic =>
  `(tactic| ((try sym_steps); sym_branch hb; · exact False.elim (not_bls64_of_ge $hx (hls := hb))))

/-! ## 1. `libcrux_sha2::hacl::sha256_update_last` (`74` Instructions) -/

/-- `AbiSpec` for `libcrux_sha2::hacl::sha256_update_last(totlen, remLen, rem, st)` (`stackNeed := 352`). -/
@[expose] def haclSha256UpdateLastSpec (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 352
  pre := fun rb =>
    ⌜rb.x0.toNat = totlen ∧ remLen ≤ 64 ∧ rb.x1.truncate 32 = BitVec.ofNat 32 remLen ∧
      rb.x2 = remA ∧ rb.x3.toNat = slice.length ∧ remLen ≤ slice.length ∧
      remA.toNat + slice.length ≤ 2 ^ 64 ∧
      rb.x4 = stA ∧ 8 ≤ rb.x5.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo remA dqRem slice ∗ ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo remA dqRem slice ∗
    ptsTo stA .full (shaStateBytes
      (haclUpdateLastState sha256CompressState totlen (slice.take remLen) st))

theorem haclSha256UpdateLastSpec_frameX16 (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) :
    (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem haclSha256UpdateLastSpec_frameX30 (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) :
    (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mov_w_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
    (x.truncate 32).zeroExtend 64 := by
  change BitVec.setWidth 64 (BitVec.setWidth 32 (0#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 x))) = _
  rw [BitVec.zero_or, setWidth32_64]

private theorem toBEBytes_8_length (w : BitVec 64) : (toBEBytes 8 w).length = 8 := by simp [toBEBytes]

private theorem lsl3_rev64_bytes {x : BitVec 64} {totlen : Nat} (hx : x.toNat = totlen) :
    leBytes64 (rev64 (x <<< 3)) = toBEBytes 8 (BitVec.ofNat 64 (8 * totlen)) := by
  rw [show x <<< 3 = BitVec.ofNat 64 (8 * totlen) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx, Nat.shiftLeft_eq]; rw [Nat.mul_comm],
    leBytes64_rev64_eq_toBEBytes_8]

private theorem ptsTo_rep_split (p : BitVec 64) {n m : Nat} (h : n + m ≤ 2 ^ 64) :
    ptsTo p .full (List.replicate (n + m) 0#8) =
      (ptsTo p .full (List.replicate n 0#8) ∗ ptsTo (p + BitVec.ofNat 64 n) .full (List.replicate m 0#8)) := by
  rw [List.replicate_add, ptsTo_append (by simp; omega), List.length_replicate]

private theorem wpOps_storePairQ_uninit {callees ab aIdx v1Idx v2Idx rest env P R addr k}
    (haddr : (VDec.IR.envGet env aIdx).as64 = addr) (hent : P ⊢ ptsToUninit addr 32 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env
      (ptsTo addr .full (leBytes128 (VDec.IR.envGet env v1Idx).as128) ∗
       ptsTo (addr + 16#64) .full (leBytes128 (VDec.IR.envGet env v2Idx).as128) ∗ R) k) :
    VDec.IR.wpOps callees ab (.storePairQ aIdx v1Idx v2Idx :: rest) env P k :=
  VDec.IR.wpOps_step ⟨R, by rw [haddr]; exact Entails.trans hent (Carbon.bupd_intro _), by rw [haddr]; exact hnext⟩

private theorem uninit128_split4 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗ ptsToUninit (p + 96#64) 32) := by
  rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl]
  iterate 3 (rw [Carbon.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem zero128_merge8 (p : BitVec 64) {remLen : Nat} (h : remLen ≤ 128) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 32#64 + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 64#64 + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 96#64) .full (leBytes128 0#128) ∗ ptsTo (p + 96#64 + 16#64) .full (leBytes128 0#128)) =
    (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
  rw [show leBytes128 0#128 = List.replicate 16 0#8 by decide]
  have h128 : ptsTo p .full (List.replicate 128 0#8) =
      (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
    conv_lhs => rw [show (128 : Nat) = remLen + (128 - remLen) by omega]
    rw [ptsTo_rep_split p (by omega)]
  rw [← h128, show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  iterate 7 (rw [ptsTo_rep_split _ (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem padTail_split (p : BitVec 64) {remLen : Nat} (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8) =
    (ptsToU8 (p + BitVec.ofNat 64 remLen) .full 0#8 ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsToU64 (p + BitVec.ofNat 64 off) .full 0#64 ∗
     ptsTo (p + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) := by
  dsimp only; unfold ptsToU8 ptsToU64; by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte]
  · rw [show 128 - remLen = 1 + ((55 - remLen) + (8 + 64)) by omega]
    iterate 3 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (55 - remLen) = 56 by omega,
      show (56 : Nat) + 8 = 64 by rfl, show List.replicate 8 0#8 = leBytes64 0#64 by decide, show List.replicate 1 0#8 = [0#8] from rfl]
  · rw [show 128 - remLen = 1 + ((119 - remLen) + 8) by omega]
    iterate 2 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (119 - remLen) = 120 by omega,
      show List.replicate 8 0#8 = leBytes64 0#64 by decide, show List.replicate 1 0#8 = [0#8] from rfl,
      List.replicate_zero, Carbon.ptsTo_nil, Carbon.sepConj_emp]

private theorem padTail_merge (p a0 : BitVec 64) {totlen remLen : Nat} {rem : List (BitVec 8)}
    (hx0 : a0.toNat = totlen) (hrem_len : rem.length = remLen) (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    (ptsTo p .full rem ∗ ptsToU8 (p + BitVec.ofNat 64 remLen) .full 0x80#8 ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsToU64 (p + BitVec.ofNat 64 off) .full (rev64 (a0 <<< 3))) = ptsTo p .full (haclPadTail totlen rem) := by
  dsimp only [haclPadTail]; rw [hrem_len]; unfold ptsToU8 ptsToU64
  by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte] <;>
  · rw [lsl3_rev64_bytes hx0, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hrem_len, toBEBytes_8_length]; omega), hrem_len,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_singleton,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_replicate]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    first | rw [show remLen + 1 + (55 - remLen) = 56 by omega] | rw [show remLen + 1 + (119 - remLen) = 120 by omega]

private def updateLastCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastMachCFG.symSigs
    [fun s => ∃ dq dstBs srcBs, s = VDec.Lift.abiCallSpec 3 1 (memcpySpec dq dstBs srcBs),
     fun s => ∃ blkA dqBlk bs stA st, s = VDec.Lift.abiCallSpec 4 0 (haclSha256UpdateSpec blkA dqBlk bs stA st)]

theorem hacl_sha256_update_last_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hcode_last : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl)
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_mc : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0x60 = none)
    (hven_u1 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xa4 = none)
    (hven_u2 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xc4 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id)
      ctx (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) := by
  have hcallees : VDec.Lift.CalleeAbiEnv onExit
      rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl ctx 160
      GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastMachCFG.symSigs (updateLastCallees pl) :=
    VDec.Lift.calleeAbiEnv_2
      (VDec.Lift.calleeEntryOk_abi rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym "memcpy" false → r.offset = 0x60) r hr hk ht]
          exact hven_mc)
        (fun _ ⟨dq, dstBs, srcBs, hs⟩ =>
          ⟨_, hs, {}, Nat.zero_le _, AbiCallOk.mono_ctx hmemcpy_code (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)⟩))
      (VDec.Lift.calleeEntryOk_abi_atom rfl
        (fun r hr hk ht => by
          rcases (by decide : ∀ r ∈ rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            r.target = .atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id 0 →
            r.offset = 0xa4 ∨ r.offset = 0xc4) r hr hk ht with h | h <;> rw [h] <;> assumption)
        (fun _ ⟨blkA', dqBlk', bs', stA', st', hs⟩ =>
          ⟨_, hs, {}, Nat.le_refl _, hacl_sha256_update_atom_ok blkA' dqBlk' bs' stA' st' hcode_upd⟩))
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack
    rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastMachCFG
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastHints
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastIR
    (updateLastCallees pl) _ 6 0 160 hcode_last
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLast_decompiled
    GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLast_all64 rfl rfl rfl rfl
    { pre_eq := fun rb => by
        rw [show VDec.Lift.readCallArgVals rb 6 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5] from rfl,
            VDec.Lift.regsOfArgs_6]; rfl
      post_eq := fun _ _ => rfl } hcallees ?_
  apply VDec.Lift.irFnOk_abi6; intro ab a0 a1 a2 a3 a4 a5
  have halloc : VDec.IR.allocasUninit ab GeneratedLean.VDec.HaclSha256UpdateLastDecomp.haclSha256UpdateLastIR.allocas 0 =
      ptsToUninit (ab 0) 128 ∗ emp := rfl
  dsimp only [haclSha256UpdateLastSpec]; rw [halloc, sepConj_assoc]
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨hx0_tot, hrem64, hx1_w, rfl, hx3_len, hrem_le, hbnd_rem, rfl, hx5_ge8, hbnd_st⟩
  refine VDec.IR.IRReaches.conseq (P' := ptsToUninit (ab 0) 128 ∗ ptsTo a2 dqRem slice ∗ ptsTo a4 .full (shaStateBytes st))
    (by sep_perm) (VDec.IR.IRReaches.ptsToUninit_va_bound (len := 128) (by decide) fun hbnd_ab => ?_)
  have hbnd_sp128 : (ab 0).toNat + 128 ≤ 2 ^ 64 := le_trans hbnd_ab (by decide)
  have hzext_rem : (a1.truncate 32).zeroExtend 64 = BitVec.ofNat 64 remLen := by
    rw [hx1_w]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
  rw [uninit128_split4 (ab 0)]
  ir_enter
  apply wpOps_storePairQ_uninit (addr := ab 0) rfl (by sep_perm); ir_pure
  apply wpOps_storePairQ_uninit (addr := ab 0 + 32#64) rfl (by sep_perm); ir_pure
  apply wpOps_storePairQ_uninit (addr := ab 0 + 64#64) rfl (by sep_perm); ir_pure
  apply wpOps_storePairQ_uninit (addr := ab 0 + 96#64) rfl (by sep_perm); ir_pure
  ir_branch_bv hb_hs129
  · exfalso; rw [hx1_w, decide_eq_true_eq] at hb_hs129; simp only [BitVec.toNat_ofNat] at hb_hs129; omega
  · ir_enter; ir_branch_bv hb_lo
    · exfalso; rw [hx1_w, decide_eq_true_eq] at hb_lo; simp only [BitVec.toNat_ofNat, hx3_len] at hb_lo; omega
    · let rem := slice.take remLen
      have hrem_len : rem.length = remLen := List.length_take_of_le hrem_le
      have hslice_split : ptsTo a2 dqRem slice =
          (ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen)) := by
        conv_lhs => rw [← List.take_append_drop remLen slice]
        rw [ptsTo_append (by rw [hrem_len, List.length_drop]; omega), hrem_len]
      ir_enter
      apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 3 1 (memcpySpec dqRem (List.replicate remLen 0#8) rem))
        (R := ptsTo (ab 0 + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8) ∗
          ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen) ∗ ptsTo a4 .full (shaStateBytes st))
      · exact ⟨dqRem, List.replicate remLen 0#8, rem, rfl⟩
      · ir_abi_simp; dsimp only [memcpySpec]; rw [hzext_rem]
        have hp_mc : (List.replicate remLen (0#8 : BitVec 8)).length = (BitVec.ofNat 64 remLen).toNat ∧
            rem.length = (BitVec.ofNat 64 remLen).toNat ∧ (ab 0).toNat + (BitVec.ofNat 64 remLen).toNat ≤ 2 ^ 64 ∧
            a2.toNat + (BitVec.ofNat 64 remLen).toNat ≤ 2 ^ 64 := by
          rw [List.length_replicate, hrem_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, by omega, by omega⟩
        refine Entails.trans (pure_sepConj_intro_left hp_mc Entails.rfl) ?_
        refine Entails.trans (sepConj_mono_right _
          (Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 16#64) .full (leBytes128 0#128) ∗
              ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 32#64 + 16#64) .full (leBytes128 0#128) ∗
              ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 64#64 + 16#64) .full (leBytes128 0#128) ∗
              ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 96#64 + 16#64) .full (leBytes128 0#128)) ∗
              ptsTo a2 dqRem slice ∗ ptsTo a4 .full (shaStateBytes st))
            (by rw [zero128_merge8 (ab 0) (remLen := remLen) (by omega), hslice_split]; sep_perm))) (by sep_perm)
      · intro v0; ir_abi_simp; dsimp only [memcpySpec]; rw [hzext_rem]
        refine VDec.IR.wpOps.conseq (Q := ⌜v0 = ab 0⌝ ∗ ptsTo (ab 0) .full rem ∗ ptsTo a2 dqRem rem ∗
          ptsTo (ab 0 + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8) ∗
          ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen) ∗ ptsTo a4 .full (shaStateBytes st)) (by sep_perm) ?_
        ir_pure_left hv0; subst hv0; ir_pure; ir_branch_bv hb_eq128
        · exfalso; rw [hx1_w] at hb_eq128
          have htn := congrArg BitVec.toNat (beq_iff_eq.mp hb_eq128); simp only [BitVec.toNat_ofNat] at htn; omega
        · ir_enter
          have htrunc_rem : (BitVec.ofNat 64 remLen).truncate 32 = BitVec.ofNat 32 remLen := by apply BitVec.eq_of_toNat_eq; simp
          have haddr_len : (ab 0 +
              if ConditionHolds .CC (Carbon.addPState (((a1.truncate 32).zeroExtend 64).truncate 32 - 56#32) 65#32) = true
              then (120#32 : BitVec 32).zeroExtend 64 else (56#32 : BitVec 32).zeroExtend 64) =
              ab 0 + BitVec.ofNat 64 (if remLen < 56 then 56 else 120) := by
            rw [hzext_rem, htrunc_rem, (by decide : ∀ k : Fin 65,
              ConditionHolds .CC (Carbon.addPState (BitVec.ofNat 32 k.val - 56#32) 65#32) = decide (56 ≤ k.val)) ⟨remLen, by omega⟩]
            by_cases h56 : remLen < 56 <;> simp [h56, show ¬(56 ≤ remLen) ↔ remLen < 56 by omega]
          rw [padTail_split (ab 0) hrem64]
          ir_store8_at 0#8, rfl; ir_store64_at 0#64, haddr_len
          let pad := haclPadTail totlen rem
          let blk0 := pad.take 64
          let blk1 := if remLen < 56 then List.replicate 64 0#8 else pad.drop 64
          have hblk_lens : blk0.length = 64 ∧ blk1.length = 64 ∧
              (ptsTo (ab 0) .full pad ∗ ptsTo (ab 0 + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) =
              (ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1) := by
            by_cases h56 : remLen < 56
            · have hp : pad.length = 64 := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
              simp only [blk0, blk1, h56, ↓reduceIte, List.take_of_length_le (le_of_eq hp), List.length_replicate, hp, and_self]
            · have hp : pad.length = 128 := haclPadTail_length_ge56 totlen (by rw [hrem_len]; omega) (by rw [hrem_len]; exact hrem64)
              have ht : (pad.take 64).length = 64 := List.length_take_of_le (by omega)
              have hd : (pad.drop 64).length = 64 := by rw [List.length_drop, hp]
              simp only [blk0, blk1, h56, ↓reduceIte, ht, hd, List.replicate_zero, Carbon.ptsTo_nil, Carbon.sepConj_emp, true_and]
              conv_lhs => rw [← List.take_append_drop 64 pad]; rw [ptsTo_append (by rw [ht, hd]; omega), ht]
          have hbupd {P : SepProp}
              (hP : P ⊢ ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1 ∗ ptsTo a2 dqRem rem ∗
                ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen) ∗
                ptsTo a4 .full (shaStateBytes (haclUpdateLastState sha256CompressState totlen rem st))) :
              P ⊢ |==> (ptsToUninit (ab 0) 128 ∗ ptsTo a2 dqRem slice ∗
                ptsTo a4 .full (shaStateBytes (haclUpdateLastState sha256CompressState totlen rem st))) := by
            have hmerge : (ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1) = ptsTo (ab 0) .full (blk0 ++ blk1) := by
              rw [ptsTo_append (by rw [hblk_lens.1, hblk_lens.2.1]; omega), hblk_lens.1]
            have hu := ptsTo_uninit_of_full (ab 0) (blk0 ++ blk1)
            rw [List.length_append, hblk_lens.1, hblk_lens.2.1] at hu
            exact Entails.trans (Entails.trans hP (by rw [← hmerge, hslice_split]; sep_perm))
              (Entails.trans (sepConj_mono_left _ hu) (Carbon.bupd_frame_r _ _))
          apply VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpec 4 0 (haclSha256UpdateSpec (ab 0) .full blk0 a4 st))
            (R := ptsTo (ab 0 + 64#64) .full blk1 ∗ ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen))
          · exact ⟨ab 0, .full, blk0, a4, st, rfl⟩
          · ir_abi_simp; dsimp only [haclSha256UpdateSpec]
            refine Entails.trans (pure_sepConj_intro_left (φ := ab 0 = ab 0 ∧ (64#64 : BitVec 64).toNat = blk0.length ∧
              64 ≤ blk0.length ∧ (ab 0).toNat + blk0.length ≤ 2 ^ 64 ∧ a4 = a4 ∧ 8 ≤ a5.toNat ∧ a4.toNat + 32 ≤ 2 ^ 64)
              ⟨rfl, by rw [hblk_lens.1]; rfl, by omega, by omega, rfl, hx5_ge8, hbnd_st⟩ Entails.rfl) ?_
            refine Entails.trans (sepConj_mono_right _
              (Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0) .full rem ∗ ptsToU8 (ab 0 + BitVec.ofNat 64 remLen) .full 0x80#8 ∗
                  ptsTo (ab 0 + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate ((if remLen < 56 then 56 else 120) - 1 - remLen) 0#8) ∗
                  ptsToU64 (ab 0 + BitVec.ofNat 64 (if remLen < 56 then 56 else 120)) .full (rev64 (a0 <<< 3))) ∗
                  ptsTo (ab 0 + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8) ∗
                  ptsTo a4 .full (shaStateBytes st) ∗ ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen))
                (by rw [padTail_merge (ab 0) a0 hx0_tot hrem_len hrem64, ← sepConj_assoc, hblk_lens.2.2]; sep_perm))) (by sep_perm)
          · ir_abi_simp; dsimp only [haclSha256UpdateSpec]; ir_pure; ir_branch_bv hb_hs2
            · have h56 : remLen < 56 := by
                rw [hx1_w, decide_eq_true_eq, BitVec.toNat_sub] at hb_hs2; simp only [BitVec.toNat_ofNat] at hb_hs2; omega
              rw [show sha256CompressState st (blk0.take 64) = haclUpdateLastState sha256CompressState totlen rem st by
                have hp := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
                rw [List.take_of_length_le (le_of_eq hblk_lens.1)]; dsimp only [blk0, pad, haclUpdateLastState]
                rw [hrem_len, List.take_of_length_le (le_of_eq hp)]; simp only [h56, ↓reduceIte]]
              apply VDec.IR.IRReaches.step rfl
              exact VDec.IR.wpOps_bupd (hbupd (by sep_perm)) (by ir_pure; ir_abi_simp; sep_frame)
            · have hge56 : 56 ≤ remLen := by
                rw [hx1_w, decide_eq_false_iff_not, BitVec.toNat_sub] at hb_hs2; simp only [BitVec.toNat_ofNat] at hb_hs2; omega
              ir_enter
              apply VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpec 4 0
                (haclSha256UpdateSpec (ab 0 + 64#64) .full blk1 a4 (sha256CompressState st (blk0.take 64))))
                (R := ptsTo (ab 0) .full blk0 ∗ ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen))
              · exact ⟨ab 0 + 64#64, .full, blk1, a4, sha256CompressState st (blk0.take 64), rfl⟩
              · ir_abi_simp; dsimp only [haclSha256UpdateSpec]
                have hbnd64 : (ab 0 + 64#64).toNat + blk1.length ≤ 2 ^ 64 := by
                  rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, hblk_lens.2.1, Nat.mod_eq_of_lt (by omega)]; omega
                exact Entails.trans (pure_sepConj_intro_left (φ := ab 0 + 64#64 = ab 0 + 64#64 ∧
                  (64#64 : BitVec 64).toNat = blk1.length ∧ 64 ≤ blk1.length ∧ (ab 0 + 64#64).toNat + blk1.length ≤ 2 ^ 64 ∧
                  a4 = a4 ∧ 8 ≤ a5.toNat ∧ a4.toNat + 32 ≤ 2 ^ 64)
                  ⟨rfl, by rw [hblk_lens.2.1]; rfl, by omega, hbnd64, rfl, hx5_ge8, hbnd_st⟩ Entails.rfl) (by sep_perm)
              · ir_abi_simp; dsimp only [haclSha256UpdateSpec]
                rw [show sha256CompressState (sha256CompressState st (blk0.take 64)) (blk1.take 64) =
                    haclUpdateLastState sha256CompressState totlen rem st by
                  rw [List.take_of_length_le (le_of_eq hblk_lens.1), List.take_of_length_le (le_of_eq hblk_lens.2.1)]
                  dsimp only [blk0, blk1, pad, haclUpdateLastState]; rw [hrem_len]; simp only [show ¬(remLen < 56) by omega, ↓reduceIte]]
                exact VDec.IR.wpOps_bupd (hbupd (by sep_perm)) (by ir_pure; ir_enter; ir_abi_simp; sep_frame)

theorem hacl_sha256_update_last_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) := by
  rw [hpl.sym_sha256_update_last]
  exact hacl_sha256_update_last_atom_ok totlen remLen remA dqRem slice stA st
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
    hmemcpy_code hsym_memcpy hpl.ven_last_memcpy hpl.ven_last_update1 hpl.ven_last_update2

theorem hacl_sha256_update_last_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) :=
  hacl_sha256_update_last_sym_ok totlen remLen remA dqRem slice stA st hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

/-! ## 2. `libcrux_sha2::hacl::hash_256` (`76` Instructions) -/

@[expose] def haclHash256UninitSpec (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧ rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧
      msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsToUninit dstA 32 ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo msgA dqMsg msg

theorem haclHash256UninitSpec_frameX16 (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) :
    (haclHash256UninitSpec dstA msgA dqMsg msg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem haclHash256UninitSpec_frameX30 (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) :
    (haclHash256UninitSpec dstA msgA dqMsg msg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def haclHash256Spec (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ 32 ≤ dst.length ∧ dstA.toNat + dst.length ≤ 2 ^ 64 ∧
      rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsTo dstA .full dst ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg ++ dst.drop 32) ∗ ptsTo msgA dqMsg msg

theorem haclHash256Spec_frameX16 (dstA : BitVec 64) (dst : List (BitVec 8)) (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) :
    (haclHash256Spec dstA dst msgA dqMsg msg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem haclHash256Spec_frameX30 (dstA : BitVec 64) (dst : List (BitVec 8)) (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) :
    (haclHash256Spec dstA dst msgA dqMsg msg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem sha2_cst16_iv_eq :
    leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0) = shaStateBytes sha256IV := by decide

private structure HashSaved (rb0 rb : MachineRegs) : Prop where
  x28_eq : rb.x28 = rb0.x28 := by rfl
  x19_eq : rb.x19 = rb0.x19 := by rfl
  x20_eq : rb.x20 = rb0.x20 := by rfl
  x21_eq : rb.x21 = rb0.x21 := by rfl
  x22_eq : rb.x22 = rb0.x22 := by rfl
  x23_eq : rb.x23 = rb0.x23 := by rfl
  d8_eq  : rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64  := by rfl
  d9_eq  : rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64  := by rfl
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by rfl
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by rfl
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by rfl
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by rfl
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by rfl
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by rfl

private theorem HashSaved.trans {a b c : MachineRegs}
    (h1 : HashSaved a b) (h2 : HashSaved b c) : HashSaved a c :=
  { x28_eq := h2.x28_eq.trans h1.x28_eq, x19_eq := h2.x19_eq.trans h1.x19_eq
    x20_eq := h2.x20_eq.trans h1.x20_eq, x21_eq := h2.x21_eq.trans h1.x21_eq
    x22_eq := h2.x22_eq.trans h1.x22_eq, x23_eq := h2.x23_eq.trans h1.x23_eq
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

private theorem hash256_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode_h : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl)
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hven : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id 0x74 = none)
    (dqMsg : Dfrac) (curA : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState)
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hsp_al : rb.sp.toNat % 16 = 0) (hbnd_sp : rb.sp.toNat + 32 ≤ 2 ^ 64)
    (hbs64 : 64 ≤ curBs.length) (hbs_max : curBs.length + 64 < 2 ^ 64) (hbnd_cur : curA.toNat + curBs.length ≤ 2 ^ 64)
    (hx27 : rb.x27 = BitVec.ofNat 64 ((curBs.length + 64) / 64)) (hx24 : rb.x24 = curA) (hx25 : rb.x25.toNat = curBs.length)
    (hnz : ∀ rbStep : MachineRegs, rbStep.sp = rb.sp → HashSaved rb rbStep →
      rbStep.x24 = curA + 64#64 → rbStep.x25 = rb.x25 - 64#64 → rbStep.x26 = rb.x26 - 1#64 → rbStep.x27 = rb.x27 - 1#64 →
      (rb.x26 - 1#64 != 0#64) = true →
      Reaches onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x60#64)
        (ctx ∗ regsOwn rbStep ∗ StackBelow rb.sp 352 ∗ ptsTo curA dqMsg curBs ∗
         ptsTo rb.sp .full (shaStateBytes (sha256CompressState curSt (curBs.take 64))) ∗ R) post)
    (hz : ∀ rbStep : MachineRegs, rbStep.sp = rb.sp → HashSaved rb rbStep → (rb.x26 - 1#64 != 0#64) = false →
      Reaches onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x8c#64)
        (ctx ∗ regsOwn rbStep ∗ StackBelow rb.sp 352 ∗ ptsTo curA dqMsg curBs ∗
         ptsTo rb.sp .full (shaStateBytes (sha256CompressState curSt (curBs.take 64))) ∗ R) post) :
    Reaches onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 352 ∗ ptsTo curA dqMsg curBs ∗ ptsTo rb.sp .full (shaStateBytes curSt) ∗ R) post := by
  sym_branch hb27
  · exfalso; rw [hx27, pos_div64_beq_zero_false hbs64 hbs_max] at hb27; exact Bool.false_ne_true hb27
  · sym_steps
    have hupd := hacl_sha256_update_atom_ok (onExit := onExit) curA dqMsg curBs rb.sp curSt hcode_upd
    have hpure_upd : curA = curA ∧ curBs.length ≥ 64 ∧ curBs.length < 2 ^ 64 ∧
        curA.toNat + curBs.length ≤ 2 ^ 64 ∧ rb.sp = rb.sp ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧ rb.sp.toNat + 32 ≤ 2 ^ 64 :=
      ⟨rfl, hbs64, by omega, hbnd_cur, rfl, by decide, hbnd_sp⟩
    (conv => arg 3; rw [hx24]); sym_call hupd; sym_steps
    let rbStep : MachineRegs := { rb_ret with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x24 := curA + 64#64,
      x25 := rb.x25 - 64#64, x26 := rb.x26 - 1#64, x27 := rb.x27 - 1#64, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
    have hhs_step : HashSaved rb rbStep :=
      { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    sym_branch hb_cbnz
    · exact Reaches.mono_pre (by dsimp only [rbStep]; sep_perm) (hnz rbStep rfl hhs_step rfl rfl rfl rfl hb_cbnz)
    · exact Reaches.mono_pre (by dsimp only [rbStep]; sep_perm) (hz rbStep rfl hhs_step hb_cbnz)

private theorem hash256_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode_h : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl)
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hven : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id 0x74 = none)
    (dqMsg : Dfrac) (rem : Nat) :
    ∀ (sp curA : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState) (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp},
      sp.toNat % 16 = 0 → sp.toNat + 32 ≤ 2 ^ 64 → rem + 1 < 2 ^ 32 → 64 * (rem + 1) ≤ curBs.length →
      curBs.length + 64 < 2 ^ 64 → curA.toNat + curBs.length ≤ 2 ^ 64 →
      rb.sp = sp → rb.x26 = BitVec.ofNat 64 (rem + 1) → rb.x27 = BitVec.ofNat 64 ((curBs.length + 64) / 64) →
      rb.x24 = curA → rb.x25.toNat = curBs.length →
      (∀ rb' : MachineRegs, rb'.sp = sp → HashSaved rb rb' →
        Reaches onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x8c#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp 352 ∗ ptsTo curA dqMsg curBs ∗
           ptsTo sp .full (shaStateBytes ((chunks64 (curBs.take (64 * (rem + 1)))).foldl sha256CompressState curSt)) ∗ R) post) →
      Reaches onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x60#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp 352 ∗ ptsTo curA dqMsg curBs ∗ ptsTo sp .full (shaStateBytes curSt) ∗ R) post := by
  induction rem with
  | zero =>
    intro sp curA curBs curSt rb R post hsp_al hbnd_sp _ hbs_ge hbs_max hbnd_cur
      hrb_sp hx26 hx27 hx24 hx25 hcont
    subst hrb_sp
    refine hash256_iter hcode_h hcode_upd hven dqMsg curA curBs curSt rb R
      hsp_al hbnd_sp (by omega) hbs_max hbnd_cur hx27 hx24 hx25 ?_ ?_
    · intro _ _ _ _ _ _ _ hb; exfalso; simp [hx26] at hb
    · intro rbStep hsp_s hhs_s _
      have hst1 : sha256CompressState curSt (curBs.take 64) =
          (chunks64 (curBs.take (64 * (0 + 1)))).foldl sha256CompressState curSt := by
        rw [chunks64_exact_one (curBs.take 64) (List.length_take_of_le (by omega)),
            List.foldl_cons, List.foldl_nil]
      exact Reaches.mono_pre (by rw [hst1]; sep_perm) (hcont rbStep hsp_s hhs_s)
  | succ rem' ih =>
    intro sp curA curBs curSt rb R post hsp_al hbnd_sp hrem32 hbs_ge hbs_max hbnd_cur
      hrb_sp hx26 hx27 hx24 hx25 hcont
    subst hrb_sp
    refine hash256_iter hcode_h hcode_upd hven dqMsg curA curBs curSt rb R
      hsp_al hbnd_sp (by omega) hbs_max hbnd_cur hx27 hx24 hx25 ?_ ?_
    · intro rbStep hsp_s hhs_s hs24 hs25 hs26 hs27 _
      have hx26_post : rbStep.x26 = BitVec.ofNat 64 (rem' + 1) := by rw [hs26, hx26]; bv_omega
      have hx27_post : rbStep.x27 = BitVec.ofNat 64 (((curBs.drop 64).length + 64) / 64) := by
        rw [hs27, hx27, List.length_drop]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hx25_post : rbStep.x25.toNat = (curBs.drop 64).length := by
        have hle : (64#64 : BitVec 64) ≤ rb.x25 := by rw [BitVec.le_def]; change 64 ≤ rb.x25.toNat; omega
        rw [hs25, List.length_drop, BitVec.toNat_sub_of_le hle, hx25]; rfl
      have htake64 : (curBs.take 64).length = 64 := List.length_take_of_le (by omega)
      have hsplit : ptsTo curA dqMsg curBs =
          (ptsTo curA dqMsg (curBs.take 64) ∗ ptsTo (curA + 64#64) dqMsg (curBs.drop 64)) := by
        conv_lhs => rw [← List.take_append_drop 64 curBs]
        rw [ptsTo_append (by rw [htake64, List.length_drop]; omega), htake64]
      have hbnd_drop : (curA + 64#64).toNat + (curBs.drop 64).length ≤ 2 ^ 64 := by
        have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
        rw [BitVec.toNat_add, h64, List.length_drop, Nat.mod_eq_of_lt (by omega)]; omega
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbStep ∗ StackBelow rb.sp 352 ∗ ptsTo (curA + 64#64) dqMsg (curBs.drop 64) ∗
          ptsTo rb.sp .full (shaStateBytes (sha256CompressState curSt (curBs.take 64))) ∗
          (ptsTo curA dqMsg (curBs.take 64) ∗ R))
        (by rw [hsplit]; sep_perm) ?_
      refine ih rb.sp (curA + 64#64) (curBs.drop 64)
        (sha256CompressState curSt (curBs.take 64)) rbStep (ptsTo curA dqMsg (curBs.take 64) ∗ R)
        hsp_al hbnd_sp (by omega) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) hbnd_drop hsp_s hx26_post hx27_post hs24 hx25_post ?_
      intro rb'' hsp'' hhs''
      refine Reaches.mono_pre ?_ (hcont rb'' hsp'' (hhs_s.trans hhs''))
      rw [chunks64_take_succ_blocks curBs (rem' + 1) hbs_ge, List.foldl_cons, hsplit]; sep_perm
    · intro _ _ _ hb
      exfalso; simp only [bne_eq_false_iff_eq, hx26] at hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at htn; omega

private theorem and32_mask_c0 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n &&& 0xffffffc0#32).zeroExtend 64 = BitVec.ofNat 64 (64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0xffffffc0#32 = (w >>> 6) <<< 6 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    interval_cases i <;> simp
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega

private theorem and32_mask_3f {n : Nat} :
    BitVec.ofNat 32 n &&& 0x3f#32 = BitVec.ofNat 32 (n - 64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0x3f#32 = (w <<< 26) >>> 26 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]; interval_cases i <;> simp
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega

private theorem eval_rev32_16b (pc : BitVec 64) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.simdTwoRegMisc true true 0#2 0#5 0#5 0#5) rb =
      some (pc + 4#64, rb.writeVReg128 0#5 (simdRev32_128 rb.simd.v0)) ∧
    Carbon.evalPureInstr? pc (.simdTwoRegMisc true true 0#2 0#5 1#5 1#5) rb =
      some (pc + 4#64, rb.writeVReg128 1#5 (simdRev32_128 rb.simd.v1)) ∧
    Arm64.decode (word32OfBytesLE rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.bytes 188) =
      some (.simdTwoRegMisc true true 0#2 0#5 0#5 0#5) ∧
    Arm64.decode (word32OfBytesLE rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.bytes 192) =
      some (.simdTwoRegMisc true true 0#2 0#5 1#5 1#5) := by
  have hw (w : BitVec 32) :
      (Id.run do
        let mut acc : BitVec 32 := 0#32
        let m32 : BitVec 64 := (1#64 <<< (8 <<< 0)) - 1#64
        for i in [0 : 32 / (8 <<< 0)] do
          let elem := (w >>> (i * (8 <<< 0))) &&& (m32.truncate 32)
          acc := acc ||| (elem <<< ((32 / (8 <<< 0) - 1 - i) * (8 <<< 0)))
        return acc) =
        LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase.simdRev32Word w := by
    change (bind (forIn [0:4] 0#32 fun i __s =>
      pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))))
      (fun __s => (pure __s : Id (BitVec 32)))).run = _
    rw [show (forIn [0:4] : _ → _ → Id (BitVec 32)) = instForInOfForIn'.forIn [0:4] from rfl,
        Std.Legacy.Range.forIn_eq_forIn_range']
    change (bind (forIn [0, 1, 2, 3] 0#32 (fun i __s =>
      (pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))) : Id _))) pure).run = _
    simp only [List.forIn_cons, List.forIn_nil, Id.run, bind, pure, Nat.zero_mul, Nat.reduceMul, Nat.reduceSub]
    rfl
  dsimp only [Carbon.evalPureInstr?, Carbon.evalSimdTwoRegMiscPure?,
    Carbon.MachineRegs.readVReg128, Carbon.SimdRegs.read]
  simp only [show (!true && 0#5 == 0#5 && 0#2 != 3#2) = false from rfl,
    show (0#2 : BitVec 2).toNat = 0 from rfl,
    show (true && 0#5 == 0#5 && decide (0 < 2)) = true from rfl,
    Bool.false_eq_true, ↓reduceIte,
    show (0#5 : BitVec 5).toNat = 0 from rfl, show (1#5 : BitVec 5).toNat = 1 from rfl]
  refine ⟨?_, ?_, rfl, rfl⟩ <;> (rw [hw, hw, hw, hw]; rfl)

set_option maxHeartbeats 400000 in
theorem hacl_hash_256_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id)
      ctx (haclHash256UninitSpec dstA msgA dqMsg msg) := by
  have hcode_h : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl := Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl := Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hro_e0 : ctx ⊢ RODataAtomLoaded libcrux_sha2_cst16_offe0Atom pl := Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded libcrux_sha2_cst16_offf0Atom pl := Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hven_u := hpl.ven_hash256_update; have hven_l := hpl.ven_hash256_last
  have hlast_ok := fun totlen remLen remA slice stA st =>
    hacl_sha256_update_last_sym_ok (onExit := onExit) totlen remLen remA dqMsg slice stA st hpl hhacl hmemcpy_code hsym_memcpy
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclHash256UninitSpec]
  refine reaches_pure_4th fun ⟨hx0_dst, hx1_ge32, hbnd_dst, hx2_msg, hx3_len, hmsg32, hbnd_msg, hx4_w⟩ => ?_
  subst hx0_dst hx2_msg; have hmsg_max : msg.length + 64 < 2 ^ 64 := by omega
  refine with_roData_ptsTo libcrux_sha2_cst16_offe0Atom hro_e0 (hk := fun _hal_e0 _hbnd_e0 => ?_)
  refine with_roData_ptsTo libcrux_sha2_cst16_offf0Atom hro_f0 (hk := fun _hal_f0 _hbnd_f0 => ?_)
  sym_stack_alloc 128; sym_steps
  (conv => arg 3; simp only [mov_w_eq])
  let sp := rb0.sp - 128#64
  have hsp_sub : sp.toNat = rb0.sp.toNat - 128 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hbnd_sp : sp.toNat + 32 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hiv_st : ptsTo sp .full
      (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0) ++
        leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0)) =
      ptsTo sp .full (shaStateBytes sha256IV) := by rw [sha2_cst16_iv_eq]
  sep_rw [hiv_st]
  let nbytes := 64 * (msg.length / 64)
  let st_mid := (chunks64 (msg.take nbytes)).foldl sha256CompressState sha256IV
  let rbInit : MachineRegs :=
    { rb0 with
      x19 := rb0.x1, x20 := rb0.x0, x21 := (rb0.x4.truncate 32).zeroExtend 64,
      x22 := rb0.x2, x23 := rb0.x3, sp := sp }
  let savedFrame : SepProp :=
    ptsToUninit rb0.x0 32 ∗
    ptsTo (pl.atomAddr libcrux_sha2_cst16_offe0Atom.id) .discarded libcrux_sha2_cst16_offe0Atom.bytes ∗
    ptsTo (pl.atomAddr libcrux_sha2_cst16_offf0Atom.id) .discarded libcrux_sha2_cst16_offf0Atom.bytes ∗
    ptsToUninit (sp + 56#64) 8 ∗
    ptsTo (sp + 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsToU64 (sp + 48#64) .full rb0.x27 ∗
    ptsTo (sp + 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (sp + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (sp + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (sp + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  suffices hjoin : ∀ rb1 : MachineRegs,
      rb1.sp = sp → HashSaved rbInit rb1 →
      Reaches onExit
        (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id + 0x8c#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp 352 ∗
         ptsTo rb0.x2 dqMsg msg ∗ ptsTo sp .full (shaStateBytes st_mid) ∗ savedFrame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 480 ∗
          (ptsTo rb0.x0 .full (sha256With sha256CompressState msg) ∗ ptsTo rb0.x2 dqMsg msg)) by
    sym_branch hb_cbz
    · have hdiv0 : msg.length / 64 = 0 := by
        simp only [ubfm_beq_self, ↓reduceIte, beq_iff_eq, setWidth32_64,
          ubfm32_lsr_eq _ 6 (by decide)] at hb_cbz
        have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w
        change (BitVec.setWidth 32 rb0.x4 >>> 6).zeroExtend 64 = _ at hz
        rw [hb_cbz] at hz
        have htn := congrArg BitVec.toNat hz
        simp only [BitVec.setWidth_zero, BitVec.toNat_ofNat] at htn; omega
      have hst0 : sha256IV = st_mid := by
        dsimp only [st_mid, nbytes]; rw [hdiv0, Nat.mul_zero, List.take_zero,
          chunks64_of_length_lt (by decide), List.foldl_nil]
      let rbSkip : MachineRegs :=
        { rbInit with
          x8 := Arm64.Obj.pageOf (pl.atomAddr libcrux_sha2_cst16_offf0Atom.id),
          x26 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4) >>> 6))
            else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
              BitVec.zeroExtend 64 ((BitVec.truncate 32 rb0.x4).sshiftRight 6)
            else BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4) >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 26 - 1))))),
          x29 := sp + 32#64,
          simd := { rb0.simd with
            v0 := word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0,
            v1 := word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0 } }
      refine Reaches.mono_pre (by dsimp only [sp, rbSkip, rbInit, savedFrame]; rw [hst0]; sep_perm)
        (hjoin rbSkip rfl {})
    · have hge64 : 64 ≤ msg.length := by
        by_contra hlt; have hd : msg.length / 64 = 0 := Nat.div_eq_of_lt (by omega)
        have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w; rw [hd] at hz
        have htr : BitVec.setWidth 32 rb0.x4 >>> 6 = 0#32 :=
          (setWidth32_64 (rb0.x4.truncate 32 >>> 6)).symm.trans (congrArg (BitVec.setWidth 32) hz)
        simp only [ubfm_beq_self, ↓reduceIte, beq_eq_false_iff_ne, ne_eq, setWidth32_64,
          ubfm32_lsr_eq _ 6 (by decide)] at hb_cbz
        exact hb_cbz htr
      let rem := msg.length / 64 - 1
      have hdiv_succ : msg.length / 64 = rem + 1 := by omega
      sym_steps
      have hx26_init : (rb0.x4.truncate 32 >>> 6).zeroExtend 64 = BitVec.ofNat 64 (rem + 1) := by
        rw [lsr6_zext32_of_lt32 hmsg32 hx4_w, hdiv_succ]
      have hx27_init : (rb0.x3 + 64#64) >>> 6 = BitVec.ofNat 64 ((msg.length + 64) / 64) :=
        add64_lsr6_eq hx3_len hmsg_max
      conv =>
        arg 3
        simp only [ubfm_beq_self, ↓reduceIte, setWidth32_64,
          ubfm32_lsr_eq _ 6 (by decide), BitVec.add_assoc, BitVec.reduceAdd]
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn
          { rbInit with
            x8 := rb0.x3 + 64#64, x24 := rb0.x2, x25 := rb0.x3,
            x26 := BitVec.ofNat 64 (rem + 1), x27 := BitVec.ofNat 64 ((msg.length + 64) / 64),
            x29 := sp + 32#64,
            simd := { rb0.simd with
              v0 := word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0,
              v1 := word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0 } } ∗
          StackBelow sp 352 ∗ ptsTo rb0.x2 dqMsg msg ∗
          ptsTo sp .full (shaStateBytes sha256IV) ∗ savedFrame)
        (by rw [hx26_init, hx27_init]; dsimp only [sp, rbInit, savedFrame]; sep_perm) ?_
      refine hash256_loop hcode_h hcode_upd hven_u dqMsg rem sp rb0.x2 msg sha256IV _ savedFrame
        hsp_al hbnd_sp (by omega) (by have := Nat.mul_div_le msg.length 64; omega) hmsg_max hbnd_msg
        rfl rfl rfl rfl hx3_len ?_
      intro rb1 hsp1 hhs1
      have hmid_eq : (chunks64 (msg.take (64 * (rem + 1)))).foldl sha256CompressState sha256IV =
          st_mid := by dsimp only [st_mid, nbytes]; rw [hdiv_succ]
      rw [hmid_eq]
      exact hjoin rb1 hsp1 (HashSaved.trans {} hhs1)
  intro rb1 hsp1 hhs1
  have hrb1_eq : rb1 =
      { rb1 with
        sp := sp, x19 := rb0.x1, x20 := rb0.x0,
        x21 := (rb0.x4.truncate 32).zeroExtend 64, x22 := rb0.x2, x23 := rb0.x3,
        x28 := rb0.x28 } := by
    rcases hhs1 with ⟨h28, h19, h20, h21, h22, h23, _, _, _, _, _, _, _, _⟩
    dsimp only [rbInit] at h28 h19 h20 h21 h22 h23
    cases rb1; dsimp only at hsp1 h28 h19 h20 h21 h22 h23
    subst hsp1 h28 h19 h20 h21 h22 h23; rfl
  rw [hrb1_eq]; norm_regs
  have hx8_nb :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4) &&& 18446743803126611904#64)) =
      BitVec.ofNat 64 nbytes := by
    rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_and, setWidth32_64, hx4_w]
    exact and32_mask_c0 hmsg32
  have hnbytes_le : nbytes ≤ msg.length := Nat.mul_div_le msg.length 64
  sym_steps; sym_branch hb_lo
  · exfalso; rw [hx8_nb, decide_eq_true_eq, BitVec.lt_def] at hb_lo
    simp only [BitVec.toNat_ofNat, hx3_len] at hb_lo; omega
  · sym_steps
    (conv => arg 3; simp only [mov_w_eq])
    let remLen := msg.length - nbytes
    have hrem64 : remLen ≤ 64 := by
      have := Nat.lt_div_mul_add (a := msg.length) (b := 64) (by decide); omega
    have hmsg_split : ptsTo rb0.x2 dqMsg msg =
        (ptsTo rb0.x2 dqMsg (msg.take nbytes) ∗
         ptsTo (rb0.x2 + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes)) := by
      have ht : (msg.take nbytes).length = nbytes := List.length_take_of_le hnbytes_le
      conv_lhs => rw [← List.take_append_drop nbytes msg]
      rw [ptsTo_append (by rw [ht, List.length_drop]; omega), ht]
    sep_rw [hmsg_split]
    have hx0_arg : (rb0.x4.truncate 32).zeroExtend 64 = BitVec.ofNat 64 msg.length := by
      rw [hx4_w]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
    have hx1_arg :
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4) &&& 270582939711#64) =
        BitVec.ofNat 32 remLen := by
      change BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.truncate 32 rb0.x4) &&& 270582939711#64) = _
      rw [BitVec.setWidth_and, setWidth32_64, hx4_w]; exact and32_mask_3f
    have hnb_tn : (BitVec.ofNat 64 nbytes).toNat = nbytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hx3_arg : (rb0.x3 - BitVec.ofNat 64 nbytes).toNat = (msg.drop nbytes).length := by
      have hle : BitVec.ofNat 64 nbytes ≤ rb0.x3 := by rw [BitVec.le_def, hnb_tn]; omega
      rw [List.length_drop, BitVec.toNat_sub_of_le hle, hx3_len, hnb_tn]
    (conv => arg 3; rw [hx8_nb])
    have hcall_last := hlast_ok msg.length remLen (rb0.x2 + BitVec.ofNat 64 nbytes)
      (msg.drop nbytes) sp st_mid
    have hpure_last :
        ((rb0.x4.truncate 32).zeroExtend 64).toNat = msg.length ∧
          remLen ≤ 64 ∧
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x4) &&& 270582939711#64) =
            BitVec.ofNat 32 remLen ∧
          rb0.x2 + BitVec.ofNat 64 nbytes = rb0.x2 + BitVec.ofNat 64 nbytes ∧
          (rb0.x3 - BitVec.ofNat 64 nbytes).toNat = (msg.drop nbytes).length ∧
          remLen ≤ (msg.drop nbytes).length ∧
          (rb0.x2 + BitVec.ofNat 64 nbytes).toNat + (msg.drop nbytes).length ≤ 2 ^ 64 ∧
          sp = sp ∧ 8 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ∧
          sp.toNat + 32 ≤ 2 ^ 64 := by
      refine ⟨by rw [hx0_arg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        hrem64, hx1_arg, rfl, hx3_arg, by rw [List.length_drop], ?_, rfl, by decide, hbnd_sp⟩
      have hm := Nat.mod_le (rb0.x2.toNat + nbytes) (2 ^ 64)
      rw [BitVec.toNat_add, hnb_tn, List.length_drop]; omega
    sym_call hcall_last
    rw [List.take_of_length_le (by rw [List.length_drop] : (msg.drop nbytes).length ≤ remLen)]
    sep_rw [← hmsg_split]
    let st_last := haclUpdateLastState sha256CompressState msg.length (msg.drop nbytes) st_mid
    dsimp only [savedFrame]; step_bls_gt hx1_ge32
    rw [bytes32_chunks2 (shaStateBytes st_last) (length_shaStateBytes st_last)]; sym_steps
    have hlen_h : 196 ≤ rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.bytes.length := by
      have hd : (rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.bytes.drop 150).length = 154 := rfl
      rw [List.length_drop] at hd; omega
    refine Carbon.ObjLink.step_atom_pure_noReloc hcode_h (off := 188) (inst := .simdTwoRegMisc true true 0#2 0#5 0#5 0#5)
      (by decide) (by omega) rfl rfl (eval_rev32_16b 0#64 rb0).2.2.1 (eval_rev32_16b _ _).1 ?_
    rw [Carbon.atomAddr_add_off_add4]
    refine Carbon.ObjLink.step_atom_pure_noReloc hcode_h (off := 192) (inst := .simdTwoRegMisc true true 0#2 0#5 1#5 1#5)
      (by decide) (by omega) rfl rfl (eval_rev32_16b 0#64 rb0).2.2.2 (eval_rev32_16b _ _).2.1 ?_
    rw [Carbon.atomAddr_add_off_add4]; norm_regs; sym_steps
    rw [shaStateBytes_rev32_pair_eq st_last,
        show st_last.toList.flatMap (toBEBytes 4) = sha256With sha256CompressState msg from
          haclHash256Pure_eq_sha256With sha256CompressState msg,
        ← bytes32_chunks2 (shaStateBytes st_last) (length_shaStateBytes st_last)]
    sep_rw [ptsTo_uninit_of_full sp (shaStateBytes st_last)]
    rw [length_shaStateBytes st_last]
    dsimp only [sp]; sym_stack_free
    refine Reaches.ret rfl ?_ (by sep_frame)
    exact { sp_eq := by dsimp only; bv_omega, d8_eq := hcs.d8_eq.trans hhs1.d8_eq, d9_eq := hcs.d9_eq.trans hhs1.d9_eq,
            d10_eq := hcs.d10_eq.trans hhs1.d10_eq, d11_eq := hcs.d11_eq.trans hhs1.d11_eq,
            d12_eq := hcs.d12_eq.trans hhs1.d12_eq, d13_eq := hcs.d13_eq.trans hhs1.d13_eq,
            d14_eq := hcs.d14_eq.trans hhs1.d14_eq, d15_eq := hcs.d15_eq.trans hhs1.d15_eq }

theorem hacl_hash_256_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256UninitSpec dstA msgA dqMsg msg) := by
  rw [hpl.sym_hash_256]; exact hacl_hash_256_uninit_atom_ok dstA msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy

theorem hacl_hash_256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dstA : BitVec 64) (dst : List (BitVec 8)) (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id)
      ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclHash256Spec]
  refine reaches_pure_4th fun ⟨hx0, hx1_ge32, hdst32, hbnd_dst, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩ => ?_
  have htake32 : (dst.take 32).length = 32 := List.length_take_of_le hdst32
  have hsplit : ptsTo dstA .full dst =
      (ptsTo dstA .full (dst.take 32) ∗ ptsTo (dstA + 32#64) .full (dst.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 dst]
    rw [ptsTo_append (by rw [htake32, List.length_drop]; omega), htake32]
  sep_rw [hsplit, ptsTo_uninit_of_full dstA (dst.take 32)]; rw [htake32]
  have hok := Reaches.frame (ptsTo (dstA + 32#64) .full (dst.drop 32))
    ((hacl_hash_256_uninit_atom_ok (onExit := onExit) dstA msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy)
      rb0 480 hsp (Nat.le_refl 480))
  dsimp only [haclHash256UninitSpec] at hok
  have hp : rb0.x0 = dstA ∧ 32 ≤ rb0.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧
      rb0.x2 = msgA ∧ rb0.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧
      msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb0.x4.truncate 32 = BitVec.ofNat 32 msg.length :=
    ⟨hx0, hx1_ge32, by omega, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩
  refine Reaches.mono_post ?_
    (Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok); intro pc'
  have hmerge : ptsTo dstA .full (sha256With sha256CompressState msg ++ dst.drop 32) =
      (ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo (dstA + 32#64) .full (dst.drop 32)) := by
    rw [ptsTo_append (by rw [sha256With_length, List.length_drop]; omega), sha256With_length]
  rw [hmerge, sepConj_assoc, sepExists_sepConj_left]
  exact sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans (by sep_perm) (sepExists_intro _ rb'))

theorem hacl_hash_256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dstA : BitVec 64) (dst : List (BitVec 8)) (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  rw [hpl.sym_hash_256]; exact hacl_hash_256_atom_ok dstA dst msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy

theorem hacl_hash_256_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dstA : BitVec 64) (dst : List (BitVec 8)) (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) :=
  hacl_hash_256_sym_ok dstA dst msgA dqMsg msg hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

end LibsignalBinary.Proofs.Crypto.Sha2.HaclApi
