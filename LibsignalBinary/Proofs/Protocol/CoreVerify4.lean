/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CoreVerify3
import LibsignalBinary.Proofs.Protocol.CoreVerify4a
import LibsignalBinary.Proofs.Protocol.CoreVerify4b

/-!
# `P002` `IdentityKeyPair::try_from` Main Loop & Top-Level Contracts (`Protocol.CoreVerify4`)

Proves the `+0x07c` protobuf key-decode loop by strong induction on remaining byte length and
assembles the top-level `0-sorry` `AbiCallOk` theorems (`identity_key_pair_try_from_atom_ok`,
`identity_key_pair_try_from_sym_ok`, `identity_key_pair_try_from_fixed_atom_ok`,
`identity_key_pair_try_from_fixed_sym_ok`, and `ProtocolCodecsCtx` + `ProtocolExtSpqr` corollaries)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right sepExists_intro
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtSpqr ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk decodeVarintSlowOk_of_spqr)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  bv64_ofNat_sub cursor_advance_bound decodeVarint_cons_bit7_false
  prostDecodeSubStack prostLoopPhys prostLoopSlots prostLoop_le_budget
  ptsToU64_pair_eq ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend32_ze64_bit31 signExtend64_bit63
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS IDKP_TRY_FROM_STACK
  IdentityKeyPairResultOwn IdkpFieldsStackOwn IdkpPost IdkpSavedArea
  IdkpSavedRegsLoop IdkpSavedRegsX24 identityKeyPairTryFromAtom identityKeyPairTryFromFixedSpec
  identityKeyPairTryFromSpec identityKeyPairTryFromSym
  idkpSavedRegsLoop_step idkp_reaches_forget idkp_sub224_bound
  idkp_uninit_split ofNat64_eq_zero_iff reaches_perm_from_2nd tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3 (idkp_empty_at_144)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (IdkpLoopIH)
open LibsignalBinary.Proofs.Protocol.CoreVerify4b (
  idkp_dispatch_at_dc idkp_key_slice_at_a8 idkp_key_slow_at_130
)

attribute [local irreducible] prostDecodeSubStack IdentityKeyPairResultOwn

/-! ## 1. Main Decode Loop (`+0x07c`) by Strong Induction on Remaining Length -/

private theorem idkp_loop_step_at_7c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (dqSlice : Dfrac) (bs curBs : List (BitVec 8))
    (paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hd_cur : curBs = bs.drop (bs.length - curBs.length))
    (hinv : IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hpa : physMin + prostLoopPhys curBs.length ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curBs.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r)
    (hx23 : r.x23 = (rb.sp - 224#64) + 32#64)
    (hx22 : r.x22 = (rb.sp - 224#64) + 40#64)
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
  match hcons : curBs with
  | [] => exact absurd rfl hne
  | b0 :: rest0 =>
    have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hcur_le hd_cur
    let curPtr := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)
    sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
    have hsplit_head : ptsTo curPtr dqSlice (b0 :: rest0) =
        (ptsTo curPtr dqSlice [b0] ∗ ptsTo (curPtr + 1#64) dqSlice rest0) := by
      have h := ptsTo_append (addr := curPtr) (dq := dqSlice) (bs1 := [b0]) (bs2 := rest0)
        (by simp at hcData ⊢; omega)
      rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
    dsimp only [IdkpSavedArea]
    have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
    have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
    conv => arg 3; arg 2; arg 1; rw [show r = { r with
        x2 := BitVec.ofNat 64 (b0 :: rest0).length,
        x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64,
        x22 := (rb.sp - 224#64) + 40#64, x23 := (rb.sp - 224#64) + 32#64,
        x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
      cases r; dsimp at hx2 hx22 hx23 hx21_r hx24_r hsp_r hx29_r hx19_r
      subst hx2 hx22 hx23 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
    rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega,
        hsplit, hsplit_head]
    dsimp only [ptsToU64]
    sym_steps; sym_branch hb7
    · sym_steps; sym_branch hhi10
      · have hgt10 : 10#64 < BitVec.ofNat 64 (b0 :: rest0).length := by simpa using hhi10
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega)] at hgt10
        have hcur_pack :
            (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
             ptsTo (rb.sp - 224#64 + 32#64) .full (leBytes64 curPtr) ∗
             ptsTo (rb.sp - 224#64 + 40#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: rest0).length))) ⊢
            ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64) curPtr (b0 :: rest0) := by
          unfold ProstBufCursorOwn
          rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
          exact pure_sepConj_intro_left ⟨hc168, hc32, hcData⟩ Entails.rfl
        apply reaches_perm_from_2nd
        · exact idkp_key_slice_at_a8 m slicePtr st dqSlice bs (b0 :: rest0) paCur saCur
            physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
            hcur_pos hcur_le hd_cur ⟨by simp, Or.inl (by omega)⟩ hinv
            hpa hsa hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
            (idkpSavedRegsLoop_step hs) rfl rfl rfl rfl hih
        · dsimp only [IdkpSavedArea]; rw [hsplit, hsplit_head]; sep_rw [hcur_pack]; sep_frame
      · have hneL : (b0 :: rest0) ≠ [] := by simp
        obtain ⟨pLast, hpLast_eq, hsplit_last⟩ :=
          ptsTo_split_last_at_m1 curPtr dqSlice (b0 :: rest0) hneL
            (by unfold FILE_CAP at hbs_cap; omega) hcData
        have hpLast_x8a : curPtr + BitVec.ofNat 64 (b0 :: rest0).length = pLast + 1#64 := by
          rw [← hpLast_eq, BitVec.sub_add_cancel]
        have hpLast_x8b :
            slicePtr + BitVec.ofNat 64 (bs.length - (rest0.length + 1) + (rest0.length + 1)) =
              pLast + 1#64 := by
          rw [← hpLast_x8a]; dsimp only [curPtr, List.length_cons]
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod]
        have hmerge_last :
            (ptsTo curPtr dqSlice [b0] ∗ ptsTo (curPtr + 1#64) dqSlice rest0) ⊢
            ptsTo curPtr dqSlice (b0 :: rest0).dropLast ∗
              ptsTo pLast dqSlice [(b0 :: rest0).getLast hneL] := by
          rw [← hsplit_head, ← hsplit_last]; exact Entails.rfl
        refine Reaches.mono_pre
          (sepConj_mono_right ctx (sepConj_mono_right (regsOwn _)
            (by sep_rw [hmerge_last]; exact Entails.rfl))) ?_
        sym_step
        conv => arg 3; arg 2; arg 1; simp only [hpLast_x8a, hpLast_x8b]
        sym_steps; sym_branch hlast7
        · have hcur_pack :
              (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
               ptsTo (rb.sp - 224#64 + 32#64) .full (leBytes64 curPtr) ∗
               ptsTo (rb.sp - 224#64 + 40#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: rest0).length))) ⊢
              ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64) curPtr (b0 :: rest0) := by
            unfold ProstBufCursorOwn
            rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hc168, hc32, hcData⟩ Entails.rfl
          apply reaches_perm_from_2nd
          · exact idkp_key_slow_at_130 m slicePtr st dqSlice bs (b0 :: rest0) paCur saCur
              physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
              hcur_pos hcur_le hd_cur hinv hpa hsa
              hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost
              (idkpSavedRegsLoop_step hs) hih
          · dsimp only [IdkpSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_pack]; sep_frame
        · have hlast_f : ((b0 :: rest0).getLast hneL).getLsbD 7 = false := by
            simpa [signExtend32_ze64_bit31] using hlast7
          have hcur_pack :
              (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
               ptsTo (rb.sp - 224#64 + 32#64) .full (leBytes64 curPtr) ∗
               ptsTo (rb.sp - 224#64 + 40#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: rest0).length))) ⊢
              ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64) curPtr (b0 :: rest0) := by
            unfold ProstBufCursorOwn
            rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hc168, hc32, hcData⟩ Entails.rfl
          apply reaches_perm_from_2nd
          · exact idkp_key_slice_at_a8 m slicePtr st dqSlice bs (b0 :: rest0) paCur saCur
              physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
              hcur_pos hcur_le hd_cur ⟨hneL, Or.inr hlast_f⟩ hinv
              hpa hsa hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
              (idkpSavedRegsLoop_step hs) rfl rfl rfl rfl hih
          · dsimp only [IdkpSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_pack]; sep_frame
    · have hb0_f : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb7
      have hdec1 : CryptoVerification.LibsignalProtoCodec.decodeVarint (b0 :: rest0) =
          some (b0.signExtend 64, rest0) :=
        decodeVarint_cons_bit7_false hb0_f
      sym_step; sym_step; sym_step; sym_step; sym_step
      have hsub1 : bs.length - (rest0.length + 1) + 1 = bs.length - rest0.length := by
        simp at hcur_le; omega
      have hlen1 : BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length := by
        have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        rw [h1, bv64_ofNat_sub (by simp) (by unfold FILE_CAP at hbs_cap; omega)]
        simp
      have hrest_bd : (slicePtr + BitVec.ofNat 64 (bs.length - rest0.length)).toNat + rest0.length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound hs_bd (by simp at hcur_le; omega : bs.length - rest0.length ≤ bs.length)
        rwa [show bs.length - (bs.length - rest0.length) = rest0.length by simp at hcur_le; omega] at h
      have hcur_pack :
          (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
           ptsTo (rb.sp - 224#64 + 32#64) .full
             (leBytes64 (slicePtr + BitVec.ofNat 64 (bs.length - (rest0.length + 1) + 1))) ∗
           ptsTo (rb.sp - 224#64 + 40#64) .full
             (leBytes64 (BitVec.ofNat 64 (b0 :: rest0).length - 1#64))) ⊢
          ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest0.length)) rest0 := by
        rw [hsub1, hlen1]
        unfold ProstBufCursorOwn
        rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hc168, hc32, hrest_bd⟩ Entails.rfl
      apply reaches_perm_from_2nd
      · exact idkp_dispatch_at_dc m slicePtr (b0.signExtend 64) st dqSlice bs (b0 :: rest0) rest0
          paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
          hcur_pos hcur_le hd_cur hdec1 hinv hpa hsa
          hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
          (idkpSavedRegsLoop_step hs) rfl hih
      · dsimp only [IdkpSavedArea]; rw [hsplit, hsplit_head]; sep_rw [hcur_pack]; sep_frame

theorem idkp_loop_at_7c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    ∀ (curBs : List (BitVec 8)) (r : MachineRegs) (st : IdentityKeyPairStructure) (paCur saCur : Nat),
      1 ≤ curBs.length →
      curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      IdentityKeyPairStructure.decode bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      physMin + prostLoopPhys curBs.length ≤ paCur →
      slotsMin + prostLoopSlots curBs.length ≤ saCur →
      IdkpSavedRegsLoop rb r →
      r.x23 = (rb.sp - 224#64) + 32#64 →
      r.x22 = (rb.sp - 224#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
        (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
          ptsToUninit (rb.sp - 224#64) 32 ∗
          ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
          IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
          ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
          ptsToUninit rb.x8 72 ∗
          ptsTo slicePtr dqSlice bs ∗
          m.Heap paCur saCur)
        (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
          physMin slotsMin stackCap rb) := by
  have hrec : ∀ (n : Nat) (curBs : List (BitVec 8)), curBs.length = n →
      ∀ (r : MachineRegs) (st : IdentityKeyPairStructure) (paCur saCur : Nat),
      1 ≤ curBs.length → curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      IdentityKeyPairStructure.decode bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      physMin + prostLoopPhys curBs.length ≤ paCur →
      slotsMin + prostLoopSlots curBs.length ≤ saCur →
      IdkpSavedRegsLoop rb r →
      r.x23 = (rb.sp - 224#64) + 32#64 →
      r.x22 = (rb.sp - 224#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
        (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
          ptsToUninit (rb.sp - 224#64) 32 ∗
          ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
          IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
          ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
          ptsToUninit rb.x8 72 ∗
          ptsTo slicePtr dqSlice bs ∗
          m.Heap paCur saCur)
        (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
          physMin slotsMin stackCap rb) := fun n =>
    Nat.strongRecOn n fun n ih curBs hlen r st paCur saCur
        hpos hle hd hinv hpa hsa hs hx23 hx22 hx2 =>
      idkp_loop_step_at_7c m slicePtr st dqSlice bs curBs paCur saCur physMin slotsMin stackCap
        rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap hpos hle hd hinv hpa hsa
        hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost hs hx23 hx22 hx2
        (fun nextBs r' st' paN saN hlt =>
          ih nextBs.length (by subst hlen; exact hlt) nextBs rfl r' st' paN saN)
  intro curBs; exact hrec curBs.length curBs rfl

/-! ## 2. Top-Level `P002` `IdentityKeyPair::try_from` `AbiCallOk` Theorems -/

private theorem reaches_with_stack_cap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : cap ≤ rb.sp.toNat → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have hsb : StackBelow rb.sp cap ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp cap := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre (by sep_rw [hsb]; sep_perm) (Reaches.pure_left hk)

/-- Budget-parameterized `[EXTDEPS-CONTRACT-SYNC-2+3]` contract for `P002`
`IdentityKeyPair::try_from` at `pl.atomAddr identityKeyPairTryFromAtom.id`. -/
theorem identity_key_pair_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed)
    (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  dsimp only [identityKeyPairTryFromSpec]
  refine reaches_with_stack_cap fun hsp_cap => ?_
  sym_open_inv as ⟨hx8, hx0, hx1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩
  subst hx8
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with
      x0 := slicePtr, x1 := BitVec.ofNat 64 bs.length } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  sym_stack_alloc 224
  have hsp224_bd := idkp_sub224_bound rb (stackNeed - 224) (by omega)
  have hu224 : ptsToUninit (rb.sp - 224#64) 224 =
      (ptsToUninit (rb.sp - 224#64) 32 ∗
       ptsToUninit (rb.sp - 224#64 + 32#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 48#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
       ptsToUninit (rb.sp - 224#64 + 144#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 160#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 176#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 192#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 208#64) 16) := by
    have h0 : ptsToUninit (rb.sp - 224#64) 224 = ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      idkp_uninit_split (rb.sp - 224#64) 0 32 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 32 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 48 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 64 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 80 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 96 48 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 144 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 160 8 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 168 8 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 176 16 224 (by omega) hsp224_bd,
      idkp_uninit_split (rb.sp - 224#64) 192 16 224 (by omega) hsp224_bd,
      BitVec.add_zero]
  rw [hu224]
  sym_steps; sym_branch hempty
  · have hlen0 : bs.length = 0 :=
      (ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hempty
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hze1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    simp only [hze1]
    refine idkp_reaches_forget (rb.sp - 224#64 + 32#64)
      (leBytes64 slicePtr ++ leBytes64 0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 48#64)
      (leBytes64 0#64 ++ leBytes64 1#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 64#64)
      (leBytes64 0#64 ++ leBytes64 0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 80#64)
      (leBytes64 1#64 ++ leBytes64 0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 168#64)
      (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl (by sep_frame; exact Entails.rfl) ?_
    have hm144 : ptsToUninit (rb.sp - 224#64) 144 =
        (ptsToUninit (rb.sp - 224#64) 32 ∗
         ptsToUninit (rb.sp - 224#64 + 32#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 48#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 96#64) 48) := by
      have h0 : ptsToUninit (rb.sp - 224#64) 144 = ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        idkp_uninit_split (rb.sp - 224#64) 0 32 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 32 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 48 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 64 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 80 16 144 (by omega) (by omega), BitVec.add_zero]
    sym_bind_regs rInit
    have hs_init : IdkpSavedRegsX24 rb rInit := ⟨rfl, rfl, rfl, rfl, {}⟩
    apply reaches_perm_from_2nd
    · exact idkp_empty_at_144 m slicePtr dqSlice []
        (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed rb physAvail slotsAvail
        hsp hsp_cap hst hsret_bd rfl (by omega) (by omega)
        hpl hcore hrt hm hlog hlog_align hlog_bnd hs_init rfl
    · dsimp only [IdkpSavedArea]; rw [hm144]; sep_frame
  · have hpos : 1 ≤ bs.length := by
      by_contra hc; have h0 : bs.length = 0 := by omega
      simp [h0] at hempty
    sym_steps to 0x07c
    have hze1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    simp only [hze1]
    have hp32 := ptsToU64_pair_eq (rb.sp - 224#64 + 32#64) slicePtr (BitVec.ofNat 64 bs.length)
    have hp48 := ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) 0#64 1#64
    have hp64 := ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) 0#64 0#64
    have hp80 := ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) 1#64 0#64
    rw [show (rb.sp - 224#64 + 64#64) + 8#64 = rb.sp - 224#64 + 72#64 by bv_omega] at hp64
    rw [show (rb.sp - 224#64 + 80#64) + 8#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hp80
    have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
        (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
        RustVecU8Own m.Block p .full [] := by
      intro p hp24; unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [↓reduceIte, List.length_nil]
      refine pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ ?_
      sep_cancel
    have hv1 := hv_empty (rb.sp - 224#64 + 48#64) (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 48 < 2 ^ 64)]; omega)
    have hv2 := hv_empty (rb.sp - 224#64 + 72#64) (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 72 < 2 ^ 64)]; omega)
    rw [show (rb.sp - 224#64 + 48#64) + 16#64 = rb.sp - 224#64 + 64#64 by bv_omega] at hv1
    rw [show (rb.sp - 224#64 + 72#64) + 8#64 = rb.sp - 224#64 + 80#64 by bv_omega,
        show (rb.sp - 224#64 + 72#64) + 16#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hv2
    have hc168_bd : (rb.sp - 224#64 + 168#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 168 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 168 < 2 ^ 64)]; omega
    have hc32_bd : (rb.sp - 224#64 + 32#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 32 < 2 ^ 64)]; omega
    have hcur_pack :
        (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
         ptsToU64 (rb.sp - 224#64 + 32#64) .full slicePtr ∗
         ptsToU64 (rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
      rw [Nat.sub_self, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      exact pure_sepConj_intro_left ⟨hc168_bd, hc32_bd, hs_bd⟩ Entails.rfl
    obtain ⟨hlp_phys, hlp_slots⟩ := prostLoop_le_budget hbs_cap
    have hpn' : (2 * 2097152 + 8) * 2200000 ≤ physNeed := hpn
    have hsn' : (2 * 2097152 + 8) * 36 ≤ slotsNeed := hsn
    sym_bind_regs rLoop
    have hs_init : IdkpSavedRegsLoop rb rLoop := ⟨rfl, rfl, rfl, rfl, rfl, {}⟩
    apply reaches_perm_from_2nd
    · exact idkp_loop_at_7c m slicePtr dqSlice bs
        (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed
        rb hsp hsp_cap hst hsret_bd hs_bd hbs_cap
        hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost
        bs rLoop IdentityKeyPairStructure.empty physAvail slotsAvail
        hpos (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) rfl
        (by omega) (by omega)
        hs_init rfl rfl rfl
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn, IdentityKeyPairStructure.empty]
      rw [hp32, hp48, hp64, hp80]
      sep_rw [hv1]; sep_rw [hv2]; sep_rw [hcur_pack]; sep_frame

/-- Budget-parameterized `[EXTDEPS-CONTRACT-SYNC-2+3]` contract for `P002`
`IdentityKeyPair::try_from` at `pl.symAddr identityKeyPairTryFromSym`. -/
theorem identity_key_pair_try_from_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed)
    (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show identityKeyPairTryFromSym =
      "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from" from rfl,
    hpl.sym_52]
  exact identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

/-- Concrete instantiation of `identity_key_pair_try_from_atom_ok` at explicit
`IDKP_TRY_FROM_PHYS`, `IDKP_TRY_FROM_SLOTS`, and `IDKP_TRY_FROM_STACK m` (`>= 32768`, covering
`skip_field` depth `100`). -/
theorem identity_key_pair_try_from_fixed_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m)
    (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

/-- Concrete instantiation of `identity_key_pair_try_from_sym_ok` at explicit
`IDKP_TRY_FROM_PHYS`, `IDKP_TRY_FROM_SLOTS`, and `IDKP_TRY_FROM_STACK m` (`>= 32768`, covering
`skip_field` depth `100`). -/
theorem identity_key_pair_try_from_fixed_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m)
    (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

/-- Turnkey discharge of `identity_key_pair_try_from_sym_ok` directly from `ProtocolCodecsCtx` and
`ProtocolExtSpqr` (via `protocolProstPrimitives_ok`). -/
theorem identity_key_pair_try_from_sym_spqr_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed)
    (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hslow := decodeVarintSlowOk_of_spqr hspqr
  have hprost := protocolProstPrimitives_ok m hpl hcodecs halloc hrt hm hwire hslow
  exact identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

/-- Turnkey discharge of `identity_key_pair_try_from_fixed_sym_ok` directly from
`ProtocolCodecsCtx` and `ProtocolExtSpqr`. -/
theorem identity_key_pair_try_from_fixed_sym_spqr_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_spqr_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m)
    (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd hwire hspqr

end LibsignalBinary.Proofs.Protocol.CoreVerify4
