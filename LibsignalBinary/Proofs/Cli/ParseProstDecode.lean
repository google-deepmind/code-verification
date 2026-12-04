/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstDecode2a
import LibsignalBinary.Proofs.Cli.ParseProstDecode2
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `SignedPreKeyRecordStructure::decode` & `decode_kyber_pre_key` (`Cli.ParseProstDecode`)

Re-exports `signed_pre_key_decode_atom_ok` (`206i`) from `Cli.ParseProstDecode3` and proves
`decode_kyber_pre_key_full_atom_ok` and `decode_kyber_pre_key_nonempty_atom_ok` (`33i`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom cliDecodeKyberPreKeyAtom
  spkDecodeSubStack spkDecodeSubStack_bounds
  spkLoopPhys spkLoopSlots spkLoop_le_decodeSpk
  signedPreKeyDecodeSpec signedPreKeyDecodeSpec_frameX16 signedPreKeyDecodeSpec_frameX30
  decodeKyberPreKeyFullSpec decodeKyberPreKeyFullSpec_eq_of_nonempty
  cli_drop_glue_decode_error_in_parse_ctx
  spk_uninit_split spk_reaches_materialize_any spk_reaches_open_vec
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode2a (reaches_forget_any)
open LibsignalBinary.Proofs.Cli.ParseProstDecode2 (
  reaches_push_front reaches_push_front2 reaches_push_front3
  reaches_push_front4 reaches_push_front5 reaches_push_front6
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps decodeKyberPreKeySpec
)

attribute [local simp]
  signedPreKeyDecodeSpec_frameX16 signedPreKeyDecodeSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] spkDecodeSubStack

private class PullCtxRegs (ctx : SepProp) (P : SepProp)
    (r : outParam Carbon.MachineRegs) (Out : outParam SepProp) : Prop where
  entails : P ⊢ ctx ∗ regsOwn r ∗ Out

private instance (priority := 100) (ctx : SepProp) (r : Carbon.MachineRegs) (rest : SepProp) :
    PullCtxRegs ctx (ctx ∗ regsOwn r ∗ rest) r rest := ⟨Entails.rfl⟩

private instance (priority := 50) {ctx B Out : SepProp} {r : Carbon.MachineRegs}
    [inst : PullCtxRegs ctx B r Out] (A : SepProp) :
    PullCtxRegs ctx (A ∗ B) r (A ∗ Out) :=
  ⟨(Carbon.sepConj_mono_right A inst.entails).trans (by sep_perm)⟩

private theorem reaches_pull_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ctx : SepProp) {P Out : SepProp} {r : Carbon.MachineRegs} [inst : PullCtxRegs ctx P r Out]
    {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Out) post) : Reaches onExit pc P post :=
  Reaches.mono_pre inst.entails h

/-- Re-exported `0-sorry` contract for `<SignedPreKeyRecordStructure as prost::Message>::decode`. -/
theorem signed_pre_key_decode_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  LibsignalBinary.Proofs.Cli.ParseProstDecode3.signed_pre_key_decode_atom_ok
    m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
theorem decode_kyber_pre_key_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDecodeKyberPreKeyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv18 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x18
  have hv64 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x64
  have hsub_stack := (spkDecodeSubStack_bounds m).2.2.2.2.2.2
  have hfree_le : 32 + m.freeStackNeed ≤ 224 + spkDecodeSubStack m := by
    have hf := (spkDecodeSubStack_bounds m).2.2.2.2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [decodeKyberPreKeyFullSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hbs_steps, hpa, hsa⟩
  subst hx0
  obtain ⟨hpa_loop, hsa_loop⟩ := spkLoop_le_decodeSpk hbs_steps
  have hpa_spk : spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail :=
    Nat.le_trans hpa_loop hpa
  have hsa_spk : spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail :=
    Nat.le_trans hsa_loop hsa
  sym_stack_alloc 128
  apply reaches_push_front2
  have hsp128 : (rb.sp - 128#64).toNat + 128 ≤ 2 ^ 64 := by
    have hle : (128#64 : BitVec 64) ≤ rb.sp := by
      rw [BitVec.le_def]; change 128 ≤ rb.sp.toNat; omega
    have hlt := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 128 + 128 ≤ 2 ^ 64; omega
  have hsplit128 : ptsToUninit (rb.sp - 128#64) 128 =
      (ptsToUninit (rb.sp - 128#64) 8 ∗
       ptsToUninit (rb.sp - 128#64 + 8#64) 88 ∗
       ptsToUninit (rb.sp - 128#64 + 96#64) 16 ∗
       ptsToUninit (rb.sp - 128#64 + 112#64) 16) := by
    have h0 : ptsToUninit (rb.sp - 128#64) 128 = ptsToUninit ((rb.sp - 128#64) + 0#64) (128 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      spk_uninit_split (rb.sp - 128#64) 0 8 128 (by omega) hsp128,
      spk_uninit_split (rb.sp - 128#64) 8 88 128 (by omega) hsp128,
      spk_uninit_split (rb.sp - 128#64) 96 16 128 (by omega) hsp128,
      BitVec.add_zero]
  have hsp8_bd : (rb.sp - 128#64 + 8#64).toNat + 88 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 128#64).toNat + 8 < 2 ^ 64)]; omega
  rw [hsplit128]
  sym_steps to 0x18
  rw [hx1, hx2]
  sym_call (signed_pre_key_decode_atom_ok m (rb.sp - 128#64 + 8#64) slicePtr dqSlice bs
    physAvail slotsAvail hpl hctx hext)
  have hcs_dec : CalleeSavedPreserved _ _ := ‹_›
  have hheap_mono := m.Heap_mono
    (show physAvail - DECODE_SPK_PHYS ≤ physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs) by omega)
    (show slotsAvail - DECODE_SPK_SLOTS ≤ slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs) by omega)
  sep_rw [hheap_mono]
  let sp0 := rb.sp - 128#64
  cases hopt : (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) with
  | some rec =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) =
        .ok ⟨rec⟩ := by
      cases hb : bs.isEmpty
      · simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
      · simp [hb] at hopt
    rw [kres_eq]
    dsimp only [SignedPreKeyDecodeResultOwn, SignedPreKeyRecordStructureOwn]
    sym_open_inv as ⟨pad4, _, hpad4⟩
    refine spk_reaches_open_vec m.Block (sp0 + 8#64) _ (by sep_frame; exact Entails.rfl)
      fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
    refine spk_reaches_open_vec m.Block ((sp0 + 8#64) + 24#64) _ (by sep_frame; exact Entails.rfl)
      fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
    refine spk_reaches_open_vec m.Block ((sp0 + 8#64) + 48#64) _ (by sep_frame; exact Entails.rfl)
      fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
    have ho1 : (sp0 + 8#64) + 8#64 = sp0 + 16#64 := by bv_omega
    have ho2 : (sp0 + 8#64) + 16#64 = sp0 + 24#64 := by bv_omega
    have ho3 : (sp0 + 8#64) + 24#64 = sp0 + 32#64 := by bv_omega
    have ho4 : ((sp0 + 8#64) + 24#64) + 8#64 = sp0 + 40#64 := by bv_omega
    have ho5 : ((sp0 + 8#64) + 24#64) + 16#64 = sp0 + 48#64 := by bv_omega
    have ho6 : (sp0 + 8#64) + 48#64 = sp0 + 56#64 := by bv_omega
    have ho7 : ((sp0 + 8#64) + 48#64) + 8#64 = sp0 + 64#64 := by bv_omega
    have ho8 : ((sp0 + 8#64) + 48#64) + 16#64 = sp0 + 72#64 := by bv_omega
    have ho9 : (sp0 + 8#64) + 72#64 = sp0 + 80#64 := by bv_omega
    have ho10 : (sp0 + 8#64) + 80#64 = sp0 + 88#64 := by bv_omega
    have ho11 : (sp0 + 8#64) + 84#64 = sp0 + 92#64 := by bv_omega
    rw [ho1, ho2, ho4, ho5, ho7, ho8, ho3, ho6, ho9, ho10, ho11]
    let wIdPad : BitVec 64 := word64OfBytesLE (leBytes32 rec.id ++ pad4) 0
    have hwIdPad : leBytes64 wIdPad = leBytes32 rec.id ++ pad4 := by
      have hl8 : (leBytes32 rec.id ++ pad4).length = 8 := by simp [hpad4]
      rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hl8)
    have hp88 : (ptsToU32 (sp0 + 88#64) .full rec.id ∗ ptsTo (sp0 + 92#64) .full pad4) =
        ptsToU64 (sp0 + 88#64) .full wIdPad := by
      have h := ptsTo_append (addr := sp0 + 88#64) (dq := .full)
        (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
      rw [show (leBytes32 rec.id).length = 4 by simp,
        show (sp0 + 88#64) + 4#64 = sp0 + 92#64 by bv_omega, ← hwIdPad] at h
      exact h.symm
    have hp24 := (ptsToU64_pair_eq (sp0 + 24#64) (BitVec.ofNat 64 rec.publicKey.length)
      (BitVec.ofNat 64 cap2)).symm
    have hp40 := (ptsToU64_pair_eq (sp0 + 40#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)).symm
    have hp64 := (ptsToU64_pair_eq (sp0 + 64#64) ptr3 (BitVec.ofNat 64 rec.signature.length)).symm
    have hp80 := (ptsToU64_pair_eq (sp0 + 80#64) rec.timestamp wIdPad).symm
    rw [show (sp0 + 24#64) + 8#64 = sp0 + 32#64 by bv_omega] at hp24
    rw [show (sp0 + 40#64) + 8#64 = sp0 + 48#64 by bv_omega] at hp40
    rw [show (sp0 + 64#64) + 8#64 = sp0 + 72#64 by bv_omega] at hp64
    rw [show (sp0 + 80#64) + 8#64 = sp0 + 88#64 by bv_omega] at hp80
    sep_rw [Entails.of_eq hp88]
    sep_rw [Entails.of_eq hp24]; sep_rw [Entails.of_eq hp40]
    sep_rw [Entails.of_eq hp64]; sep_rw [Entails.of_eq hp80]
    dsimp only [sp0]
    apply reaches_pull_ctx_regs ctx
    sym_steps; sym_branch hcmn
    · exfalso
      have heq : BitVec.ofNat 64 cap1 + 1#64 = 0#64 := beq_iff_eq.mp hcmn
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap1 < 2 ^ 64),
        show (1#64 : BitVec 64).toNat = 1 by decide,
        show (0#64 : BitVec 64).toNat = 0 by decide,
        Nat.mod_eq_of_lt (by omega : cap1 + 1 < 2 ^ 64)] at ht
      omega
    · sym_steps
      refine reaches_forget_any (sp0 + 8#64) (leBytes64 (BitVec.ofNat 64 cap1)) 8
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 16#64) (leBytes64 ptr1) 8
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 24#64)
        (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) 16
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 40#64)
        (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 16
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 56#64) (leBytes64 (BitVec.ofNat 64 cap3)) 8
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 64#64)
        (leBytes64 ptr3 ++ leBytes64 (BitVec.ofNat 64 rec.signature.length)) 16
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 80#64)
        (leBytes64 rec.timestamp ++ leBytes64 wIdPad) 16
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      have hm96 : ptsToUninit sp0 96 =
          (ptsToUninit sp0 8 ∗
           ptsToUninit (sp0 + 8#64) 8 ∗
           ptsToUninit (sp0 + 16#64) 8 ∗
           ptsToUninit (sp0 + 24#64) 16 ∗
           ptsToUninit (sp0 + 40#64) 16 ∗
           ptsToUninit (sp0 + 56#64) 8 ∗
           ptsToUninit (sp0 + 64#64) 16 ∗
           ptsToUninit (sp0 + 80#64) 16) := by
        have h0 : ptsToUninit sp0 96 = ptsToUninit (sp0 + 0#64) (96 - 0) := by rw [BitVec.add_zero]
        rw [h0,
          spk_uninit_split sp0 0 8 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 8 8 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 16 8 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 24 16 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 40 16 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 56 8 96 (by omega) (by dsimp [sp0]; omega),
          spk_uninit_split sp0 64 16 96 (by omega) (by dsimp [sp0]; omega),
          BitVec.add_zero]
      refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm96.symm]; exact Entails.rfl) ?_
      dsimp only [sp0]
      apply reaches_pull_ctx_regs ctx
      sym_stack_free
      sym_bind_regs rEnd
      have hcs_end : CalleeSavedPreserved rb rEnd := by
        exact {
          x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs_dec.d8_eq, d9_eq := hcs_dec.d9_eq,
          d10_eq := hcs_dec.d10_eq, d11_eq := hcs_dec.d11_eq,
          d12_eq := hcs_dec.d12_eq, d13_eq := hcs_dec.d13_eq,
          d14_eq := hcs_dec.d14_eq, d15_eq := hcs_dec.d15_eq }
      refine Carbon.Reaches.ret rfl hcs_end ?_
      refine Entails.trans ?_ (Carbon.bupd_intro _)
      rw [Carbon.Pure.leBytes128_append (BitVec.ofNat 64 cap2) (BitVec.ofNat 64 rec.publicKey.length),
          Carbon.Pure.leBytes128_append (BitVec.ofNat 64 rec.privateKey.length) ptr2,
          Carbon.Pure.leBytes128_append (BitVec.ofNat 64 rec.signature.length) ptr3]
      have h16_32 : ptsTo (rb.x0 + 16#64) .full
          ((leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ++
           (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) =
          (ptsTo (rb.x0 + 16#64) .full
             (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ∗
           ptsTo (rb.x0 + 32#64) .full
             (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) := by
        have h := ptsTo_append (addr := rb.x0 + 16#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2))
          (bs2 := leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))
          (by simp [leBytes64])
        rwa [show (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++
              leBytes64 (BitVec.ofNat 64 cap2)).length = 16 by simp [leBytes64],
          show (rb.x0 + 16#64) + 16#64 = rb.x0 + 32#64 by bv_omega] at h
      have ha56 : (rb.x0 + 48#64) + 8#64 = rb.x0 + 56#64 := by bv_omega
      have ha72 : (rb.x0 + 56#64) + 16#64 = rb.x0 + 72#64 := by bv_omega
      have hq72 : leBytes128 (word128OfBytesLE
          (leBytes64 ptr3 ++ (leBytes64 (BitVec.ofNat 64 rec.signature.length) ++
            (leBytes64 rec.timestamp ++ leBytes64 wIdPad))) 16) =
          leBytes64 rec.timestamp ++ leBytes64 wIdPad := by
        rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [leBytes64])]
        simp [leBytes64]
      have hs48 : ptsTo (rb.x0 + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap3)) =
          ptsToU64 (rb.x0 + 48#64) .full (BitVec.ofNat 64 cap3) := rfl
      have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
      have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
      have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
      have hs56 := ptsToU64_pair_eq (rb.x0 + 56#64) ptr3 (BitVec.ofNat 64 rec.signature.length)
      have hs72 := ptsToU64_pair_eq (rb.x0 + 72#64) rec.timestamp wIdPad
      rw [show (rb.x0 + 16#64) + 8#64 = rb.x0 + 24#64 by bv_omega] at hs16
      rw [show (rb.x0 + 32#64) + 8#64 = rb.x0 + 40#64 by bv_omega] at hs32
      rw [show (rb.x0 + 56#64) + 8#64 = rb.x0 + 64#64 by bv_omega] at hs56
      rw [show (rb.x0 + 72#64) + 8#64 = rb.x0 + 80#64 by bv_omega] at hs72
      have hs80 : ptsToU64 (rb.x0 + 80#64) .full wIdPad =
          (ptsToU32 (rb.x0 + 80#64) .full rec.id ∗ ptsTo (rb.x0 + 84#64) .full pad4) := by
        unfold ptsToU64; rw [hwIdPad]
        have h := ptsTo_append (addr := rb.x0 + 80#64) (dq := .full)
          (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
        rwa [show (leBytes32 rec.id).length = 4 by simp,
          show (rb.x0 + 80#64) + 4#64 = rb.x0 + 84#64 by bv_omega] at h
      rw [h16_32, ha56, ha72, hq72, hs48, hs0, hs16, hs32, hs56, hs72, hs80]
      have hv1 : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 (rb.x0 + 8#64) .full ptr1 ∗
          ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 rec.publicKey.length) ∗
          (if cap1 = 0 then emp else ptsTo ptr1 .full rec.publicKey ∗
            (if (Dfrac.full : Dfrac) = .full then
               ptsToUninit (ptr1 + BitVec.ofNat 64 rec.publicKey.length) (cap1 - rec.publicKey.length) ∗
               m.Block ptr1 cap1 else emp))) ⊢
          RustVecU8Own m.Block rb.x0 .full rec.publicKey := by
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ cap1)
        refine Entails.trans ?_ (sepExists_intro _ ptr1)
        exact pure_sepConj_intro_left ⟨by omega, hle1, hc1_63, hp1_ne, hbd1⟩ Entails.rfl
      have hv2 : (ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 (rb.x0 + 32#64) .full ptr2 ∗
          ptsToU64 (rb.x0 + 40#64) .full (BitVec.ofNat 64 rec.privateKey.length) ∗
          (if cap2 = 0 then emp else ptsTo ptr2 .full rec.privateKey ∗
            (if (Dfrac.full : Dfrac) = .full then
               ptsToUninit (ptr2 + BitVec.ofNat 64 rec.privateKey.length) (cap2 - rec.privateKey.length) ∗
               m.Block ptr2 cap2 else emp))) ⊢
          RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey := by
        have h24_bd : (rb.x0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rb.x0.toNat + 24 < 2 ^ 64)]; omega
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ cap2)
        refine Entails.trans ?_ (sepExists_intro _ ptr2)
        rw [show (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 by bv_omega,
            show (rb.x0 + 24#64) + 16#64 = rb.x0 + 40#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨h24_bd, hle2, hc2_63, hp2_ne, hbd2⟩ Entails.rfl
      have hv3 : (ptsToU64 (rb.x0 + 48#64) .full (BitVec.ofNat 64 cap3) ∗
          ptsToU64 (rb.x0 + 56#64) .full ptr3 ∗
          ptsToU64 (rb.x0 + 64#64) .full (BitVec.ofNat 64 rec.signature.length) ∗
          (if cap3 = 0 then emp else ptsTo ptr3 .full rec.signature ∗
            (if (Dfrac.full : Dfrac) = .full then
               ptsToUninit (ptr3 + BitVec.ofNat 64 rec.signature.length) (cap3 - rec.signature.length) ∗
               m.Block ptr3 cap3 else emp))) ⊢
          RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature := by
        have h48_bd : (rb.x0 + 48#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rb.x0.toNat + 48 < 2 ^ 64)]; omega
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ cap3)
        refine Entails.trans ?_ (sepExists_intro _ ptr3)
        rw [show (rb.x0 + 48#64) + 8#64 = rb.x0 + 56#64 by bv_omega,
            show (rb.x0 + 48#64) + 16#64 = rb.x0 + 64#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨h48_bd, hle3, hc3_63, hp3_ne, hbd3⟩ Entails.rfl
      have hrec_pack :
          (RustVecU8Own m.Block rb.x0 .full rec.publicKey ∗
           RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey ∗
           RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature ∗
           ptsToU64 (rb.x0 + 72#64) .full rec.timestamp ∗
           ptsToU32 (rb.x0 + 80#64) .full rec.id ∗
           ptsTo (rb.x0 + 84#64) .full pad4) ⊢
          KyberPreKeyResultOwn m.Block rb.x0 .full (.ok ⟨rec⟩) := by
        unfold KyberPreKeyResultOwn SignedPreKeyRecordStructureOwn
        refine Entails.trans ?_ (sepExists_intro _ pad4)
        exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ Entails.rfl
      sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hrec_pack]
      sep_frame
  | none =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) =
        .error .invalidProtobufEncoding := by
      cases hb : bs.isEmpty
      · simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
      · rfl
    rw [kres_eq]
    dsimp only [SignedPreKeyDecodeResultOwn]
    sym_open_inv as ⟨errPtr, tail72, _, htail72⟩
    have ho1 : (sp0 + 8#64) + 8#64 = sp0 + 16#64 := by bv_omega
    have ho2 : (sp0 + 8#64) + 16#64 = sp0 + 24#64 := by bv_omega
    rw [ho1, ho2]
    dsimp only [sp0]
    apply reaches_pull_ctx_regs ctx
    sym_steps to 0x64
    sym_call (cli_drop_glue_decode_error_in_parse_ctx m errPtr 4
      (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS)
      hpl hctx hext.runtimeCtx hext.mallocCtx)
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hsret_err : ptsToUninit rb.x0 88 =
        (ptsToUninit rb.x0 16 ∗
         ptsToUninit (rb.x0 + 16#64) 40 ∗
         ptsToUninit (rb.x0 + 56#64) 32) := by
      have h0 : ptsToUninit rb.x0 88 = ptsToUninit (rb.x0 + 0#64) (88 - 0) := by rw [BitVec.add_zero]
      rw [h0,
        spk_uninit_split rb.x0 0 16 88 (by omega) hsret_bd,
        spk_uninit_split rb.x0 16 40 88 (by omega) hsret_bd,
        BitVec.add_zero]
    rw [hsret_err]
    sym_steps
    refine spk_reaches_materialize_any (rb.x0 + 16#64) 40 (by sep_frame; exact Entails.rfl)
      fun pad40 hpad40 => ?_
    refine spk_reaches_materialize_any (rb.x0 + 56#64) 32 (by sep_frame; exact Entails.rfl)
      fun tail32 htail32 => ?_
    refine reaches_forget_any (sp0 + 8#64) (leBytes64 vecNoneNicheWord) 8
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 16#64) (leBytes64 errPtr) 8
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 24#64) tail72 72
      htail72 (by sep_frame; exact Entails.rfl) ?_
    have hm96 : ptsToUninit sp0 96 =
        (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗
         ptsToUninit (sp0 + 16#64) 8 ∗ ptsToUninit (sp0 + 24#64) 72) := by
      have h0 : ptsToUninit sp0 96 = ptsToUninit (sp0 + 0#64) (96 - 0) := by rw [BitVec.add_zero]
      rw [h0,
        spk_uninit_split sp0 0 8 96 (by omega) (by dsimp [sp0]; omega),
        spk_uninit_split sp0 8 8 96 (by omega) (by dsimp [sp0]; omega),
        spk_uninit_split sp0 16 8 96 (by omega) (by dsimp [sp0]; omega),
        BitVec.add_zero]
    refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm96.symm]; exact Entails.rfl) ?_
    dsimp only [sp0]
    apply reaches_pull_ctx_regs ctx
    sym_stack_free
    sym_bind_regs rEnd
    have hcs_end : CalleeSavedPreserved rb rEnd := by
      exact {
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs_drop.d8_eq.trans hcs_dec.d8_eq,
        d9_eq := hcs_drop.d9_eq.trans hcs_dec.d9_eq,
        d10_eq := hcs_drop.d10_eq.trans hcs_dec.d10_eq,
        d11_eq := hcs_drop.d11_eq.trans hcs_dec.d11_eq,
        d12_eq := hcs_drop.d12_eq.trans hcs_dec.d12_eq,
        d13_eq := hcs_drop.d13_eq.trans hcs_dec.d13_eq,
        d14_eq := hcs_drop.d14_eq.trans hcs_dec.d14_eq,
        d15_eq := hcs_drop.d15_eq.trans hcs_dec.d15_eq }
    refine Carbon.Reaches.ret rfl hcs_end ?_
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    have hs0 := ptsToU64_pair_eq rb.x0 vecNoneNicheWord 0x8000000000000002#64
    rw [hs0]
    have hspe :
        (ptsToU64 (rb.x0 + 8#64) .full 0x8000000000000002#64 ∗
         ptsTo (rb.x0 + 16#64) .full pad40) ⊢
        SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding := by
      have h8_bd : (rb.x0 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rb.x0.toNat + 8 < 2 ^ 64)]; omega
      unfold SignalProtocolErrorOwn
      refine Entails.trans ?_ (sepExists_intro _ (.copy 2 pad40))
      refine pure_sepConj_intro_left (by intro pl40 h; cases h) ?_
      unfold SignalProtocolErrorValOwn
      rw [show (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨h8_bd, by decide, hpad40⟩ Entails.rfl
    have herr_pack :
        (ptsToU64 rb.x0 .full vecNoneNicheWord ∗
         SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding ∗
         ptsTo (rb.x0 + 56#64) .full tail32) ⊢
        KyberPreKeyResultOwn m.Block rb.x0 .full (.error .invalidProtobufEncoding) := by
      unfold KyberPreKeyResultOwn
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      exact pure_sepConj_intro_left ⟨hsret_bd, htail32⟩ Entails.rfl
    sep_rw [hspe]; sep_rw [herr_pack]
    sep_frame

/-- Non-empty slice specialization of `decode_kyber_pre_key_full_atom_ok`, matching
`StoresDefs.decodeKyberPreKeySpec` directly (`1 ≤ bs.length`, as guaranteed at all `stores::record()`
callsites). -/
theorem decode_kyber_pre_key_nonempty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  rw [← decodeKyberPreKeyFullSpec_eq_of_nonempty m sretPtr slicePtr dqSlice bs physAvail slotsAvail hne]
  exact decode_kyber_pre_key_full_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

end LibsignalBinary.Proofs.Cli.ParseProstDecode
