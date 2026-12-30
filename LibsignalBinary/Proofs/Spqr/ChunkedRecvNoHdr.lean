/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPaths

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Top-Level Proof (`ChunkedRecvNoHdr`)

Exports `noHdrPhysNeed`, `noHdrSlotsNeed`, `noHdrStackNeed`, and `no_hdr_recv_hdr_chunk_ok`
(`AbiCallOk` for `noHdrRecvHdrChunkAtom`, `0x5ec` B) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append sepConj_assoc sepExists_elim sepExists_intro sepExists_sepConj_left
  pure_sepConj_elim_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrOptByteVecOwn AuthenticatorOwn ChunkOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedNoHeaderReceivedOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf
  optAllocPhysCost optAllocSlotsCost hdrLabelAtom noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  NoHdrRecvHdrResOwn noHdrRecvHdrChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrBase (
  pure_intro_left uninitList uninitList0_split reaches_perm_tail reaches_unpack_vec_in
  reaches_unpack_call_exists2 reaches_pull_pure reaches_with_post reaches_ret_exact
  word64_pair_0 word64_pair_8 SimdEq calleeSaved_of_gpr_simd
  recv_hdr_chunk_nonpanic recv_hdr_chunk_eq_stillReceiving
  vecHdrBytes vecHdrBytes_length auth48_copy_merge
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPaths (
  stillRes no_hdr_still_b4_reaches no_hdr_opt_some_88_reaches
)

attribute [local simp]
  AtomSep.Pure.leBytes16_length AtomSep.Pure.leBytes32_length
  AtomSep.Pure.leBytes64_length AtomSep.Pure.leBytes128_length

@[expose] def noHdrPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F)) : Nat :=
  let n := self.receiving_hdr.ptsNeeded
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed n +
    optAllocPhysCost (2 * n - 64) + mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed

@[expose] def noHdrSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F)) : Nat :=
  let n := self.receiving_hdr.ptsNeeded
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed n +
    optAllocSlotsCost (2 * n - 64) + mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed

@[expose] def noHdrStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x670 + Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN
    (Nat.max deps.allocSN (Nat.max deps.concat3SN (Nat.max deps.hmacSN
      (Nat.max deps.deallocSN deps.dropSortedSet16SN))))))

private theorem pull_regs {r : MachineRegs} : regsOwn r = regsOwn r := rfl
private theorem pull_stackBelow {sp : BitVec 64} {n : Nat} : StackBelow sp n = StackBelow sp n := rfl

set_option maxHeartbeats 350000 in
theorem no_hdr_recv_hdr_chunk_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id) ctx
      (noHdrRecvHdrChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa
        (noHdrPhysNeed deps self) (noHdrSlotsNeed deps self) (noHdrStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have _hv6c := hpl.ven_no_hdr 0x6c (by decide); have _hv78 := hpl.ven_no_hdr 0x78 (by decide)
  have _hv84 := hpl.ven_no_hdr 0x84 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
  dsimp only [noHdrRecvHdrChunkSpec, noHdrStackNeed]
  let stackCap := Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN
    (Nat.max deps.allocSN (Nat.max deps.concat3SN (Nat.max deps.hmacSN
      (Nat.max deps.deallocSN deps.dropSortedSet16SN))))))
  have hsn_mc : 16 ≤ stackCap := Nat.le_max_left _ _
  have hsn_add : deps.addChunkSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsn_dec : deps.decodedMsgSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hsn_alloc : deps.allocSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hsn_cat3 : deps.concat3SN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hsn_hmac : deps.hmacSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have hsn_dealloc : deps.deallocSN ≤ stackCap := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))
  have hsn_drop : deps.dropSortedSet16SN ≤ stackCap := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))
  refine reaches_pull_pure fun ⟨hx0, hx1, hx2, hx3, hpan, hwf, hout_al, hout_bnd, hself_al, hself_bnd, hchunk_bnd, hpa_all, hsa_all⟩ => ?_
  obtain ⟨hep, dec', optMsg, hadd, hdec⟩ := recv_hdr_chunk_nonpanic self ep chunk hpan
  refine reaches_perm_tail ?_ (by sep_rw [show (StackBelow rb0.sp (0x670 + stackCap) ∗ PolyDecoderOwn m.Block (selfPtr + 0x38#64) .full self.receiving_hdr) ⊢ _ from Entails.rfl]; exact Entails.rfl)
  refine reaches_reloc_4th (relocatable_polyDecoderOwn m.Block self.receiving_hdr)
    (add_ofNat_bound (n1 := 0x38) (n2 := 0x190) hself_bnd) fun decInitBs HdecInit hdecInit_len hdecInit_rec => ?_
  unfold UnchunkedNoHeaderReceivedOwn AuthenticatorOwn
  refine reaches_unpack_vec_in m.Block selfPtr self.uc.auth.rootKey (by sep_cancel; exact Entails.rfl)
    fun rootCap rootPtr _ hr_le hr_cap hr_nz hr_bnd => ?_
  refine reaches_unpack_vec_in m.Block (selfPtr + 24#64) self.uc.auth.macKey (by sep_cancel; exact Entails.rfl)
    fun macKeyCap macKeyPtr _ hm_le hm_cap hm_nz hm_bnd => ?_
  let auth48 := vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++ vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  have hself_auth_m : (ptsTo selfPtr .full (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length) ∗
      ptsTo (selfPtr + 24#64) .full (vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length)) = ptsTo selfPtr .full auth48 := by
    dsimp only [auth48]; rw [ptsTo_append (by rw [vecHdrBytes_length, vecHdrBytes_length]; decide)]; rfl
  unfold ptsToU64; sym_stack_alloc 0x670
  have hrb0_args : regsOwn rb0 = regsOwn { rb0 with x0 := outPtr, x1 := selfPtr, x2 := ep, x3 := chunkPtr } := by
    congr 1; cases rb0; dsimp only at hx0 hx1 hx2 hx3; subst hx0 hx1 hx2 hx3; rfl
  rw [hrb0_args]
  let sp0 := rb0.sp - 0x670#64
  have hsp0_sub : rb0.sp - 0x60#64 - 0x610#64 = sp0 := by dsimp only [sp0]; bv_omega
  have hsp0_29 : rb0.sp - 0x60#64 = sp0 + 0x610#64 := by dsimp only [sp0]; bv_omega
  have hsp0_nat : sp0.toNat = rb0.sp.toNat - 0x670 := by
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hsp0_al16 : sp0.toNat % 16 = 0 := by omega
  have hsp0_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hsp0_fold : rb0.sp - 0x670#64 = sp0 := rfl
  sym_steps 8; repeat rw [hsp0_sub]; repeat rw [hsp0_fold]; repeat rw [hsp0_29]
  rw [uninitList0_split sp0 [8, 8, 8, 8, 32, 16, 8, 400, 24, 400, 80, 456, 88, 16] 0x610 (by decide) rfl]
  dsimp only [uninitList]; rw [BitVec.add_zero, Nat.add_sub_cancel_left]
  sep_rw [Entails.of_eq hself_auth_m]
  have _ : auth48.length = 48 := hauth48_len
  sym_steps to 0x34; sym_branch hbr_ep0
  · exfalso; rw [hep] at hbr_ep0; simp at hbr_ep0
  · sym_steps to 0x6c
    have h20_48 := auth48_copy_merge hauth48_len (sp0 + 0x20#64) (add_ofNat_bound (n1 := 0x20) (n2 := 48) (by omega))
    simp only [BitVec.add_assoc] at h20_48
    have h58_bnd := add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega : sp0.toNat + 0x58 + 0x190 ≤ 2 ^ 64)
    have hself38_bnd := add_ofNat_bound (n1 := 0x38) (n2 := 0x190) hself_bnd
    have hpure_mc0 : (400#64 : BitVec 64).toNat = decInitBs.length ∧ (sp0 + 0x58#64).toNat + decInitBs.length ≤ 2 ^ 64 ∧ (selfPtr + 0x38#64).toNat + decInitBs.length ≤ 2 ^ 64 :=
      ⟨hdecInit_len.symm, by omega, by omega⟩
    sym_call (deps.memcpy_ok .full decInitBs); have hs_mc0 := (SimdEq.refl rb0).step_cs hcs
    sep_rw [Entails.of_eq h20_48, hdecInit_rec (sp0 + 0x58#64) h58_bnd]
    sym_steps to 0x78
    have h58_al8 : (sp0 + 0x58#64).toNat % 8 = 0 := by
      have h88 : (sp0 + 0x58#64).toNat = sp0.toNat + 88 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 88 < 2 ^ 64; omega)]; rfl
      omega
    have hpure_add := And.intro hadd (And.intro hwf.1 (And.intro h58_al8 (And.intro h58_bnd
      (And.intro hchunk_bnd (And.intro (show deps.addChunkPhysNeed ≤ pa by dsimp only [noHdrPhysNeed] at hpa_all; omega)
        (show deps.addChunkSlotsNeed ≤ sa by dsimp only [noHdrSlotsNeed] at hsa_all; omega))))))
    have hwf_base := hwf.1
    sym_call (deps.poly_add_chunk_ok (sp0 + 0x58#64) chunkPtr dqChunk self.receiving_hdr dec' chunk pa sa)
    have hs_add := hs_mc0.step_cs hcs
    refine reaches_unpack_call_exists2 fun pa1 sa1 ⟨hpa1, hsa1, hdec'_wf, hpts_eq⟩ => ?_
    have hwf' : DecoderRecvWf dec' := ⟨hdec'_wf, by rw [hpts_eq]; exact hwf.2⟩
    sym_steps to 0x84
    have h1e8_al8 : (sp0 + 0x1e8#64).toNat % 8 = 0 := by
      have h488 : (sp0 + 0x1e8#64).toNat = sp0.toNat + 488 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 488 < 2 ^ 64; omega)]; rfl
      omega
    have h1e8_bnd := add_ofNat_bound (n1 := 0x1e8) (n2 := 24) (by omega : sp0.toNat + 0x1e8 + 24 ≤ 2 ^ 64)
    have hpure_dec : dec'.decodedMessage = .ok optMsg ∧ DecoderRecvWf dec' ∧ (sp0 + 0x58#64).toNat % 8 = 0 ∧
        (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 ∧ (sp0 + 0x1e8#64).toNat % 8 = 0 ∧ (sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧
        deps.decodedMsgPhysNeed dec'.ptsNeeded ≤ pa1 ∧ deps.decodedMsgSlotsNeed dec'.ptsNeeded ≤ sa1 :=
      ⟨hdec, hwf', h58_al8, h58_bnd, h1e8_al8, h1e8_bnd,
       by rw [hpts_eq]; dsimp only [noHdrPhysNeed] at hpa_all; omega,
       by rw [hpts_eq]; dsimp only [noHdrSlotsNeed] at hsa_all; omega⟩
    sym_call (deps.poly_decoded_msg_ok (sp0 + 0x58#64) (sp0 + 0x1e8#64) .full dec' optMsg pa1 sa1)
    have hs_dec := hs_add.step_cs hcs
    refine reaches_unpack_call_exists2 fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
    rw [hpts_eq] at hpa2 hsa2
    let savedRegs60 : SepProp :=
      ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
    have hsaved_eq : (ptsTo (sp0 + 0x610#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp0 + 0x610#64 + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (sp0 + 0x610#64 + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (sp0 + 0x610#64 + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp0 + 0x610#64 + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp0 + 0x610#64 + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) = savedRegs60 := by
      dsimp only [savedRegs60, sp0]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    apply reaches_with_post; intro postGoal hpostGoal
    have hat4dc : ∀ (rb_e : MachineRegs) (pa_fin sa_fin : Nat), rb_e.sp = sp0 → SimdEq rb0 rb_e →
        pa - noHdrPhysNeed deps self ≤ pa_fin → sa - noHdrSlotsNeed deps self ≤ sa_fin →
        Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
          (ctx ∗ regsOwn rb_e ∗ StackBelow sp0 stackCap ∗ NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
            ptsToUninit selfPtr 0x1c8 ∗ ptsToUninit sp0 0x610 ∗ m.Heap pa_fin sa_fin ∗
            (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60)) postGoal := by
      intro rb_e pa_fin sa_fin hsp_e hsimd_e hpa_fin hsa_fin; dsimp only [savedRegs60]
      have hrb_e : rb_e = { rb_e with sp := sp0 } := by cases rb_e; dsimp only at hsp_e; subst hsp_e; rfl
      rw [hrb_e]; have hsp_add610 : sp0 + 0x610#64 = rb0.sp - 0x60#64 := hsp0_29.symm
      sym_steps 1; repeat rw [hsp_add610]
      sym_steps; dsimp only [sp0]; sym_stack_free
      rw [Nat.add_comm stackCap 0x670]; simp only [word64_pair_0, word64_pair_8]; rw [hpostGoal]
      sep_rw [pull_regs, pull_stackBelow]
      refine reaches_ret_exact (calleeSaved_of_gpr_simd {} hsimd_e.trans_rfl) ?_
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ pa_fin)
      refine Entails.trans ?_ (sepExists_intro _ sa_fin)
      refine Entails.trans ?_ (pure_intro_left ⟨hpa_fin, hsa_fin⟩); sep_cancel
    cases optMsg with
    | none =>
      have hres_still : self.recv_hdr_chunk ep chunk = stillRes F self.uc dec' :=
        recv_hdr_chunk_eq_stillReceiving self ep chunk dec' hep hadd hdec
      dsimp only [SpqrOptByteVecOwn]; simp only [sepConj_assoc]
      have hpulled_none : ∀ {rb_cur : MachineRegs} {Rest_n : SepProp},
          (ctx ∗ regsOwn rb_cur ∗ StackBelow sp0 stackCap ∗
            (∃ₛ tail : List (BitVec 8), ⌜(sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
              ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗ ptsTo ((sp0 + 0x1e8#64) + 8#64) .full tail) ∗ Rest_n) ⊢
          ∃ₛ tail : List (BitVec 8), ⌜tail.length = 16⌝ ∗
            (ctx ∗ regsOwn rb_cur ∗ StackBelow sp0 stackCap ∗ ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
              ptsTo (sp0 + 0x1f0#64) .full tail ∗ Rest_n) := by
        intro _ _; simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, BitVec.add_assoc]
        rw [show (0x1e8#64 : BitVec 64) + 8#64 = 0x1f0#64 from rfl]
        apply sepExists_elim; intro tail; refine Entails.trans ?_ (sepExists_intro _ tail)
        have hp : (⌜(sp0 + 0x1e8#64).toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ : SepProp) ⊢ ⌜tail.length = 16⌝ := by
          rw [← AtomSep.sepConj_emp (⌜_ ∧ _⌝)]; apply pure_sepConj_elim_left; rintro ⟨_, h16⟩; simpa using pure_intro_left (P := emp) h16
        sep_rw [hp]; sep_cancel
      refine Reaches.mono_pre hpulled_none (Reaches.exists_left fun tail16Opt => Reaches.pure_left fun htail16Opt => ?_)
      sym_steps to 0x90; sym_branch hbr_none
      refine reaches_perm_tail
        (no_hdr_still_b4_reaches hpl hcode deps outPtr selfPtr sp0 rootPtr macKeyPtr rootCap macKeyCap
          self ep chunk dec' decInitBs tail16Opt pa2 sa2 stackCap hres_still hwf' hout_bnd hself_bnd hsp0_al16 hsp0_bnd
          hdecInit_len htail16Opt hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hsn_mc
          (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60) rfl rfl rfl rfl fun rb_e hsp_e hsimd_e =>
          hat4dc rb_e pa2 sa2 hsp_e (hs_dec.step_simd hsimd_e) (by dsimp only [noHdrPhysNeed] at hpa_all ⊢; omega) (by dsimp only [noHdrSlotsNeed] at hsa_all ⊢; omega))
        ?_
      try sep_rw [Entails.of_eq hsaved_eq]
      dsimp only [savedRegs60]; sep_perm
    | some hdrFull =>
      dsimp only [SpqrOptByteVecOwn]
      refine reaches_perm_tail
        (no_hdr_opt_some_88_reaches hpl hcode deps hro_hdr outPtr selfPtr sp0 rootPtr macKeyPtr rootCap macKeyCap
          self ep chunk dec' hdrFull decInitBs pa2 sa2 stackCap hpan hep hadd hpts_eq hdec hout_bnd hsp0_al16 hsp0_bnd hdecInit_len
          hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
          (by dsimp only [noHdrPhysNeed] at hpa_all; omega) (by dsimp only [noHdrSlotsNeed] at hsa_all; omega)
          hsn_mc hsn_alloc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop (ChunkOwn chunkPtr dqChunk chunk ∗ savedRegs60)
          rfl rfl rfl rfl fun rb_e pa_fin sa_fin hsp_e hsimd_e hpa_fin hsa_fin =>
          hat4dc rb_e pa_fin sa_fin hsp_e (hs_dec.step_simd hsimd_e) (by dsimp only [noHdrPhysNeed] at hpa_all ⊢; omega) (by dsimp only [noHdrSlotsNeed] at hsa_all ⊢; omega))
        ?_
      try sep_rw [Entails.of_eq hsaved_eq]
      dsimp only [auth48, savedRegs60]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr
