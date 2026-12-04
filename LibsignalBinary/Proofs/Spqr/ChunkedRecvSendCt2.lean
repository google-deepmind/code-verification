/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Loop
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Tail
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Verification (`ChunkedRecvSendCt2`)

Proves `0-sorry` `ct1_sent_ek_recv_send_ct2_ok` (`AbiCallOk`) for
`spqr::v1::unchunked::send_ct::Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_add
  sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  word128OfBytesLE_append_leBytes128_sixteen
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem spqrAuthApi
  flipEndiannessOfEncapsulationStateBytes issue1275NeedsFlip
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (ptsTo_128_split_add)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentEkReceivedOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  optAllocPhysCost
  ct1SentEkRecvSendCt2Atom ctLabelAtom ctLabelAtom_bytes
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  mlKemEncaps2CallSpec_frameX16 mlKemEncaps2CallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (ct1SentEkRecvSendCt2Spec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  SendCt2OkInv send_ct2_ok_inv maxAllocPhysBound mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Loop (issue1275_phase_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve (
  ptsToU64_pair_eq_128 vec_buf_expose
  sp_frame_slot_bnd ct1_reserve_phase_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue (
  bind_ptr ptsTo_pair64_off_eq ptsToU64_pair_off_eq ptsTo_128_join_from_stp4
  reaches_forget_at reaches_forget_u64_at
  uninit_128_as_4x32 uninit_frame_0x150 cs_simd_chain4
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Tail (reaches_bind_regs send_ct2_tail_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  mlKemEncaps2CallSpec_frameX16 mlKemEncaps2CallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_sixteen

/-! ## 1. Heap & Stack Resource Budgets -/

/-- Physical memory budget for `Ct1SentEkReceived::send_ct2`. -/
@[expose] def sendCt2PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ct1Len : Nat) : Nat :=
  mallocPhysCost 2080 +
    mallocPhysCost 128 +
    maxAllocPhysBound (2 * (ct1Len + 128)) +
    optAllocPhysCost (ct1Len + 171) +
    deps.hmacPhysNeed

/-- Virtual-address slot budget for `Ct1SentEkReceived::send_ct2`. -/
@[expose] def sendCt2SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  132 + deps.hmacSlotsNeed

/-- Stack budget (`0x150` frame plus maximum callee stack requirement) for `send_ct2`. -/
@[expose] def sendCt2StackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x150 + max (112 + deps.allocSN)
    (max (112 + deps.reallocSN)
      (max deps.deallocSN
        (max deps.encaps2SN
          (max deps.concat3SN deps.hmacSN))))

/-! ## 2. Register Helper -/

private theorem regs_cs_all_eq (r : MachineRegs)
    (v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 vsp : BitVec 64)
    (h19 : r.x19 = v19) (h20 : r.x20 = v20) (h21 : r.x21 = v21) (h22 : r.x22 = v22)
    (h23 : r.x23 = v23) (h24 : r.x24 = v24) (h25 : r.x25 = v25) (h26 : r.x26 = v26)
    (h27 : r.x27 = v27) (h28 : r.x28 = v28) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
      x19 := v19, x20 := v20, x21 := v21, x22 := v22, x23 := v23, x24 := v24,
      x25 := v25, x26 := v26, x27 := v27, x28 := v28, x29 := v29, sp := vsp } := by
  cases r
  dsimp only at h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp
  subst h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hsp
  rfl

private theorem cs_patch_from_rb {rb rb_p5c t rb1 : MachineRegs}
    (v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 vsp : BitVec 64)
    (hr : rb_p5c = t)
    (hgpr : t.x19 = v19 ∧ t.x20 = v20 ∧ t.x23 = v23 ∧ t.x24 = v24 ∧
      t.x25 = v25 ∧ t.x26 = v26 ∧ t.x28 = v28 ∧ t.x29 = v29 ∧ t.sp = vsp)
    (hsimd : t.simd.v8 = rb.simd.v8 ∧ t.simd.v9 = rb.simd.v9 ∧
      t.simd.v10 = rb.simd.v10 ∧ t.simd.v11 = rb.simd.v11 ∧
      t.simd.v12 = rb.simd.v12 ∧ t.simd.v13 = rb.simd.v13 ∧
      t.simd.v14 = rb.simd.v14 ∧ t.simd.v15 = rb.simd.v15)
    (hcs1 : CalleeSavedPreserved { rb_p5c with x21 := v21, x22 := v22, x27 := v27 } rb1) :
    CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := v21, x22 := v22, x23 := v23, x24 := v24,
        x25 := v25, x26 := v26, x27 := v27, x28 := v28, x29 := v29, sp := vsp } rb1 := by
  subst hr
  rcases hgpr with ⟨e19, e20, e23, e24, e25, e26, e28, e29, esp⟩
  rcases hsimd with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hcs1.x19_eq.trans e19, hcs1.x20_eq.trans e20, hcs1.x21_eq, hcs1.x22_eq,
    hcs1.x23_eq.trans e23, hcs1.x24_eq.trans e24, hcs1.x25_eq.trans e25, hcs1.x26_eq.trans e26,
    hcs1.x27_eq, hcs1.x28_eq.trans e28, hcs1.x29_eq.trans e29, hcs1.sp_eq.trans esp,
    hcs1.d8_eq.trans (congrArg (·.truncate 64) d8),
    hcs1.d9_eq.trans (congrArg (·.truncate 64) d9),
    hcs1.d10_eq.trans (congrArg (·.truncate 64) d10),
    hcs1.d11_eq.trans (congrArg (·.truncate 64) d11),
    hcs1.d12_eq.trans (congrArg (·.truncate 64) d12),
    hcs1.d13_eq.trans (congrArg (·.truncate 64) d13),
    hcs1.d14_eq.trans (congrArg (·.truncate 64) d14),
    hcs1.d15_eq.trans (congrArg (·.truncate 64) d15)⟩

private theorem cs_simd_chain5 {rb r0 a1 a2 b2 a3 b3 a4 b4 a5 b5 rb2 t5 : MachineRegs}
    (v19 v20 v23 v24 v25 v26 v28 v29 vsp : BitVec 64)
    (hr : rb2 = t5)
    (h1 : CalleeSavedPreserved r0 a1) (hd0 : r0.simd = rb.simd)
    (h2 : CalleeSavedPreserved a2 b2)
    (h3 : CalleeSavedPreserved a3 b3)
    (h4 : CalleeSavedPreserved a4 b4)
    (h5 : CalleeSavedPreserved a5 b5)
    (hd12 : a2.simd = a1.simd) (hd23 : a3.simd = b2.simd) (hd34 : a4.simd = b3.simd)
    (hd45 : a5.simd.v8 = b4.simd.v8 ∧ a5.simd.v9 = b4.simd.v9 ∧ a5.simd.v10 = b4.simd.v10 ∧
      a5.simd.v11 = b4.simd.v11 ∧ a5.simd.v12 = b4.simd.v12 ∧ a5.simd.v13 = b4.simd.v13 ∧
      a5.simd.v14 = b4.simd.v14 ∧ a5.simd.v15 = b4.simd.v15)
    (hdt5 : t5.simd = b5.simd)
    (hgpr5 : t5.x19 = v19 ∧ t5.x20 = v20 ∧ t5.x23 = v23 ∧ t5.x24 = v24 ∧
      t5.x25 = v25 ∧ t5.x26 = v26 ∧ t5.x28 = v28 ∧ t5.x29 = v29 ∧ t5.sp = vsp) :
    CalleeSavedPreserved
      { rb with
        x19 := v19, x20 := v20, x21 := rb2.x21, x22 := rb2.x22,
        x23 := v23, x24 := v24, x25 := v25, x26 := v26,
        x27 := rb2.x27, x28 := v28, x29 := v29, sp := vsp } rb2 := by
  have hs : rb2.simd = b5.simd := (congrArg MachineRegs.simd hr).trans hdt5
  rcases hd45 with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases hgpr5 with ⟨e19, e20, e23, e24, e25, e26, e28, e29, esp⟩
  have c : ∀ (f : Carbon.SimdRegs → BitVec 128),
      (f b5.simd).truncate 64 = (f a5.simd).truncate 64 →
      f a5.simd = f b4.simd →
      (f b4.simd).truncate 64 = (f a4.simd).truncate 64 →
      (f b3.simd).truncate 64 = (f a3.simd).truncate 64 →
      (f b2.simd).truncate 64 = (f a2.simd).truncate 64 →
      (f a1.simd).truncate 64 = (f r0.simd).truncate 64 →
      (f rb2.simd).truncate 64 = (f rb.simd).truncate 64 := by
    intro f e5 e45 e4 e3 e2 e1
    rw [hs, e5, e45, e4, hd34, e3, hd23, e2, hd12, e1, hd0]
  exact ⟨(congrArg MachineRegs.x19 hr).trans e19,
    (congrArg MachineRegs.x20 hr).trans e20, rfl, rfl,
    (congrArg MachineRegs.x23 hr).trans e23,
    (congrArg MachineRegs.x24 hr).trans e24,
    (congrArg MachineRegs.x25 hr).trans e25,
    (congrArg MachineRegs.x26 hr).trans e26,
    rfl,
    (congrArg MachineRegs.x28 hr).trans e28,
    (congrArg MachineRegs.x29 hr).trans e29,
    (congrArg MachineRegs.sp hr).trans esp,
    c (·.v8) h5.d8_eq d8 h4.d8_eq h3.d8_eq h2.d8_eq h1.d8_eq,
    c (·.v9) h5.d9_eq d9 h4.d9_eq h3.d9_eq h2.d9_eq h1.d9_eq,
    c (·.v10) h5.d10_eq d10 h4.d10_eq h3.d10_eq h2.d10_eq h1.d10_eq,
    c (·.v11) h5.d11_eq d11 h4.d11_eq h3.d11_eq h2.d11_eq h1.d11_eq,
    c (·.v12) h5.d12_eq d12 h4.d12_eq h3.d12_eq h2.d12_eq h1.d12_eq,
    c (·.v13) h5.d13_eq d13 h4.d13_eq h3.d13_eq h2.d13_eq h1.d13_eq,
    c (·.v14) h5.d14_eq d14 h4.d14_eq h3.d14_eq h2.d14_eq h1.d14_eq,
    c (·.v15) h5.d15_eq d15 h4.d15_eq h3.d15_eq h2.d15_eq h1.d15_eq⟩

/-! ## 3. Main Theorem: `ct1_sent_ek_recv_send_ct2_ok` -/

set_option maxHeartbeats 400000 in
theorem ct1_sent_ek_recv_send_ct2_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
      (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
        (LogFilterOff pl dqLog logVal) pa sa
        (sendCt2PhysNeed deps self.ct1.length)
        (sendCt2SlotsNeed deps)
        (sendCt2StackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hcode_ro1 :
      (ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcode_ro3 :
      (ctx ∗ ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hro_ctLabel : ctx ⊢ RODataAtomLoaded ctLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have _hven268 := hpl.ven_send_ct2 0x268 (by decide)
  have _hven26c := hpl.ven_send_ct2 0x26c (by decide)
  have _hven278 := hpl.ven_send_ct2 0x278 (by decide)
  have _hven2b4 := hpl.ven_send_ct2 0x2b4 (by decide)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ct1SentEkRecvSendCt2Spec]
  have hctx_ro : ctx ⊢ ctx ∗
      (⌜(pl.atomAddr ctLabelAtom.id).toNat % 1 = 0 ∧
          (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) := by
    refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono Entails.rfl ?_)
    have hro := roDataAtomLoaded_ptsTo_bounds (atom := ctLabelAtom) (pl := pl)
    rw [ctLabelAtom_bytes] at hro
    exact Entails.trans hro_ctLabel hro
  refine Reaches.mono_pre (sepConj_mono hctx_ro Entails.rfl) ?_
  sym_open_inv [UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn, SpqrByteVecOwn, LogFilterOff] as
    ⟨rkCap, rkPtr, mkCap, mkPtr, esCap, esPtr, ekCap, ekPtr, ct1Cap, ct1Ptr,
     _, hct_bnd48,
     hx0, hx1, hsend, _hout_al, hout_bnd, _hself_al, _hself_bnd, hpa, hsa,
     _, _,
     _, hrk_le, hrk_lt, hrk_nz, hrk_bnd,
     _, hmk_le, hmk_lt, hmk_nz, hmk_bnd,
     _, hes_le, hes_lt, hes_nz, hes_bnd,
     _, hek_le, hek_lt, hek_nz, hek_bnd,
     _, hct1_le, hct1_lt, hct1_nz, hct1_bnd,
     hlog_le⟩
  have hpair_assoc : ∀ (p v0 v1 : BitVec 64) (R : SepProp),
      (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ R) =
        (ptsTo p .full (leBytes128 (v1 ++ v0)) ∗ R) := by
    intro p v0 v1 R; rw [← Carbon.sepConj_assoc, ptsToU64_pair_eq_128]
  have ha20 : (selfPtr + 24#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (selfPtr + 24#64) + 16#64 = selfPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have ha38 : (selfPtr + 0x30#64) + 8#64 = selfPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (selfPtr + 0x30#64) + 16#64 = selfPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  have ha50 : (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha58 : (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  have ha70 : (selfPtr + 0x60#64) + 16#64 = selfPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  have ha18 : selfPtr + 24#64 = (selfPtr + 0x10#64) + 8#64 := by simp [BitVec.add_assoc]
  have hct1_if :
      (if ct1Cap = 0 then emp
       else ptsTo ct1Ptr .full self.ct1 ∗
         (if (.full : Dfrac) = .full then
           ptsToUninit (ct1Ptr + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
             m.Block ct1Ptr ct1Cap
          else emp)) =
      (if ct1Cap = 0 then emp
       else ptsTo ct1Ptr .full self.ct1 ∗
         ptsToUninit (ct1Ptr + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
         m.Block ct1Ptr ct1Cap) := by simp
  have hswap_mid : ∀ (A B C D : SepProp), (A ∗ B ∗ C ∗ D) = (B ∗ (A ∗ C) ∗ D) := by
    intro A B C D; rw [Carbon.sepConj_left_comm A B, ← Carbon.sepConj_assoc A C D]
  rw [vec_buf_expose m.Block mkPtr mkCap self.auth.macKey hmk_le, hct1_if,
      ha20, ha28, ha38, ha40, ha50, ha58, ha70,
      hpair_assoc selfPtr, hpair_assoc (selfPtr + 0x60#64),
      show selfPtr + 16#64 = selfPtr + 0x10#64 from rfl, ha18,
      hswap_mid (ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 self.auth.rootKey.length)),
      ptsToU64_pair_eq_128 (selfPtr + 0x10#64)]
  subst hx0 hx1
  rcases send_ct2_ok_inv hsend with ⟨inv⟩
  let esVec := SendCt2OkInv.esVec inv
  let ekVec := SendCt2OkInv.ekVec inv
  have hes_len : self.es.length = 2080 := SendCt2OkInv.es_len inv
  have hek_len : self.ek.length = 1152 := SendCt2OkInv.ek_len inv
  have hesVec_eq := SendCt2OkInv.esVec_eq inv
  have hekVec_eq := SendCt2OkInv.ekVec_eq inv
  have hmacKey_lt := SendCt2OkInv.macKey_lt inv
  have hmacData_lt := SendCt2OkInv.macData_lt inv
  have hres_eq := SendCt2OkInv.res_eq inv
  have hes_cap_nz : esCap ≠ 0 := by omega
  have hek_cap_nz : ekCap ≠ 0 := by omega
  have hes_if :
      (if esCap = 0 then emp
       else ptsToUninit (esPtr + BitVec.ofNat 64 self.es.length) (esCap - self.es.length) ∗
         m.Block esPtr esCap) =
      (ptsToUninit (esPtr + BitVec.ofNat 64 self.es.length) (esCap - self.es.length) ∗
       m.Block esPtr esCap) := by simp [hes_cap_nz]
  have hek_if :
      (if ekCap = 0 then emp
       else ptsToUninit (ekPtr + BitVec.ofNat 64 self.ek.length) (ekCap - self.ek.length) ∗
         m.Block ekPtr ekCap) =
      (ptsToUninit (ekPtr + BitVec.ofNat 64 self.ek.length) (ekCap - self.ek.length) ∗
       m.Block ekPtr ekCap) := by simp [hek_cap_nz]
  rw [vec_buf_expose m.Block esPtr esCap self.es hes_le, hes_if,
      vec_buf_expose m.Block ekPtr ekCap self.ek hek_le, hek_if,
      hes_len, hek_len]
  set ct2 := (K.encaps2 esVec ekVec).toList
  have hct2_len : ct2.length = 128 := (K.encaps2 esVec ekVec).2
  have hct_lbl_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe_ep_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  set ctMacData := Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)
  have hmacData_len : ctMacData.length = self.ct1.length + 171 := by
    dsimp only [ctMacData]
    simp only [List.length_append, hct_lbl_len, hbe_ep_len, hct2_len]; omega
  have htot_lt_u32 : self.ct1.length + 171 < 2 ^ 32 := by
    omega
  have hct1_128_u32 : self.ct1.length + 128 < 2 ^ 32 := by omega
  have hes_2080_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64 := by omega
  have hek_1152_bnd : ekPtr.toNat + 1152 ≤ 2 ^ 64 := by omega
  have hct_lbl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64 := by omega
  -- Stack allocation (`0x150 = 336` B) & prologue (`+0x00..+0x5c`)
  dsimp only [sendCt2StackNeed]
  sym_stack_alloc 0x150
  set stackRest := max (112 + deps.allocSN)
    (max (112 + deps.reallocSN)
      (max deps.deallocSN
        (max deps.encaps2SN
          (max deps.concat3SN deps.hmacSN))))
  rw [Nat.add_sub_cancel_left]
  have hfp_align : (rb.sp - 0x150#64).toNat % 16 = 0 := by
    have hlt := rb.sp.isLt
    have hsub : (rb.sp - 0x150#64).toNat = rb.sp.toNat - 0x150 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
    omega
  obtain ⟨hfp20_bnd, _⟩ := sp_frame_slot_bnd (off := 0x20) (sz := 24) hsp hsp_bound (by decide) (by decide)
  obtain ⟨hfp40_128_bnd, hfp40_al⟩ := sp_frame_slot_bnd (off := 0x40) (sz := 128) hsp hsp_bound (by decide) (by decide)
  obtain ⟨hfpc0_bnd, _⟩ := sp_frame_slot_bnd (off := 0xc0) (sz := 24) hsp hsp_bound (by decide) (by decide)
  obtain ⟨hfpd8_bnd, _⟩ := sp_frame_slot_bnd (off := 0xd8) (sz := 8) hsp hsp_bound (by decide) (by decide)
  change ((rb.sp - 0x150#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 at hfp20_bnd
  change ((rb.sp - 0x150#64) + 0x40#64).toNat + 128 ≤ 2 ^ 64 at hfp40_128_bnd
  change ((rb.sp - 0x150#64) + 0x40#64).toNat % 8 = 0 at hfp40_al
  change ((rb.sp - 0x150#64) + 0xc0#64).toNat + 24 ≤ 2 ^ 64 at hfpc0_bnd
  change ((rb.sp - 0x150#64) + 0xd8#64).toNat + 8 ≤ 2 ^ 64 at hfpd8_bnd
  sym_block to 0x04
  generalize hfp_eq : rb.sp - 0x150#64 = fp at hfp_align hfp20_bnd hfp40_128_bnd hfp40_al hfpc0_bnd hfpd8_bnd ⊢
  rw [uninit_frame_0x150 fp]
  sym_block to 0x5c
  rw [ptsTo_pair64_off_eq fp 0x08#64 0x10#64 rfl,
      ptsTo_pair64_off_eq fp 0xf0#64 0xf8#64 rfl,
      ptsTo_pair64_off_eq fp 0x100#64 0x108#64 rfl,
      ptsTo_pair64_off_eq fp 0x110#64 0x118#64 rfl,
      ptsTo_pair64_off_eq fp 0x120#64 0x128#64 rfl,
      ptsTo_pair64_off_eq fp 0x130#64 0x138#64 rfl,
      ptsTo_pair64_off_eq fp 0x140#64 0x148#64 rfl,
      ← ptsToU64_pair_off_eq fp 0x20#64 0x28#64 rfl,
      show ptsTo (fp + 0x18#64) .full (leBytes64 self.epoch) =
        ptsToU64 (fp + 0x18#64) .full self.epoch from rfl,
      show ptsTo (fp + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 self.ct1.length)) =
        ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) from rfl,
      show ptsTo (fp + 0x40#64) .full (leBytes64 2080#64) =
        ptsToU64 (fp + 0x40#64) .full 2080#64 from rfl]
  -- Unify `needsFlip = true` and `needsFlip = false` at `+0x250`
  set needsFlip := issue1275NeedsFlip ((self.es.drop 1536).take 512)
  set pa1 := pa - mallocPhysCost 2080
  set sa1 := sa - 32
  have hpa_init : mallocPhysCost 2080 ≤ pa := by unfold sendCt2PhysNeed at hpa; omega
  have hsa_init : mallocSlotsCost 2080 ≤ sa := by
    have := mallocSlotsCost_le_32 2080; unfold sendCt2SlotsNeed at hsa; omega
  let commonFrame : SepProp :=
    ptsToUninit fp 8 ∗
    ptsToU64 (fp + 0x08#64) .full (BitVec.ofNat 64 esCap) ∗
    ptsToU64 (fp + 0x10#64) .full (BitVec.ofNat 64 ekCap) ∗
    ptsToU64 (fp + 0x18#64) .full self.epoch ∗
    ptsToUninit (fp + 0x38#64) 8 ∗
    ptsToU64 (fp + 0xf0#64) .full rb.x29 ∗
    ptsToU64 (fp + 0xf8#64) .full rb.x30 ∗
    ptsToU64 (fp + 0x100#64) .full rb.x28 ∗
    ptsToU64 (fp + 0x108#64) .full rb.x27 ∗
    ptsToU64 (fp + 0x110#64) .full rb.x26 ∗
    ptsToU64 (fp + 0x118#64) .full rb.x25 ∗
    ptsToU64 (fp + 0x120#64) .full rb.x24 ∗
    ptsToU64 (fp + 0x128#64) .full rb.x23 ∗
    ptsToU64 (fp + 0x130#64) .full rb.x22 ∗
    ptsToU64 (fp + 0x138#64) .full rb.x21 ∗
    ptsToU64 (fp + 0x140#64) .full rb.x20 ∗
    ptsToU64 (fp + 0x148#64) .full rb.x19 ∗
    ptsToUninit rb.x0 0x68 ∗
    ptsTo rb.x1 .full (leBytes128 (rkPtr ++ BitVec.ofNat 64 rkCap)) ∗
    ptsTo (rb.x1 + 0x10#64) .full
      (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
    ptsToU64 (rb.x1 + 0x20#64) .full mkPtr ∗
    ptsToU64 (rb.x1 + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
    ptsToU64 (rb.x1 + 0x30#64) .full (BitVec.ofNat 64 esCap) ∗
    ptsToU64 (rb.x1 + 0x38#64) .full esPtr ∗
    ptsToU64 (rb.x1 + 0x40#64) .full 2080#64 ∗
    ptsToU64 (rb.x1 + 0x48#64) .full (BitVec.ofNat 64 ekCap) ∗
    ptsToU64 (rb.x1 + 0x50#64) .full ekPtr ∗
    ptsToU64 (rb.x1 + 0x58#64) .full 1152#64 ∗
    ptsTo (rb.x1 + 0x60#64) .full (leBytes128 (ct1Ptr ++ BitVec.ofNat 64 ct1Cap)) ∗
    ptsToU64 (rb.x1 + 0x70#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
    ptsToU64 (rb.x1 + 0x78#64) .full self.epoch ∗
    (if rkCap = 0 then emp
     else ptsTo rkPtr .full self.auth.rootKey ∗
       (if (.full : Dfrac) = .full then
         ptsToUninit (rkPtr + BitVec.ofNat 64 self.auth.rootKey.length)
           (rkCap - self.auth.rootKey.length) ∗ m.Block rkPtr rkCap
        else emp)) ∗
    ptsTo mkPtr .full self.auth.macKey ∗
    (if mkCap = 0 then emp
     else ptsToUninit (mkPtr + BitVec.ofNat 64 self.auth.macKey.length)
         (mkCap - self.auth.macKey.length) ∗ m.Block mkPtr mkCap) ∗
    ptsToUninit (esPtr + 2080#64) (esCap - 2080) ∗ m.Block esPtr esCap ∗
    ptsToUninit (ekPtr + 1152#64) (ekCap - 1152) ∗ m.Block ekPtr ekCap
  suffices hcont250 :
      ∀ (rb1 : MachineRegs) (esWorkPtr : BitVec 64),
        esWorkPtr.toNat + 2080 ≤ 2 ^ 64 →
        (needsFlip = true → esWorkPtr ≠ 0#64) →
        (needsFlip = false → esWorkPtr = esPtr) →
        CalleeSavedPreserved
          { rb with
            x19 := esPtr, x20 := ekPtr,
            x21 := if needsFlip then 1#64 else 0#64,
            x22 := esWorkPtr, x23 := rb.x0, x24 := rb.x1,
            x25 := mkPtr, x26 := BitVec.ofNat 64 self.auth.macKey.length,
            x27 := if needsFlip then 2080#64 else 0xffffffffffffffff#64,
            x28 := 1152#64, x29 := fp + 0xf0#64, sp := fp } rb1 →
        Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x250#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow fp stackRest ∗
            ptsTo esWorkPtr .full esVec.toList ∗
            ptsTo ekPtr .full ekVec.toList ∗
            (if needsFlip then ptsTo esPtr .full self.es ∗ m.Block esWorkPtr 2080 else emp) ∗
            m.Heap pa1 sa1 ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
            ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
            ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap) ∗
            ptsToU64 (fp + 0x28#64) .full ct1Ptr ∗
            ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
            ptsToU64 (fp + 0x40#64) .full 2080#64 ∗
            ptsToUninit (fp + 0x48#64) 168 ∗
            (if ct1Cap = 0 then emp
             else ptsTo ct1Ptr .full self.ct1 ∗
               ptsToUninit (ct1Ptr + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
               m.Block ct1Ptr ct1Cap) ∗
            commonFrame) _ by
    apply reaches_bind_regs; intro rb_p5c hrb_p5c
    refine Reaches.mono_pre ?_
      (issue1275_phase_ok hpl hcode deps esPtr self.es dqLog logVal hlog_le pa sa stackRest rb_p5c
        (ptsTo ekPtr .full self.ek ∗
          ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
          ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (fp + 0x28#64) .full ct1Ptr ∗
          ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToU64 (fp + 0x40#64) .full 2080#64 ∗
          ptsToUninit (fp + 0x48#64) 168 ∗
          (if ct1Cap = 0 then emp
           else ptsTo ct1Ptr .full self.ct1 ∗
             ptsToUninit (ct1Ptr + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
             m.Block ct1Ptr ct1Cap) ∗
          commonFrame)
        hes_len hes_2080_bnd
        (by rw [(congrArg MachineRegs.sp hrb_p5c : rb_p5c.sp = fp)]; exact hfp_align)
        (by dsimp [stackRest]; omega) hpa_init hsa_init
        (congrArg MachineRegs.x19 hrb_p5c)
        (fun htr rb1 esWorkPtr hnz hbnd hcs1 => ?_)
        (fun hfl rb1 hcs1 => ?_))
    · rw [(congrArg MachineRegs.sp hrb_p5c : rb_p5c.sp = fp)]
      dsimp only [commonFrame]
      sep_perm
    · have hnf_eq : needsFlip = true := htr
      have hesV : esVec.toList = flipEndiannessOfEncapsulationStateBytes self.es := by
        rw [hesVec_eq]; simp [needsFlip, htr]
      have hheap_sub : m.Heap (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) ⊢
          m.Heap pa1 sa1 := by
        have := mallocSlotsCost_le_32 2080
        exact m.Heap_mono (Nat.le_refl _) (by dsimp [sa1]; omega)
      have hcs1' : CalleeSavedPreserved
          { rb with
            x19 := esPtr, x20 := ekPtr, x21 := 1#64, x22 := esWorkPtr,
            x23 := rb.x0, x24 := rb.x1, x25 := mkPtr,
            x26 := BitVec.ofNat 64 self.auth.macKey.length,
            x27 := 2080#64, x28 := 1152#64, x29 := fp + 0xf0#64, sp := fp } rb1 :=
        cs_patch_from_rb esPtr ekPtr 1#64 esWorkPtr rb.x0 rb.x1 mkPtr
          (BitVec.ofNat 64 self.auth.macKey.length) 2080#64 1152#64 (fp + 0xf0#64) fp
          hrb_p5c ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs1
      refine Reaches.mono_pre ?_
        (hcont250 rb1 esWorkPtr hbnd (fun _ => hnz) (by simp [hnf_eq]) (by rw [hnf_eq]; exact hcs1'))
      rw [(congrArg MachineRegs.sp hrb_p5c : rb_p5c.sp = fp), hnf_eq, hesV, hekVec_eq]
      simp only [↓reduceIte]
      sep_rw [hheap_sub]
      sep_perm
    · have hnf_eq : needsFlip = false := hfl
      have hesV : esVec.toList = self.es := by
        rw [hesVec_eq]; simp [needsFlip, hfl]
      have hheap_sub : m.Heap pa sa ⊢ m.Heap pa1 sa1 :=
        m.Heap_mono (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
      have hcs1' : CalleeSavedPreserved
          { rb with
            x19 := esPtr, x20 := ekPtr, x21 := 0#64, x22 := esPtr,
            x23 := rb.x0, x24 := rb.x1, x25 := mkPtr,
            x26 := BitVec.ofNat 64 self.auth.macKey.length,
            x27 := 0xffffffffffffffff#64, x28 := 1152#64, x29 := fp + 0xf0#64, sp := fp } rb1 :=
        cs_patch_from_rb esPtr ekPtr 0#64 esPtr rb.x0 rb.x1 mkPtr
          (BitVec.ofNat 64 self.auth.macKey.length) 0xffffffffffffffff#64 1152#64 (fp + 0xf0#64) fp
          hrb_p5c ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs1
      refine Reaches.mono_pre ?_
        (hcont250 rb1 esPtr hes_2080_bnd (by simp [hnf_eq]) (fun _ => rfl) (by rw [hnf_eq]; exact hcs1'))
      rw [(congrArg MachineRegs.sp hrb_p5c : rb_p5c.sp = fp), hnf_eq, hesV, hekVec_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      sep_rw [hheap_sub]
      sep_perm
  -- Proof of `hcont250` (`+0x250..+0x3ec`)
  intro rb1 esWorkPtr hesW_bnd hesW_nz hesW_eq hcs1
  rw [regs_cs_all_eq rb1 esPtr ekPtr (if needsFlip then 1#64 else 0#64) esWorkPtr rb.x0 rb.x1
    mkPtr (BitVec.ofNat 64 self.auth.macKey.length)
    (if needsFlip then 2080#64 else 0xffffffffffffffff#64) 1152#64 (fp + 0xf0#64) fp
    hcs1.x19_eq hcs1.x20_eq hcs1.x21_eq hcs1.x22_eq
    hcs1.x23_eq hcs1.x24_eq hcs1.x25_eq hcs1.x26_eq
    hcs1.x27_eq hcs1.x28_eq hcs1.x29_eq hcs1.sp_eq]
  sym_steps
  sym_branch hcbz_ek
  · exfalso; simp at hcbz_ek; exact hek_nz hcbz_ek
  · sym_block to 0x268
    -- Forget `fp + 0x40` (`8` B) and merge with `fp + 0x48` (`120` B) -> `ptsToUninit (fp + 0x40#64) 128`
    refine reaches_forget_u64_at (fp + 0x40#64) 2080#64 (by sep_cancel; exact Entails.rfl) ?_
    have huninit_40_split :
        (ptsToUninit (fp + 0x40#64) 8 ∗ ptsToUninit (fp + 0x48#64) 168) =
          (ptsToUninit (fp + 0x40#64) 128 ∗ ptsToUninit (fp + 0xc0#64) 48) := by
      have ha48 : fp + 0x48#64 = (fp + 0x40#64) + 8#64 := by bv_omega
      have hac0 : (fp + 0x48#64) + 120#64 = fp + 0xc0#64 := by bv_omega
      have h168 : ptsToUninit (fp + 0x48#64) 168 =
          (ptsToUninit ((fp + 0x40#64) + 8#64) 120 ∗ ptsToUninit (fp + 0xc0#64) 48) := by
        rw [show (168 : Nat) = 120 + 48 from rfl, ptsToUninit_add (by decide), hac0, ha48]
      rw [h168, ← Carbon.sepConj_assoc, ← ptsToUninit_add (by decide)]
    sep_rw [huninit_40_split]
    -- `+0x268: bl extMlKemEncaps2Sym`
    have hstk_enc : deps.encaps2SN ≤ stackRest := by dsimp [stackRest]; omega
    have hcall_enc := deps.encaps2_ok esWorkPtr ekPtr (fp + 0x40#64) .full .full esVec ekVec
    sym_call hcall_enc
    have hcs_enc := ‹CalleeSavedPreserved _ _›
    -- `+0x26c: bl shim; +0x270..+0x278: bl __rust_alloc(128, 1)`
    sym_call deps.shim_ok
    have hcs_shim2 := ‹CalleeSavedPreserved _ _›
    sym_block to 0x278
    have hw128 : BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 := rfl
    have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    rw [hw128, hw1]
    have hstk_alloc : deps.allocSN ≤ stackRest := by dsimp [stackRest]; omega
    have h128_max : (128#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ := by
      unfold MAX_MALLOC_REQ; decide
    have hpa_128 : mallocPhysCost (128#64 : BitVec 64).toNat ≤ pa1 := by
      change mallocPhysCost 128 ≤ pa1; dsimp [pa1]; unfold sendCt2PhysNeed at hpa; omega
    have hsa_128 : mallocSlotsCost (128#64 : BitVec 64).toNat ≤ sa1 := by
      change mallocSlotsCost 128 ≤ sa1
      have := mallocSlotsCost_le_32 128; dsimp [sa1]; unfold sendCt2SlotsNeed at hsa; omega
    have hcall_ct2 := deps.alloc_ok pa1 sa1
    sym_call hcall_ct2
    have hcs_ct2 := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨ct2Nz, _, _, hct2_bnd0⟩
    sym_branch hcbz_ct2
    · exfalso; simp at hcbz_ct2; exact ct2Nz hcbz_ct2
    · -- `+0x280..+0x2a0`: copy `128`-B `ct2` from `fp + 0x40` to `ct2Ptr`, setting `x28 := ct2Ptr`
      have hct2_stack_split := ptsTo_128_split_add fp 0x40#64 hct2_len
      rw [hct2_stack_split]
      refine bind_ptr ct2Nz fun ct2Ptr hct2_ptr_eq => ?_
      rw [← hct2_ptr_eq] at ct2Nz hct2_bnd0 ⊢
      have hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64 := by omega
      rw [uninit_128_as_4x32 ct2Ptr]
      sym_block to 0x2a4
      sep_rw [ptsTo_128_join_from_stp4 ct2Ptr hct2_len, Entails.of_eq hct2_stack_split.symm]
      set pa2 := pa1 - mallocPhysCost 128
      set sa2 := sa1 - 32
      have hheap2 : m.Heap (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128) ⊢
          m.Heap pa2 sa2 := by
        have := mallocSlotsCost_le_32 128
        exact m.Heap_mono (Nat.le_refl _) (by dsimp [sa2]; omega)
      sep_rw [hheap2]
      rw [hekVec_eq]
      -- `+0x2a4..+0x2b8`: unify `needsFlip = false` and `needsFlip = true` at `+0x2b8`
      suffices hcont2b8 :
          ∀ rb2 : MachineRegs,
            CalleeSavedPreserved
              { rb with
                x19 := esPtr, x20 := ekPtr, x21 := rb2.x21, x22 := rb2.x22,
                x23 := rb.x0, x24 := rb.x1,
                x25 := mkPtr, x26 := BitVec.ofNat 64 self.auth.macKey.length,
                x27 := rb2.x27, x28 := ct2Ptr, x29 := fp + 0xf0#64, sp := fp } rb2 →
            Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x2b8#64)
              (ctx ∗ regsOwn rb2 ∗ StackBelow fp stackRest ∗
                ptsTo esPtr .full self.es ∗
                ptsTo ekPtr .full self.ek ∗
                ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
                ptsTo (fp + 0x40#64) .full ct2 ∗
                ptsToUninit (fp + 0xc0#64) 48 ∗
                m.Heap pa2 sa2 ∗
                ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
                ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap) ∗
                ptsToU64 (fp + 0x28#64) .full ct1Ptr ∗
                ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
                (if ct1Cap = 0 then emp
                 else ptsTo ct1Ptr .full self.ct1 ∗
                   ptsToUninit (ct1Ptr + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
                   m.Block ct1Ptr ct1Cap) ∗
                commonFrame) _ by
        cases hnf : needsFlip
        · -- `needsFlip = false`: `w21 = 0`, `cbz w21, 0x2b8` jumps directly!
          have hes_eq_ptr := hesW_eq hnf
          have hesV_eq : esVec.toList = self.es := by
            rw [hesVec_eq]; simp [needsFlip, hnf]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hcs1 ⊢
          sym_block to 0x2b8
          apply reaches_bind_regs; intro rb2 hrb2
          have hcs2 := cs_simd_chain4 hrb2 hcs1 hcs_enc hcs_shim2 hcs_ct2 rfl rfl rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by constructor <;> rfl)
          have hx28_rb2 : rb2.x28 = ct2Ptr := congrArg MachineRegs.x28 hrb2
          rw [hx28_rb2] at hcs2
          refine Reaches.mono_pre ?_ (hcont2b8 rb2 hcs2)
          rw [hes_eq_ptr, hesV_eq]; sep_perm
        · -- `needsFlip = true`: `w21 = 1`, calls `dealloc(esWorkPtr, 2080, 1)` at `+0x2b4`!
          have hesW_ne := hesW_nz hnf
          simp only [hnf, ↓reduceIte] at hcs1 ⊢
          sym_block to 0x2b4
          refine reaches_forget_at (bs := esVec.toList) esWorkPtr 2080 (by sep_cancel; exact Entails.rfl) esVec.2 ?_
          have hstk_dealloc : deps.deallocSN ≤ stackRest := by dsimp [stackRest]; omega
          have hcall_free_esW := deps.dealloc_no_refund_ok esWorkPtr 2080 pa2 sa2
          sym_call hcall_free_esW
          have hcs_free_esW := ‹CalleeSavedPreserved _ _›
          apply reaches_bind_regs; intro rb2 hrb2
          have hcs2 := cs_simd_chain5 (rb := rb) esPtr ekPtr rb.x0 rb.x1 mkPtr
            (BitVec.ofNat 64 self.auth.macKey.length) ct2Ptr (fp + 0xf0#64) fp
            hrb2 hcs1 rfl hcs_enc hcs_shim2 hcs_ct2 hcs_free_esW rfl rfl rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine Reaches.mono_pre ?_ (hcont2b8 rb2 hcs2)
          sep_perm
      -- Proof of `hcont2b8` (`+0x2b8..+0x3ec`): `ct1_reserve_phase_ok` -> `send_ct2_tail_ok`
      intro rb2 hcs2
      have hpa_res : maxAllocPhysBound (2 * (self.ct1.length + 128)) ≤ pa2 := by
        dsimp [pa2, pa1]; unfold sendCt2PhysNeed at hpa; omega
      have hsa_res : 36 ≤ sa2 := by
        dsimp [sa2, sa1]; unfold sendCt2SlotsNeed at hsa; omega
      refine Reaches.mono_pre ?_
        (ct1_reserve_phase_ok hpl hctx hcode deps fp ct1Ptr ct1Cap self.ct1 pa2 sa2 stackRest rb2
          (ptsTo esPtr .full self.es ∗
            ptsTo ekPtr .full self.ek ∗
            ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
            ptsTo (fp + 0x40#64) .full ct2 ∗
            ptsToUninit (fp + 0xc0#64) 48 ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
            ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
            commonFrame)
          hcs2.sp_eq hfp_align hfp20_bnd
          (by dsimp [stackRest]; omega) (by dsimp [stackRest]; omega)
          hct1_le hct1_lt hct1_nz hct1_bnd hct1_128_u32 hpa_res hsa_res
          fun rb3 ct1Cap' ct1Ptr' hcs_res hx1_3 hcap_ge' hcap_lt' hnz' hbnd' => ?_)
      · sep_perm
      · set pa3 := pa2 - maxAllocPhysBound (2 * (self.ct1.length + 128))
        set sa3 := sa2 - 36
        have hcs3 : CalleeSavedPreserved
            { rb with
              x19 := rb3.x19, x20 := rb3.x20, x21 := rb3.x21, x22 := rb3.x22,
              x23 := rb3.x23, x24 := rb3.x24, x25 := rb3.x25, x26 := rb3.x26,
              x27 := rb3.x27, x28 := rb3.x28, x29 := rb3.x29, sp := rb3.sp } rb3 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hcs_res.d8_eq.trans hcs2.d8_eq, hcs_res.d9_eq.trans hcs2.d9_eq,
            hcs_res.d10_eq.trans hcs2.d10_eq, hcs_res.d11_eq.trans hcs2.d11_eq,
            hcs_res.d12_eq.trans hcs2.d12_eq, hcs_res.d13_eq.trans hcs2.d13_eq,
            hcs_res.d14_eq.trans hcs2.d14_eq, hcs_res.d15_eq.trans hcs2.d15_eq⟩
        have hfp40_48_bnd : (fp + 0x40#64).toNat + 48 ≤ 2 ^ 64 := by omega
        dsimp only [commonFrame]
        clear commonFrame
        subst hfp_eq
        refine Reaches.mono_pre (by simp only [↓reduceIte]; sep_perm)
          (send_ct2_tail_ok hpl hcode hro_ctLabel deps rb.x0 rb.x1 self res ct2 dqLog logVal
            pa sa pa3 sa3 (sendCt2PhysNeed deps self.ct1.length) (sendCt2SlotsNeed deps) stackRest
            rkCap rkPtr mkCap mkPtr esCap esPtr ekCap ekPtr ct1Cap ct1Ptr ct1Cap' ct1Ptr' ct2Ptr
            rb rb3 hsp hsp_bound hfp_align
            hfp40_48_bnd hfp40_al hfpc0_bnd hfpd8_bnd
            (by dsimp [stackRest]; omega) (by dsimp [stackRest]; omega) (by dsimp [stackRest]; omega)
            hout_bnd hlog_le hct_lbl_bnd
            hrk_le hrk_lt hrk_nz hrk_bnd
            hmk_le hmk_lt hmk_nz hmk_bnd hmacKey_lt
            (by omega) hes_lt hes_nz hes_bnd
            (by omega) hek_lt hek_nz hek_bnd
            hes_len hek_len hct2_len ct2Nz hct2_bnd
            hcap_ge' hcap_lt' hnz' hbnd' htot_lt_u32 hres_eq
            (by dsimp [pa3, pa2, pa1]; unfold sendCt2PhysNeed at hpa; omega)
            (by dsimp [sa3, sa2, sa1]; unfold sendCt2SlotsNeed at hsa; omega)
            (by dsimp [pa3, pa2, pa1]; unfold sendCt2PhysNeed at hpa ⊢; omega)
            (by dsimp [sa3, sa2, sa1]; unfold sendCt2SlotsNeed at hsa ⊢; omega)
            hcs3 hx1_3
            (hcs_res.x19_eq.trans hcs2.x19_eq)
            (hcs_res.x20_eq.trans hcs2.x20_eq)
            (hcs_res.x23_eq.trans hcs2.x23_eq)
            (hcs_res.x24_eq.trans hcs2.x24_eq)
            (hcs_res.x25_eq.trans hcs2.x25_eq)
            (hcs_res.x26_eq.trans hcs2.x26_eq)
            (hcs_res.x28_eq.trans hcs2.x28_eq)
            (hcs_res.x29_eq.trans hcs2.x29_eq)
            (hcs_res.sp_eq.trans hcs2.sp_eq))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2
