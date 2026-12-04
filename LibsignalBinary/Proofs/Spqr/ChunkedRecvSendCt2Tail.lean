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
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Tail Phase (`+0x2cc..+0x3ec`)

Proves the `ct1.extend_from_slice(&ct2)`, `slice::concat`, `libcrux_hmac::hmac`, and temporary
concat-buffer deallocation phase (`+0x2cc..+0x36c`) of `Ct1SentEkReceived::send_ct2`
(`ct1SentEkRecvSendCt2Atom`), chaining into `ChunkedRecvSendCt2Epilogue.send_ct2_epilogue_ok`
(`+0x36c..+0x3ec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Tail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add
  word128OfBytesLE_append_leBytes128_sixteen
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator MlKem spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsTo_128_split)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement LogFilterOff
  optAllocPhysCost optAllocSlotsCost
  ct1SentEkRecvSendCt2Atom ctLabelAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30
  libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SendCt2OutOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  leBytes64_rev64_eq_toBEBytes8 optAllocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Epilogue (
  add_off ptsTo_pair64_off_eq ptsToU64_pair_off_eq ptsTo_128_join_from_stp4
  reaches_forget_at reaches_forget_u64_at reaches_forget_buf_at
  uninit_104_out uninit_128_as_4x32 send_ct2_epilogue_ok
)

attribute [local simp]
  sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30
  libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_sixteen

/-! ## 1. Stack-Slot, Register-Binding, & SIMD Preservation Helpers -/

class ReplaceRegs (P : SepProp) (rb : outParam MachineRegs)
    (Q : outParam (MachineRegs → SepProp)) : Prop where
  eq_at : P = Q rb

instance instReplaceRegsHere (rb : MachineRegs) :
    ReplaceRegs (regsOwn rb) rb (fun r => regsOwn r) := ⟨rfl⟩

instance instReplaceRegsLeft (A B : SepProp) (rb : MachineRegs) (QA : MachineRegs → SepProp)
    [h : ReplaceRegs A rb QA] : ReplaceRegs (A ∗ B) rb (fun r => QA r ∗ B) :=
  ⟨congrArg (· ∗ B) h.eq_at⟩

instance instReplaceRegsRight (A B : SepProp) (rb : MachineRegs) (QB : MachineRegs → SepProp)
    [h : ReplaceRegs B rb QB] : ReplaceRegs (A ∗ B) rb (fun r => A ∗ QB r) :=
  ⟨congrArg (A ∗ ·) h.eq_at⟩

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb' : MachineRegs} {Q : MachineRegs → SepProp}
    [h : ReplaceRegs P rb' Q] {post : BitVec 64 → SepProp}
    (k : ∀ r : MachineRegs, r = rb' → Reaches onExit pc (Q r) post) :
    Reaches onExit pc P post :=
  h.eq_at ▸ k rb' rfl

private theorem regs_tail_init_eq (r : MachineRegs)
    (vx1 v19 v20 v23 v24 v25 v26 v28 v29 vsp : BitVec 64)
    (hx1 : r.x1 = vx1)
    (h19 : r.x19 = v19) (h20 : r.x20 = v20)
    (h23 : r.x23 = v23) (h24 : r.x24 = v24) (h25 : r.x25 = v25) (h26 : r.x26 = v26)
    (h28 : r.x28 = v28) (h29 : r.x29 = v29) (hsp : r.sp = vsp) :
    r = { r with
      x1 := vx1, x19 := v19, x20 := v20, x23 := v23, x24 := v24,
      x25 := v25, x26 := v26, x28 := v28, x29 := v29, sp := vsp } := by
  cases r
  dsimp only at hx1 h19 h20 h23 h24 h25 h26 h28 h29 hsp
  subst hx1 h19 h20 h23 h24 h25 h26 h28 h29 hsp
  rfl

private theorem uninit_fp40_128 (fp : BitVec 64) :
    ptsToUninit (fp + 0x40#64) 128 =
      (ptsToUninit (fp + 0x40#64) 16 ∗ ptsToUninit (fp + 0x50#64) 16 ∗
       ptsToUninit (fp + 0x60#64) 16 ∗ ptsToUninit (fp + 0x70#64) 80) := by
  rw [show (128 : Nat) = 16 + 112 from rfl, ptsToUninit_add (by decide),
      show (112 : Nat) = 16 + 96 from rfl, ptsToUninit_add (by decide),
      show (96 : Nat) = 16 + 80 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

private theorem uninit_fpc0_48 (fp : BitVec 64) :
    ptsToUninit (fp + 0xc0#64) 48 =
      (ptsToUninit (fp + 0xc0#64) 24 ∗ ptsToUninit (fp + 0xd8#64) 8 ∗
       ptsToUninit (fp + 0xe0#64) 16) := by
  rw [show (48 : Nat) = 24 + 24 from rfl, ptsToUninit_add (by decide),
      show ptsToUninit ((fp + 0xc0#64) + 24#64) 24 =
        ptsToUninit ((fp + 0xc0#64) + 24#64) (8 + 16) from rfl,
      ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

private theorem cs_tail_chain3 {rb0 rb3 a2 b2 a3 b3 a4 b4 r t : MachineRegs}
    (hr : r = t)
    (h1 : CalleeSavedPreserved
      { rb0 with
        x19 := rb3.x19, x20 := rb3.x20, x21 := rb3.x21, x22 := rb3.x22,
        x23 := rb3.x23, x24 := rb3.x24, x25 := rb3.x25, x26 := rb3.x26,
        x27 := rb3.x27, x28 := rb3.x28, x29 := rb3.x29, sp := rb3.sp } rb3)
    (h2 : CalleeSavedPreserved a2 b2)
    (h3 : CalleeSavedPreserved a3 b3)
    (h4 : CalleeSavedPreserved a4 b4)
    (hd12 : a2.simd.v8 = rb3.simd.v8 ∧ a2.simd.v9 = rb3.simd.v9 ∧
      a2.simd.v10 = rb3.simd.v10 ∧ a2.simd.v11 = rb3.simd.v11 ∧
      a2.simd.v12 = rb3.simd.v12 ∧ a2.simd.v13 = rb3.simd.v13 ∧
      a2.simd.v14 = rb3.simd.v14 ∧ a2.simd.v15 = rb3.simd.v15)
    (hd23 : a3.simd = b2.simd) (hd34 : a4.simd = b3.simd) (hd4t : t.simd = b4.simd) :
    CalleeSavedPreserved
      { rb0 with
        x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
        x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26,
        x27 := r.x27, x28 := r.x28, x29 := r.x29, sp := r.sp } r := by
  rcases hd12 with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hs : r.simd = b4.simd := (congrArg MachineRegs.simd hr).trans hd4t
  have c : ∀ (f : Carbon.SimdRegs → BitVec 128),
      (f b4.simd).truncate 64 = (f a4.simd).truncate 64 →
      (f b3.simd).truncate 64 = (f a3.simd).truncate 64 →
      (f b2.simd).truncate 64 = (f a2.simd).truncate 64 →
      f a2.simd = f rb3.simd →
      (f rb3.simd).truncate 64 = (f rb0.simd).truncate 64 →
      (f r.simd).truncate 64 = (f rb0.simd).truncate 64 := by
    intro f e4 e3 e2 e12 e1
    rw [hs, e4, hd34, e3, hd23, e2, e12, e1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    c (·.v8) h4.d8_eq h3.d8_eq h2.d8_eq d8 h1.d8_eq,
    c (·.v9) h4.d9_eq h3.d9_eq h2.d9_eq d9 h1.d9_eq,
    c (·.v10) h4.d10_eq h3.d10_eq h2.d10_eq d10 h1.d10_eq,
    c (·.v11) h4.d11_eq h3.d11_eq h2.d11_eq d11 h1.d11_eq,
    c (·.v12) h4.d12_eq h3.d12_eq h2.d12_eq d12 h1.d12_eq,
    c (·.v13) h4.d13_eq h3.d13_eq h2.d13_eq d13 h1.d13_eq,
    c (·.v14) h4.d14_eq h3.d14_eq h2.d14_eq d14 h1.d14_eq,
    c (·.v15) h4.d15_eq h3.d15_eq h2.d15_eq d15 h1.d15_eq⟩

/-! ## 2. Tail Phase Theorem (`+0x2cc..+0x3ec`) -/

set_option maxHeartbeats 400000 in
/-- Executes `+0x2cc..+0x3ec` of `Ct1SentEkReceived::send_ct2`, finishing at `ret`. -/
theorem send_ct2_tail_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (_hro_ctLabel : ctx ⊢ RODataAtomLoaded ctLabelAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (ct2 : List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64)
    (pa sa pa3 sa3 physNeed slotsNeed stackRest : Nat)
    (rkCap : Nat) (rkPtr : BitVec 64) (mkCap : Nat) (mkPtr : BitVec 64)
    (esCap : Nat) (esPtr : BitVec 64) (ekCap : Nat) (ekPtr : BitVec 64)
    (ct1CapOrig : Nat) (ct1PtrOrig : BitVec 64)
    (ct1Cap' : Nat) (ct1Ptr' ct2Ptr : BitVec 64)
    (rb0 rb3 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_frame : 0x150 ≤ rb0.sp.toNat)
    (hfp_align : (rb0.sp - 0x150#64).toNat % 16 = 0)
    (hfp40_48_bnd : ((rb0.sp - 0x150#64) + 0x40#64).toNat + 48 ≤ 2 ^ 64)
    (hfp40_al : ((rb0.sp - 0x150#64) + 0x40#64).toNat % 8 = 0)
    (hfpc0_bnd : ((rb0.sp - 0x150#64) + 0xc0#64).toNat + 24 ≤ 2 ^ 64)
    (hfpd8_bnd : ((rb0.sp - 0x150#64) + 0xd8#64).toNat + 8 ≤ 2 ^ 64)
    (hstack_cc : deps.concat3SN ≤ stackRest)
    (hstack_hmac : deps.hmacSN ≤ stackRest)
    (hstack_dealloc : deps.deallocSN ≤ stackRest)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1)
    (hct_lbl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_lt : rkCap < 2 ^ 63)
    (hrk_nz : rkPtr ≠ 0#64) (hrk_bnd : rkPtr.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_lt : mkCap < 2 ^ 63)
    (hmk_nz : mkPtr ≠ 0#64) (hmk_bnd : mkPtr.toNat + mkCap ≤ 2 ^ 64)
    (hmk_u32 : self.auth.macKey.length < 2 ^ 32)
    (hes_le : 2080 ≤ esCap) (hes_lt : esCap < 2 ^ 63)
    (hes_nz : esPtr ≠ 0#64) (hes_bnd : esPtr.toNat + esCap ≤ 2 ^ 64)
    (hek_le : 1152 ≤ ekCap) (hek_lt : ekCap < 2 ^ 63)
    (hek_nz : ekPtr ≠ 0#64) (hek_bnd : ekPtr.toNat + ekCap ≤ 2 ^ 64)
    (hes_len : self.es.length = 2080)
    (hek_len : self.ek.length = 1152)
    (hct2_len : ct2.length = 128) (hct2_nz : ct2Ptr ≠ 0#64)
    (hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64)
    (hct1_cap_ge : self.ct1.length + 128 ≤ ct1Cap')
    (hct1_cap_lt : ct1Cap' < 2 ^ 63)
    (hct1_nz' : ct1Ptr' ≠ 0#64)
    (hct1_bnd' : ct1Ptr'.toNat + ct1Cap' ≤ 2 ^ 64)
    (htot_u32 : self.ct1.length + 171 < 2 ^ 32)
    (hres_eq :
      res = (({ epoch := self.epoch, auth := self.auth } : Ct2Sent (spqrAuthApi F)),
        ct2,
        (hmacWith F self.auth.macKey
          (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2))).take 32))
    (hpa_tail : optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa3)
    (hsa_tail : 32 + deps.hmacSlotsNeed ≤ sa3)
    (hpa_final : pa - physNeed ≤ pa3 - optAllocPhysCost (self.ct1.length + 171) - deps.hmacPhysNeed)
    (hsa_final : sa - slotsNeed ≤ sa3 - 32 - deps.hmacSlotsNeed)
    (hcs_d : CalleeSavedPreserved
      { rb0 with
        x19 := rb3.x19, x20 := rb3.x20, x21 := rb3.x21, x22 := rb3.x22,
        x23 := rb3.x23, x24 := rb3.x24, x25 := rb3.x25, x26 := rb3.x26,
        x27 := rb3.x27, x28 := rb3.x28, x29 := rb3.x29, sp := rb3.sp } rb3)
    (hx1 : rb3.x1 = BitVec.ofNat 64 self.ct1.length)
    (hx19 : rb3.x19 = esPtr) (hx20 : rb3.x20 = ekPtr)
    (hx23 : rb3.x23 = outPtr) (hx24 : rb3.x24 = selfPtr)
    (hx25 : rb3.x25 = mkPtr) (hx26 : rb3.x26 = BitVec.ofNat 64 self.auth.macKey.length)
    (hx28 : rb3.x28 = ct2Ptr) (hx29 : rb3.x29 = (rb0.sp - 0x150#64) + 0xf0#64)
    (hsp3 : rb3.sp = rb0.sp - 0x150#64) :
    let fp := rb0.sp - 0x150#64
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fp stackRest ∗
        ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap') ∗
        ptsToU64 (fp + 0x28#64) .full ct1Ptr' ∗
        ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsTo ct1Ptr' .full self.ct1 ∗
        ptsToUninit (ct1Ptr' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) ∗
        m.Block ct1Ptr' ct1Cap' ∗
        m.Heap pa3 sa3 ∗
        ptsTo esPtr .full self.es ∗ ptsToUninit (esPtr + 2080#64) (esCap - 2080) ∗ m.Block esPtr esCap ∗
        ptsTo ekPtr .full self.ek ∗ ptsToUninit (ekPtr + 1152#64) (ekCap - 1152) ∗ m.Block ekPtr ekCap ∗
        ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
        ptsTo (fp + 0x40#64) .full ct2 ∗
        ptsToUninit (fp + 0xc0#64) 48 ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
        ptsToUninit fp 8 ∗ ptsToU64 (fp + 0x08#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (fp + 0x10#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (fp + 0x18#64) .full self.epoch ∗ ptsToUninit (fp + 0x38#64) 8 ∗
        ptsToU64 (fp + 0xf0#64) .full rb0.x29 ∗ ptsToU64 (fp + 0xf8#64) .full rb0.x30 ∗
        ptsToU64 (fp + 0x100#64) .full rb0.x28 ∗ ptsToU64 (fp + 0x108#64) .full rb0.x27 ∗
        ptsToU64 (fp + 0x110#64) .full rb0.x26 ∗ ptsToU64 (fp + 0x118#64) .full rb0.x25 ∗
        ptsToU64 (fp + 0x120#64) .full rb0.x24 ∗ ptsToU64 (fp + 0x128#64) .full rb0.x23 ∗
        ptsToU64 (fp + 0x130#64) .full rb0.x22 ∗ ptsToU64 (fp + 0x138#64) .full rb0.x21 ∗
        ptsToU64 (fp + 0x140#64) .full rb0.x20 ∗ ptsToU64 (fp + 0x148#64) .full rb0.x19 ∗
        ptsToUninit outPtr 0x68 ∗
        ptsTo selfPtr .full (leBytes128 (rkPtr ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (selfPtr + 0x10#64) .full
          (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsToU64 (selfPtr + 0x20#64) .full mkPtr ∗
        ptsToU64 (selfPtr + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (selfPtr + 0x38#64) .full esPtr ∗ ptsToU64 (selfPtr + 0x40#64) .full 2080#64 ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (selfPtr + 0x50#64) .full ekPtr ∗ ptsToU64 (selfPtr + 0x58#64) .full 1152#64 ∗
        ptsTo (selfPtr + 0x60#64) .full (leBytes128 (ct1PtrOrig ++ BitVec.ofNat 64 ct1CapOrig)) ∗
        ptsToU64 (selfPtr + 0x70#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsToU64 (selfPtr + 0x78#64) .full self.epoch ∗
        (if rkCap = 0 then emp
         else ptsTo rkPtr .full self.auth.rootKey ∗
           (if (.full : Dfrac) = .full then
             ptsToUninit (rkPtr + BitVec.ofNat 64 self.auth.rootKey.length)
               (rkCap - self.auth.rootKey.length) ∗ m.Block rkPtr rkCap
            else emp)) ∗
        ptsTo mkPtr .full self.auth.macKey ∗
        (if mkCap = 0 then emp
         else ptsToUninit (mkPtr + BitVec.ofNat 64 self.auth.macKey.length)
             (mkCap - self.auth.macKey.length) ∗ m.Block mkPtr mkCap))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (0x150 + stackRest) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜pa - physNeed ≤ physAfter ∧ sa - slotsNeed ≤ slotsAfter⌝ ∗
            SendCt2OutOwn m.Block outPtr .full res ∗
            ptsToUninit selfPtr 0x80 ∗
            m.Heap physAfter slotsAfter ∗
            LogFilterOff pl dqLog logVal)) := by
  intro fp
  change fp.toNat % 16 = 0 at hfp_align
  change (fp + 0x40#64).toNat + 48 ≤ 2 ^ 64 at hfp40_48_bnd
  change (fp + 0x40#64).toNat % 8 = 0 at hfp40_al
  change (fp + 0xc0#64).toNat + 24 ≤ 2 ^ 64 at hfpc0_bnd
  change (fp + 0xd8#64).toNat + 8 ≤ 2 ^ 64 at hfpd8_bnd
  have hcode_ro1 :
      (ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcode_ro2 :
      (ctx ∗ ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcode_ro3 :
      (ctx ∗ ctx ∗ ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have _hven330 := hpl.ven_send_ct2 0x330 (by decide)
  have _hven354 := hpl.ven_send_ct2 0x354 (by decide)
  have _hven368 := hpl.ven_send_ct2 0x368 (by decide)
  rw [regs_tail_init_eq rb3 (BitVec.ofNat 64 self.ct1.length)
    esPtr ekPtr outPtr selfPtr mkPtr (BitVec.ofNat 64 self.auth.macKey.length)
    ct2Ptr (fp + 0xf0#64) fp hx1 hx19 hx20 hx23 hx24 hx25 hx26 hx28 hx29 hsp3]
  refine reaches_forget_at (fp + 0x40#64) 128 (by sep_cancel; exact Entails.rfl) hct2_len ?_
  rw [uninit_fp40_128 fp, uninit_fpc0_48 fp, uninit_104_out outPtr]
  have hct1_uninit_split :
      ptsToUninit (ct1Ptr' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) =
        (ptsToUninit (ct1Ptr' + BitVec.ofNat 64 self.ct1.length) 128 ∗
         ptsToUninit ((ct1Ptr' + BitVec.ofNat 64 self.ct1.length) + 128#64)
           (ct1Cap' - (self.ct1 ++ ct2).length)) := by
    have hrem_eq : ct1Cap' - self.ct1.length = 128 + (ct1Cap' - (self.ct1 ++ ct2).length) := by
      rw [List.length_append, hct2_len]; omega
    rw [hrem_eq, ptsToUninit_add (by rw [List.length_append, hct2_len]; omega)]
  rw [hct1_uninit_split]
  have happend_bnd : (ct1Ptr' + BitVec.ofNat 64 self.ct1.length).toNat + 128 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := self.ct1.length) (n2 := 128) (by omega)
  have hct2_split := ptsTo_128_split ct2Ptr hct2_len
  rw [hct2_split]
  sym_block to 0x2e0
  generalize happend_eq : ct1Ptr' + BitVec.ofNat 64 self.ct1.length = appendPtr at happend_bnd ⊢
  rw [uninit_128_as_4x32 appendPtr]
  sym_block to 0x330
  sep_rw [Entails.of_eq hct2_split.symm, ptsTo_128_join_from_stp4 appendPtr hct2_len]
  rw [← happend_eq]
  have hct12_join :
      (ptsTo ct1Ptr' .full self.ct1 ∗
       ptsTo (ct1Ptr' + BitVec.ofNat 64 self.ct1.length) .full ct2) =
      ptsTo ct1Ptr' .full (self.ct1 ++ ct2) :=
    (ptsTo_append (by omega)).symm
  sep_rw [Entails.of_eq hct12_join]
  have hct12_rem_addr :
      (ct1Ptr' + BitVec.ofNat 64 self.ct1.length) + 128#64 =
        ct1Ptr' + BitVec.ofNat 64 (self.ct1 ++ ct2).length := by
    rw [List.length_append, hct2_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hct12_rem_addr]
  have hfpc0_sub : (fp + 0xf0#64) - 0x30#64 = fp + 0xc0#64 := by bv_omega
  have hfpd8_sub : (fp + 0xf0#64) - 0x18#64 = fp + 0xd8#64 := by bv_omega
  have hlen128_bv :
      BitVec.ofNat 64 self.ct1.length + 128#64 =
        BitVec.ofNat 64 (self.ct1.length + ct2.length) := by
    rw [hct2_len]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, show (128#64 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hfpc0_sub, hfpd8_sub, hlen128_bv, leBytes64_rev64_eq_toBEBytes8]
  rw [ptsTo_pair64_off_eq fp 0x40#64 0x48#64 rfl,
      ptsTo_pair64_off_eq fp 0x50#64 0x58#64 rfl,
      ptsTo_pair64_off_eq fp 0x60#64 0x68#64 rfl]
  have hct_lbl_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe_ep_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  have hct12_len : (self.ct1 ++ ct2).length = self.ct1.length + 128 := by
    rw [List.length_append, hct2_len]
  have hct_lbl_bnd' : (pl.atomAddr ctLabelAtom.id).toNat + Authenticator.ctLabel.length ≤ 2 ^ 64 := by
    rw [hct_lbl_len]; exact hct_lbl_bnd
  have hfpd8_bnd' : (fp + 0xd8#64).toNat + (toBEBytes 8 self.epoch).length ≤ 2 ^ 64 := by
    rw [hbe_ep_len]; exact hfpd8_bnd
  have hct12_bnd' : ct1Ptr'.toNat + (self.ct1.length + ct2.length) ≤ 2 ^ 64 := by omega
  set ctMacData := Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)
  have hmacData_len : ctMacData.length = self.ct1.length + 171 := by
    dsimp only [ctMacData]
    rw [List.length_append, List.length_append, hct_lbl_len, hbe_ep_len, hct12_len]; omega
  have htot_eq' :
      Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length) =
        self.ct1.length + 171 := by
    rw [hct_lbl_len, hbe_ep_len, hct2_len]; omega
  have htot_max' :
      Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length) ≤
        MAX_MALLOC_REQ := by
    rw [htot_eq']; unfold MAX_MALLOC_REQ; omega
  have htot_max_num :
      Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length) ≤
        9223372036854775772 := by omega
  have hcc_phys' :
      optAllocPhysCost
        (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length)) ≤
        pa3 := by rw [htot_eq']; omega
  have hcc_slots' :
      optAllocSlotsCost
        (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length)) ≤
        sa3 := by
    have := optAllocSlotsCost_le_32
      (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length))
    omega
  have h35_eq :
      BitVec.zeroExtend 64 (BitVec.truncate 32 35#64) =
        BitVec.ofNat 64 Authenticator.ctLabel.length := by
    rw [hct_lbl_len]; rfl
  have h8_eq :
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) =
        BitVec.ofNat 64 (toBEBytes 8 self.epoch).length := by
    rw [hbe_ep_len]; rfl
  rw [h35_eq, h8_eq]
  have hcall_cc := deps.slice_concat3_ok
    (fp + 0xc0#64) (fp + 0x40#64)
    (pl.atomAddr ctLabelAtom.id) (fp + 0xd8#64) ct1Ptr'
    .full .discarded .full .full
    Authenticator.ctLabel (toBEBytes 8 self.epoch) (self.ct1 ++ ct2)
    pa3 sa3
  sym_call hcall_cc
  have hcs_cc := ‹CalleeSavedPreserved _ _›
  set pa4 := pa3 - optAllocPhysCost (self.ct1.length + 171)
  set sa4 := sa3 - 32
  have hheap4 :
      m.Heap
        (pa3 - optAllocPhysCost
          (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length)))
        (sa3 - optAllocSlotsCost
          (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length))) ⊢
      m.Heap pa4 sa4 := by
    have := optAllocSlotsCost_le_32 (self.ct1.length + 171)
    rw [htot_eq']
    exact m.Heap_mono (Nat.le_refl _) (by dsimp [sa4]; omega)
  sep_rw [hheap4]
  sym_open_inv [SpqrByteVecOwn] as
    ⟨concatCap, concatPtr, _, hcc_le, hcc_lt, hconcat_nz, hconcat_bnd⟩
  change ctMacData.length ≤ concatCap at hcc_le
  have hconcat_cap_nz : concatCap ≠ 0 := by omega
  simp only [hconcat_cap_nz, ↓reduceIte]
  rw [add_off fp 0xc0#64 8#64 0xc8#64 rfl, add_off fp 0xc0#64 16#64 0xd0#64 rfl]
  refine reaches_forget_u64_at (fp + 0x40#64) _ (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64_at (fp + 0x48#64) _ (by sep_cancel; exact Entails.rfl) ?_
  refine reaches_forget_u64_at (fp + 0x50#64) _ (by sep_cancel; exact Entails.rfl) ?_
  have huninit_hmac24 :
      (ptsToUninit (fp + 0x40#64) 8 ∗ ptsToUninit (fp + 0x48#64) 8 ∗ ptsToUninit (fp + 0x50#64) 8) =
        ptsToUninit (fp + 0x40#64) 24 := by
    have h16 : (ptsToUninit (fp + 0x40#64) 8 ∗ ptsToUninit (fp + 0x48#64) 8) =
        ptsToUninit (fp + 0x40#64) 16 := by
      rw [show fp + 0x48#64 = (fp + 0x40#64) + 8#64 by bv_omega, ← ptsToUninit_add (by decide)]
    rw [← Carbon.sepConj_assoc, h16,
      show fp + 0x50#64 = (fp + 0x40#64) + 16#64 by bv_omega, ← ptsToUninit_add (by decide)]
  sep_rw [Entails.of_eq huninit_hmac24]
  have hfpc8_off : (fp + 0xf0#64) + 0xffffffffffffffd8#64 = fp + 0xc8#64 := by bv_omega
  sym_block to 0x354
  have hlen_mac_eq :
      Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1.length + ct2.length) =
        ctMacData.length := by
    rw [htot_eq', hmacData_len]
  rw [hlen_mac_eq]
  have hmacData_u32 : ctMacData.length < 2 ^ 32 := by omega
  have hmk_data_bnd : mkPtr.toNat + self.auth.macKey.length ≤ 2 ^ 64 := by omega
  have hconcat_data_bnd : concatPtr.toNat + ctMacData.length ≤ 2 ^ 64 := by omega
  have hfp40_24_bnd : (fp + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hhmac_phys : deps.hmacPhysNeed ≤ pa4 := by dsimp [pa4]; omega
  have hhmac_slots : deps.hmacSlotsNeed ≤ sa4 := by dsimp [sa4]; omega
  have hcall_hmac := deps.hmac_ok
    (fp + 0x40#64) mkPtr concatPtr .full .full self.auth.macKey ctMacData pa4 sa4
  sym_call hcall_hmac
  have hcs_hmac := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨physAfter, slotsAfter, hpa_post, hsa_post⟩
  have hconcat_bv_nz : BitVec.ofNat 64 concatCap ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hcc_lt (by decide))] at ht
    simp at ht; omega
  sym_steps
  sym_branch hcbz_cc
  · exfalso; exact hconcat_bv_nz (by simpa using hcbz_cc)
  · sym_block to 0x368
    refine reaches_forget_buf_at concatPtr concatCap (by sep_cancel; exact Entails.rfl)
      hcc_le (Nat.le_of_lt (Nat.lt_trans hcc_lt (by decide))) ?_
    have hcall_free_cc := deps.dealloc_no_refund_ok concatPtr concatCap physAfter slotsAfter
    sym_call hcall_free_cc
    have hcs_free_cc := ‹CalleeSavedPreserved _ _›
    set mac := (hmacWith F self.auth.macKey ctMacData).take 32
    sym_open_inv [SpqrByteVecOwn] as
      ⟨macCap, macPtr, _, hmac_le, hmac_lt, hmac_nz, hmac_bnd⟩
    rw [add_off fp 0x40#64 8#64 0x48#64 rfl, add_off fp 0x40#64 16#64 0x50#64 rfl]
    sep_rw [Entails.of_eq (ptsToU64_pair_off_eq fp 0x40#64 0x48#64 rfl (BitVec.ofNat 64 macCap) macPtr)]
    apply reaches_bind_regs; intro rb4 hrb4
    have hcs4_d := cs_tail_chain3 hrb4 hcs_d hcs_cc hcs_hmac hcs_free_cc
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    have hpa_fin : pa - physNeed ≤ physAfter := by dsimp [pa4] at hpa_post; omega
    have hsa_fin : sa - slotsNeed ≤ slotsAfter := by dsimp [sa4] at hsa_post; omega
    refine Reaches.mono_pre
      (by sep_cancel; simp only [↓reduceIte]; sep_cancel)
      (send_ct2_epilogue_ok hpl hcode deps fp outPtr selfPtr self res ct2 mac dqLog logVal
        pa sa physAfter slotsAfter physNeed slotsNeed stackRest
        rkCap rkPtr mkCap mkPtr esCap esPtr ekCap ekPtr ct1CapOrig ct1PtrOrig
        ct1Cap' ct1Ptr' ct2Ptr macCap macPtr
        (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length)
        ct1Ptr'
        (BitVec.ofNat 64 (self.ct1.length + ct2.length))
        (BitVec.ofNat 64 concatCap) concatPtr
        (BitVec.ofNat 64 (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)).length)
        rb0 rb4 rfl hsp0 hsp_frame hfp_align hstack_dealloc hout_bnd hlog_le
        hrk_le hrk_lt hrk_nz hrk_bnd
        hmk_le hmk_lt hmk_nz hmk_bnd
        hes_le hes_lt hes_nz hes_bnd
        hek_le hek_lt hek_nz hek_bnd
        hes_len hek_len hct2_len hct2_nz hct2_bnd
        hct1_cap_ge hct1_cap_lt hct1_nz' hct1_bnd'
        hmac_le hmac_lt hmac_nz hmac_bnd
        hres_eq hpa_fin hsa_fin hcs4_d
        (congrArg MachineRegs.x19 hrb4) (congrArg MachineRegs.x20 hrb4)
        (congrArg MachineRegs.x22 hrb4) (congrArg MachineRegs.x23 hrb4)
        (congrArg MachineRegs.x24 hrb4) (congrArg MachineRegs.x25 hrb4)
        (congrArg MachineRegs.x26 hrb4) (congrArg MachineRegs.x28 hrb4)
        (congrArg MachineRegs.x29 hrb4) (congrArg MachineRegs.sp hrb4))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Tail
