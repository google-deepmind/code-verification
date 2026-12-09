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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrUcRecvEkDecomp

/-!
# SPQR v1.6.0 `Ct1Sent::recv_ek` Proof (`ChunkedRecvCtRecvEk`)

Proves `AbiCallOk` for `unchunked::send_ct::Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`) via
`ProofLib.VDec` (`GeneratedLean.VDec.SpqrUcRecvEkDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_nil ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch MlKem spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn SpqrErrorOwn SpqrErrorBytesMatch
  extMlKemValidatePkSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx ct1SentRecvEkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps mlKemValidatePkCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (Ct1SentRecvEkResOwn ct1SentRecvEkSpec)
open GeneratedLean.VDec.SpqrUcRecvEkDecomp (
  spqrUcRecvEkMachCFG spqrUcRecvEkHints spqrUcRecvEkIR
  spqrUcRecvEk_decompiled spqrUcRecvEk_all64 spqrUcRecvEk_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_2 calleeEntryOk_abi abiCallSpec abiCallPost
  irFnOkAlloca_abi4 liftFnAtom_abi_sound_withMaxCalleeStack_alloca
)

/-- Stack budget for `Ct1Sent::recv_ek`. -/
@[expose] def ct1RecvEkStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0xd0 + Nat.max deps.validatePkSN deps.deallocSN

/-! ## 1. Pure & Separation-Logic Helpers -/

private def ByteVecTail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

private theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ByteVecTail block cap bufPtr bs.length := by
  unfold SpqrByteVecOwn ByteVecTail
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn ByteVecTail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hbnd, hle, hcap, hne, hbuf⟩ Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 63) (h : BitVec.ofNat 64 cap = 0#64) :
    cap = 0 := by
  have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht

private theorem byteVecTail_zero {block : BitVec 64 → Nat → SepProp}
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ 0) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail block 0 bufPtr bs.length) ⊢ emp := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil]; unfold ByteVecTail
  simp only [↓reduceIte, ptsTo_nil, emp_sepConj]; exact Entails.rfl

private theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hc : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hc, ↓reduceIte]; exact reclaim_byteVec_buf m hle hcap

private theorem vecHdr_uninit (p : BitVec 64) (a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split2 p 8 16 (by decide), ptsToUninit_split2 (p + 8#64) 8 8 (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by simp [BitVec.add_assoc]]
  sep_frame

private theorem pair64_at (p : BitVec 64) (off : BitVec 64) (a b : BitVec 64)
    (hoff : (p + off) + 8#64 = p + (off + 8#64) := by simp [BitVec.add_assoc]) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + (off + 8#64)) .full b) =
      ptsTo (p + off) .full (leBytes64 a ++ leBytes64 b) := by
  rw [← hoff, ptsToU64_pair_eq]

private theorem append_ptsTo16 (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo p .full bs1 ∗ ptsTo (p + 16#64) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  simpa [h1] using (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm

private theorem merge_8_16_8 (p : BitVec 64) (a b c d : BitVec 64) :
    (ptsToU64 (p + 64#64) .full a ∗
     ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE (leBytes64 b ++ leBytes64 c) 0)) ∗
     ptsToU64 (p + 88#64) .full d) =
    ptsTo (p + 64#64) .full ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) := by
  rw [← AtomSep.Pure.leBytes128_append c b, AtomSep.word128OfBytesLE_leBytes128,
      AtomSep.Pure.leBytes128_append]
  unfold ptsToU64
  have h72 : (p + 64#64) + 8#64 = p + 72#64 := by simp [BitVec.add_assoc]
  have h88 : (p + 64#64) + 24#64 = p + 88#64 := by simp [BitVec.add_assoc]
  rw [← h72, ← h88]
  have hm1 : (ptsTo (p + 64#64) .full (leBytes64 a) ∗ ptsTo ((p + 64#64) + 8#64) .full (leBytes64 b ++ leBytes64 c)) =
      ptsTo (p + 64#64) .full (leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) := by
    simpa [AtomSep.length_leBytes64] using
      (ptsTo_append (addr := p + 64#64) (dq := .full) (bs1 := leBytes64 a)
        (bs2 := leBytes64 b ++ leBytes64 c) (by simp)).symm
  have hm2 : (ptsTo (p + 64#64) .full (leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) ∗
      ptsTo ((p + 64#64) + 24#64) .full (leBytes64 d)) =
      ptsTo (p + 64#64) .full ((leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) ++ leBytes64 d) := by
    simpa [AtomSep.length_leBytes64] using
      (ptsTo_append (addr := p + 64#64) (dq := .full)
        (bs1 := leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) (bs2 := leBytes64 d) (by simp)).symm
  rw [← sepConj_assoc, hm1, hm2]; simp only [List.append_assoc]

private theorem recv_ek_no_panic {F : ShaCompress} {K : MlKem}
    {self : Ct1Sent (spqrAuthApi F)} {ep : Epoch} {ek : List (BitVec 8)}
    (h : !(self.recv_ek K ep ek).isPanic) :
    ep = self.epoch ∧
      (if K.validPkBytes self.hdr ek then
         self.recv_ek K ep ek = .ok
           { epoch := self.epoch, auth := self.auth, es := self.es, ek := ek, ct1 := self.ct1 }
       else
         self.recv_ek K ep ek = .error (.err .erroneousDataReceived)) := by
  unfold Ct1Sent.recv_ek CryptoVerification.LibsignalSpqrV1.ek_matches_header at h ⊢
  by_cases hne : ep != self.epoch
  · simp [hne, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
  · have heq : ep = self.epoch := by simpa [bne_iff_ne] using hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨heq, by split <;> rfl⟩

private theorem erroneous_error_own (p : BitVec 64) (hbnd : p.toNat + 0x18 ≤ 2 ^ 64)
    (tail23 : List (BitVec 8)) (htail : tail23.length = 23) :
    (ptsToU8 p .full 12#8 ∗ ptsTo (p + 1#64) .full tail23) ⊢
      SpqrErrorOwn p .full .erroneousDataReceived := by
  unfold SpqrErrorOwn ptsToU8
  rw [(by simpa using (ptsTo_append (addr := p) (dq := .full) (bs1 := [12#8]) (bs2 := tail23)
    (by simp; omega)).symm : (ptsTo p .full [12#8] ∗ ptsTo (p + 1#64) .full tail23) = _)]
  refine Entails.trans ?_ (sepExists_intro _ (12#8 :: tail23))
  exact pure_sepConj_intro_left ⟨hbnd, by simp [htail], rfl, trivial⟩ (by dsimp only; sep_cancel)

private theorem unchunkedCt1SentOwn_strip_pure {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (self : Ct1Sent (spqrAuthApi F)) :
    UnchunkedCt1SentOwn block p .full self ⊢
      SpqrByteVecOwn block p .full self.auth.rootKey ∗
      SpqrByteVecOwn block (p + 24#64) .full self.auth.macKey ∗
      SpqrByteVecOwn block (p + 0x30#64) .full self.hdr ∗
      SpqrByteVecOwn block (p + 0x48#64) .full self.es ∗
      SpqrByteVecOwn block (p + 0x60#64) .full self.ct1 ∗
      ptsToU64 (p + 0x78#64) .full self.epoch := by
  unfold UnchunkedCt1SentOwn AuthenticatorOwn
  refine pure_sepConj_elim_left fun _ =>
    Entails.trans (sepConj_mono (pure_sepConj_elim_left fun _ => Entails.rfl) Entails.rfl) (by sep_perm)

/-! ## 2. `Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`) -/

set_option maxHeartbeats 600000 in
/-- `AbiCallOk` for `Ct1Sent::recv_ek` (`ct1SentRecvEkAtom`). -/
theorem ct1_sent_recv_ek_ok
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr ekVecPtr : BitVec 64)
    (self : Ct1Sent (spqrAuthApi F)) (ep : Epoch) (ek : List (BitVec 8))
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1SentRecvEkAtom.id) ctx
      (ct1SentRecvEkSpec F K m.Heap m.Block outPtr selfPtr ekVecPtr self ep ek
        pa sa (ct1RecvEkStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1SentRecvEkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  let mcs := Nat.max deps.validatePkSN deps.deallocSN
  let callees : CalleeEnv := calleeEnvOfList pl spqrUcRecvEkMachCFG.symSigs [
    fun s => ∃ ptr req, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN),
    fun s => ∃ hdrPtr ekPtr, s = abiCallSpec 4 1 (mlKemValidatePkCallSpec K deps.validatePkSN hdrPtr ekPtr .full .full self.hdr ek)
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit ct1SentRecvEkAtom pl ctx mcs
      spqrUcRecvEkMachCFG.symSigs callees :=
    calleeAbiEnv_2
      (calleeEntryOk_abi (symId := 0) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk ht => by
          dsimp only [ct1SentRecvEkAtom, rustDeallocSym] at hr ht; rw [spqrUcRecvEk_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht)) <;> exact hpl.ven_ct1_recv_ek _ (by decide))
        fun _ ⟨ptr, req, hs⟩ => ⟨_, hs, {}, Nat.le_max_right _ _,
          deps.dealloc_no_refund_ok ptr req pa sa⟩)
      (calleeEntryOk_abi (symId := 1) (symName := extMlKemValidatePkSym) (argCount := 4) (retCount := 1) rfl
        (fun r hr hk ht => by
          dsimp only [ct1SentRecvEkAtom, extMlKemValidatePkSym] at hr ht; rw [spqrUcRecvEk_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht))
          exact hpl.ven_ct1_recv_ek _ (by decide))
        fun _ ⟨hdrPtr, ekPtr, hs⟩ => ⟨_, hs, {}, Nat.le_max_left _ _,
          deps.validate_pk_ok hdrPtr ekPtr .full .full self.hdr ek⟩)
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca ct1SentRecvEkAtom spqrUcRecvEkMachCFG
    spqrUcRecvEkHints spqrUcRecvEkIR callees _ 4 0 mcs
    hcode spqrUcRecvEk_decompiled spqrUcRecvEk_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (Nat.zero_le _))
  apply irFnOkAlloca_abi4; intro ab x0 x1 x2 x3 hab
  rcases hab 0 128 rfl with ⟨_, _, hab_bnd⟩
  dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
  conv => arg 7; dsimp only [ct1SentRecvEkSpec, spqrUcRecvEkIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hnop, _, hout_bnd, _, hself_bnd, _, hek_bnd⟩
  obtain ⟨hep_eq, hres_split⟩ := recv_ek_no_panic hnop
  subst hep_eq; subst x0 x1 x2 x3
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    (ct1SentRecvEkSpec F K m.Heap m.Block outPtr selfPtr ekVecPtr self self.epoch ek
      pa sa (ct1RecvEkStackNeed deps))
    [.i64 outPtr, .i64 selfPtr, .i64 self.epoch, .i64 ekVecPtr] 0
  change IRReaches spqrUcRecvEkIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 0 _ _ tailPost
  ir_sep_apply (unchunkedCt1SentOwn_strip_pure m.Block selfPtr self)
  ir_sep_apply (spqrByteVecOwn_unpack m.Block selfPtr self.auth.rootKey)
  ir_exists rkCap; ir_exists rkBuf; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 24#64) self.auth.macKey)
  ir_exists mkCap; ir_exists mkBuf; ir_pure_left ⟨_, hmk_le, hmk_cap, hmk_ne, hmk_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x30#64) self.hdr)
  ir_exists hdrCap; ir_exists hdrBuf; ir_pure_left ⟨_, hhdr_le, hhdr_cap, hhdr_ne, hhdr_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x48#64) self.es)
  ir_exists esCap; ir_exists esBuf; ir_pure_left ⟨_, hes_le, hes_cap, hes_ne, hes_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x60#64) self.ct1)
  ir_exists ct1Cap; ir_exists ct1Buf; ir_pure_left ⟨_, hct1_le, hct1_cap, hct1_ne, hct1_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block ekVecPtr ek)
  ir_exists ekCap; ir_exists ekBuf; ir_pure_left ⟨_, hek_le, hek_cap, hek_ne, hek_buf⟩
  simp only [BitVec.add_assoc]
  -- Shared epilogue helpers: B17 (ret) and B16 (tailCall dealloc)
  have hB17 : IRReaches spqrUcRecvEkIR callees ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 17 []
      (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 128) tailPost := by
    ir_enter; dsimp only [tailPost, abiCallPost, ct1SentRecvEkSpec]
    refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ pa) Entails.rfl)
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left le_rfl Entails.rfl) Entails.rfl)
    sep_perm
  have hB16 : ∀ (ptr : BitVec 64) (cap : Nat), ptr ≠ 0#64 → cap ≠ 0 → cap < 2 ^ 63 →
      IRReaches spqrUcRecvEkIR callees ab
        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 16
        [.i64 ptr, .i64 (BitVec.ofNat 64 cap)]
        (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
          ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗
          ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 128) tailPost := by
    intro ptr cap hne hcnz hcap
    ir_enter; dsimp only [spqrUcRecvEkIR]
    refine VDec.IR.wpTerm_tailCall_alloca_post_rw
      (spec := abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa deps.deallocSN))
      (R := Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24)
      ⟨ptr, cap, rfl⟩
      (by ir_abi_simp; dsimp only [freeBlockNoRefundSpec, VDec.IR.allocasUninit]
          exact Entails.trans (by sep_cancel)
            (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl)))
      (fun _ => rfl) fun rv => ?_
    dsimp only [abiCallSpec, VDec.IR.IRCallSpec.post, tailPost, abiCallPost, freeBlockNoRefundSpec, ct1SentRecvEkSpec]
    cases rv with
    | nil =>
      simp only []
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (pure_sepConj_intro_left le_rfl Entails.rfl)
      sep_perm
    | cons _ _ => exact pure_sepConj_elim_left False.elim
  -- B0: compare epoch -> B1
  ir_enter; ir_steps; ir_branch hne_ep
  · exfalso; simp at hne_ep
  · -- B1: call validate_pk_bytes
    ir_enter; ir_steps
    ir_call (mlKemValidatePkCallSpec K deps.validatePkSN hdrBuf ekBuf .full .full self.hdr ek) with rvPk
    · by_cases hvalid : K.validPkBytes self.hdr ek
      · -- VALID PATH -> B14
        simp only [hvalid, ↓reduceIte] at hres_split ⊢
        ir_pure_left hrv_ff; subst rvPk
        ir_steps; ir_branch hvalid_br
        · -- B14: copy 5 vecs + epoch via alloca 0 to outPtr
          ir_sep_rw [ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 rkCap) rkBuf]
          ir_sep_rw [pair64_at selfPtr 16#64 (BitVec.ofNat 64 self.auth.rootKey.length) (BitVec.ofNat 64 mkCap)]
          ir_sep_rw [append_ptsTo16 selfPtr
            (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf)
            (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))
            (by simp) (by simp)]
          ir_sep_rw [pair64_at selfPtr 0x20#64 mkBuf (BitVec.ofNat 64 self.auth.macKey.length)]
          ir_sep_rw [pair64_at selfPtr 0x48#64 (BitVec.ofNat 64 esCap) esBuf]
          ir_sep_rw [pair64_at selfPtr 0x60#64 (BitVec.ofNat 64 ct1Cap) ct1Buf]
          ir_sep_rw [ptsToU64_pair_eq ekVecPtr (BitVec.ofNat 64 ekCap) ekBuf]
          ir_alloca_split (ab 0) [32, 32, 8, 16, 8, 16, 8, 8]
          ir_alloca_split outPtr [32, 32, 16, 32, 16]
          ir_enter; ir_steps
          ir_sep_rw [merge_8_16_8 (ab 0) (BitVec.ofNat 64 self.es.length)
            (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length)]
          repeat ir_step_mem
          ir_alloca_reclaim (ab 0) [32, 16, 16, 32, 16, 8, 8]
          ir_alloca_reclaim selfPtr [32, 16, 8, 8, 8, 16, 8, 16, 8, 8]
          ir_alloca_reclaim ekVecPtr [16, 8]
          ir_sep_rw [← append_ptsTo16 outPtr
            (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf)
            (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))
            (by simp) (by simp)]
          have hpair128 : ∀ a b : BitVec 64,
              leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := fun a b => by
            rw [← AtomSep.Pure.leBytes128_append b a, AtomSep.word128OfBytesLE_leBytes128, AtomSep.Pure.leBytes128_append]
          have htake16 : ∀ a b c d : BitVec 64,
              List.take 16 (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) = leBytes64 a ++ leBytes64 b := fun a b c d =>
            List.take_left' (by simp)
          have hdrop16 : ∀ a b c d : BitVec 64,
              List.drop 16 (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) = leBytes64 c ++ leBytes64 d := fun a b c d =>
            List.drop_left' (by simp)
          simp only [htake16, hdrop16, hpair128, BitVec.add_assoc]
          -- Pack Ct1SentRecvEkResOwn at outPtr
          have hout_pack :
              (ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ∗
                ptsTo (outPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap)) ∗
                ptsTo (outPtr + 32#64) .full (leBytes64 mkBuf ++ leBytes64 (BitVec.ofNat 64 self.auth.macKey.length)) ∗
                ptsTo (outPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 esCap) ++ leBytes64 esBuf) ∗
                ptsTo (outPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 self.es.length) ++ leBytes64 (BitVec.ofNat 64 ekCap)) ∗
                ptsTo (outPtr + 80#64) .full (leBytes64 ekBuf ++ leBytes64 (BitVec.ofNat 64 ek.length)) ∗
                ptsTo (outPtr + 96#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) ∗
                ptsToU64 (outPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
                ptsToU64 (outPtr + 120#64) .full self.epoch ∗
                ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
                ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
                ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
                ptsTo ekBuf .full ek ∗ ByteVecTail m.Block ekCap ekBuf ek.length ∗
                ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length) ⊢
                Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) := by
            rw [hres_split]; dsimp only [Ct1SentRecvEkResOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
            rw [← ptsToU64_pair_eq outPtr, ← ptsToU64_pair_eq (outPtr + 16#64),
                ← ptsToU64_pair_eq (outPtr + 32#64), ← ptsToU64_pair_eq (outPtr + 48#64),
                ← ptsToU64_pair_eq (outPtr + 64#64), ← ptsToU64_pair_eq (outPtr + 80#64),
                ← ptsToU64_pair_eq (outPtr + 96#64)]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            have hrk_p := spqrByteVecOwn_pack m.Block outPtr rkBuf rkCap self.auth.rootKey (by omega) hrk_le hrk_cap hrk_ne hrk_buf
            have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 24#64) mkBuf mkCap self.auth.macKey (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hmk_le hmk_cap hmk_ne hmk_buf
            have hes_p := spqrByteVecOwn_pack m.Block (outPtr + 48#64) esBuf esCap self.es (add_ofNat_bound (n1 := 48) (n2 := 24) (by omega)) hes_le hes_cap hes_ne hes_buf
            have hek_p := spqrByteVecOwn_pack m.Block (outPtr + 72#64) ekBuf ekCap ek (add_ofNat_bound (n1 := 72) (n2 := 24) (by omega)) hek_le hek_cap hek_ne hek_buf
            have hct_p := spqrByteVecOwn_pack m.Block (outPtr + 96#64) ct1Buf ct1Cap self.ct1 (add_ofNat_bound (n1 := 96) (n2 := 24) (by omega)) hct1_le hct1_cap hct1_ne hct1_buf
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmk_p hes_p hek_p hct_p
            sep_rw [hrk_p, hmk_p, hes_p, hek_p, hct_p]; sep_cancel; omega
          ir_sep_apply hout_pack
          ir_steps; ir_branch hhdr0
          · have hc0 := cap_eq_zero_of_bv hhdr_cap (by simpa using hhdr0)
            subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hhdr_le)
            exact VDec.IR.IRReaches.conseq (by sep_perm) hB17
          · have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hhdr0
            ir_sep_apply (byteVecTail_reclaim m hcnz hhdr_le hhdr_cap)
            ir_enter
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hB16 hdrBuf hdrCap hhdr_ne hcnz hhdr_cap)
        · exfalso; revert hvalid_br; decide
      · -- ERROR PATH -> B2..B13 (drop all 6 vecs)
        simp only [hvalid, Bool.false_eq_true, ↓reduceIte] at hres_split ⊢
        ir_pure_left hrv_err
        ir_steps; ir_branch hvalid_br
        · exfalso; rcases hrv_err with rfl | rfl <;> (revert hvalid_br; decide)
        · ir_alloca_split outPtr [8, 1, 23, 96]
          refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 9#64) 23 (by sep_perm) fun errTail23 herr23 => ?_
          refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 32#64) 96 (by sep_perm) fun pad96 hpad96 => ?_
          ir_enter; ir_steps
          have herr_out :
              (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full (BitVec.truncate 8 12#32) ∗
                ptsTo (outPtr + 9#64) .full errTail23 ∗ ptsTo (outPtr + 32#64) .full pad96) ⊢
                Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) := by
            rw [hres_split]; dsimp only [Ct1SentRecvEkResOwn]
            have herr := erroneous_error_own (outPtr + 8#64)
              (add_ofNat_bound (n1 := 8) (n2 := 0x18) (by omega)) errTail23 herr23
            rw [show (outPtr + 8#64) + 1#64 = outPtr + 9#64 by simp [BitVec.add_assoc]] at herr
            sep_rw [herr]; refine Entails.trans ?_ (sepExists_intro _ pad96)
            exact pure_sepConj_intro_left ⟨hout_bnd, hpad96⟩ (by sep_perm)
          let errBase : SepProp :=
            Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
            ptsToUninit ekVecPtr 24 ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 128
          let s12 : SepProp :=
            ptsToU64 (selfPtr + 0x60#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (selfPtr + 0x68#64) .full ct1Buf ∗
            ptsToU64 (selfPtr + 0x70#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 0x78#64) .full self.epoch ∗
            ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length
          let s10 : SepProp :=
            ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 0x50#64) .full esBuf ∗
            ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 self.es.length) ∗
            ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗ s12
          let s8 : SepProp :=
            ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗ ptsToU64 (selfPtr + 0x38#64) .full hdrBuf ∗
            ptsToU64 (selfPtr + 0x40#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
            ptsTo hdrBuf .full self.hdr ∗ ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗ s10
          let s6 : SepProp :=
            ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (selfPtr + 0x20#64) .full mkBuf ∗
            ptsToU64 (selfPtr + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
            ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗ s8
          let s4 : SepProp :=
            ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
            ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
            ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗ s6
          have hB12 : IRReaches spqrUcRecvEkIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 12 [.i64 selfPtr]
              (errBase ∗ ptsToUninit selfPtr 0x60 ∗ s12) tailPost := by
            dsimp only [errBase, s12]; ir_enter; ir_steps; ir_branch hct0
            · have hc0 := cap_eq_zero_of_bv hct1_cap (by simpa using hct0)
              subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hct1_le)
              ir_alloca_reclaim selfPtr [96, 8, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by sep_perm) hB17
            · have hcnz : ct1Cap ≠ 0 := by rintro rfl; simp at hct0
              ir_sep_apply (byteVecTail_reclaim m hcnz hct1_le hct1_cap)
              ir_enter; ir_steps; ir_alloca_reclaim selfPtr [96, 8, 8, 8, 8]
              exact VDec.IR.IRReaches.conseq (by sep_perm) (hB16 ct1Buf ct1Cap hct1_ne hcnz hct1_cap)
          have hB10 : IRReaches spqrUcRecvEkIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 10 [.i64 selfPtr]
              (errBase ∗ ptsToUninit selfPtr 0x48 ∗ s10) tailPost := by
            dsimp only [errBase, s10]; ir_enter; ir_steps; ir_branch hes0
            · have hc0 := cap_eq_zero_of_bv hes_cap (by simpa using hes0)
              subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hes_le)
              ir_alloca_reclaim selfPtr [72, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB12
            · have hcnz : esCap ≠ 0 := by rintro rfl; simp at hes0
              ir_sep_apply (byteVecTail_reclaim m hcnz hes_le hes_cap)
              ir_enter; ir_steps
              ir_call (freeBlockNoRefundSpec m.Heap m.Block esBuf esCap pa sa deps.deallocSN)
              · ir_steps; ir_alloca_reclaim selfPtr [72, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB12
              · exact ⟨esBuf, esCap, rfl⟩
          have hB8 : IRReaches spqrUcRecvEkIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 8 [.i64 selfPtr, .i64 hdrBuf]
              (errBase ∗ ptsToUninit selfPtr 0x30 ∗ s8) tailPost := by
            dsimp only [errBase, s8]; ir_enter; ir_steps; ir_branch hhdr0
            · have hc0 := cap_eq_zero_of_bv hhdr_cap (by simpa using hhdr0)
              subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hhdr_le)
              ir_alloca_reclaim selfPtr [48, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB10
            · have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hhdr0
              ir_sep_apply (byteVecTail_reclaim m hcnz hhdr_le hhdr_cap)
              ir_enter
              ir_call (freeBlockNoRefundSpec m.Heap m.Block hdrBuf hdrCap pa sa deps.deallocSN)
              · ir_steps; ir_alloca_reclaim selfPtr [48, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB10
              · exact ⟨hdrBuf, hdrCap, rfl⟩
          have hB6 : IRReaches spqrUcRecvEkIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 6 [.i64 selfPtr, .i64 hdrBuf]
              (errBase ∗ ptsToUninit selfPtr 0x18 ∗ s6) tailPost := by
            dsimp only [errBase, s6]; ir_enter; ir_steps; ir_branch hmk0
            · have hc0 := cap_eq_zero_of_bv hmk_cap (by simpa using hmk0)
              subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hmk_le)
              ir_alloca_reclaim selfPtr [24, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB8
            · have hcnz : mkCap ≠ 0 := by rintro rfl; simp at hmk0
              ir_sep_apply (byteVecTail_reclaim m hcnz hmk_le hmk_cap)
              ir_enter; ir_steps
              ir_call (freeBlockNoRefundSpec m.Heap m.Block mkBuf mkCap pa sa deps.deallocSN)
              · ir_steps; ir_alloca_reclaim selfPtr [24, 8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB8
              · exact ⟨mkBuf, mkCap, rfl⟩
          have hB4 : IRReaches spqrUcRecvEkIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 128 ∗ emp) 4 [.i64 selfPtr, .i64 hdrBuf]
              (errBase ∗ s4) tailPost := by
            dsimp only [errBase, s4]; ir_enter; ir_steps; ir_branch hrk0
            · have hc0 := cap_eq_zero_of_bv hrk_cap (by simpa using hrk0)
              subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hrk_le)
              ir_alloca_reclaim selfPtr [8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB6
            · have hcnz : rkCap ≠ 0 := by rintro rfl; simp at hrk0
              ir_sep_apply (byteVecTail_reclaim m hcnz hrk_le hrk_cap)
              ir_enter; ir_steps
              ir_call (freeBlockNoRefundSpec m.Heap m.Block rkBuf rkCap pa sa deps.deallocSN)
              · ir_steps; ir_alloca_reclaim selfPtr [8, 8, 8]; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase]; sep_perm) hB6
              · exact ⟨rkBuf, rkCap, rfl⟩
          ir_branch hek0
          · ir_sep_apply herr_out
            ir_sep_apply (vecHdr_uninit ekVecPtr (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length))
            have hc0 := cap_eq_zero_of_bv hek_cap (by simpa using hek0)
            subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hek_le)
            exact VDec.IR.IRReaches.conseq (by dsimp only [errBase, s4, s6, s8, s10, s12]; sep_perm) hB4
          · ir_sep_apply herr_out
            ir_sep_apply (vecHdr_uninit ekVecPtr (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length))
            have hcnz : ekCap ≠ 0 := by rintro rfl; simp at hek0
            ir_sep_apply (byteVecTail_reclaim m hcnz hek_le hek_cap)
            ir_enter
            ir_call (freeBlockNoRefundSpec m.Heap m.Block ekBuf ekCap pa sa deps.deallocSN)
            · ir_steps; exact VDec.IR.IRReaches.conseq (by dsimp only [errBase, s4, s6, s8, s10, s12]; sep_perm) hB4
            · exact ⟨ekBuf, ekCap, rfl⟩
    · exact ⟨hdrBuf, ekBuf, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk
