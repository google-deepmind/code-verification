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
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase

/-!
# SPQR v1.6.0 `Ct1Sent::recv_ek` Proof (`ChunkedRecvCtRecvEk`)

Proves `AbiCallOk` for `unchunked::send_ct::Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem Error spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1Sent
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  SpqrErrorOwn SpqrErrorBytesMatch
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  reclaim_byteVec_buf
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx ct1SentRecvEkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  mlKemValidatePkCallSpec_frameX16 mlKemValidatePkCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  Ct1SentRecvEkResOwn ct1SentRecvEkSpec
)

attribute [local simp]
  mlKemValidatePkCallSpec_frameX16 mlKemValidatePkCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-- Stack budget for `Ct1Sent::recv_ek`. -/
@[expose] def ct1RecvEkStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0xd0 + Nat.max deps.validatePkSN deps.deallocSN

/-! ## 1. Pure, Framing, & `Vec<u8>` Unpack/Drop Helpers -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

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
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hpure
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left hpure)
  by_cases hc : cap = 0
  · subst hc
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]
    exact Entails.rfl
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
  apply Entails.trans _ (sepExists_intro _ cap); apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hle, hcap, hne, hbuf⟩)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs; simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 := by
  rw [beq_iff_eq]; constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  · rintro rfl; rfl

private theorem byteVecTail_zero {block : BitVec 64 → Nat → SepProp}
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ 0) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail block 0 bufPtr bs.length) ⊢ emp := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil]; unfold ByteVecTail; simp only [↓reduceIte, ptsTo_nil, emp_sepConj]; exact Entails.rfl

private theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hc : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hc, ↓reduceIte]
  exact reclaim_byteVec_buf m hle hcap

private theorem vecHdr_uninit (p : BitVec 64) (hbnd : p.toNat + 24 ≤ 2 ^ 64) (a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split2 p 8 16 (by decide), ptsToUninit_split2 (p + 8#64) 8 8 (by decide)]
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by simp [BitVec.add_assoc]
  rw [h16]
  have _ := hbnd
  sep_frame

@[local simp] private theorem leBytes128_word128_pair64 (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := by
  rw [← Carbon.Pure.leBytes128_append b a, Carbon.word128OfBytesLE_leBytes128]
@[local simp] private theorem leBytes128_word128_quad64_zero (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
  rw [← Carbon.Pure.leBytes128_append b a, Carbon.word128OfBytesLE_append_leBytes128_zero]
@[local simp] private theorem leBytes128_word128_quad64_sixteen (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 16) =
      leBytes64 c ++ leBytes64 d := by
  rw [← Carbon.Pure.leBytes128_append b a, ← Carbon.Pure.leBytes128_append d c,
      Carbon.word128OfBytesLE_append_leBytes128_sixteen, Carbon.word128OfBytesLE_leBytes128]
@[local simp] private theorem leBytes128_word128_quad64_sixteen_assoc (a b c d : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
      leBytes64 c ++ leBytes64 d := by
  rw [← List.append_assoc, leBytes128_word128_quad64_sixteen]
@[local simp] private theorem readSlice_quad64 (a b c d : BitVec 64) :
    Carbon.Pure.readSlice ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      (leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d) := by
  simp [Carbon.Pure.readSlice]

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

private theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post
  rcases h with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, _, _, _⟩
  rfl

private structure GprSpEq (pre post : MachineRegs) : Prop where
  (x19_eq : post.x19 = pre.x19 := by rfl) (x20_eq : post.x20 = pre.x20 := by rfl)
  (x21_eq : post.x21 = pre.x21 := by rfl) (x22_eq : post.x22 = pre.x22 := by rfl)
  (x23_eq : post.x23 = pre.x23 := by rfl) (x24_eq : post.x24 = pre.x24 := by rfl)
  (x25_eq : post.x25 = pre.x25 := by rfl) (x26_eq : post.x26 = pre.x26 := by rfl)
  (x27_eq : post.x27 = pre.x27 := by rfl) (x28_eq : post.x28 = pre.x28 := by rfl)
  (x29_eq : post.x29 = pre.x29 := by rfl) (sp_eq : post.sp = pre.sp := by rfl)
private structure SimdEq (pre post : MachineRegs) : Prop where
  (d8_eq : post.simd.v8.truncate 64 = pre.simd.v8.truncate 64 := by rfl)
  (d9_eq : post.simd.v9.truncate 64 = pre.simd.v9.truncate 64 := by rfl)
  (d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl)
  (d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl)
  (d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl)
  (d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl)
  (d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl)
  (d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl)
private theorem cs_mk {pre post : MachineRegs} (hg : GprSpEq pre post) (hs : SimdEq pre post) :
    CalleeSavedPreserved pre post :=
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }
private theorem SimdEq.trans {a b c : MachineRegs} (h1 : SimdEq a b) (h2 : SimdEq b c) : SimdEq a c :=
  { d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }
private theorem cs_to_simd {a b : MachineRegs} (h : CalleeSavedPreserved a b) : SimdEq a b :=
  { d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }
private theorem cs_step_base {rb_base r r' : MachineRegs} (hcs : CalleeSavedPreserved rb_base r)
    (hg : GprSpEq rb_base r' := by exact {}) (hs : SimdEq r r' := by exact {}) :
    CalleeSavedPreserved rb_base r' := cs_mk hg ((cs_to_simd hcs).trans hs)
private theorem cs_step_call {rb_base r r_mid rb_ret r_after : MachineRegs}
    (hcs_in : CalleeSavedPreserved rb_base r) (hcall : CalleeSavedPreserved r_mid rb_ret)
    (hg : GprSpEq rb_base r_after := by exact {})
    (hs1 : SimdEq r r_mid := by exact {}) (hs2 : SimdEq rb_ret r_after := by exact {}) :
    CalleeSavedPreserved rb_base r_after :=
  cs_mk hg (((cs_to_simd hcs_in).trans hs1).trans ((cs_to_simd hcall).trans hs2))
private theorem cs_from_pk {rb_base r_pre r_pk r_after : MachineRegs}
    (hpk : CalleeSavedPreserved r_pre r_pk) (hg : GprSpEq rb_base r_after := by exact {})
    (hs1 : SimdEq rb_base r_pre := by exact {}) (hs2 : SimdEq r_pk r_after := by exact {}) :
    CalleeSavedPreserved rb_base r_after := cs_mk hg ((hs1.trans (cs_to_simd hpk)).trans hs2)
private theorem cs_from_pk_call {rb_base r_pre r_pk r_mid rb_ret r_after : MachineRegs}
    (hpk : CalleeSavedPreserved r_pre r_pk) (hcall : CalleeSavedPreserved r_mid rb_ret)
    (hg : GprSpEq rb_base r_after := by exact {}) (hs1 : SimdEq rb_base r_pre := by exact {})
    (hs2 : SimdEq r_pk r_mid := by exact {}) (hs3 : SimdEq rb_ret r_after := by exact {}) :
    CalleeSavedPreserved rb_base r_after :=
  cs_mk hg ((((hs1.trans (cs_to_simd hpk)).trans hs2).trans (cs_to_simd hcall)).trans hs3)
private theorem full_to_uninit (p : BitVec 64) {bs : List (BitVec 8)} :
    ptsTo p .full bs ⊢ |==> ptsToUninit p bs.length := ptsTo_uninit_of_full p bs
private theorem u64_to_uninit (p : BitVec 64) {v : BitVec 64} :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [Carbon.length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem erroneous_error_own (p : BitVec 64) (hbnd : p.toNat + 0x18 ≤ 2 ^ 64)
    (tail23 : List (BitVec 8)) (htail : tail23.length = 23) :
    (ptsToU8 p .full 12#8 ∗ ptsTo (p + 1#64) .full tail23) ⊢
      SpqrErrorOwn p .full .erroneousDataReceived := by
  unfold SpqrErrorOwn ptsToU8
  have hm : (ptsTo p .full [12#8] ∗ ptsTo (p + 1#64) .full tail23) =
      ptsTo p .full (12#8 :: tail23) := by
    simpa using (ptsTo_append (addr := p) (dq := .full) (bs1 := [12#8]) (bs2 := tail23)
      (by simp; omega)).symm
  rw [hm]
  apply Entails.trans _ (sepExists_intro _ (12#8 :: tail23))
  have hmatch : SpqrErrorBytesMatch (12#8 :: tail23) .erroneousDataReceived :=
    ⟨by simp [htail], rfl, trivial⟩
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hmatch⟩)
  dsimp only
  sep_cancel

private theorem pull_front (P : SepProp) : P = P := rfl
private theorem pull_regs {r : MachineRegs} : regsOwn r = regsOwn r := rfl
private theorem pull_eq64 {a : BitVec 64} (v : BitVec 64) : (⌜a = v⌝ : SepProp) = ⌜a = v⌝ := rfl
private theorem pull_or_eq64 {a : BitVec 64} (v1 v2 : BitVec 64) :
    (⌜a = v1 ∨ a = v2⌝ : SepProp) = ⌜a = v1 ∨ a = v2⌝ := rfl

private theorem join_step {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_base r_cur : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hnext : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ Q) post)
    (hcs : CalleeSavedPreserved rb_base r_cur)
    (hperm : P ⊢ Q) :
    Reaches onExit pc (ctx ∗ regsOwn r_cur ∗ P) post :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm)) (hnext r_cur hcs)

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
  apply pure_sepConj_elim_left; intro _
  refine Entails.trans (sepConj_mono (pure_sepConj_elim_left fun _ => Entails.rfl) Entails.rfl) ?_
  sep_perm

private theorem reaches_unpack_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hk : ∀ cap bufPtr,
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length ∗ rest) post) :
    Reaches onExit pc (SpqrByteVecOwn block hdrPtr .full bs ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono (spqrByteVecOwn_unpack block hdrPtr bs) Entails.rfl) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5

/-! ## 2. `Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`) -/

set_option maxHeartbeats 400000 in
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
  have hv48 := hpl.ven_ct1_recv_ek 0x48 (by decide)
  have hv78 := hpl.ven_ct1_recv_ek 0x78 (by decide)
  have hv8c := hpl.ven_ct1_recv_ek 0x8c (by decide)
  have hva0 := hpl.ven_ct1_recv_ek 0xa0 (by decide)
  have hvb4 := hpl.ven_ct1_recv_ek 0xb4 (by decide)
  have hvc8 := hpl.ven_ct1_recv_ek 0xc8 (by decide)
  have hv154 := hpl.ven_ct1_recv_ek 0x154 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ct1SentRecvEkSpec, ct1RecvEkStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hnop, _, hout_bnd, _, hself_bnd, _, hek_bnd⟩ => ?_
  obtain ⟨hep_eq, hres_split⟩ := recv_ek_no_panic hnop
  subst hep_eq
  subst hx0 hx1 hx3
  sep_rw [unchunkedCt1SentOwn_strip_pure m.Block rb.x1 self]
  sep_rw [pull_front (SpqrByteVecOwn m.Block rb.x1 .full self.auth.rootKey)]
  refine reaches_unpack_byteVec rb.x1 self.auth.rootKey fun rkCap rkBuf hrk_h hrk_le hrk_cap hrk_ne hrk_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block (rb.x1 + 24#64) .full self.auth.macKey)]
  refine reaches_unpack_byteVec (rb.x1 + 24#64) self.auth.macKey fun mkCap mkBuf hmk_h hmk_le hmk_cap hmk_ne hmk_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block (rb.x1 + 0x30#64) .full self.hdr)]
  refine reaches_unpack_byteVec (rb.x1 + 0x30#64) self.hdr fun hdrCap hdrBuf hhdr_h hhdr_le hhdr_cap hhdr_ne hhdr_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block (rb.x1 + 0x48#64) .full self.es)]
  refine reaches_unpack_byteVec (rb.x1 + 0x48#64) self.es fun esCap esBuf hes_h hes_le hes_cap hes_ne hes_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block (rb.x1 + 0x60#64) .full self.ct1)]
  refine reaches_unpack_byteVec (rb.x1 + 0x60#64) self.ct1 fun ct1Cap ct1Buf hct1_h hct1_le hct1_cap hct1_ne hct1_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block rb.x3 .full ek)]
  refine reaches_unpack_byteVec rb.x3 ek fun ekCap ekBuf hek_h hek_le hek_cap hek_ne hek_buf => ?_
  have h_ek8_8 : (rb.x3 + 8#64) + 8#64 = rb.x3 + 16#64 := by simp [BitVec.add_assoc]
  have h_hdr38 : (rb.x1 + 0x30#64) + 8#64 = rb.x1 + 0x38#64 := by simp [BitVec.add_assoc]
  have h_hdr40 : (rb.x1 + 0x30#64) + 16#64 = rb.x1 + 0x40#64 := by simp [BitVec.add_assoc]
  have h_hdr38_8 : (rb.x1 + 0x38#64) + 8#64 = rb.x1 + 0x40#64 := by simp [BitVec.add_assoc]
  rw [← h_ek8_8]
  sep_rw [ptsToU64_pair_eq (rb.x3 + 8#64) ekBuf (BitVec.ofNat 64 ek.length)]
  rw [h_hdr38, h_hdr40, ← h_hdr38_8]
  sep_rw [ptsToU64_pair_eq (rb.x1 + 0x38#64) hdrBuf (BitVec.ofNat 64 self.hdr.length)]
  sym_stack_alloc 0xd0
  rw [ptsToUninit_split2 (rb.sp - 0xd0#64) 144 64 (by decide),
      ptsToUninit_split2 (rb.sp - 0xd0#64) 8 136 (by decide),
      ptsToUninit_split2 ((rb.sp - 0xd0#64) + 8#64) 8 128 (by decide),
      ptsToUninit_split2 ((rb.sp - 0xd0#64) + 144#64) 16 48 (by decide),
      ptsToUninit_split2 (((rb.sp - 0xd0#64) + 144#64) + 16#64) 16 32 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0xd0#64) + 144#64) + 16#64) + 16#64) 16 16 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps; sym_branch hcmp
  · exact False.elim ((bne_iff_ne.mp hcmp) hx2)
  rw [hx2]; sym_steps
  have hpk := deps.validate_pk_ok hdrBuf ekBuf .full .full self.hdr ek
  sym_call hpk
  sep_rw [← ptsToU64_pair_eq (rb.x3 + 8#64) ekBuf (BitVec.ofNat 64 ek.length),
          ← ptsToU64_pair_eq (rb.x1 + 0x38#64) hdrBuf (BitVec.ofNat 64 self.hdr.length)]
  rw [h_ek8_8, h_hdr38_8]
  have hsp0_b : (rb.sp - 0xd0#64).toNat + 144 ≤ 2 ^ 64 := by bv_omega
  by_cases hvalid : K.validPkBytes self.hdr ek
  · -- VALID PATH (`0xdc..0x16c`)
    simp only [hvalid, ↓reduceIte] at hres_split ⊢
    sep_rw [pull_eq64 0xff#64]
    apply Reaches.pure_left; intro hx0_ff
    sym_steps
    sym_branch hbics
    · have h_rk_pair := ptsToU64_pair_eq rb.x1 (BitVec.ofNat 64 rkCap) rkBuf
      have h_rkmk_pair : (ptsToU64 (rb.x1 + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
          ptsToU64 (rb.x1 + 0x18#64) .full (BitVec.ofNat 64 mkCap)) =
          ptsTo (rb.x1 + 16#64) .full
            (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap)) := by
        have h16_8 : (rb.x1 + 16#64) + 8#64 = rb.x1 + 0x18#64 := by simp [BitVec.add_assoc]
        rw [← h16_8]; exact ptsToU64_pair_eq (rb.x1 + 16#64) _ _
      have h_auth32 :
          (ptsTo rb.x1 .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ∗
            ptsTo (rb.x1 + 16#64) .full
              (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))) =
          ptsTo rb.x1 .full
            ((leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ++
             (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))) := by
        simpa only [List.length_append, Carbon.length_leBytes64] using
          (ptsTo_append (addr := rb.x1) (dq := .full)
            (bs1 := leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf)
            (bs2 := leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))
            (by simp only [List.length_append, Carbon.length_leBytes64]; omega)).symm
      have h_mk_tail : (ptsToU64 (rb.x1 + 0x20#64) .full mkBuf ∗
          ptsToU64 (rb.x1 + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length)) =
          ptsTo (rb.x1 + 0x20#64) .full
            (leBytes64 mkBuf ++ leBytes64 (BitVec.ofNat 64 self.auth.macKey.length)) := by
        have h20_8 : (rb.x1 + 0x20#64) + 8#64 = rb.x1 + 0x28#64 := by simp [BitVec.add_assoc]
        rw [← h20_8]; exact ptsToU64_pair_eq (rb.x1 + 0x20#64) _ _
      have h_es_pair : (ptsToU64 (rb.x1 + 0x48#64) .full (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (rb.x1 + 0x50#64) .full esBuf) =
          ptsTo (rb.x1 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 esCap) ++ leBytes64 esBuf) := by
        have h48_8 : (rb.x1 + 0x48#64) + 8#64 = rb.x1 + 0x50#64 := by simp [BitVec.add_assoc]
        rw [← h48_8]; exact ptsToU64_pair_eq (rb.x1 + 0x48#64) _ _
      have h_ct_pair : (ptsToU64 (rb.x1 + 0x60#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (rb.x1 + 0x68#64) .full ct1Buf) =
          ptsTo (rb.x1 + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) := by
        have h60_8 : (rb.x1 + 0x60#64) + 8#64 = rb.x1 + 0x68#64 := by simp [BitVec.add_assoc]
        rw [← h60_8]; exact ptsToU64_pair_eq (rb.x1 + 0x60#64) _ _
      have h_ek_pair := ptsToU64_pair_eq rb.x3 (BitVec.ofNat 64 ekCap) ekBuf
      sep_rw [Entails.of_eq h_rk_pair, Entails.of_eq h_rkmk_pair, Entails.of_eq h_auth32,
              Entails.of_eq h_mk_tail, Entails.of_eq h_es_pair, Entails.of_eq h_ct_pair,
              Entails.of_eq h_ek_pair]
      rw [ptsToUninit_split2 ((rb.sp - 0xd0#64) + 0x10#64) 64 64 (by decide),
          ptsToUninit_split2 ((rb.sp - 0xd0#64) + 0x10#64) 32 32 (by decide),
          ptsToUninit_split2 (((rb.sp - 0xd0#64) + 0x10#64) + 64#64) 32 32 (by decide),
          ptsToUninit_split2 (((rb.sp - 0xd0#64) + 0x10#64) + 64#64) 8 24 (by decide),
          ptsToUninit_split2 ((((rb.sp - 0xd0#64) + 0x10#64) + 64#64) + 8#64) 16 8 (by decide),
          ptsToUninit_split2 ((((rb.sp - 0xd0#64) + 0x10#64) + 64#64) + 32#64) 16 16 (by decide),
          ptsToUninit_split2 (((((rb.sp - 0xd0#64) + 0x10#64) + 64#64) + 32#64) + 16#64) 8 8 (by decide)]
      rw [ptsToUninit_split2 rb.x0 64 64 (by decide),
          ptsToUninit_split2 rb.x0 32 32 (by decide),
          ptsToUninit_split2 (rb.x0 + 64#64) 16 48 (by decide),
          ptsToUninit_split2 ((rb.x0 + 64#64) + 16#64) 32 16 (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      sym_steps to 0x11c
      simp only [Carbon.Pure.leBytes128_append, leBytes128_word128_quad64_sixteen_assoc]
      have hsp50_merge :
          (ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 self.es.length)) ∗
            ptsTo ((rb.sp - 0xd0#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf) ∗
            ptsTo ((rb.sp - 0xd0#64) + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 ek.length))) =
          ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full
            ((leBytes64 (BitVec.ofNat 64 self.es.length) ++ leBytes64 (BitVec.ofNat 64 ekCap)) ++
             (leBytes64 ekBuf ++ leBytes64 (BitVec.ofNat 64 ek.length))) := by
        have h50_b := add_ofNat_bound (n1 := 0x50) (n2 := 32) (by omega : (rb.sp - 0xd0#64).toNat + 0x70 ≤ 2 ^ 64)
        have hm1 :
            (ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 self.es.length)) ∗
              ptsTo ((rb.sp - 0xd0#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf)) =
            ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full
              (leBytes64 (BitVec.ofNat 64 self.es.length) ++ (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf)) := by
          simpa only [List.length_append, Carbon.length_leBytes64,
            BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            (ptsTo_append (addr := (rb.sp - 0xd0#64) + 0x50#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 self.es.length))
              (bs2 := leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf)
              (by simp only [List.length_append, Carbon.length_leBytes64]; omega)).symm
        have hm2 :
            (ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full
              (leBytes64 (BitVec.ofNat 64 self.es.length) ++ (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf)) ∗
              ptsTo ((rb.sp - 0xd0#64) + 0x68#64) .full (leBytes64 (BitVec.ofNat 64 ek.length))) =
            ptsTo ((rb.sp - 0xd0#64) + 0x50#64) .full
              ((leBytes64 (BitVec.ofNat 64 self.es.length) ++ (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf)) ++
               leBytes64 (BitVec.ofNat 64 ek.length)) := by
          simpa only [List.length_append, Carbon.length_leBytes64,
            BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            (ptsTo_append (addr := (rb.sp - 0xd0#64) + 0x50#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 self.es.length) ++ (leBytes64 (BitVec.ofNat 64 ekCap) ++ leBytes64 ekBuf))
              (bs2 := leBytes64 (BitVec.ofNat 64 ek.length))
              (by simp only [List.length_append, Carbon.length_leBytes64]; omega)).symm
        rw [← sepConj_assoc, hm1, hm2]; simp only [List.append_assoc]
      sep_rw [hsp50_merge]
      sym_steps to 0x134
      simp only [Carbon.Pure.leBytes128_append, leBytes128_word128_quad64_sixteen_assoc]
      have hout_assemble :
          (ptsTo rb.x0 .full
              ((leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ++
               (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))) ∗
            ptsTo (rb.x0 + 0x20#64) .full
              ((leBytes64 mkBuf ++ leBytes64 (BitVec.ofNat 64 self.auth.macKey.length)) ++
               (leBytes64 (BitVec.ofNat 64 esCap) ++ leBytes64 esBuf)) ∗
            ptsTo (rb.x0 + 0x40#64) .full
              (leBytes64 (BitVec.ofNat 64 self.es.length) ++ leBytes64 (BitVec.ofNat 64 ekCap)) ∗
            ptsTo (rb.x0 + 0x50#64) .full
              ((leBytes64 ekBuf ++ leBytes64 (BitVec.ofNat 64 ek.length)) ++
               (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf)) ∗
            ptsTo (rb.x0 + 0x70#64) .full
              (leBytes64 (BitVec.ofNat 64 self.ct1.length) ++ leBytes64 self.epoch) ∗
            ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
            ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
            ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
            ptsTo ekBuf .full ek ∗ ByteVecTail m.Block ekCap ekBuf ek.length ∗
            ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length) ⊢
            Ct1SentRecvEkResOwn m.Block rb.x0 .full (self.recv_ek K self.epoch ek) := by
        rw [hres_split]; dsimp only [Ct1SentRecvEkResOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
        have h20_b := add_ofNat_bound (n1 := 0x20) (n2 := 32) (by omega : rb.x0.toNat + 0x40 ≤ 2 ^ 64)
        have h50_b := add_ofNat_bound (n1 := 0x50) (n2 := 32) (by omega : rb.x0.toNat + 0x70 ≤ 2 ^ 64)
        rw [ptsTo_append (addr := rb.x0)
              (by simp only [List.length_append, Carbon.length_leBytes64]; omega),
            ptsTo_append (addr := rb.x0 + 0x20#64)
              (by simp only [List.length_append, Carbon.length_leBytes64]; omega),
            ptsTo_append (addr := rb.x0 + 0x50#64)
              (by simp only [List.length_append, Carbon.length_leBytes64]; omega)]
        simp only [List.length_append, Carbon.length_leBytes64,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        rw [← ptsToU64_pair_eq rb.x0, ← ptsToU64_pair_eq (rb.x0 + 16#64),
            ← ptsToU64_pair_eq (rb.x0 + 32#64), ← ptsToU64_pair_eq (rb.x0 + 48#64),
            ← ptsToU64_pair_eq (rb.x0 + 64#64), ← ptsToU64_pair_eq (rb.x0 + 80#64),
            ← ptsToU64_pair_eq (rb.x0 + 96#64), ← ptsToU64_pair_eq (rb.x0 + 112#64)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have hrk_p := spqrByteVecOwn_pack m.Block rb.x0 rkBuf rkCap self.auth.rootKey
          (by omega) hrk_le hrk_cap hrk_ne hrk_buf
        have hmk_p := spqrByteVecOwn_pack m.Block (rb.x0 + 24#64) mkBuf mkCap self.auth.macKey
          (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hmk_le hmk_cap hmk_ne hmk_buf
        have hes_p := spqrByteVecOwn_pack m.Block (rb.x0 + 48#64) esBuf esCap self.es
          (add_ofNat_bound (n1 := 48) (n2 := 24) (by omega)) hes_le hes_cap hes_ne hes_buf
        have hek_p := spqrByteVecOwn_pack m.Block (rb.x0 + 72#64) ekBuf ekCap ek
          (add_ofNat_bound (n1 := 72) (n2 := 24) (by omega)) hek_le hek_cap hek_ne hek_buf
        have hct_p := spqrByteVecOwn_pack m.Block (rb.x0 + 96#64) ct1Buf ct1Cap self.ct1
          (add_ofNat_bound (n1 := 96) (n2 := 24) (by omega)) hct1_le hct1_cap hct1_ne hct1_buf
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmk_p hes_p hek_p hct_p
        sep_rw [hrk_p, hmk_p, hes_p, hek_p, hct_p]
        sep_cancel
        omega
      sep_rw [hout_assemble,
        full_to_uninit rb.x1, full_to_uninit (rb.x1 + 32#64),
        u64_to_uninit (rb.x1 + 48#64), u64_to_uninit (rb.x1 + 56#64), u64_to_uninit (rb.x1 + 64#64),
        full_to_uninit (rb.x1 + 72#64), u64_to_uninit (rb.x1 + 88#64),
        full_to_uninit (rb.x1 + 96#64), u64_to_uninit (rb.x1 + 112#64), u64_to_uninit (rb.x1 + 120#64),
        full_to_uninit rb.x3, u64_to_uninit (rb.x3 + 16#64)]
      simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd]
      have huninit_x1 :
          ptsToUninit rb.x1 0x80 =
          (ptsToUninit rb.x1 32 ∗ ptsToUninit (rb.x1 + 32#64) 16 ∗
            ptsToUninit (rb.x1 + 48#64) 8 ∗ ptsToUninit (rb.x1 + 56#64) 8 ∗
            ptsToUninit (rb.x1 + 64#64) 8 ∗ ptsToUninit (rb.x1 + 72#64) 16 ∗
            ptsToUninit (rb.x1 + 88#64) 8 ∗ ptsToUninit (rb.x1 + 96#64) 16 ∗
            ptsToUninit (rb.x1 + 112#64) 8 ∗ ptsToUninit (rb.x1 + 120#64) 8) := by
        rw [ptsToUninit_split2 rb.x1 64 64 (by decide),
            ptsToUninit_split2 rb.x1 32 32 (by decide),
            ptsToUninit_split2 (rb.x1 + 32#64) 16 16 (by decide),
            ptsToUninit_split2 ((rb.x1 + 32#64) + 16#64) 8 8 (by decide),
            ptsToUninit_split2 (rb.x1 + 64#64) 32 32 (by decide),
            ptsToUninit_split2 (rb.x1 + 64#64) 8 24 (by decide),
            ptsToUninit_split2 ((rb.x1 + 64#64) + 8#64) 16 8 (by decide),
            ptsToUninit_split2 ((rb.x1 + 64#64) + 32#64) 16 16 (by decide),
            ptsToUninit_split2 (((rb.x1 + 64#64) + 32#64) + 16#64) 8 8 (by decide)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
      have huninit_x3 := ptsToUninit_split2 rb.x3 16 8 (by decide)
      sym_branch hcbz_hdr
      · have hc0 : hdrCap = 0 := (cap_ofNat64_eq_zero_iff hhdr_cap).mp hcbz_hdr
        subst hc0; sep_rw [byteVecTail_zero hhdr_le]
        sym_steps; sym_stack_free; sym_ret
        apply Entails.trans _ (Carbon.bupd_intro _)
        apply Entails.trans _ (sepExists_intro _ pa)
        refine Entails.trans ?_ (pure_intro_left le_rfl)
        rw [huninit_x1, huninit_x3]; sep_frame
      · have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hcbz_hdr
        sep_rw [byteVecTail_reclaim m hcnz hhdr_le hhdr_cap]
        sym_steps; sym_stack_free
        have hfree := deps.dealloc_no_refund_ok hdrBuf hdrCap pa sa
        sym_call hfree
        apply Entails.trans _ (sepExists_intro _ pa)
        refine Entails.trans ?_ (pure_intro_left le_rfl)
        rw [huninit_x1, huninit_x3]; sep_frame
    · exfalso; rw [hx0_ff] at hbics; simp at hbics
  · -- ERROR PATH (`0x58..0xd8`, `0x13c..0x16c`)
    simp only [hvalid, Bool.false_eq_true, ↓reduceIte] at hres_split ⊢
    sep_rw [pull_or_eq64 0#64 2#64]
    apply Reaches.pure_left; intro hx0_err
    rw [ptsToUninit_split2 rb.x0 8 120 (by decide),
        ptsToUninit_split2 (rb.x0 + 8#64) 1 119 (by decide),
        ptsToUninit_split2 ((rb.x0 + 8#64) + 1#64) 23 96 (by decide)]
    simp only [BitVec.add_assoc]
    sep_rw [pull_front (ptsToUninit (rb.x0 + 9#64) 23)]
    refine Reaches.materialize_uninit (rb.x0 + 9#64) 23 fun errTail23 herr23 => ?_
    sep_rw [pull_front (ptsToUninit (rb.x0 + 0x20#64) 96)]
    refine Reaches.materialize_uninit (rb.x0 + 0x20#64) 96 fun pad96 hpad96 => ?_
    sym_steps
    sym_branch hbics
    · exfalso; rcases hx0_err with hx0 | hx0 <;> (rw [hx0] at hbics; simp at hbics)
    · sym_steps to 0x6c
      have herr_out :
          (ptsToU64 rb.x0 .full vecNoneNicheWord ∗
            ptsToU8 (rb.x0 + 8#64) .full 12#8 ∗
            ptsTo (rb.x0 + 9#64) .full errTail23 ∗
            ptsTo (rb.x0 + 0x20#64) .full pad96) ⊢
            Ct1SentRecvEkResOwn m.Block rb.x0 .full (self.recv_ek K self.epoch ek) := by
        rw [hres_split]; dsimp only [Ct1SentRecvEkResOwn]
        have h9 : (rb.x0 + 8#64) + 1#64 = rb.x0 + 9#64 := by simp [BitVec.add_assoc]
        have herr := erroneous_error_own (rb.x0 + 8#64)
          (add_ofNat_bound (n1 := 8) (n2 := 0x18) (by omega)) errTail23 herr23
        rw [h9] at herr
        sep_rw [herr]
        apply Entails.trans _ (sepExists_intro _ pad96)
        refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, hpad96⟩)
        sep_perm
      sep_rw [herr_out]
      let hdrAtoms : SepProp :=
        ptsToU64 rb.x1 .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (rb.x1 + 8#64) .full rkBuf ∗
        ptsToU64 (rb.x1 + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
        ptsToU64 (rb.x1 + 0x18#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (rb.x1 + 0x20#64) .full mkBuf ∗
        ptsToU64 (rb.x1 + 0x28#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
        ptsToU64 (rb.x1 + 0x30#64) .full (BitVec.ofNat 64 hdrCap) ∗ ptsToU64 (rb.x1 + 0x38#64) .full hdrBuf ∗
        ptsToU64 (rb.x1 + 0x40#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
        ptsToU64 (rb.x1 + 0x48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (rb.x1 + 0x50#64) .full esBuf ∗
        ptsToU64 (rb.x1 + 0x58#64) .full (BitVec.ofNat 64 self.es.length) ∗
        ptsToU64 (rb.x1 + 0x60#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (rb.x1 + 0x68#64) .full ct1Buf ∗
        ptsToU64 (rb.x1 + 0x70#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsToU64 (rb.x1 + 0x78#64) .full self.epoch ∗
        ptsToU64 rb.x3 .full (BitVec.ofNat 64 ekCap) ∗ ptsToU64 (rb.x3 + 8#64) .full ekBuf ∗
        ptsToU64 (rb.x3 + 16#64) .full (BitVec.ofNat 64 ek.length) ∗
        ptsToUninit (rb.sp - 0xd0#64) 8 ∗ ptsTo ((rb.sp - 0xd0#64) + 8#64) .full (leBytes64 self.epoch) ∗
        ptsToUninit ((rb.sp - 0xd0#64) + 0x10#64) 128
      have hhdrs_uninit :
          hdrAtoms ⊢ |==> (ptsToUninit rb.x1 0x80 ∗ ptsToUninit rb.x3 24 ∗ ptsToUninit (rb.sp - 0xd0#64) 144) := by
        dsimp only [hdrAtoms]
        have hrk_u := vecHdr_uninit rb.x1 hrk_h (BitVec.ofNat 64 rkCap) rkBuf (BitVec.ofNat 64 self.auth.rootKey.length)
        have hmk_u := vecHdr_uninit (rb.x1 + 0x18#64) hmk_h (BitVec.ofNat 64 mkCap) mkBuf (BitVec.ofNat 64 self.auth.macKey.length)
        have hhdr_u := vecHdr_uninit (rb.x1 + 0x30#64) hhdr_h (BitVec.ofNat 64 hdrCap) hdrBuf (BitVec.ofNat 64 self.hdr.length)
        have hes_u := vecHdr_uninit (rb.x1 + 0x48#64) hes_h (BitVec.ofNat 64 esCap) esBuf (BitVec.ofNat 64 self.es.length)
        have hct_u := vecHdr_uninit (rb.x1 + 0x60#64) hct1_h (BitVec.ofNat 64 ct1Cap) ct1Buf (BitVec.ofNat 64 self.ct1.length)
        have hek_u := vecHdr_uninit rb.x3 hek_h (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length)
        simp only [BitVec.add_assoc] at hmk_u hhdr_u hes_u hct_u
        sep_rw [hrk_u, hmk_u, hhdr_u, hes_u, hct_u, hek_u]
        rw [ptsToUninit_split2 rb.x1 48 80 (by decide),
            ptsToUninit_split2 rb.x1 24 24 (by decide),
            ptsToUninit_split2 (rb.x1 + 48#64) 48 32 (by decide),
            ptsToUninit_split2 (rb.x1 + 48#64) 24 24 (by decide),
            ptsToUninit_split2 ((rb.x1 + 48#64) + 48#64) 24 8 (by decide),
            ptsToUninit_split2 (rb.sp - 0xd0#64) 16 128 (by decide),
            ptsToUninit_split2 (rb.sp - 0xd0#64) 8 8 (by decide)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sep_frame
      dsimp only [hdrAtoms] at hhdrs_uninit
      have hsp_sp0 : (rb.sp - 0xd0#64).toNat % 16 = 0 := by bv_omega
      let rb_base : MachineRegs :=
        { rb with x19 := rb.x1, x20 := hdrBuf, x21 := rb.x0, x22 := self.epoch,
                  x23 := rb.x3, x24 := ekBuf, x29 := (rb.sp - 0xd0#64) + 0x90#64, sp := (rb.sp - 0xd0#64) }
      let savedCallee : SepProp :=
        ptsTo ((rb.sp - 0xd0#64) + 144#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 0xd0#64) + 160#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 0xd0#64) + 176#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 0xd0#64) + 192#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
      let postGoal : BitVec 64 → SepProp := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (0xd0 + Nat.max deps.validatePkSN deps.deallocSN) ∗
          (∃ₛ physAfter : Nat,
            ⌜pa ≤ physAfter⌝ ∗
            Ct1SentRecvEkResOwn m.Block rb.x0 .full (self.recv_ek K self.epoch ek) ∗
            ptsToUninit rb.x1 0x80 ∗ ptsToUninit rb.x3 24 ∗ m.Heap physAfter sa)
      let commonTail : SepProp :=
        StackBelow (rb.sp - 0xd0#64) (0xd0 + Nat.max deps.validatePkSN deps.deallocSN - 208) ∗
        savedCallee ∗ hdrAtoms ∗
        Ct1SentRecvEkResOwn m.Block rb.x0 .full (self.recv_ek K self.epoch ek) ∗
        m.Heap pa sa
      have hjoin_cc : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
          Reaches onExit (pl.atomAddr ct1SentRecvEkAtom.id + 0xcc#64)
            (ctx ∗ regsOwn r ∗ commonTail ∗
              ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length)
            postGoal := by
        intro r hcs; rw [callee_saved_regs_eq hcs]
        dsimp only [commonTail, hdrAtoms]; sym_steps; sym_branch hcbz
        · have hc0 : ct1Cap = 0 := (cap_ofNat64_eq_zero_iff hct1_cap).mp hcbz
          subst hc0; sep_rw [byteVecTail_zero hct1_le, hhdrs_uninit]
          dsimp only [savedCallee, postGoal]; sym_steps; sym_stack_free; sym_ret
          apply Entails.trans _ (Carbon.bupd_intro _)
          apply Entails.trans _ (sepExists_intro _ pa)
          refine Entails.trans ?_ (pure_intro_left le_rfl); sep_frame
        · have hcnz : ct1Cap ≠ 0 := by rintro rfl; simp at hcbz
          dsimp only [savedCallee, postGoal]; sym_steps
          sep_rw [byteVecTail_reclaim m hcnz hct1_le hct1_cap, hhdrs_uninit]
          sym_stack_free
          have hfree := deps.dealloc_no_refund_ok ct1Buf ct1Cap pa sa
          sym_call hfree
          apply Entails.trans _ (sepExists_intro _ pa)
          refine Entails.trans ?_ (pure_intro_left le_rfl); sep_frame
      have hjoin_b8 : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
          Reaches onExit (pl.atomAddr ct1SentRecvEkAtom.id + 0xb8#64)
            (ctx ∗ regsOwn r ∗ commonTail ∗
              ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
              ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length)
            postGoal := by
        intro r hcs_in; rw [callee_saved_regs_eq hcs_in]
        dsimp only [commonTail, hdrAtoms]; sym_steps; sym_branch hcbz
        · have hc0 : esCap = 0 := (cap_ofNat64_eq_zero_iff hes_cap).mp hcbz
          subst hc0; sep_rw [byteVecTail_zero hes_le, pull_regs, pull_front ctx]
          exact join_step hjoin_cc (cs_step_base hcs_in) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
        · have hcnz : esCap ≠ 0 := by rintro rfl; simp at hcbz
          sep_rw [byteVecTail_reclaim m hcnz hes_le hes_cap]; sym_steps
          have hfree := deps.dealloc_no_refund_ok esBuf esCap pa sa
          sym_call hfree; sep_rw [pull_regs, pull_front ctx]
          exact join_step hjoin_cc (cs_step_call hcs_in hcs) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
      have hjoin_a4 : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
          Reaches onExit (pl.atomAddr ct1SentRecvEkAtom.id + 0xa4#64)
            (ctx ∗ regsOwn r ∗ commonTail ∗
              ptsTo hdrBuf .full self.hdr ∗ ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
              ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
              ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length)
            postGoal := by
        intro r hcs_in; rw [callee_saved_regs_eq hcs_in]
        dsimp only [commonTail, hdrAtoms]; sym_steps; sym_branch hcbz
        · have hc0 : hdrCap = 0 := (cap_ofNat64_eq_zero_iff hhdr_cap).mp hcbz
          subst hc0; sep_rw [byteVecTail_zero hhdr_le, pull_regs, pull_front ctx]
          exact join_step hjoin_b8 (cs_step_base hcs_in) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
        · have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hcbz
          sep_rw [byteVecTail_reclaim m hcnz hhdr_le hhdr_cap]; sym_steps
          have hfree := deps.dealloc_no_refund_ok hdrBuf hdrCap pa sa
          sym_call hfree; sep_rw [pull_regs, pull_front ctx]
          exact join_step hjoin_b8 (cs_step_call hcs_in hcs) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
      have hjoin_90 : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
          Reaches onExit (pl.atomAddr ct1SentRecvEkAtom.id + 0x90#64)
            (ctx ∗ regsOwn r ∗ commonTail ∗
              ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
              ptsTo hdrBuf .full self.hdr ∗ ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
              ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
              ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length)
            postGoal := by
        intro r hcs_in; rw [callee_saved_regs_eq hcs_in]
        dsimp only [commonTail, hdrAtoms]; sym_steps; sym_branch hcbz
        · have hc0 : mkCap = 0 := (cap_ofNat64_eq_zero_iff hmk_cap).mp hcbz
          subst hc0; sep_rw [byteVecTail_zero hmk_le, pull_regs, pull_front ctx]
          exact join_step hjoin_a4 (cs_step_base hcs_in) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
        · have hcnz : mkCap ≠ 0 := by rintro rfl; simp at hcbz
          sep_rw [byteVecTail_reclaim m hcnz hmk_le hmk_cap]; sym_steps
          have hfree := deps.dealloc_no_refund_ok mkBuf mkCap pa sa
          sym_call hfree; sep_rw [pull_regs, pull_front ctx]
          exact join_step hjoin_a4 (cs_step_call hcs_in hcs) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
      have hjoin_7c : ∀ r : MachineRegs, CalleeSavedPreserved rb_base r →
          Reaches onExit (pl.atomAddr ct1SentRecvEkAtom.id + 0x7c#64)
            (ctx ∗ regsOwn r ∗ commonTail ∗
              ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
              ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
              ptsTo hdrBuf .full self.hdr ∗ ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
              ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
              ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length)
            postGoal := by
        intro r hcs_in; rw [callee_saved_regs_eq hcs_in]
        dsimp only [commonTail, hdrAtoms]; sym_steps; sym_branch hcbz
        · have hc0 : rkCap = 0 := (cap_ofNat64_eq_zero_iff hrk_cap).mp hcbz
          subst hc0; sep_rw [byteVecTail_zero hrk_le, pull_regs, pull_front ctx]
          exact join_step hjoin_90 (cs_step_base hcs_in) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
        · have hcnz : rkCap ≠ 0 := by rintro rfl; simp at hcbz
          sep_rw [byteVecTail_reclaim m hcnz hrk_le hrk_cap]; sym_steps
          have hfree := deps.dealloc_no_refund_ok rkBuf rkCap pa sa
          sym_call hfree; sep_rw [pull_regs, pull_front ctx]
          exact join_step hjoin_90 (cs_step_call hcs_in hcs) (by dsimp only [commonTail, hdrAtoms]; sep_perm)
      -- Initial drop at 0x6c (`ek` -> 0x7c)
      let hcs_pk := hcs
      sym_branch hcbz_ek
      · have hc0 : ekCap = 0 := (cap_ofNat64_eq_zero_iff hek_cap).mp hcbz_ek
        subst hc0; sep_rw [byteVecTail_zero hek_le, pull_regs, pull_front ctx]
        exact join_step hjoin_7c (cs_from_pk hcs_pk)
          (by dsimp only [commonTail, hdrAtoms, savedCallee]; sep_perm)
      · have hcnz : ekCap ≠ 0 := by rintro rfl; simp at hcbz_ek
        sep_rw [byteVecTail_reclaim m hcnz hek_le hek_cap]; sym_steps
        have hfree := deps.dealloc_no_refund_ok ekBuf ekCap pa sa
        sym_call hfree; sep_rw [pull_regs, pull_front ctx]
        exact join_step hjoin_7c (cs_from_pk_call hcs_pk hcs)
          (by dsimp only [commonTail, hdrAtoms, savedCallee]; sep_perm)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk
