/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedSteps
import GeneratedLean.VDec.SpqrV5ChunkedRecvCtEkDecomp

/-!
# SPQR v1.6.0 `Ct1Sent::recv_ek` Proof (`ChunkedRecvCtRecvEk`)

Proves `AbiCallOk` for `unchunked::send_ct::Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`) via
ProofLib V5 (`GeneratedLean.VDec.SpqrV5ChunkedRecvCtEkDecomp`) in [LibsignalBinary](../../../README.md).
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
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn SpqrErrorOwn extMlKemValidatePkSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx ct1SentRecvEkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps mlKemValidatePkCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (Ct1SentRecvEkResOwn ct1SentRecvEkSpec)
open GeneratedLean.VDec.SpqrV5ChunkedRecvCtEkDecomp (
  spqrChunkedRecvCtEk_cc spqrChunkedRecvCtEk_ccTable
  spqrChunkedRecvCtEk_hints spqrChunkedRecvCtEk_l1
)
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open ProofLib.V4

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
    (m : MallocngIface onExit pl) {cap : Nat} (bufPtr : BitVec 64) {bs : List (BitVec 8)}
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

private theorem pair64_128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes128 (b ++ a)) := by
  rw [ptsToU64_pair_eq, ← AtomSep.Pure.leBytes128_append]

private theorem pair64_128_at (p off a b : BitVec 64)
    (hoff : (p + off) + 8#64 = p + (off + 8#64) := by simp [BitVec.add_assoc]) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + (off + 8#64)) .full b) =
      ptsTo (p + off) .full (leBytes128 (b ++ a)) := by
  rw [← hoff, pair64_128]

private theorem val_encodeLE_v128 (v : BitVec 128) :
    Val.encodeLE MemW.w128 (Val.v128 v) = leBytes128 v := rfl

private theorem merge_8_16_8_to_16x2 (p a b c d : BitVec 64) :
    (ptsTo (p + 80#64) .full (leBytes64 a) ∗
     ptsTo (p + 88#64) .full (leBytes128 (c ++ b)) ∗
     ptsTo (p + 104#64) .full (leBytes64 d)) =
    (ptsTo (p + 80#64) .full (leBytes128 (b ++ a)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (d ++ c))) := by
  rw [AtomSep.Pure.leBytes128_append c b, AtomSep.Pure.leBytes128_append b a,
      AtomSep.Pure.leBytes128_append d c]
  have h1 := ptsTo_append (addr := p + 80#64) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b ++ leBytes64 c) (by simp)
  have h2 := ptsTo_append (addr := p + 80#64) (dq := .full)
    (bs1 := leBytes64 a ++ (leBytes64 b ++ leBytes64 c)) (bs2 := leBytes64 d) (by simp)
  have h3 := ptsTo_append (addr := p + 80#64) (dq := .full)
    (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c ++ leBytes64 d) (by simp)
  simp only [AtomSep.length_leBytes64, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd] at h1 h2 h3
  rw [← sepConj_assoc, ← h1, ← h2, ← h3]; simp only [List.append_assoc]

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

private theorem bupd_pair2 {A B : SepProp} : ((|==> A) ∗ (|==> B)) ⊢ |==> (A ∗ B) :=
  Entails.trans (AtomSep.bupd_frame_r _ _)
    (Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _))
      (by rw [AtomSep.bupd_trans]; exact Entails.rfl))

private theorem bupd_join3 {A B C : SepProp} :
    ((|==> A) ∗ (|==> B) ∗ (|==> C)) ⊢ |==> (A ∗ B ∗ C) :=
  Entails.trans (sepConj_mono Entails.rfl bupd_pair2) bupd_pair2

private theorem bupd_uninit_append {p : BitVec 64} {n1 n2 : Nat} (hb : n1 + n2 ≤ 2 ^ 64) :
    ((|==> ptsToUninit p n1) ∗ (|==> ptsToUninit (p + BitVec.ofNat 64 n1) n2)) ⊢
      |==> ptsToUninit p (n1 + n2) := by
  rw [ptsToUninit_split2 p n1 n2 hb]; exact bupd_pair2

private theorem wpAt_materialize_uninit {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {len : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ AtomSep.IPM.WpAt onExit pc post) :
    (ptsToUninit addr len ∗ R) ⊢ AtomSep.IPM.WpAt onExit pc post :=
  AtomSep.IPM.wpAt_of_reaches (AtomSep.Reaches.materialize_uninit addr len fun bs hbs =>
    AtomSep.IPM.reaches_of_wpAt (h bs hbs))

private theorem split_ab128 (p : BitVec 64) :
    ptsToUninit (p + 16#64) 128 =
      (ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗
        ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 16 ∗
        ptsToUninit (p + 104#64) 8 ∗ ptsToUninit (p + 112#64) 16 ∗
        ptsToUninit (p + 128#64) 8 ∗ ptsToUninit (p + 136#64) 8) := by
  have h1 := ptsToUninit_split2 (p + 16#64) 16 112 (by decide)
  have h2 := ptsToUninit_split2 (p + 32#64) 16 96 (by decide)
  have h3 := ptsToUninit_split2 (p + 48#64) 16 80 (by decide)
  have h4 := ptsToUninit_split2 (p + 64#64) 16 64 (by decide)
  have h5 := ptsToUninit_split2 (p + 80#64) 8 56 (by decide)
  have h6 := ptsToUninit_split2 (p + 88#64) 16 40 (by decide)
  have h7 := ptsToUninit_split2 (p + 104#64) 8 32 (by decide)
  have h8 := ptsToUninit_split2 (p + 112#64) 16 16 (by decide)
  have h9 := ptsToUninit_split2 (p + 128#64) 8 8 (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem split_out128 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
        ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
        ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
        ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8 ∗
        ptsToUninit (p + 120#64) 8) := by
  have h1 := ptsToUninit_split2 p 16 112 (by decide)
  have h2 := ptsToUninit_split2 (p + 16#64) 16 96 (by decide)
  have h3 := ptsToUninit_split2 (p + 32#64) 16 80 (by decide)
  have h4 := ptsToUninit_split2 (p + 48#64) 16 64 (by decide)
  have h5 := ptsToUninit_split2 (p + 64#64) 16 48 (by decide)
  have h6 := ptsToUninit_split2 (p + 80#64) 16 32 (by decide)
  have h7 := ptsToUninit_split2 (p + 96#64) 16 16 (by decide)
  have h8 := ptsToUninit_split2 (p + 112#64) 8 8 (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## 2. V5 Lowering Bridge & Path Helpers -/

private def validatePkV4Spec (K : MlKem) (hdrPtr ekPtr : BitVec 64)
    (hdr ek : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 4 1
    (fun xs =>
      ⌜xs = [hdrPtr, BitVec.ofNat 64 hdr.length, ekPtr, BitVec.ofNat 64 ek.length] ∧
        hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64 ∧
        hdr.length < 2 ^ 64 ∧ ek.length < 2 ^ 64⌝ ∗
      ptsTo hdrPtr .full hdr ∗ ptsTo ekPtr .full ek)
    (fun _ rs =>
      (match rs with
      | [r0] =>
        ⌜if K.validPkBytes hdr ek then r0 = 0xff#64 else r0 = 0#64 ∨ r0 = 2#64⌝
      | _ => ⌜False⌝) ∗
      ptsTo hdrPtr .full hdr ∗ ptsTo ekPtr .full ek)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun xs =>
      ⌜xs = [ptr, BitVec.ofNat 64 req, 1#64] ∧ ptr ≠ 0#64⌝ ∗
      (|==> (ptsToUninit ptr req ∗ block ptr req)) ∗ heap pa sa)
    (fun _ _ => heap pa sa)

private theorem deallocV4Spec_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sn : Nat} (ptr : BitVec 64) (req pa sa : Nat)
    (hOk : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (ChunkedRecvDeps.freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa sn)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 sn .sysv)
        (deallocV4Spec m.Heap m.Block ptr req pa sa)) := by
  have hOkBupd : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := sn
        pre := fun rb =>
          ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
          (|==> (ptsToUninit ptr req ∗ m.Block ptr req)) ∗ m.Heap pa sa
        post := fun _ _ => m.Heap pa sa } := by
    intro rb cap hsp16 hsp_hi
    apply AtomSep.IPM.reaches_of_wpAt
    have hW := AtomSep.IPM.wpAt_of_reaches (hOk rb cap hsp16 hsp_hi)
    dsimp only [ChunkedRecvDeps.freeBlockNoRefundSpec] at hW
    dsimp only
    refine Entails.trans ?_ (AtomSep.IPM.instElimBupdWpAt _ _ _ |>.elim_bupd)
    refine Entails.trans ?_ (AtomSep.bupd_mono hW)
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> (ptsToUninit ptr req ∗ m.Block ptr req)) ∗
        (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
          ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ m.Heap pa sa)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    sep_perm
  exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0) le_rfl
    (fun rb => by
      dsimp only [aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨hxs, hne⟩ => ?_
      simp only [List.cons.injEq, and_true] at hxs
      exact pure_sepConj_intro_left ⟨hxs.1, hne⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOkBupd

-- Remap the tail-call `___rust_dealloc` (`sym 1` -> `sym 2`) so the tail-alloca bridge discharges
-- the symbolic `deps.deallocSN` stack need across the local-alloca frame without clamping to 64 B.
private def remapTailDeallocTerm : Term → Term
  | .tailCall 1 cc args => .tailCall 2 cc args
  | t => t

private def ct1RecvEkL1 : V4Fn :=
  { spqrChunkedRecvCtEk_l1 with
    blocks := spqrChunkedRecvCtEk_l1.blocks.map fun b =>
      { b with term := remapTailDeallocTerm b.term } }

private def ct1RecvEkL2 : V4Fn :=
  L2.raiseFn .erased ct1RecvEkL1 {}

private def ct1RecvEkTailHints : Arm64AtomHints :=
  { spqrChunkedRecvCtEk_hints with
    tailAllocCallees := (spqrChunkedRecvCtEk_hints.callees.drop 1).map fun d => { d with sym := 2 } }

private theorem ct1RecvEkTailHints_ok :
    checkArm64Atom ct1SentRecvEkAtom spqrChunkedRecvCtEk_ccTable ct1RecvEkTailHints ct1RecvEkL1 = true := by
  decide +kernel

private theorem heap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    m.Heap pa sa ⊢ ∃ₛ tp : BitVec 64, AtomSep.tpidrOwn .discarded tp ∗ m.Heap pa sa := by
  refine Entails.trans (m.split_errno pa sa) ?_
  refine Entails.trans (sepConj_mono VerifiedLibraries.Mallocng.V5Helpers.errnoOwn_dup_tpidr Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun tp => Entails.trans ?_ (sepExists_intro _ tp)
  rw [sepConj_assoc]
  exact sepConj_mono Entails.rfl (m.join_errno pa sa)

private def ct1RecvEkEnvCtx {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdr ek : List (BitVec 8)) (pa sa : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  { symAddr := fun s =>
      match s with
      | 0 => pl.symAddr extMlKemValidatePkSym
      | 1 | 2 => pl.symAddr rustDeallocSym
      | _ => pl.atomAddr ct1SentRecvEkAtom.id
    callConvs := spqrChunkedRecvCtEk_ccTable
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = 1 ∧ ∃ hdrPtr ekPtr, spec = validatePkV4Spec K hdrPtr ekPtr hdr ek) ∨
      (sym = 1 ∧ cc = 2 ∧ ∃ ptr req, spec = deallocV4Spec m.Heap m.Block ptr req pa sa) ∨
      (sym = 2 ∧ cc = 2 ∧ ∃ ptr req,
        spec = V4CallSpec.withTailAlloca ct1RecvEkL1.allocas ab
          (deallocV4Spec m.Heap m.Block ptr req pa sa))
    callsInd := fun _ _ _ => False }

private theorem dealloc_call_br_erased {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {hdr ek : List (BitVec 8)} {pa sa : Nat}
    {ab : AllocaId → BitVec 64} {cfg : Arm64CallCfg}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars brVars : List VarId}
    {env tgtArgs : List Val} {P F : SepProp}
    (ptr : BitVec 64) (cap : Nat) (hne : ptr ≠ 0#64)
    (hArgs : envGetList env argVars = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 1#64])
    (hBr : envGetList env brVars = tgtArgs)
    (hPre : P ⊢ ((|==> (ptsToUninit ptr cap ∗ m.Block ptr cap)) ∗ m.Heap pa sa) ∗ F)
    (hCont : (m.Heap pa sa ∗ F) ⊢ jump tgt tgtArgs) :
    P ⊢ wpOps arm64V4Arch .erased (ct1RecvEkEnvCtx (K := K) m hdr ek pa sa ab) cfg ab
      (fun out _ => onExit out) [.call 1 2 argVars] env fun env' =>
        wpTerm arm64V4Arch .erased (ct1RecvEkEnvCtx (K := K) m hdr ek pa sa ab) blkId jump
          post tailPost (.br tgt brVars) env' :=
  wpOps_call_mkV4GprSpec_void_erased
    (hCall := Or.inr (Or.inl ⟨rfl, rfl, ptr, cap, rfl⟩))
    (argBvs := [ptr, BitVec.ofNat 64 cap, 1#64]) hArgs rfl (F := F)
    (Entails.trans hPre (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl) Entails.rfl))
    (by
      apply ProofLib.Arm64.V4.wpOps_nil_erased
      apply ProofLib.Arm64.V4.wpTerm_br_erased
      rw [hBr]; exact hCont)

private theorem ct1RecvEk_B17
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {outPtr selfPtr ekVecPtr tp : BitVec 64}
    {self : Ct1Sent (spqrAuthApi F)} {ek : List (BitVec 8)} {pa sa : Nat}
    {ab : AllocaId → BitVec 64} :
    let outPost : SepProp :=
      ∃ₛ pa', ⌜pa ≤ pa'⌝ ∗
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa' sa
    (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
      (|==> ptsToUninit selfPtr 0x80) ∗ (|==> ptsToUninit ekVecPtr 24) ∗
      m.Heap pa sa ∗ (|==> allocaRes ct1RecvEkL1.allocas ab)) ⊢
    wpBlockTerm arm64V4Arch .erased (ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab)
      { tlsBase := tp } ct1RecvEkL2 ab
      (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
      (fun _ => |==> outPost) (fun out _ => onExit out) 17 [] := by
  intro outPost
  prog_enter
  prog_steps_block
  have halloc : ct1RecvEkL2.allocas = ct1RecvEkL1.allocas :=
    (L2.raiseFn_meta .erased ct1RecvEkL1 {}).2.2
  rw [halloc]
  refine Entails.trans (by sep_perm : _ ⊢
      ((|==> allocaRes ct1RecvEkL1.allocas ab) ∗ (|==> ptsToUninit selfPtr 0x80) ∗
        (|==> ptsToUninit ekVecPtr 24)) ∗
      (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗ m.Heap pa sa)) ?_
  refine Entails.trans (sepConj_mono bupd_join3 Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  dsimp only [outPost]
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ pa))
  refine Entails.trans ?_ (sepConj_mono Entails.rfl (pure_sepConj_intro_left le_rfl Entails.rfl))
  sep_perm

private theorem ct1RecvEk_B16
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {outPtr selfPtr ekVecPtr tp : BitVec 64}
    {self : Ct1Sent (spqrAuthApi F)} {ek : List (BitVec 8)} {pa sa : Nat}
    {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (cap : Nat) (hne : ptr ≠ 0#64) :
    let outPost : SepProp :=
      ∃ₛ pa', ⌜pa ≤ pa'⌝ ∗
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa' sa
    (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
      (|==> ptsToUninit selfPtr 0x80) ∗ (|==> ptsToUninit ekVecPtr 24) ∗
      (|==> (ptsToUninit ptr cap ∗ m.Block ptr cap)) ∗ m.Heap pa sa ∗
      (|==> allocaRes ct1RecvEkL1.allocas ab)) ⊢
    wpTerm arm64V4Arch .erased (ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab) 16
      (wpBlockTerm arm64V4Arch .erased (ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab)
        { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out))
      (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
      (fun _ => |==> outPost) (Term.tailCall 2 2 [2, 1, 0])
      [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 cap), .int .w64 ptr] := by
  intro outPost
  refine Entails.trans ?_
    (ProofLib.Arm64.V4.ErasedSteps.wpTerm_tailCall_erased
      (ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab) 16 _ _ _ 2 2 [2, 1, 0] _
      (V4CallSpec.withTailAlloca ct1RecvEkL1.allocas ab
        (deallocV4Spec m.Heap m.Block ptr cap pa sa))
      (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        (|==> ptsToUninit selfPtr 0x80) ∗ (|==> ptsToUninit ekVecPtr 24))
      (Or.inr (Or.inr ⟨rfl, rfl, ptr, cap, rfl⟩))
      fun retVals => by
        dsimp only [V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec, outPost]
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        cases retVals with
        | nil =>
          dsimp only [matchGprList]
          refine Entails.trans (by sep_perm : _ ⊢
              ((|==> ptsToUninit selfPtr 0x80) ∗ (|==> ptsToUninit ekVecPtr 24)) ∗
              (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗ m.Heap pa sa)) ?_
          refine Entails.trans (sepConj_mono bupd_pair2 Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          refine Entails.trans ?_ (sepExists_intro _ pa)
          refine Entails.trans ?_ (pure_sepConj_intro_left le_rfl Entails.rfl)
          sep_perm
        | cons _ _ =>
          dsimp only [matchGprList]
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim))
  dsimp only [V4CallSpec.withTailAlloca, deallocV4Spec, mkV4GprSpec]
  simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  dsimp only [matchGprList]
  refine Entails.trans (by sep_perm : _ ⊢
      ((|==> allocaRes ct1RecvEkL1.allocas ab) ∗
        ((|==> (ptsToUninit ptr cap ∗ m.Block ptr cap)) ∗ m.Heap pa sa)) ∗
      (Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        (|==> ptsToUninit selfPtr 0x80) ∗ (|==> ptsToUninit ekVecPtr 24))) ?_
  exact sepConj_mono (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨rfl, hne⟩ Entails.rfl)) Entails.rfl

private theorem ct1RecvEk_err_path
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {outPtr selfPtr ekVecPtr tp : BitVec 64}
    {self : Ct1Sent (spqrAuthApi F)} {ek : List (BitVec 8)} {pa sa : Nat}
    {ab : AllocaId → BitVec 64}
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hres_err : self.recv_ek K self.epoch ek = .error (.err .erroneousDataReceived))
    {hdrCap : Nat} {hdrBuf : BitVec 64}
    (hhdr_le : self.hdr.length ≤ hdrCap) (hhdr_cap : hdrCap < 2 ^ 63) (hhdr_ne : hdrBuf ≠ 0#64)
    {ekCap : Nat} {ekBuf : BitVec 64}
    (hek_le : ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    {errTail23 pad96 : List (BitVec 8)}
    (herr23 : errTail23.length = 23) (hpad96 : pad96.length = 96) :
    let outPost : SepProp :=
      ∃ₛ pa', ⌜pa ≤ pa'⌝ ∗
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa' sa
    let env := ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab
    (ptsTo outPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 18446744073709551615#64)) ∗
      ptsTo (outPtr + 8#64) .full [12#8] ∗
      ptsTo (outPtr + 9#64) .full errTail23 ∗
      ptsTo (outPtr + 32#64) .full pad96 ∗
      (ptsTo hdrBuf .full self.hdr ∗ ptsTo ekBuf .full ek) ∗
      ptsToU64 ekVecPtr .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ekVecPtr + 8#64) .full ekBuf ∗
      ptsToU64 (ekVecPtr + 16#64) .full (BitVec.ofNat 64 ek.length) ∗
      ByteVecTail m.Block ekCap ekBuf ek.length ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
      ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
      ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
      SpqrByteVecOwn m.Block selfPtr .full self.auth.rootKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 72#64) .full self.es ∗
      SpqrByteVecOwn m.Block (selfPtr + 96#64) .full self.ct1 ∗
      ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      m.Heap pa sa ∗ (|==> allocaRes ct1RecvEkL1.allocas ab)) ⊢
    if (BitVec.ofNat 64 ekCap == 0#64) = true then
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 4 [.int .w64 selfPtr, .int .w64 hdrBuf]
    else
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 3
        [.int .w64 (BitVec.ofNat 64 ekCap), .int .w64 selfPtr, .int .w64 hdrBuf, .int .w64 ekBuf] := by
  intro outPost env
  let errBase0 : SepProp :=
    Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
    (|==> ptsToUninit ekVecPtr 24) ∗ (|==> allocaRes ct1RecvEkL1.allocas ab)
  let s12 : SepProp :=
    SpqrByteVecOwn m.Block (selfPtr + 96#64) .full self.ct1 ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch
  let s10 : SepProp := SpqrByteVecOwn m.Block (selfPtr + 72#64) .full self.es ∗ s12
  let s8 : SepProp :=
    ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
    ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
    ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
    ptsTo hdrBuf .full self.hdr ∗ ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗ s10
  let s6 : SepProp := SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗ s8
  let s4 : SepProp := SpqrByteVecOwn m.Block selfPtr .full self.auth.rootKey ∗ s6
  have hB12 :
      (m.Heap pa sa ∗ errBase0 ∗ (|==> ptsToUninit selfPtr 0x60) ∗ s12) ⊢
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 12 [.int .w64 selfPtr] := by
    dsimp only [s12]
    sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 96#64) self.ct1]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct1Cap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct1Buf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hct1_le, hct1_cap, hct1_ne, _⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    prog_enter; prog_steps_block
    have hself128 :
        ((|==> ptsToUninit selfPtr 0x60) ∗
          ptsToU64 (selfPtr + 96#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 104#64) .full ct1Buf ∗
          ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToU64 (selfPtr + 120#64) .full self.epoch) ⊢ |==> ptsToUninit selfPtr 0x80 := by
      have hv := vecHdr_uninit (selfPtr + 96#64) (BitVec.ofNat 64 ct1Cap) ct1Buf (BitVec.ofNat 64 self.ct1.length)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hv
      have he : ptsToU64 (selfPtr + 120#64) .full self.epoch ⊢ |==> ptsToUninit (selfPtr + 120#64) 8 := by
        simpa [ptsToU64, AtomSep.length_leBytes64] using ptsTo_uninit_of_full (selfPtr + 120#64) (leBytes64 self.epoch)
      rw [ptsToUninit_split2 selfPtr 96 32 (by decide), ptsToUninit_split2 (selfPtr + 96#64) 24 8 (by decide),
          show (selfPtr + 96#64) + 24#64 = selfPtr + 120#64 by simp [BitVec.add_assoc]]
      refine Entails.trans (by sep_perm : _ ⊢
          (|==> ptsToUninit selfPtr 96) ∗
          (ptsToU64 (selfPtr + 96#64) .full (BitVec.ofNat 64 ct1Cap) ∗
            ptsToU64 (selfPtr + 104#64) .full ct1Buf ∗
            ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length)) ∗
          ptsToU64 (selfPtr + 120#64) .full self.epoch) ?_
      exact Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hv he)) bupd_join3
    prog_branch
    · rename_i hct0
      have hc0 := cap_eq_zero_of_bv hct1_cap (by simpa using hct0)
      subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hct1_le]
      refine Entails.trans ?_
        (ct1RecvEk_B17 (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr) (ekVecPtr := ekVecPtr) (tp := tp))
      dsimp only [errBase0]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono hself128 Entails.rfl) (by sep_perm))
    · rename_i hct0
      have hcnz : ct1Cap ≠ 0 := by rintro rfl; simp at hct0
      prog_enter; prog_steps_block; prog_enter; prog_steps_block
      have hbuf := byteVecTail_reclaim m ct1Buf hcnz hct1_le hct1_cap
      refine Entails.trans ?_
        (ct1RecvEk_B16 (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr) (ekVecPtr := ekVecPtr) (tp := tp)
          ct1Buf ct1Cap hct1_ne)
      dsimp only [errBase0]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _)
        (Entails.trans (sepConj_mono hself128 (sepConj_mono hbuf Entails.rfl)) (by sep_perm))
  have hB10 :
      (m.Heap pa sa ∗ errBase0 ∗ (|==> ptsToUninit selfPtr 0x48) ∗ s10) ⊢
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 10 [.int .w64 selfPtr] := by
    dsimp only [s10]
    sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 72#64) self.es]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hes_le, hes_cap, hes_ne, _⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    prog_enter; prog_steps_block
    have hself96 :
        ((|==> ptsToUninit selfPtr 0x48) ∗
          ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (selfPtr + 80#64) .full esBuf ∗
          ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.es.length)) ⊢ |==> ptsToUninit selfPtr 0x60 := by
      have hv := vecHdr_uninit (selfPtr + 72#64) (BitVec.ofNat 64 esCap) esBuf (BitVec.ofNat 64 self.es.length)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hv
      exact Entails.trans (sepConj_mono Entails.rfl hv) (bupd_uninit_append (n1 := 72) (n2 := 24) (by decide))
    prog_branch
    · rename_i hes0
      have hc0 := cap_eq_zero_of_bv hes_cap (by simpa using hes0)
      subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hes_le]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono hself96 Entails.rfl) (Entails.trans (by sep_perm) hB12))
    · rename_i hes0
      have hcnz : esCap ≠ 0 := by rintro rfl; simp at hes0
      prog_enter; prog_steps_block
      have hbuf := byteVecTail_reclaim m esBuf hcnz hes_le hes_cap
      exact dealloc_call_br_erased esBuf esCap hes_ne rfl rfl
        (F := errBase0 ∗ (|==> ptsToUninit selfPtr 0x60) ∗ s12)
        (Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _) (Entails.trans (sepConj_mono hself96 (sepConj_mono hbuf Entails.rfl)) (by sep_perm)))
        hB12
  have hB8 :
      (m.Heap pa sa ∗ errBase0 ∗ (|==> ptsToUninit selfPtr 0x30) ∗ s8) ⊢
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 8 [.int .w64 selfPtr, .int .w64 hdrBuf] := by
    dsimp only [s8]
    prog_enter; prog_steps_block
    have hself72 :
        ((|==> ptsToUninit selfPtr 0x30) ∗
          ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
          ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
          ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length)) ⊢ |==> ptsToUninit selfPtr 0x48 := by
      have hv := vecHdr_uninit (selfPtr + 48#64) (BitVec.ofNat 64 hdrCap) hdrBuf (BitVec.ofNat 64 self.hdr.length)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hv
      exact Entails.trans (sepConj_mono Entails.rfl hv) (bupd_uninit_append (n1 := 48) (n2 := 24) (by decide))
    prog_branch
    · rename_i hhdr0
      have hc0 := cap_eq_zero_of_bv hhdr_cap (by simpa using hhdr0)
      subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hhdr_le]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono hself72 Entails.rfl) (Entails.trans (by sep_perm) hB10))
    · rename_i hhdr0
      have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hhdr0
      prog_enter; prog_steps_block
      have hbuf := byteVecTail_reclaim m hdrBuf hcnz hhdr_le hhdr_cap
      exact dealloc_call_br_erased hdrBuf hdrCap hhdr_ne rfl rfl
        (F := errBase0 ∗ (|==> ptsToUninit selfPtr 0x48) ∗ s10)
        (Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _) (Entails.trans (sepConj_mono hself72 (sepConj_mono hbuf Entails.rfl)) (by sep_perm)))
        hB10
  have hB6 :
      (m.Heap pa sa ∗ errBase0 ∗ (|==> ptsToUninit selfPtr 0x18) ∗ s6) ⊢
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 6 [.int .w64 selfPtr, .int .w64 hdrBuf] := by
    dsimp only [s6]
    sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 24#64) self.auth.macKey]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mkCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mkBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hmk_le, hmk_cap, hmk_ne, _⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    prog_enter; prog_steps_block
    have hself48 :
        ((|==> ptsToUninit selfPtr 0x18) ∗
          ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
          ptsToU64 (selfPtr + 32#64) .full mkBuf ∗
          ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length)) ⊢ |==> ptsToUninit selfPtr 0x30 := by
      have hv := vecHdr_uninit (selfPtr + 24#64) (BitVec.ofNat 64 mkCap) mkBuf (BitVec.ofNat 64 self.auth.macKey.length)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hv
      exact Entails.trans (sepConj_mono Entails.rfl hv) (bupd_uninit_append (n1 := 24) (n2 := 24) (by decide))
    prog_branch
    · rename_i hmk0
      have hc0 := cap_eq_zero_of_bv hmk_cap (by simpa using hmk0)
      subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hmk_le]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono hself48 Entails.rfl) (Entails.trans (by sep_perm) hB8))
    · rename_i hmk0
      have hcnz : mkCap ≠ 0 := by rintro rfl; simp at hmk0
      prog_enter; prog_steps_block
      have hbuf := byteVecTail_reclaim m mkBuf hcnz hmk_le hmk_cap
      exact dealloc_call_br_erased mkBuf mkCap hmk_ne rfl rfl
        (F := errBase0 ∗ (|==> ptsToUninit selfPtr 0x30) ∗ s8)
        (Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _) (Entails.trans (sepConj_mono hself48 (sepConj_mono hbuf Entails.rfl)) (by sep_perm)))
        hB8
  have hB4 :
      (m.Heap pa sa ∗ errBase0 ∗ s4) ⊢
      wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
        (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
        (fun _ => |==> outPost) (fun out _ => onExit out) 4 [.int .w64 selfPtr, .int .w64 hdrBuf] := by
    dsimp only [s4]
    sep_rw [spqrByteVecOwn_unpack m.Block selfPtr self.auth.rootKey]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rkCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rkBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hrk_le, hrk_cap, hrk_ne, _⟩ => ?_
    prog_enter; prog_steps_block
    have hself24 := vecHdr_uninit selfPtr (BitVec.ofNat 64 rkCap) rkBuf (BitVec.ofNat 64 self.auth.rootKey.length)
    prog_branch
    · rename_i hrk0
      have hc0 := cap_eq_zero_of_bv hrk_cap (by simpa using hrk0)
      subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hrk_le]
      exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (Entails.trans (sepConj_mono hself24 Entails.rfl) (Entails.trans (by sep_perm) hB6))
    · rename_i hrk0
      have hcnz : rkCap ≠ 0 := by rintro rfl; simp at hrk0
      prog_enter; prog_steps_block
      have hbuf := byteVecTail_reclaim m rkBuf hcnz hrk_le hrk_cap
      exact dealloc_call_br_erased rkBuf rkCap hrk_ne rfl rfl
        (F := errBase0 ∗ (|==> ptsToUninit selfPtr 0x18) ∗ s6)
        (Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _) (Entails.trans (sepConj_mono hself24 (sepConj_mono hbuf Entails.rfl)) (by sep_perm)))
        hB6
  have herr_pack :
      (ptsTo outPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 18446744073709551615#64)) ∗
        ptsTo (outPtr + 8#64) .full [12#8] ∗
        ptsTo (outPtr + 9#64) .full errTail23 ∗
        ptsTo (outPtr + 32#64) .full pad96) ⊢
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) := by
    rw [hres_err]; dsimp only [Ct1SentRecvEkResOwn]
    have herr := erroneous_error_own (outPtr + 8#64)
      (add_ofNat_bound (n1 := 8) (n2 := 0x18) (by omega)) errTail23 herr23
    rw [show (outPtr + 8#64) + 1#64 = outPtr + 9#64 by simp [BitVec.add_assoc]] at herr
    have h12 : ptsTo (outPtr + 8#64) .full [12#8] = ptsToU8 (outPtr + 8#64) .full 12#8 := rfl
    have hni : ptsTo outPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 18446744073709551615#64)) =
        ptsToU64 outPtr .full vecNoneNicheWord := rfl
    rw [h12, hni]
    sep_rw [herr]; refine Entails.trans ?_ (sepExists_intro _ pad96)
    exact pure_sepConj_intro_left ⟨hout_bnd, hpad96⟩ (by sep_perm)
  sep_rw [herr_pack]
  have hek_hdr := vecHdr_uninit ekVecPtr (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length)
  split_ifs with hek0
  · have hc0 := cap_eq_zero_of_bv hek_cap (by simpa using hek0)
    subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hek_le]
    exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _)
      (Entails.trans (sepConj_mono hek_hdr Entails.rfl) (Entails.trans (by dsimp only [errBase0, s4, s6, s8, s10, s12]; sep_perm) hB4))
  · have hcnz : ekCap ≠ 0 := by rintro rfl; simp at hek0
    prog_enter; prog_steps_block
    have hbuf := byteVecTail_reclaim m ekBuf hcnz hek_le hek_cap
    exact dealloc_call_br_erased ekBuf ekCap hek_ne rfl rfl
      (F := errBase0 ∗ s4)
      (Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _)
        (Entails.trans (sepConj_mono hek_hdr (sepConj_mono hbuf Entails.rfl))
          (by dsimp only [errBase0, s4, s6, s8, s10, s12]; sep_perm)))
      hB4

private theorem ct1RecvEk_valid_path
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {outPtr selfPtr ekVecPtr tp : BitVec 64}
    {self : Ct1Sent (spqrAuthApi F)} {ek : List (BitVec 8)} {pa sa : Nat}
    {ab : AllocaId → BitVec 64}
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (hres_ok : self.recv_ek K self.epoch ek =
      .ok { epoch := self.epoch, auth := self.auth, es := self.es, ek := ek, ct1 := self.ct1 })
    {hdrCap : Nat} {hdrBuf : BitVec 64}
    (hhdr_le : self.hdr.length ≤ hdrCap) (hhdr_cap : hdrCap < 2 ^ 63) (hhdr_ne : hdrBuf ≠ 0#64)
    {ekCap : Nat} {ekBuf : BitVec 64}
    (hek_le : ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    (hek_buf : ekBuf.toNat + ekCap ≤ 2 ^ 64) :
    let outPost : SepProp :=
      ∃ₛ pa', ⌜pa ≤ pa'⌝ ∗
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
        ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa' sa
    let env := ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa ab
    ((ptsTo hdrBuf .full self.hdr ∗ ptsTo ekBuf .full ek) ∗
      ptsToU64 ekVecPtr .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ekVecPtr + 8#64) .full ekBuf ∗
      ptsToU64 (ekVecPtr + 16#64) .full (BitVec.ofNat 64 ek.length) ∗
      ByteVecTail m.Block ekCap ekBuf ek.length ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
      ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
      ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 self.epoch) ∗
      SpqrByteVecOwn m.Block selfPtr .full self.auth.rootKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 72#64) .full self.es ∗
      SpqrByteVecOwn m.Block (selfPtr + 96#64) .full self.ct1 ∗
      ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsToUninit outPtr 128 ∗
      m.Heap pa sa ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToUninit (ab 0 + 16#64) 128) ⊢
    wpBlockTerm arm64V4Arch .erased env { tlsBase := tp } ct1RecvEkL2 ab
      (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
      (fun _ => |==> outPost) (fun out _ => onExit out) 14
      [.int .w64 selfPtr, .int .w64 hdrBuf, .int .w64 outPtr, .int .w64 self.epoch, .int .w64 ekVecPtr] := by
  intro outPost env
  sep_rw [spqrByteVecOwn_unpack m.Block selfPtr self.auth.rootKey]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rkCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun rkBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩ => ?_
  sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 24#64) self.auth.macKey]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mkCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mkBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hmk_le, hmk_cap, hmk_ne, hmk_buf⟩ => ?_
  sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 72#64) self.es]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun esBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hes_le, hes_cap, hes_ne, hes_buf⟩ => ?_
  sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 96#64) self.ct1]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct1Cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct1Buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hct1_le, hct1_cap, hct1_ne, hct1_buf⟩ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [pair64_128 selfPtr (BitVec.ofNat 64 rkCap) rkBuf]
  sep_rw [pair64_128_at selfPtr 16#64 (BitVec.ofNat 64 self.auth.rootKey.length) (BitVec.ofNat 64 mkCap)]
  sep_rw [pair64_128_at selfPtr 32#64 mkBuf (BitVec.ofNat 64 self.auth.macKey.length)]
  sep_rw [pair64_128_at selfPtr 72#64 (BitVec.ofNat 64 esCap) esBuf]
  sep_rw [pair64_128_at selfPtr 96#64 (BitVec.ofNat 64 ct1Cap) ct1Buf]
  sep_rw [pair64_128 ekVecPtr (BitVec.ofNat 64 ekCap) ekBuf]
  rw [split_ab128 (ab 0), split_out128 outPtr]
  prog_enter
  prog_steps_block
  simp only [val_encodeLE_v128]
  sep_rw [merge_8_16_8_to_16x2 (ab 0) (BitVec.ofNat 64 self.es.length)
    (BitVec.ofNat 64 ekCap) ekBuf (BitVec.ofNat 64 ek.length)]
  prog_steps_block
  simp only [val_encodeLE_v128]
  have hab_rec :
      (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 self.epoch) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 (rkBuf ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (ab 0 + 32#64) .full (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsTo (ab 0 + 48#64) .full (leBytes128 (BitVec.ofNat 64 self.auth.macKey.length ++ mkBuf)) ∗
        ptsTo (ab 0 + 64#64) .full (leBytes128 (esBuf ++ BitVec.ofNat 64 esCap)) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes128 (BitVec.ofNat 64 ekCap ++ BitVec.ofNat 64 self.es.length)) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes128 (BitVec.ofNat 64 ek.length ++ ekBuf)) ∗
        ptsTo (ab 0 + 112#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
        ptsTo (ab 0 + 128#64) .full (leBytes64 (BitVec.ofNat 64 self.ct1.length)) ∗
        ptsToUninit (ab 0 + 136#64) 8) ⊢ |==> allocaRes ct1RecvEkL1.allocas ab := by
    change _ ⊢ |==> (⌜(ab 0).toNat + 144 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 144 ∗ emp)
    have h1 := ptsToUninit_split2 (ab 0) 8 136 (by decide)
    have h2 := ptsToUninit_split2 (ab 0 + 8#64) 8 128 (by decide)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2
    rw [h1, h2, split_out128 (ab 0 + 16#64)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans ?_
      (AtomSep.bupd_mono (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.rfl)))
    sep_frame
  have hself_rec :
      (ptsTo selfPtr .full (leBytes128 (rkBuf ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (selfPtr + 16#64) .full (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsTo (selfPtr + 32#64) .full (leBytes128 (BitVec.ofNat 64 self.auth.macKey.length ++ mkBuf)) ∗
        ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
        ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
        ptsTo (selfPtr + 72#64) .full (leBytes128 (esBuf ++ BitVec.ofNat 64 esCap)) ∗
        ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.es.length) ∗
        ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
        ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
        ptsToU64 (selfPtr + 120#64) .full self.epoch) ⊢ |==> ptsToUninit selfPtr 0x80 := by
    have h1 := ptsToUninit_split2 selfPtr 16 112 (by decide)
    have h2 := ptsToUninit_split2 (selfPtr + 16#64) 16 96 (by decide)
    have h3 := ptsToUninit_split2 (selfPtr + 32#64) 16 80 (by decide)
    have h4 := ptsToUninit_split2 (selfPtr + 48#64) 8 72 (by decide)
    have h5 := ptsToUninit_split2 (selfPtr + 56#64) 8 64 (by decide)
    have h6 := ptsToUninit_split2 (selfPtr + 64#64) 8 56 (by decide)
    have h7 := ptsToUninit_split2 (selfPtr + 72#64) 16 40 (by decide)
    have h8 := ptsToUninit_split2 (selfPtr + 88#64) 8 32 (by decide)
    have h9 := ptsToUninit_split2 (selfPtr + 96#64) 16 16 (by decide)
    have h10 := ptsToUninit_split2 (selfPtr + 112#64) 8 8 (by decide)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    sep_frame
  have hek_rec :
      (ptsTo ekVecPtr .full (leBytes128 (ekBuf ++ BitVec.ofNat 64 ekCap)) ∗
        ptsToU64 (ekVecPtr + 16#64) .full (BitVec.ofNat 64 ek.length)) ⊢ |==> ptsToUninit ekVecPtr 24 := by
    rw [ptsToUninit_split2 ekVecPtr 16 8 (by decide)]; sep_frame
  have hout_pack :
      (ptsTo outPtr .full (leBytes128 (rkBuf ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (outPtr + 16#64) .full (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsTo (outPtr + 32#64) .full (leBytes128 (BitVec.ofNat 64 self.auth.macKey.length ++ mkBuf)) ∗
        ptsTo (outPtr + 48#64) .full (leBytes128 (esBuf ++ BitVec.ofNat 64 esCap)) ∗
        ptsTo (outPtr + 64#64) .full (leBytes128 (BitVec.ofNat 64 ekCap ++ BitVec.ofNat 64 self.es.length)) ∗
        ptsTo (outPtr + 80#64) .full (leBytes128 (BitVec.ofNat 64 ek.length ++ ekBuf)) ∗
        ptsTo (outPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
        ptsTo (outPtr + 112#64) .full (leBytes64 (BitVec.ofNat 64 self.ct1.length)) ∗
        ptsTo (outPtr + 120#64) .full (leBytes64 self.epoch) ∗
        ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
        ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
        ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
        ptsTo ekBuf .full ek ∗ ByteVecTail m.Block ekCap ekBuf ek.length ∗
        ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length) ⊢
        Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) := by
    rw [hres_ok]; dsimp only [Ct1SentRecvEkResOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
    rw [← pair64_128 outPtr, ← pair64_128 (outPtr + 16#64), ← pair64_128 (outPtr + 32#64),
        ← pair64_128 (outPtr + 48#64), ← pair64_128 (outPtr + 64#64), ← pair64_128 (outPtr + 80#64),
        ← pair64_128 (outPtr + 96#64)]
    have h112 : ptsTo (outPtr + 112#64) .full (leBytes64 (BitVec.ofNat 64 self.ct1.length)) =
        ptsToU64 (outPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) := rfl
    have h120 : ptsTo (outPtr + 120#64) .full (leBytes64 self.epoch) =
        ptsToU64 (outPtr + 120#64) .full self.epoch := rfl
    rw [h112, h120]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hrk_p := spqrByteVecOwn_pack m.Block outPtr rkBuf rkCap self.auth.rootKey (by omega) hrk_le hrk_cap hrk_ne hrk_buf
    have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 24#64) mkBuf mkCap self.auth.macKey (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hmk_le hmk_cap hmk_ne hmk_buf
    have hes_p := spqrByteVecOwn_pack m.Block (outPtr + 48#64) esBuf esCap self.es (add_ofNat_bound (n1 := 48) (n2 := 24) (by omega)) hes_le hes_cap hes_ne hes_buf
    have hek_p := spqrByteVecOwn_pack m.Block (outPtr + 72#64) ekBuf ekCap ek (add_ofNat_bound (n1 := 72) (n2 := 24) (by omega)) hek_le hek_cap hek_ne hek_buf
    have hct_p := spqrByteVecOwn_pack m.Block (outPtr + 96#64) ct1Buf ct1Cap self.ct1 (add_ofNat_bound (n1 := 96) (n2 := 24) (by omega)) hct1_le hct1_cap hct1_ne hct1_buf
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmk_p hes_p hek_p hct_p
    sep_rw [hrk_p, hmk_p, hes_p, hek_p, hct_p]
    refine Entails.trans ?_
      (pure_sepConj_intro_left hout_bnd (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl))
    sep_perm
  split_ifs with hhdr0
  · have hc0 := cap_eq_zero_of_bv hhdr_cap (by simpa using hhdr0)
    subst hc0; sep_rw [byteVecTail_zero (block := m.Block) hhdr_le]
    refine Entails.trans ?_
      (ct1RecvEk_B17 (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr) (ekVecPtr := ekVecPtr) (tp := tp))
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _)
      (Entails.trans (sepConj_mono hout_pack (sepConj_mono hself_rec (sepConj_mono hek_rec (sepConj_mono hab_rec Entails.rfl))))
        (by sep_perm))
  · have hcnz : hdrCap ≠ 0 := by rintro rfl; simp at hhdr0
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    have hbuf := byteVecTail_reclaim m hdrBuf hcnz hhdr_le hhdr_cap
    refine Entails.trans ?_
      (ct1RecvEk_B16 (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr) (ekVecPtr := ekVecPtr) (tp := tp)
        hdrBuf hdrCap hhdr_ne)
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _)
      (Entails.trans (sepConj_mono hout_pack (sepConj_mono hself_rec (sepConj_mono hek_rec (sepConj_mono hab_rec (sepConj_mono hbuf Entails.rfl)))))
        (by sep_perm))

/-! ## 3. Main Theorem (`ct1_sent_recv_ek_ok`) -/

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ct1SentRecvEkAtom pl :=
    Entails.trans (by sep_cancel)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind =>
        hpl.ven_ct1_recv_ek r.offset
          ((by decide : ∀ r ∈ ct1SentRecvEkAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            r.offset ∈ [72, 120, 140, 160, 180, 200, 340, 392]) r hr hkind))
  let envCtx := ct1RecvEkEnvCtx (K := K) m self.hdr ek pa sa
  have hValidateOk : ∀ hdrPtr ekPtr,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr extMlKemValidatePkSym)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 deps.validatePkSN .sysv)
          (validatePkV4Spec K hdrPtr ekPtr self.hdr ek)) := fun hdrPtr ekPtr =>
    fnSpecAt_of_abiCallOk_gpr (nArgs := 4) (nRets := 1) le_rfl
      (fun rb => by
        dsimp only [mlKemValidatePkCallSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun ⟨hxs, hb1, hb2, hl1, hl2⟩ => ?_
        simp only [List.cons.injEq, and_true] at hxs
        exact pure_sepConj_intro_left
          ⟨hxs.1, hxs.2.1, hxs.2.2.1, hxs.2.2.2, by omega, by omega, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by dsimp only [mlKemValidatePkCallSpec, aapcs64GprVals]; exact Entails.rfl)
      (deps.validate_pk_ok hdrPtr ekPtr .full .full self.hdr ek)
  have hDeallocOk : ∀ ptr req,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustDeallocSym)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv)
          (deallocV4Spec m.Heap m.Block ptr req pa sa)) := fun ptr req =>
    deallocV4Spec_fnSpecAt ptr req pa sa (deps.dealloc_no_refund_ok ptr req pa sa)
  have hLowerL1 : Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1SentRecvEkAtom.id) ctx
      envCtx spqrChunkedRecvCtEk_cc (ct1RecvEkStackNeed deps) .sysv
      (FrameChunksAbLayout ct1RecvEkTailHints.frameSize ct1RecvEkTailHints.chunks)
      ct1RecvEkL1 := by
    change Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1SentRecvEkAtom.id) ctx
      envCtx spqrChunkedRecvCtEk_cc (ct1RecvEkTailHints.frameSize + Nat.max deps.validatePkSN deps.deallocSN) .sysv
      (FrameChunksAbLayout ct1RecvEkTailHints.frameSize ct1RecvEkTailHints.chunks)
      ct1RecvEkL1
    refine arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc
      (onExit := onExit) (atom := ct1SentRecvEkAtom) (pl := pl) (ctx := ctx)
      (ccTable := spqrChunkedRecvCtEk_ccTable) (cc := spqrChunkedRecvCtEk_cc)
      (hints := ct1RecvEkTailHints) (fn := ct1RecvEkL1) (envCtx := envCtx)
      (maxCalleeStack := Nat.max deps.validatePkSN deps.deallocSN)
      (calleeStack := fun d => if d.sym = 0 then deps.validatePkSN else deps.deallocSN)
      (tailAllocStack := fun _ => deps.deallocSN)
      (hcc := rfl) (hPres := fun _ h => h) (hCode := hcode) (hVen := hven)
      (hChk := ct1RecvEkTailHints_ok)
      (hStackLe := fun d hd => by
        dsimp only [ct1RecvEkTailHints, spqrChunkedRecvCtEk_hints] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _)
      (hTailAllocStackLe := fun d _ => Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
      (hCalls := fun ab desc calleeCc sig spec _ hmem hccLk hsigLk hcall => by
        dsimp only [ct1RecvEkTailHints, spqrChunkedRecvCtEk_hints] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only [envCtx, ct1RecvEkEnvCtx] at hccLk hsigLk hcall
        · simp only [↓reduceIte] at hsigLk
          rcases hcall with ⟨_, _, hdrPtr, ekPtr, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · rw [show spqrChunkedRecvCtEk_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) from rfl] at hccLk
            cases hccLk
            rw [show callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) deps.validatePkSN .sysv =
              some (AtomSep.ABI.V2.CallSig.c 4 1 deps.validatePkSN .sysv) from rfl] at hsigLk
            cases hsigLk
            exact ⟨rfl, by simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, extMlKemValidatePkSym] using hValidateOk hdrPtr ekPtr⟩
          · simp at h1
          · simp at h2
        · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hsigLk
          rcases hcall with ⟨h0, _⟩ | ⟨_, _, ptr, req, rfl⟩ | ⟨h2, _⟩
          · simp at h0
          · rw [show spqrChunkedRecvCtEk_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) from rfl] at hccLk
            cases hccLk
            rw [show callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) deps.deallocSN .sysv =
              some (AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv) from rfl] at hsigLk
            cases hsigLk
            exact ⟨rfl, by simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym] using hDeallocOk ptr req⟩
          · simp at h2)
      (hTailAllocCalls := fun ab desc calleeCc sig spec _ hmem hccLk hsigLk hcall => by
        dsimp only [ct1RecvEkTailHints, spqrChunkedRecvCtEk_hints, List.drop, List.map] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl
        dsimp only [envCtx, ct1RecvEkEnvCtx] at hccLk hsigLk hcall
        rcases hcall with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, ptr, req, rfl⟩
        · simp at h0
        · simp at h1
        · rw [show spqrChunkedRecvCtEk_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) from rfl] at hccLk
          cases hccLk
          rw [show callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) deps.deallocSN .sysv =
            some (AtomSep.ABI.V2.CallSig.c 3 0 deps.deallocSN .sysv) from rfl] at hsigLk
          cases hsigLk
          refine ⟨rfl, deallocV4Spec m.Heap m.Block ptr req pa sa,
            fun _ => by dsimp only [V4CallSpec.withTailAlloca]; exact AtomSep.bupd_frame_r _ _,
            fun _ _ => Entails.rfl,
            by simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, rustDeallocSym] using hDeallocOk ptr req⟩)
  have hPersEmp : arm64V4Arch.logic.Persistent emp := AtomSep.IPM.instIsPersistentEmp.persistent
  have hLowerL2 : Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr ct1SentRecvEkAtom.id) ctx
      envCtx spqrChunkedRecvCtEk_cc (ct1RecvEkStackNeed deps) .sysv
      (FrameChunksAbLayout ct1RecvEkTailHints.frameSize ct1RecvEkTailHints.chunks)
      ct1RecvEkL2 :=
    hLowerL1.of_refines (ctxRef := emp) (hPers := hPersEmp)
      (L2.raiseFn_meta .erased ct1RecvEkL1 {}).2.2 (by sep_cancel)
      (L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp ct1RecvEkL1 {}
        (L2.rodataCtxOk_nil arm64V4Arch emp) (L2.rawTableConsistent_empty arm64V4Arch))
  unfold Arm64AbiLowerSoundTermTpidrWithEnv at hLowerL2
  intro rb cap hsp_lo hsp_hi
  apply AtomSep.IPM.reaches_of_wpAt
  dsimp only [ct1SentRecvEkSpec]
  sep_rw [heap_dup_tpidr m pa sa]
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun tp => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = ep ∧ rb.x3 = ekVecPtr ∧
        !(self.recv_ek K ep ek).isPanic ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        ekVecPtr.toNat % 8 = 0 ∧ ekVecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        ptsToUninit outPtr 0x80 ∗ UnchunkedCt1SentOwn m.Block selfPtr .full self ∗
        SpqrByteVecOwn m.Block ekVecPtr .full ek ∗ m.Heap pa sa ∗
        AtomSep.tpidrOwn .discarded tp))
    (pure_sepConj_elim_left fun
      ⟨hx0, hx1, hx2, hx3, hnop, _, hout_bnd, _, hself_bnd, _, hek_bnd⟩ => ?_)
  obtain ⟨hep_eq, hres_split⟩ := recv_ek_no_panic hnop
  subst hep_eq
  let outPost : SepProp :=
    ∃ₛ pa', ⌜pa ≤ pa'⌝ ∗
      Ct1SentRecvEkResOwn m.Block outPtr .full (self.recv_ek K self.epoch ek) ∗
      ptsToUninit selfPtr 0x80 ∗ ptsToUninit ekVecPtr 24 ∗ m.Heap pa' sa
  obtain ⟨ab, _, hReach⟩ := hLowerL2 tp rb cap (fun _ => outPost) (fun _ => outPost) hsp_lo hsp_hi
  let outSlot (errTail23 pad96 : List (BitVec 8)) : SepProp :=
    if K.validPkBytes self.hdr ek then ptsToUninit outPtr 128
    else ptsToUninit outPtr 9 ∗ ptsTo (outPtr + 9#64) .full errTail23 ∗ ptsTo (outPtr + 32#64) .full pad96
  suffices hMain : ∀ (errTail23 pad96 : List (BitVec 8)),
      errTail23.length = 23 → pad96.length = 96 →
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        (outSlot errTail23 pad96 ∗
          UnchunkedCt1SentOwn m.Block selfPtr .full self ∗
          SpqrByteVecOwn m.Block ekVecPtr .full ek ∗
          m.Heap pa sa) ∗
        AtomSep.tpidrOwn .discarded tp) ⊢
      AtomSep.IPM.WpAt onExit (pl.atomAddr ct1SentRecvEkAtom.id) fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ outPost by
    by_cases hvalid : K.validPkBytes self.hdr ek
    · refine Entails.trans (by dsimp only [outSlot]; simp only [hvalid, ↓reduceIte]; sep_perm)
        (hMain (List.replicate 23 0#8) (List.replicate 96 0#8) (by simp) (by simp))
    · rw [ptsToUninit_split2 outPtr 9 119 (by decide),
          ptsToUninit_split2 (outPtr + 9#64) 23 96 (by decide),
          show (outPtr + 9#64) + 23#64 = outPtr + 32#64 by simp [BitVec.add_assoc]]
      let rest0 : SepProp :=
        ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
          ptsToUninit outPtr 9 ∗ UnchunkedCt1SentOwn m.Block selfPtr .full self ∗
          SpqrByteVecOwn m.Block ekVecPtr .full ek ∗ m.Heap pa sa ∗
          AtomSep.tpidrOwn .discarded tp
      refine Entails.trans
        (by dsimp only [rest0]; sep_perm : _ ⊢ ptsToUninit (outPtr + 9#64) 23 ∗ (ptsToUninit (outPtr + 32#64) 96 ∗ rest0))
        (wpAt_materialize_uninit fun errTail23 herr23 =>
          Entails.trans
            (by sep_perm : _ ⊢ ptsToUninit (outPtr + 32#64) 96 ∗ (ptsTo (outPtr + 9#64) .full errTail23 ∗ rest0))
            (wpAt_materialize_uninit fun pad96 hpad96 =>
              Entails.trans
                (by dsimp only [outSlot, rest0]; simp only [hvalid, Bool.false_eq_true, ↓reduceIte]; sep_perm)
                (hMain errTail23 pad96 herr23 hpad96)))
  intro errTail23 pad96 herr23 hpad96
  have hBody :
      (outSlot errTail23 pad96 ∗ UnchunkedCt1SentOwn m.Block selfPtr .full self ∗
        SpqrByteVecOwn m.Block ekVecPtr .full ek ∗ m.Heap pa sa) ⊢
      (allocaRes ct1RecvEkL2.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } ct1RecvEkL2 ab
            (fun _ => |==> (allocaRes ct1RecvEkL2.allocas ab ∗ outPost))
            (fun _ => |==> outPost)
            (fun out _ => onExit out)
            (readCallConvArgs spqrChunkedRecvCtEk_cc rb))) := by
    refine AtomSep.sepImp_intro (Entails.trans ?_ (uninitBupd_intro arm64V4Arch.logic _))
    have hargs : readCallConvArgs spqrChunkedRecvCtEk_cc rb =
        [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 self.epoch, .int .w64 ekVecPtr] := by
      simp [readCallConvArgs, spqrChunkedRecvCtEk_cc, Arm64Loc.readMachineRegs,
        AtomSep.MachineRegs.readGpr, hx0, hx1, hx2, hx3]
    rw [hargs]
    sep_rw [unchunkedCt1SentOwn_strip_pure m.Block selfPtr self]
    have hab_split : allocaRes ct1RecvEkL2.allocas ab ⊢
        ⌜(ab 0).toNat + 144 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 128 := by
      rw [show ct1RecvEkL2.allocas = [{ size := 144, align := 16 }] from (L2.raiseFn_meta .erased ct1RecvEkL1 {}).2.2]
      dsimp only [allocaRes, allocaResAux]
      rw [ptsToUninit_split2 (ab 0) 8 136 (by decide),
          ptsToUninit_split2 (ab 0 + 8#64) 8 128 (by decide),
          show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by simp [BitVec.add_assoc]]
      sep_perm
    sep_rw [hab_split]
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    have hab_reclaim :
        (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 self.epoch) ∗
          ptsToUninit (ab 0 + 16#64) 128) ⊢ |==> allocaRes ct1RecvEkL1.allocas ab := by
      change _ ⊢ |==> (⌜(ab 0).toNat + 144 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 144 ∗ emp)
      rw [ptsToUninit_split2 (ab 0) 8 136 (by decide),
          ptsToUninit_split2 (ab 0 + 8#64) 8 128 (by decide),
          show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by simp [BitVec.add_assoc]]
      refine Entails.trans ?_
        (AtomSep.bupd_mono (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.rfl)))
      sep_frame
    -- Enter B0: compare epoch -> branch to B1 (dead panic branch pruned automatically)
    prog_enter; prog_steps_block; prog_branch
    -- Unpack `hdr` and `ek` for `validate_pk_bytes` in B1
    sep_rw [spqrByteVecOwn_unpack m.Block (selfPtr + 0x30#64) self.hdr]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun hdrBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hhdr_le, hhdr_cap, hhdr_ne, hhdr_buf⟩ => ?_
    sep_rw [spqrByteVecOwn_unpack m.Block ekVecPtr ek]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ekCap => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ekBuf => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hek_le, hek_cap, hek_ne, hek_buf⟩ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    prog_enter; prog_steps_block
    -- Call `validate_pk_bytes` (`sym = 0, cc = 1`)
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := Or.inl ⟨rfl, rfl, hdrBuf, ekBuf, rfl⟩)
      (argBvs := [hdrBuf, BitVec.ofNat 64 self.hdr.length, ekBuf, BitVec.ofNat 64 ek.length])
      rfl rfl
      (F := ptsToU64 ekVecPtr .full (BitVec.ofNat 64 ekCap) ∗
        ptsToU64 (ekVecPtr + 8#64) .full ekBuf ∗
        ptsToU64 (ekVecPtr + 16#64) .full (BitVec.ofNat 64 ek.length) ∗
        ByteVecTail m.Block ekCap ekBuf ek.length ∗
        ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (selfPtr + 56#64) .full hdrBuf ∗
        ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.hdr.length) ∗
        ByteVecTail m.Block hdrCap hdrBuf self.hdr.length ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 self.epoch) ∗
        SpqrByteVecOwn m.Block selfPtr .full self.auth.rootKey ∗
        SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗
        SpqrByteVecOwn m.Block (selfPtr + 72#64) .full self.es ∗
        SpqrByteVecOwn m.Block (selfPtr + 96#64) .full self.ct1 ∗
        ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
        outSlot errTail23 pad96 ∗ m.Heap pa sa ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 128)
      (by exact Entails.trans (by sep_perm)
            (sepConj_mono (pure_sepConj_intro_left ⟨rfl, by omega, by omega, by omega, by omega⟩ Entails.rfl) Entails.rfl))
      fun rvPk => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hrvPk => ?_
    by_cases hvalid : K.validPkBytes self.hdr ek
    · -- VALID PATH -> B14
      dsimp only [outSlot]
      simp only [hvalid, ↓reduceIte] at hres_split hrvPk ⊢
      prog_steps_block; subst hrvPk; prog_branch
      exact Entails.trans (by sep_perm)
        (ct1RecvEk_valid_path (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr)
          (ekVecPtr := ekVecPtr) (tp := tp) (pa := pa) (sa := sa) (ab := ab)
          hout_bnd hab_bnd hres_split hhdr_le hhdr_cap hhdr_ne hek_le hek_cap hek_ne hek_buf)
    · -- ERROR PATH -> B2..B13
      dsimp only [outSlot]
      simp only [hvalid, Bool.false_eq_true, ↓reduceIte] at hres_split hrvPk ⊢
      rw [ptsToUninit_split2 outPtr 8 1 (by decide)]
      have hErr := ct1RecvEk_err_path (K := K) (m := m) (outPtr := outPtr) (selfPtr := selfPtr)
        (ekVecPtr := ekVecPtr) (tp := tp) (pa := pa) (sa := sa) (ab := ab)
        hout_bnd hres_split hhdr_le hhdr_cap hhdr_ne hek_le hek_cap hek_ne herr23 hpad96
      rcases hrvPk with rfl | rfl <;> (
        prog_steps_block
        prog_enter; prog_steps_block
        exact Entails.trans (by sep_perm : _ ⊢ _ ∗ _)
          (Entails.trans (sepConj_mono hab_reclaim Entails.rfl) (Entails.trans (by sep_perm) hErr)))
  refine Entails.trans (by sep_rw [hBody]; sep_perm)
    (Entails.trans (AtomSep.IPM.wpAt_of_reaches hReach) (AtomSep.IPM.wpAt_mono fun pc' => ?_))
  refine Entails.trans (sepConj_mono Entails.rfl (by sep_cancel : AtomSep.tpidrOwn .discarded tp ⊢ emp)) ?_
  rw [sepConj_emp]
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
  have hor : (outPost ∨ₛ outPost) ⊢ outPost := AtomSep.sepOr_elim Entails.rfl Entails.rfl
  sep_rw [hor]; dsimp only [outPost]; sep_cancel

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk
