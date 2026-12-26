/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase

/-!
# SPQR v1.6.0 Leaf `send_ct` Receive Contracts (`ChunkedRecvCtLeaf`)

Proves `AbiCallOk` for the leaf `send_ct` transitions in
[LibsignalBinary](../../../README.md):
1. `Ct2Sampled::recv_next_epoch` (`ct2_sampled_recv_next_epoch_ok`),
2. `Ct1Sent::recv_ek` (`ct1_sent_recv_ek_ok`, re-exported from `ChunkedRecvCtRecvEk`),
3. `send_ct2_encoder` (`send_ct2_encoder_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  rawVecGrowCapGen
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch PolyEncoder MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  AuthenticatorOwn PointSliceOwn PolySliceOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn relocatable_polyEncoderOwn
  ptsToUninit_split2 reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  PolyEncoderEncodeResOwn reclaim_byteVec_buf
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedCt2SentOwn
  ChunkedCt2SampledOwn dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx
  ct2SampledRecvNextEpochAtom sendCt2EncoderAtom dropGluePoly16Atom
  polyEncoder_word0_ne_two
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  polyEncoderEncodeBytesCallSpec_frameX16 polyEncoderEncodeBytesCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  ct2SampledRecvNextEpochSpec sendCt2EncoderSpec
)

export LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk (
  ct1RecvEkStackNeed ct1_sent_recv_ek_ok
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  polyEncoderEncodeBytesCallSpec_frameX16 polyEncoderEncodeBytesCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Budget Definitions -/

/-- Stack budget for `Ct2Sampled::recv_next_epoch`. -/
@[expose] def ct2NextStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x20 + deps.dropPoly16SN

/-- Physical heap budget for `send_ct2_encoder` (`ct2.length = 128`, `mac.length = 32`). -/
@[expose] def sendCt2EncPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  mallocPhysCost 128 + reallocPhysCost 256 + deps.encodeBytesPhysNeed 160

/-- Slot heap budget for `send_ct2_encoder` (`ct2.length = 128`, `mac.length = 32`). -/
@[expose] def sendCt2EncSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  mallocSlotsCost 128 + reallocSlotsCost 256 + deps.encodeBytesSlotsNeed 160

/-- Stack budget for `send_ct2_encoder`. -/
@[expose] def sendCt2EncStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x200 + Nat.max deps.allocSN
    (Nat.max (112 + deps.reallocSN) (Nat.max deps.encodeBytesSN deps.deallocSN))

/-! ## 2. Shared Framing & Byte-Layout Helpers -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem memcpy_pure (bs : List (BitVec 8)) (dst src szBv : BitVec 64) (sz : Nat)
    (hsz : szBv.toNat = sz) (hlen : bs.length = sz)
    (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64) :
    bs.length = szBv.toNat ∧ dst.toNat + szBv.toNat ≤ 2 ^ 64 ∧ src.toNat + szBv.toNat ≤ 2 ^ 64 := by
  rw [hsz]; exact ⟨hlen, hdst, hsrc⟩

private theorem bytes_48_eq {bs : List (BitVec 8)} (h : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         leBytes128 (word128OfBytesLE bs 16) ++
         leBytes128 (word128OfBytesLE bs 32) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  have h2 : bs.take 32 = bs.take 16 ++ (bs.drop 16).take 16 := by
    simpa [List.take_add] using (List.take_add (l := bs) (i := 16) (j := 16))
  have h3 : bs.drop 32 = (bs.drop 32).take 16 := by
    rw [List.take_of_length_le (by simp [h])]
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

private theorem ptsTo_48_split (p : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : p.toNat + 48 ≤ 2 ^ 64) (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  conv_lhs => rw [bytes_48_eq h]
  rw [ptsTo_append (by simp only [List.length_append, AtomSep.length_leBytes128]; omega)]
  simp only [List.length_append, AtomSep.length_leBytes128]

private theorem sp_sub_toNat {sp : BitVec 64} {frame : Nat}
    (hframe : frame ≤ sp.toNat) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
  have hmod : (BitVec.ofNat 64 frame).toNat = frame := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmod]; exact hframe), hmod]

private theorem sp_sub_add_bnd_al8 {sp : BitVec 64} {frame off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : off + sz ≤ frame) (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (h64 : frame < 2 ^ 64) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub := sp_sub_toNat hframe h64
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat =
      sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem pull_front (P : SepProp) : P = P := rfl
@[local simp] private theorem readSlice_pair64 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice]
private theorem pull_pure_ne (p v : BitVec 64) {Q : Prop} :
    (⌜p ≠ v ∧ Q⌝ : SepProp) = ⌜p ≠ v ∧ Q⌝ := rfl

/-! ## 3. `Ct2Sampled::recv_next_epoch` (`ct2_sampled_recv_next_epoch_ok`) -/

private theorem recv_next_epoch_pure {F : ShaCompress}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)}
    {ep : Epoch}
    {res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)}
    (h : self.recv_next_epoch ep = .ok res) :
    self.uc.epoch + 1#64 ≠ 0#64 ∧
      self.uc.epoch + 1#64 = ep ∧
      res = { uc := { epoch := ep, auth := self.uc.auth } } := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.recv_next_epoch at h
  unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.recv_next_epoch at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i v hinner
    cases h
    split at hinner
    · simp at hinner
    · rename_i hovf
      split at hinner
      · simp at hinner
      · rename_i hne
        cases hinner
        have heq : self.uc.epoch + 1#64 = ep := by simpa [bne_iff_ne] using hne
        have hno : self.uc.epoch ≠ BitVec.allOnes 64 := by simpa [beq_iff_eq] using hovf
        have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
        have hnz : self.uc.epoch + 1#64 ≠ 0#64 := by
          intro hz; apply hno; apply BitVec.eq_of_toNat_eq
          have hlt := self.uc.epoch.isLt
          have hzNat := congrArg BitVec.toNat hz
          rw [BitVec.toNat_add] at hzNat
          change (self.uc.epoch.toNat + 1) % 2 ^ 64 = 0 at hzNat
          omega
        subst heq
        exact ⟨hnz, rfl, rfl⟩

private theorem polyEncoder_drop_ready
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (p : BitVec 64) (enc : PolyEncoder) (pa sa : Nat) :
    ∃ (SliceOwn : SepProp),
      AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
        (dropGlueSpec m.Heap (p + 8#64) 0x180 SliceOwn pa sa deps.dropPoly16SN) ∧
      (PolyEncoderOwn m.Block p .full enc ⊢
        |==> (ptsToUninit p 8 ∗ SliceOwn ∗ ptsToUninit (p + 0x188#64) 8)) := by
  cases hs : enc.s with
  | points pts =>
    by_cases hlen : pts.length = 16
    · refine ⟨PointSliceOwn m.Block (p + 8#64) .full pts,
        deps.drop_poly16_pts_ok (p + 8#64) pts pa sa hlen, ?_⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      rw [ptsToUninit_split2 p 4 4 (by decide), ptsToUninit_split2 (p + 0x188#64) 4 4 (by decide)]
      simp only [BitVec.add_assoc]
      sep_frame
    · refine ⟨⌜False⌝, ?_, ?_⟩
      · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [dropGlueSpec]
        sep_rw [pull_front (⌜False⌝)]; exact Reaches.pure_left False.elim
      · unfold PolyEncoderOwn; simp only [hs]
        apply sepExists_elim; intro _; apply sepExists_elim; intro _
        apply pure_sepConj_elim_left; intro _
        sep_rw [pull_front (⌜pts.length = 16⌝)]
        exact pure_sepConj_elim_left fun h16 => False.elim (hlen h16)
  | polys polys =>
    by_cases hlen : polys.length = 16
    · refine ⟨PolySliceOwn m.Block (p + 8#64) .full polys,
        deps.drop_poly16_polys_ok (p + 8#64) polys pa sa hlen, ?_⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      rw [ptsToUninit_split2 p 4 4 (by decide), ptsToUninit_split2 (p + 0x188#64) 4 4 (by decide)]
      simp only [BitVec.add_assoc]
      sep_frame
    · refine ⟨⌜False⌝, ?_, ?_⟩
      · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [dropGlueSpec]
        sep_rw [pull_front (⌜False⌝)]; exact Reaches.pure_left False.elim
      · unfold PolyEncoderOwn; simp only [hs]
        apply sepExists_elim; intro _; apply sepExists_elim; intro _
        apply pure_sepConj_elim_left; intro _
        sep_rw [pull_front (⌜polys.length = 16⌝)]
        exact pure_sepConj_elim_left fun h16 => False.elim (hlen h16)

/-- `AbiCallOk` for `Ct2Sampled::recv_next_epoch` (`ct2SampledRecvNextEpochAtom`). -/
theorem ct2_sampled_recv_next_epoch_ok
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct2SampledRecvNextEpochAtom.id) ctx
      (ct2SampledRecvNextEpochSpec F m.Heap m.Block outPtr selfPtr self ep res
        pa sa (ct2NextStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct2SampledRecvNextEpochAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven50 : pl.veneerAt ct2SampledRecvNextEpochAtom.id 0x50 = none :=
    hpl.ven_ct2_next 0x50 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ct2SampledRecvNextEpochSpec, ct2NextStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hres, _, hout_bnd, _, hself_bnd⟩ => ?_
  subst hx0 hx1 hx2
  obtain ⟨hno_ovf, hep_eq, hres_eq⟩ := recv_next_epoch_pure hres
  unfold ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x20 + deps.dropPoly16SN) ∗
      ⌜rb.x1.toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
      (⌜(rb.x1 + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
        AuthenticatorOwn m.Block (rb.x1 + 0x190#64) .full self.uc.auth ∗
        ptsToUninit rb.x0 0x38 ∗
        PolyEncoderOwn m.Block rb.x1 .full self.sending_ct2 ∗
        ptsToU64 ((rb.x1 + 0x190#64) + 0x30#64) .full self.uc.epoch ∗
        m.Heap pa sa)) ?_
  refine reaches_pure_4th fun _ => reaches_pure_4th fun huc_bnd => ?_
  refine reaches_reloc_4th (sz := 0x30) (relocatable_authenticatorOwn m.Block self.uc.auth)
    (by omega) fun authBs Hauth hauth_len hauth_rec => ?_
  have h1c0 : (rb.x1 + 0x190#64) + 0x30#64 = rb.x1 + 0x1c0#64 := by simp [BitVec.add_assoc]
  have h1b0 : (rb.x1 + 0x190#64) + 20#64 + 12#64 = rb.x1 + 0x1b0#64 := by simp [BitVec.add_assoc]
  have h1b0' : (rb.x1 + 0x190#64) + 0x20#64 = rb.x1 + 0x1b0#64 := by simp [BitVec.add_assoc]
  rw [h1c0, ptsTo_48_split (rb.x1 + 0x190#64) (by omega) hauth_len, h1b0']
  rw [ptsToUninit_split2 rb.x0 0x30 8 (by decide), ptsToUninit_split2 rb.x0 0x20 0x10 (by decide)]
  sym_stack_alloc 0x20
  sym_steps
  sym_branch hcmn
  · exfalso
    have hz : self.uc.epoch + 1#64 = 0#64 := by simpa [beq_iff_eq] using hcmn
    exact hno_ovf hz
  · sym_steps
    sym_branch hcmp
    · exfalso; exact (bne_iff_ne.mp hcmp) hep_eq
    · sym_steps
      have hout_auth :
          (ptsTo rb.x0 .full
              (leBytes128 (word128OfBytesLE authBs 0) ++ leBytes128 (word128OfBytesLE authBs 16)) ∗
            ptsTo (rb.x0 + 0x20#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗ Hauth) ⊢
            AuthenticatorOwn m.Block rb.x0 .full self.uc.auth := by
        rw [← sepConj_assoc, ← ptsTo_48_split rb.x0 (by omega) hauth_len]
        exact hauth_rec rb.x0 (by omega)
      have hself_uc_uninit :
          (ptsTo (rb.x1 + 0x190#64) .full
              (leBytes128 (word128OfBytesLE authBs 0) ++ leBytes128 (word128OfBytesLE authBs 16)) ∗
            ptsTo (rb.x1 + 0x1b0#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
            ptsToU64 (rb.x1 + 0x1c0#64) .full self.uc.epoch) ⊢
            |==> ptsToUninit (rb.x1 + 0x190#64) 0x38 := by
        rw [ptsToUninit_split2 (rb.x1 + 0x190#64) 32 24 (by decide),
            ptsToUninit_split2 ((rb.x1 + 0x190#64) + 32#64) 16 8 (by decide)]
        simp only [BitVec.add_assoc]
        sep_frame
      obtain ⟨SliceOwn, hdrop_ok, henc_upd⟩ :=
        polyEncoder_drop_ready deps rb.x1 self.sending_ct2 pa sa
      sep_rw [hout_auth, henc_upd, hself_uc_uninit]
      sym_stack_free
      have hpure_drop : True ∧ (rb.x1 + 8#64).toNat + 0x180 ≤ 2 ^ 64 :=
        ⟨trivial, add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)⟩
      sym_call hdrop_ok
      rw [hres_eq]; unfold UnchunkedKeysUnsampledOwn; dsimp only
      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro physAfter
      sep_rw [pull_front (⌜pa ≤ physAfter⌝)]; apply pure_sepConj_elim_left; intro hpa_le
      apply Entails.trans _ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (pure_intro_left hpa_le)
      rw [ptsToUninit_split2 rb.x1 0x190 0x38 (by decide),
          ptsToUninit_split2 rb.x1 8 0x188 (by decide),
          ptsToUninit_split2 (rb.x1 + 8#64) 0x180 8 (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      sep_frame

/-! ## 4. `send_ct2_encoder` (`send_ct2_encoder_ok`) -/

private theorem send_ct2_encoder_pure {ct2 mac : List (BitVec 8)} {enc : PolyEncoder}
    (h : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc) :
    PolyEncoder.encodeBytes (ct2 ++ mac) = .ok (.ok enc) := by
  simp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder,
    CryptoVerification.LibsignalSpqrV1.expectEncodeBytes, spqrPolyApi,
    liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic,
    Bind.bind, Except.bind, Except.mapError] at h
  cases he : PolyEncoder.encodeBytes (ct2 ++ mac) with
  | error e => simp [he] at h
  | ok r =>
    simp only [he] at h
    cases r with
    | error e => simp at h
    | ok enc' => cases h; rfl

private theorem polyEncoder_expose_word0 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block p .full enc ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ H : SepProp,
        ⌜w0 ≠ 2#64 ∧ ((ptsToU64 p .full w0 ∗ H) ⊢ PolyEncoderOwn block p .full enc)⌝ ∗
        ptsToU64 p .full w0 ∗ H := by
  conv_lhs => unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only
    sep_rw [pull_front (⌜pts.length = 16⌝)]
    apply pure_sepConj_elim_left; intro hpts
    let bs0 := leBytes32 0#32 ++ pad0
    have hl32 : (leBytes32 0#32).length = 4 := rfl
    have hbs0_len : bs0.length = 8 := by simp [bs0, hl32, hp0]
    have hbs0_eq : bs0 = leBytes64 (word64OfBytesLE bs0 0) :=
      LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_eq_leBytes64 hbs0_len
    have hne : word64OfBytesLE bs0 0 ≠ 2#64 := polyEncoder_word0_ne_two (Or.inl rfl) hp0
    have hm : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) =
        ptsToU64 p .full (word64OfBytesLE bs0 0) := by
      unfold ptsToU32 ptsToU64
      rw [← hbs0_eq, ptsTo_append (by rw [hl32, hp0]; omega), hl32]
    let H := ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
      PointSliceOwn block (p + 8#64) .full pts
    have hrest : (ptsToU64 p .full (word64OfBytesLE bs0 0) ∗ H) ⊢
        PolyEncoderOwn block p .full enc := by
      unfold PolyEncoderOwn
      rw [← hm]; dsimp only [H]
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      simp only [hs]; sep_cancel
    apply Entails.trans _ (sepExists_intro _ (word64OfBytesLE bs0 0))
    apply Entails.trans _ (sepExists_intro _ H)
    refine Entails.trans ?_ (pure_intro_left ⟨hne, hrest⟩)
    dsimp only [H]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
      (ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
       PointSliceOwn block (p + 8#64) .full pts)) ?_
    rw [hm]; exact Entails.rfl
  | polys polys =>
    dsimp only
    sep_rw [pull_front (⌜polys.length = 16⌝)]
    apply pure_sepConj_elim_left; intro hpolys
    let bs0 := leBytes32 1#32 ++ pad0
    have hl32 : (leBytes32 1#32).length = 4 := rfl
    have hbs0_len : bs0.length = 8 := by simp [bs0, hl32, hp0]
    have hbs0_eq : bs0 = leBytes64 (word64OfBytesLE bs0 0) :=
      LibsignalBinary.Proofs.Spqr.RelocOwn.bytes_eq_leBytes64 hbs0_len
    have hne : word64OfBytesLE bs0 0 ≠ 2#64 := polyEncoder_word0_ne_two (Or.inr rfl) hp0
    have hm : (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) =
        ptsToU64 p .full (word64OfBytesLE bs0 0) := by
      unfold ptsToU32 ptsToU64
      rw [← hbs0_eq, ptsTo_append (by rw [hl32, hp0]; omega), hl32]
    let H := ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
      PolySliceOwn block (p + 8#64) .full polys
    have hrest : (ptsToU64 p .full (word64OfBytesLE bs0 0) ∗ H) ⊢
        PolyEncoderOwn block p .full enc := by
      unfold PolyEncoderOwn
      rw [← hm]; dsimp only [H]
      apply Entails.trans _ (sepExists_intro _ pad0)
      apply Entails.trans _ (sepExists_intro _ pad1)
      refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hp0, hp1⟩)
      simp only [hs]; sep_cancel
    apply Entails.trans _ (sepExists_intro _ (word64OfBytesLE bs0 0))
    apply Entails.trans _ (sepExists_intro _ H)
    refine Entails.trans ?_ (pure_intro_left ⟨hne, hrest⟩)
    dsimp only [H]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full pad0) ∗
      (ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
       PolySliceOwn block (p + 8#64) .full polys)) ?_
    rw [hm]; exact Entails.rfl

private theorem pull_uninit128 {p : BitVec 64} : ptsToUninit p 128 = ptsToUninit p 128 := rfl
private theorem with_uninit128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {p : BitVec 64} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ ptr : BitVec 64, ptr = p → Reaches onExit pc (ptsToUninit ptr 128 ∗ rest) post) :
    Reaches onExit pc (ptsToUninit p 128 ∗ rest) post := hk p rfl
private theorem pull_sepExists_ptr {Body : BitVec 64 → SepProp} :
    (∃ₛ p : BitVec 64, Body p) = (∃ₛ p : BitVec 64, Body p) := rfl
private theorem pull_sepExists_nat {Body : Nat → SepProp} :
    (∃ₛ n : Nat, Body n) = (∃ₛ n : Nat, Body n) := rfl

private theorem reaches_unpack_reloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hRel : LibsignalBinary.Proofs.Spqr.RelocOwn.Relocatable sz P)
    (ptr : BitVec 64) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo ptr .full bs ∗ H ∗ rest) post) :
    Reaches onExit pc (P ptr ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono (hRel ptr hbnd) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  rw [sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` for `send_ct2_encoder` (`sendCt2EncoderAtom`) on `128`-byte `ct2` and `32`-byte `mac`. -/
theorem send_ct2_encoder_ok
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr ct2Ptr macPtr : BitVec 64) (dqCt2 dqMac : Dfrac)
    (ct2 mac : List (BitVec 8)) (enc : PolyEncoder) (pa sa : Nat)
    (hct2 : ct2.length = 128) (hmac : mac.length = 32) :
    AbiCallOk onExit (pl.atomAddr sendCt2EncoderAtom.id) ctx
      (sendCt2EncoderSpec m.Heap m.Block outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc
        pa sa (sendCt2EncPhysNeed deps) (sendCt2EncSlotsNeed deps) (sendCt2EncStackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded sendCt2EncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hv34 := hpl.ven_send_ct2_enc 0x34 (by decide)
  have hv40 := hpl.ven_send_ct2_enc 0x40 (by decide)
  have hv58 := hpl.ven_send_ct2_enc 0x58 (by decide)
  have hv74 := hpl.ven_send_ct2_enc 0x74 (by decide)
  have hv90 := hpl.ven_send_ct2_enc 0x90 (by decide)
  have hvbc := hpl.ven_send_ct2_enc 0xbc (by decide)
  have hve4 := hpl.ven_send_ct2_enc 0xe4 (by decide)
  have hvf8 := hpl.ven_send_ct2_enc 0xf8 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendCt2EncoderSpec, sendCt2EncPhysNeed, sendCt2EncSlotsNeed, sendCt2EncStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hres, _, hout_bnd, hct2_bnd, hmac_bnd, hpa, hsa⟩ => ?_
  have henc_bytes := send_ct2_encoder_pure hres
  rw [hct2] at hx2 hct2_bnd; rw [hmac] at hx4 hmac_bnd
  change rb.x2 = 128#64 at hx2; change rb.x4 = 32#64 at hx4
  subst hx0 hx1 hx3
  sym_stack_alloc 0x200
  sym_steps
  have hsp_eq : rb.sp - 80#64 - 432#64 = rb.sp - 0x200#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsp_eq, hx2, hx4]
  rw [ptsToUninit_split2 (rb.sp - 0x200#64) 32 400 (by decide),
      ptsToUninit_split2 (rb.sp - 0x200#64) 8 24 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x200#64) + 8#64) 16 8 (by decide)]
  have ha24 : ((rb.sp - 0x200#64) + 8#64) + 16#64 = (rb.sp - 0x200#64) + 0x18#64 := by
    simp [BitVec.add_assoc]
  rw [ha24]
  sym_steps
  sym_call deps.shim_ok
  sym_steps
  have hpure_alloc :
      1 ≤ (128#64 : BitVec 64).toNat ∧
        (128#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (128#64 : BitVec 64).toNat ∧
        mallocPhysCost (128#64 : BitVec 64).toNat ≤ pa ∧
        mallocSlotsCost (128#64 : BitVec 64).toNat ≤ sa := by
    change 1 ≤ 128 ∧ 128 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 128 ∧
      mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa
    exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
  have halloc := deps.alloc_ok pa sa
  sym_call halloc
  sep_rw [pull_uninit128]
  refine with_uninit128 fun buf1 hbuf1_def => ?_
  rw [← hbuf1_def] at *; clear hbuf1_def
  sep_rw [pull_pure_ne buf1 0#64]
  apply Reaches.pure_left; rintro ⟨hbuf1_ne, _, _, hbuf1_bnd⟩
  sym_branch hcbz_buf1
  · exfalso; exact hbuf1_ne (beq_iff_eq.mp hcbz_buf1)
  · sym_steps
    have hpure_mc1 := memcpy_pure ct2 buf1 rb.x1 128#64 128 rfl hct2 (by omega) hct2_bnd
    have hmc1 := deps.memcpy_ok dqCt2 ct2
    sym_call hmc1
    sym_steps
    rw [← ptsToU64_pair_eq ((rb.sp - 0x200#64) + 8#64) 128#64 buf1]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    obtain ⟨hsp8_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x200) (off := 8) (sz := 16)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hsp20_bnd, hsp20_al⟩ := sp_sub_add_bnd_al8 (frame := 0x200) (off := 0x20) (sz := 0x190)
      hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
    have hgrow_cap : rawVecGrowCapGen 1 128 ((128#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat) = 256 := by
      decide
    have hdr_max : 1 * rawVecGrowCapGen 1 128 160 ≤ MAX_MALLOC_REQ := by decide
    have hdr_pa : reallocPhysCost (1 * rawVecGrowCapGen 1 128 160) ≤ pa - mallocPhysCost 128 := by
      rw [show 1 * rawVecGrowCapGen 1 128 160 = 256 by decide]; omega
    have hdr_sa : reallocSlotsCost (1 * rawVecGrowCapGen 1 128 160) ≤ sa - mallocSlotsCost 128 := by
      rw [show 1 * rawVecGrowCapGen 1 128 160 = 256 by decide]; omega
    have huninit0 : emp = ptsToUninit (buf1 + BitVec.ofNat 64 ct2.length) (1 * 128 - ct2.length) := by
      rw [hct2]; simp [ptsToUninit_zero]
    sep_rw [Entails.of_eq huninit0]
    have hdr := deps.do_reserve_grow_ok hpl hctx ((rb.sp - 0x200#64) + 8#64) buf1 1 1 128 ct2
      (pa - mallocPhysCost 128) (sa - mallocSlotsCost 128)
    sym_call hdr
    sep_rw [pull_sepExists_ptr]
    rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro buf2
    have hgrow256 : rawVecGrowCapGen 1 128 160 = 256 := by decide
    rw [hgrow256, Nat.one_mul]
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hbuf2_ne, _, _, hbuf2_bnd⟩
    have ha18' : ((rb.sp - 0x200#64) + 0x10#64) + 8#64 = (rb.sp - 0x200#64) + 0x18#64 := by
      simp [BitVec.add_assoc]
    rw [← ha18']
    sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 0x200#64) + 0x10#64) buf2 128#64)]
    sym_steps
    rw [hct2]
    rw [ptsToUninit_split2 (buf2 + 128#64) 32 96 (by decide)]
    have hpure_mc2 := memcpy_pure mac (buf2 + 128#64) rb.x3 32#64 32 rfl hmac
      (add_ofNat_bound (n1 := 128) (n2 := 32) (by omega)) hmac_bnd
    have hmc2 := deps.memcpy_ok dqMac mac
    sym_call hmc2
    have hmsg_len : (ct2 ++ mac).length = 160 := by simp [List.length_append, hct2, hmac]
    have hmsg_merge : (ptsTo buf2 .full ct2 ∗ ptsTo (buf2 + 128#64) .full mac) =
        ptsTo buf2 .full (ct2 ++ mac) := by
      rw [ptsTo_append (by omega), hct2]
    sep_rw [Entails.of_eq hmsg_merge]
    rw [← ptsToU64_pair_eq ((rb.sp - 0x200#64) + 0x10#64), ha18']
    sym_steps
    have henc_len_bv : 160#64 = BitVec.ofNat 64 (ct2.length + mac.length) := by
      rw [hct2, hmac]
    have henc_lt64 : ct2.length + mac.length < 2 ^ 64 := by rw [hct2, hmac]; decide
    have henc_buf_bnd : buf2.toNat + (ct2.length + mac.length) ≤ 2 ^ 64 := by omega
    have henc_pa : deps.encodeBytesPhysNeed (ct2.length + mac.length) ≤
        pa - mallocPhysCost 128 - reallocPhysCost 256 + freePhysRefund 128 := by
      rw [show ct2.length + mac.length = 160 by omega]; omega
    have henc_sa : deps.encodeBytesSlotsNeed (ct2.length + mac.length) ≤
        sa - mallocSlotsCost 128 - reallocSlotsCost 256 := by
      rw [show ct2.length + mac.length = 160 by omega]; omega
    have henc_call := deps.poly_encode_bytes_ok ((rb.sp - 0x200#64) + 0x20#64) buf2 .full
      (ct2 ++ mac) (.ok enc)
      (pa - mallocPhysCost 128 - reallocPhysCost 256 + freePhysRefund 128)
      (sa - mallocSlotsCost 128 - reallocSlotsCost 256)
    sym_call henc_call
    sep_rw [pull_sepExists_nat]
    rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro paEnc
    rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro saEnc
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpaEnc, hsaEnc⟩
    dsimp only [PolyEncoderEncodeResOwn]
    sep_rw [polyEncoder_expose_word0 m.Block ((rb.sp - 0x200#64) + 0x20#64) enc]
    rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro w0
    rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro Hw0
    sep_rw [pull_pure_ne w0 2#64]
    apply Reaches.pure_left; rintro ⟨hw0_ne, hw0_restore⟩
    sym_steps
    sym_branch hcmp2
    · exfalso; exact hw0_ne (beq_iff_eq.mp hcmp2)
    · sep_rw [hw0_restore, pull_front (PolyEncoderOwn m.Block ((rb.sp - 0x200#64) + 0x20#64) .full enc)]
      refine reaches_unpack_reloc (relocatable_polyEncoderOwn m.Block enc)
        ((rb.sp - 0x200#64) + 0x20#64) hsp20_bnd fun encBs Henc henc_len henc_rec => ?_
      sym_steps
      have h400_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 400#64) = 400#64 := rfl
      simp only [h400_zext]
      have hpure_mc3 := memcpy_pure encBs rb.x0 ((rb.sp - 0x200#64) + 0x20#64) 400#64 400
        rfl henc_len hout_bnd hsp20_bnd
      have hmc3 := deps.memcpy_ok .full encBs
      sym_call hmc3
      sep_rw [henc_rec rb.x0 hout_bnd]
      sym_steps
      have ha160 : (buf2 + 128#64) + 32#64 = buf2 + BitVec.ofNat 64 (ct2 ++ mac).length := by
        rw [hmsg_len]; simp [BitVec.add_assoc]
      rw [ha160]
      have h96_eq : (96 : Nat) = 256 - (ct2 ++ mac).length := by rw [hmsg_len]
      rw [h96_eq]
      have hrec_buf2 := reclaim_byteVec_buf m (bufPtr := buf2) (bs := ct2 ++ mac) (cap := 256)
        (by rw [hmsg_len]; decide) (by decide)
      sep_rw [hrec_buf2]
      have hsp80 : rb.sp - 80#64 = (rb.sp - 0x200#64) + 432#64 := by
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [hsp80]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      sym_stack_free
      have hfree := deps.dealloc_no_refund_ok buf2 256 paEnc saEnc
      sym_call hfree
      have h160 : ct2.length + mac.length = 160 := by omega
      rw [h160] at hpaEnc hsaEnc
      apply Entails.trans _ (sepExists_intro _ paEnc)
      apply Entails.trans _ (sepExists_intro _ saEnc)
      refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
      sep_frame

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf
