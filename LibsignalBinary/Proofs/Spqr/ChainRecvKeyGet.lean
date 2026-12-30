/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# SPQR v1.6.0 `KeyHistory::get` & `KeyHistory::gc` Loops (`LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet`)

Proves `KeyHistory` loop unfolding lemmas and the inlined 36-byte `KeyHistory::gc` loop
(`recv_gc_loop`: `0x3b8 .. 0x420 -> 0x294`) inside `Chain::recv_key`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Reaches ReachesAt Entails SepProp SepPersistent regsOwn ptsTo ptsToU64 ptsToUninit)
open AtomSep.Pure (writeSlice leBytes32_word32OfBytesLE word32OfBytesLE_leBytes32 leBytes128_word128OfBytesLE)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB KeyHistory bytesLt)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom add_ofNat_bound addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reachesAt_done reaches_forget_ptsTo reaches_merge_uninit ofNat64_sub decide_ofNat64_le_iff decide_ofNat64_lt_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_split_ptsTo reaches_join_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (ofNat64_add)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (
  rev32U32 rev32U32_involutive rev32_lt_iff_bytesLt_be swap_remove_writeSlice_eq
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved)

/-! ## 1. Pure Unfolding & Slice Extraction / Swap-Remove Repacking Lemmas -/

theorem word32OfBytesLE_readSlice_drop {bs : List (BitVec 8)} {k m : Nat}
    (h : k + m + 4 ≤ bs.length) :
    word32OfBytesLE (AtomSep.Pure.readSlice (bs.drop k) m 4) 0 = word32OfBytesLE bs (k + m) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_drop, ← leBytes32_word32OfBytesLE h, word32OfBytesLE_leBytes32]

private theorem leBytes128_readSlice32_drop {bs : List (BitVec 8)} {k j : Nat}
    (hj : j + 16 ≤ 32) (h : k + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (bs.drop k) 0 32) j) =
      leBytes128 (word128OfBytesLE bs (k + j)) := by
  unfold AtomSep.Pure.readSlice
  rw [leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero, List.drop_take,
    List.take_take, Nat.min_eq_left (by omega), List.drop_drop, leBytes128_word128OfBytesLE (by omega)]

private theorem writeSlice2_drop_append {bs w4 w32 : List (BitVec 8)} {i : Nat}
    (hi36 : i + 36 ≤ bs.length) (hw4 : w4.length = 4) (hw32 : w32.length = 32) :
    bs.take i ++ writeSlice (writeSlice (bs.drop i) 32 w4) 0 w32 =
      writeSlice (writeSlice bs (i + 32) w4) i w32 := by
  unfold writeSlice
  have hlhs_drop : ((bs.drop i).take 32 ++ w4 ++ (bs.drop i).drop (32 + w4.length)).drop (0 + w32.length) =
      w4 ++ bs.drop (i + 36) := by
    rw [Nat.zero_add, hw32, hw4, List.append_assoc, List.drop_append,
      show ((bs.drop i).take 32).length = 32 by rw [List.length_take_of_le (by simp; omega)],
      Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by simp; omega)]),
      List.nil_append, List.drop_drop]
  have hrhs_take : (bs.take (i + 32) ++ w4 ++ bs.drop (i + 32 + w4.length)).take i = bs.take i := by
    rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega),
      List.take_take, Nat.min_eq_left (by omega)]
  have hrhs_drop : (bs.take (i + 32) ++ w4 ++ bs.drop (i + 32 + w4.length)).drop (i + w32.length) =
      w4 ++ bs.drop (i + 36) := by
    rw [hw32, hw4, List.append_assoc, List.drop_append,
      show (bs.take (i + 32)).length = i + 32 by rw [List.length_take_of_le (by omega)],
      Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by omega)]), List.nil_append]
  rw [List.take_zero, List.nil_append, hlhs_drop, hrhs_take, hrhs_drop, List.append_assoc]

private theorem writeSlice_drop_len_ge36 {bs : List (BitVec 8)} {i : Nat} {w4 : List (BitVec 8)}
    (hi36 : i + 36 ≤ bs.length) (hw4 : w4.length = 4) : 36 ≤ (writeSlice (bs.drop i) 32 w4).length := by
  unfold writeSlice; rw [List.length_append, List.length_append, hw4, List.length_take_of_le (by simp; omega)]; omega

private theorem reaches_split_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (prevPtr : BitVec 64) (bs : List (BitVec 8)) (k : Nat) {post : BitVec 64 → SepProp}
    (hk_le : k ≤ bs.length) (hlt64 : bs.length < 2 ^ 64) (hP : P ⊢ ptsTo prevPtr .full bs ∗ R)
    (hcont : Reaches onExit pc ((ptsTo prevPtr .full (bs.take k) ∗ ptsTo (prevPtr + BitVec.ofNat 64 k) .full (bs.drop k)) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_; rw [← List.take_append_drop k bs]
  refine reaches_split_ptsTo prevPtr (bs.take k) (bs.drop k) (by rw [List.take_append_drop]; exact hlt64) (by sep_frame; exact Entails.rfl) ?_
  rw [List.length_take_of_le hk_le]; exact Reaches.mono_pre (by sep_perm) hcont

private theorem reaches_unsplit_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (prevPtr : BitVec 64) (bs : List (BitVec 8)) (k : Nat) {post : BitVec 64 → SepProp}
    (hk_le : k ≤ bs.length) (hlt64 : bs.length < 2 ^ 64)
    (hP : P ⊢ (ptsTo prevPtr .full (bs.take k) ∗ ptsTo (prevPtr + BitVec.ofNat 64 k) .full (bs.drop k)) ∗ R)
    (hcont : Reaches onExit pc (ptsTo prevPtr .full bs ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_
  refine reaches_join_ptsTo prevPtr (bs.take k) (bs.drop k) (by rw [List.take_append_drop]; exact hlt64)
    (by rw [List.length_take_of_le hk_le]; sep_frame; exact Entails.rfl) ?_
  rw [List.take_append_drop]; exact Reaches.mono_pre (by sep_perm) hcont

private theorem reaches_drop_tail_repack {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (prevPtr : BitVec 64) (self : KeyHistory) (i capP : Nat) (params : ChainParamsPB) {post : BitVec 64 → SepProp}
    (hi_le : i ≤ self.data.length) (hlast : self.data.length ≤ i + 36) (hlen_le : self.data.length ≤ capP) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hP : P ⊢ (ptsTo prevPtr .full (self.data.take i) ∗ ptsTo (prevPtr + BitVec.ofNat 64 i) .full (self.data.drop i) ∗
        ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length)) ∗ R)
    (hcont : (self.remove i params).data.length = i →
      Reaches onExit pc ((ptsTo prevPtr .full (self.remove i params).data ∗
          ptsToUninit (prevPtr + BitVec.ofNat 64 (self.remove i params).data.length) (capP - (self.remove i params).data.length)) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hP ?_
  have hself'_eq : (self.remove i params).data = self.data.take i := by
    dsimp only [KeyHistory.remove, KeyHistory.KEY_SIZE]; simp [show ¬ (i + (4 + 32) < self.data.length) by omega]
  have hself'_len : (self.remove i params).data.length = i := by rw [hself'_eq, List.length_take_of_le hi_le]
  refine reaches_forget_ptsTo (prevPtr + BitVec.ofNat 64 i) (self.data.length - i) (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (prevPtr + BitVec.ofNat 64 i) (self.data.length - i) (capP - self.data.length) (by omega)
    (by rw [addr_add_nat_add prevPtr i (self.data.length - i), show i + (self.data.length - i) = self.data.length by omega]; sep_frame; exact Entails.rfl) ?_
  rw [← hself'_eq, show self.data.length - i + (capP - self.data.length) = capP - (self.remove i params).data.length by omega]
  conv in ptsToUninit (prevPtr + BitVec.ofNat 64 i) _ => arg 1; rw [← hself'_len]
  exact Reaches.mono_pre (by sep_perm) (hcont hself'_len)

private theorem reaches_swap_remove_repack {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (prevPtr : BitVec 64) (self : KeyHistory) (i capP : Nat) (params : ChainParamsPB) {post : BitVec 64 → SepProp}
    (hi36_lt : i + 36 < self.data.length) (hlen_le : self.data.length ≤ capP) (hcapP_lt63 : capP < 2 ^ 63) (_hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hP : P ⊢ (ptsTo prevPtr .full (self.data.take i) ∗
        ptsTo (prevPtr + BitVec.ofNat 64 i) .full
          (writeSlice (writeSlice (self.data.drop i) 32
              (leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (self.data.drop (self.data.length - 36)) 32 4) 0))) 0
            (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (self.data.drop (self.data.length - 36)) 0 32) 0) ++
              leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (self.data.drop (self.data.length - 36)) 0 32) 16))) ∗
        ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length)) ∗ R)
    (hcont : (self.remove i params).data.length = self.data.length - 36 →
      Reaches onExit pc ((ptsTo prevPtr .full (self.remove i params).data ∗
          ptsToUninit (prevPtr + BitVec.ofNat 64 (self.remove i params).data.length) (capP - (self.remove i params).data.length)) ∗ R) post) :
    Reaches onExit pc P post := by
  let newEnd := self.data.length - 36; refine Reaches.mono_pre hP ?_
  conv in ptsTo (prevPtr + BitVec.ofNat 64 i) _ _ =>
    rw [word32OfBytesLE_readSlice_drop (by omega), leBytes128_readSlice32_drop (by decide) (by omega), leBytes128_readSlice32_drop (by decide) (by omega), Nat.add_zero]
  obtain ⟨hupd_len, hupd_take⟩ := swap_remove_writeSlice_eq self i params hi36_lt
  let updated := writeSlice (writeSlice self.data (i + 32) (leBytes32 (word32OfBytesLE self.data (newEnd + 32)))) i
    (leBytes128 (word128OfBytesLE self.data newEnd) ++ leBytes128 (word128OfBytesLE self.data (newEnd + 16)))
  let patched := writeSlice (writeSlice (self.data.drop i) 32 (leBytes32 (word32OfBytesLE self.data (newEnd + 32)))) 0
    (leBytes128 (word128OfBytesLE self.data newEnd) ++ leBytes128 (word128OfBytesLE self.data (newEnd + 16)))
  have hjoin_eq : self.data.take i ++ patched = updated := writeSlice2_drop_append (by omega) (by simp) (by simp)
  refine reaches_join_ptsTo prevPtr (self.data.take i) patched (by rw [hjoin_eq, hupd_len]; omega)
    (by rw [List.length_take_of_le (by omega)]; sep_frame; exact Entails.rfl) ?_
  rw [hjoin_eq]
  have hself'_len : (self.remove i params).data.length = newEnd := by rw [← hupd_take, List.length_take_of_le (by rw [hupd_len]; omega)]
  conv in ptsTo prevPtr .full _ => rw [← List.take_append_drop newEnd updated]
  refine reaches_split_ptsTo prevPtr (updated.take newEnd) (updated.drop newEnd) (by rw [List.take_append_drop, hupd_len]; omega) (by sep_frame; exact Entails.rfl) ?_
  rw [List.length_take_of_le (by rw [hupd_len]; dsimp only [newEnd]; omega), hupd_take]
  refine reaches_forget_ptsTo (prevPtr + BitVec.ofNat 64 newEnd) 36 (by sep_frame; exact Entails.rfl) (by rw [List.length_drop, hupd_len]; dsimp only [newEnd]; omega) ?_
  refine reaches_merge_uninit (prevPtr + BitVec.ofNat 64 newEnd) 36 (capP - self.data.length) (by omega)
    (by rw [addr_add_nat_add prevPtr newEnd 36, show newEnd + 36 = self.data.length by dsimp only [newEnd]; omega]; sep_frame; exact Entails.rfl) ?_
  rw [show 36 + (capP - self.data.length) = capP - (self.remove i params).data.length by dsimp only [newEnd] at hself'_len; omega]
  conv in ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd) _ => rw [← hself'_len]
  exact Reaches.mono_pre (by sep_perm) (hcont hself'_len)

theorem getLoop_step {self : KeyHistory} {atIdx : BitVec 32} {want : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hi : i < self.data.length) :
    KeyHistory.getLoop self atIdx want params i =
      if (self.data.drop i).take 4 == want then .ok (self.remove i params, (self.data.drop (i + 4)).take 32)
      else KeyHistory.getLoop self atIdx want params (i + 36) := by
  rw [KeyHistory.getLoop]; simp [hi, KeyHistory.KEY_SIZE]

theorem getLoop_done {self : KeyHistory} {atIdx : BitVec 32} {want : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hi : ¬ i < self.data.length) :
    KeyHistory.getLoop self atIdx want params i = .error (.err (.keyAlreadyRequested atIdx)) := by
  rw [KeyHistory.getLoop]; simp [hi]

theorem gcLoop_step {self : KeyHistory} {horizon : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hi : i < self.data.length) :
    KeyHistory.gcLoop self horizon params i =
      if self.data.length < i + 4 then .error .gcSliceBounds
      else if bytesLt ((self.data.drop i).take 4) horizon then KeyHistory.gcLoop (self.remove i params) horizon params i
      else KeyHistory.gcLoop self horizon params (i + 36) := by
  rw [KeyHistory.gcLoop]; simp [hi, KeyHistory.KEY_SIZE]

theorem gcLoop_done {self : KeyHistory} {horizon : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hi : ¬ i < self.data.length) : KeyHistory.gcLoop self horizon params i = .ok self := by
  rw [KeyHistory.gcLoop]; simp [hi]

/-! ## 2. `KeyHistory::gcLoop` (`0x3b8 .. 0x420 -> 0x294`) -/

set_option maxHeartbeats 800000 in
/-- Executes `KeyHistory::gcLoop` (`0x3b8 .. 0x420 -> 0x294`), swap-removing every 36-byte entry
whose 4-byte BE key index is `< horizon` until `i ≥ prevGc.data.length`. -/
theorem recv_gc_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretPtr linkPtr prevPtr : BitVec 64) (capP : Nat)
    (horizon : BitVec 32) (params : ChainParamsPB) (prevGc : KeyHistory) (rb0 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64) (_hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcapP_lt63 : capP < 2 ^ 63) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64) :
    ∀ (fuel i : Nat) (self : KeyHistory) (rb : AtomSep.MachineRegs),
      self.data.length - i ≤ fuel → i < self.data.length → self.data.length ≤ capP →
      KeyHistory.gcLoop self (toBEBytes 4 horizon) params i = .ok prevGc →
      rb.sp = spF → rb.x29 = spF + 0x30#64 → rb.x0 = BitVec.ofNat 64 i →
      rb.x2 = BitVec.ofNat 64 self.data.length → rb.x8 = prevPtr → rb.x19 = sretPtr →
      rb.x21 = linkPtr + 0x68#64 → rb.x22 = linkPtr → RecvCsPreserved rb0 rb →
      ReachesAt onExit (pl.atomAddr chainRecvKeyAtom.id + 0x3b8#64) (pl.atomAddr chainRecvKeyAtom.id + 0x294#64)
        (ctx ∗ regsOwn rb ∗ ptsTo (spF + 8#64) .full (leBytes32 (rev32U32 horizon)) ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.data.length) ∗
          ptsTo prevPtr .full self.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) ∗ m.Block prevPtr capP)
        (∃ₛ rbOut : AtomSep.MachineRegs,
          ⌜rbOut.sp = spF ∧ rbOut.x29 = spF + 0x30#64 ∧ rbOut.x19 = sretPtr ∧ rbOut.x21 = linkPtr + 0x68#64 ∧
            rbOut.x22 = linkPtr ∧ RecvCsPreserved rb0 rbOut⌝ ∗
          ctx ∗ regsOwn rbOut ∗ ptsTo (spF + 8#64) .full (leBytes32 (rev32U32 horizon)) ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗
          ptsTo prevPtr .full prevGc.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 prevGc.data.length) (capP - prevGc.data.length) ∗ m.Block prevPtr capP) := by
  intro fuel; induction fuel with
  | zero => intro i self _ hfuel hi_lt; omega
  | succ fuel' ih =>
    intro i self rb hfuel hi_lt hlen_le hgc hsp hx29 hx0 hx2 hx8 hx19 hx21 hx22 hsimd
    unfold ReachesAt; rw [gcLoop_step hi_lt] at hgc
    have hi4_le : i + 4 ≤ self.data.length := by by_contra h; simp [show self.data.length < i + 4 by omega] at hgc
    simp only [show ¬ (self.data.length < i + 4) by omega, ↓reduceIte] at hgc
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x0 := BitVec.ofNat 64 i,
        x2 := BitVec.ofNat 64 self.data.length, x8 := prevPtr, x19 := sretPtr, x21 := linkPtr + 0x68#64, x22 := linkPtr } := by
      cases rb; dsimp only at *; simp only [hsp, hx29, hx0, hx2, hx8, hx19, hx21, hx22]
    conv in regsOwn rb => rw [hrb]
    have hx1_i4 : BitVec.ofNat 64 i + 4#64 = BitVec.ofNat 64 (i + 4) := ofNat64_add (by omega)
    have hhi4_false : decide (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 (i + 4)) = false := by
      rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
    have hdata_lt64 : self.data.length < 2 ^ 64 := by omega
    refine reaches_split_at prevPtr self.data i (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x3bc; conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx1_i4]
    sym_steps to 0x3dc
    have hrev_h : (Arm64.rev32_64 (BitVec.zeroExtend 64 (rev32U32 horizon))).truncate 32 = horizon := rev32U32_involutive horizon
    have hrev_e : (Arm64.rev32_64 (BitVec.zeroExtend 64 (word32OfBytesLE (AtomSep.Pure.readSlice (self.data.drop i) 0 4) 0))).truncate 32 =
        rev32U32 (word32OfBytesLE self.data i) := by rw [word32OfBytesLE_readSlice_drop (bs := self.data) (k := i) (m := 0) (by omega), Nat.add_zero]; rfl
    conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hrev_h, hrev_e]
    have hlt_eq := rev32_lt_iff_bytesLt_be (bs := self.data) (i := i) horizon hi4_le
    by_cases hblt : bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = true
    · simp only [hblt, ↓reduceIte] at hgc
      have hls_false : decide (horizon ≤ rev32U32 (word32OfBytesLE self.data i)) = false := by
        have hlt_bv : rev32U32 (word32OfBytesLE self.data i) < horizon := of_decide_eq_true (hlt_eq.trans hblt)
        rw [decide_eq_false_iff_not]; bv_omega
      let self' := self.remove i params
      have hx9_i36 : BitVec.ofNat 64 i + 36#64 = BitVec.ofNat 64 (i + 36) := ofNat64_add (by omega)
      sym_steps to 0x3e4; conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx9_i36]
      by_cases hlast : self.data.length ≤ i + 36
      · have hhs_last : decide (BitVec.ofNat 64 self.data.length ≤ BitVec.ofNat 64 (i + 36)) = true := by
          rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_true_iff]; exact hlast
        have hhi_i_false : decide (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 i) = false := by
          rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
        have hlo_ii_false : decide (BitVec.ofNat 64 i < BitVec.ofNat 64 i) = false := by simp
        sym_steps to 0x294
        refine reaches_drop_tail_repack prevPtr self i capP params (by omega) hlast hlen_le hprev_bnd (by sep_frame; exact Entails.rfl) fun hself'_len => ?_
        have hgc_end : self.remove i params = prevGc := by rw [gcLoop_done (by rw [hself'_len]; omega)] at hgc; exact Except.ok.inj hgc
        conv in ptsToU64 (linkPtr + 96#64) _ _ => rw [← hself'_len]
        rw [hgc_end]; sym_bind_regs rbOut; apply reachesAt_done rfl; sym_pack_post [rbOut]
      · have hi36_lt : i + 36 < self.data.length := by omega
        let newEnd := self.data.length - 36
        have hiPtr_bnd : (prevPtr + BitVec.ofNat 64 i).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := i) (n2 := 36) (by omega)
        have hdrop_i : 36 ≤ (self.data.drop i).length := by simp; omega
        have hnePtr_bnd : (prevPtr + BitVec.ofNat 64 newEnd).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := newEnd) (n2 := 36) (by dsimp only [newEnd]; omega)
        have hdrop_ne : 36 ≤ (self.data.drop newEnd).length := by simp [newEnd]; omega
        have hhs_not_last : decide (BitVec.ofNat 64 self.data.length ≤ BitVec.ofNat 64 (i + 36)) = false := by
          rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
        have hsub36 : BitVec.ofNat 64 self.data.length - 36#64 = BitVec.ofNat 64 newEnd := ofNat64_sub (b := 36) (by omega) (by omega)
        have hhi_ne_false : decide (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 newEnd) = false := by
          rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
        sym_steps to 0x3f4; conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hsub36]
        sym_steps to 0x3f8
        refine reaches_unsplit_at prevPtr self.data i (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_split_at prevPtr self.data newEnd (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
        generalize hptr_ne : prevPtr + BitVec.ofNat 64 newEnd = nePtr at hnePtr_bnd ⊢
        sym_steps to 0x400; subst hptr_ne
        refine reaches_unsplit_at prevPtr self.data newEnd (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_split_at prevPtr self.data i (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
        generalize hptr_i : prevPtr + BitVec.ofNat 64 i = iPtr at hiPtr_bnd ⊢
        sym_steps to 0x404
        have hws_len := writeSlice_drop_len_ge36 (bs := self.data) (i := i)
          (w4 := leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (self.data.drop newEnd) 32 4) 0)) (by omega) (by simp)
        sym_steps to 0x41c; subst hptr_i
        refine reaches_swap_remove_repack prevPtr self i capP params hi36_lt hlen_le hcapP_lt63 hprev_bnd (by sep_frame; exact Entails.rfl) fun hself'_len => ?_
        conv in ptsToU64 (linkPtr + 96#64) _ _ => dsimp only [newEnd]; rw [← hself'_len]
        by_cases hmore : i < newEnd
        · have hlo_in : decide (BitVec.ofNat 64 i < BitVec.ofNat 64 newEnd) = true := by
            rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_true_iff]; exact hmore
          sym_steps to 0x3b8; sym_bind_regs rbNext
          exact Reaches.mono_pre (by sep_perm) (ih i self' rbNext (by dsimp only [self']; omega) (by dsimp only [self']; omega)
            (by dsimp only [self']; omega) hgc rfl rfl rfl (by dsimp only [rbNext, self', newEnd]; rw [hself'_len]) rfl rfl rfl rfl (by by_recv_cs))
        · have hlo_in_false : decide (BitVec.ofNat 64 i < BitVec.ofNat 64 newEnd) = false := by
            rw [decide_ofNat64_lt_iff (by omega) (by omega), decide_eq_false_iff_not]; exact hmore
          sym_steps to 0x294
          have hgc_end : self.remove i params = prevGc := by rw [gcLoop_done (by rw [hself'_len]; exact hmore)] at hgc; exact Except.ok.inj hgc
          rw [hgc_end]; sym_bind_regs rbOut; apply reachesAt_done rfl; sym_pack_post [rbOut]; by_recv_cs
    · have hblt_false : bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = false := Bool.eq_false_iff.mpr hblt
      rw [hblt_false] at hgc; simp only [Bool.false_eq_true, ↓reduceIte] at hgc
      have hls_true : decide (horizon ≤ rev32U32 (word32OfBytesLE self.data i)) = true := by
        have hnlt : ¬ (rev32U32 (word32OfBytesLE self.data i) < horizon) := of_decide_eq_false (hlt_eq.trans hblt_false)
        rw [decide_eq_true_iff]; bv_omega
      have hx0_i36 : BitVec.ofNat 64 i + 36#64 = BitVec.ofNat 64 (i + 36) := ofNat64_add (by omega)
      refine reaches_unsplit_at prevPtr self.data i (by omega) hdata_lt64 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x3b0; conv in regsOwn _ => rw [hx0_i36]
      by_cases hend : self.data.length ≤ i + 36
      · have hhs_end : decide (BitVec.ofNat 64 self.data.length ≤ BitVec.ofNat 64 (i + 36)) = true := by
          rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_true_iff]; exact hend
        sym_steps to 0x294
        have hgc_end : self = prevGc := by rw [gcLoop_done (by omega)] at hgc; exact Except.ok.inj hgc
        subst hgc_end; sym_bind_regs rbOut; apply reachesAt_done rfl; sym_pack_post [rbOut]
      · have hhs_more : decide (BitVec.ofNat 64 self.data.length ≤ BitVec.ofNat 64 (i + 36)) = false := by
          rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not]; exact hend
        sym_steps to 0x3b8; sym_bind_regs rbNext
        exact Reaches.mono_pre (by sep_perm) (ih (i + 36) self rbNext (by omega) (by omega) hlen_le hgc rfl rfl rfl rfl rfl rfl rfl rfl (by by_recv_cs))

end LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet
