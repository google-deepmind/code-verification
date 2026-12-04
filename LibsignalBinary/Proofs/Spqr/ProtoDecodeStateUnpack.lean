/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PqRatchetStatePBOwn` Head-16 + Tail-336 Unpack (`ProtoDecodeStateUnpack`)

Proves `pqRatchetStatePBOwn_unpack_head16_tail336`, splitting `PqRatchetStatePBOwn` (`352` B) into
its leading `16` bytes `leBytes64 w0 ++ leBytes64 w1` (with `w0 + 2#64 ≠ 0#64`, discharging the
`cmn x21, #2` niche check at `0x6bc` of `spqr::decode_state`) and its `336`-byte tail copied by
`memcpy` at `0x6b8` and `0x6d0`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateUnpack

open Arm64
open Carbon (SepProp Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append length_leBytes64 length_leBytes32)
open Carbon.Pure (leBytes64_word64OfBytesLE)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn VersionNegotiationPBOwn
  OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_optChainParamsPBOwn
  relocatable_optChainPBOwn relocatable_optPqRatchetInner)

theorem pqRatchetStatePBOwn_unpack_head16_tail336 (block : BitVec 64 → Nat → SepProp)
    (pqPtr : BitVec 64) (st : PqRatchetState) :
    PqRatchetStatePBOwn block pqPtr .full st ⊢
      ∃ₛ w0 w1 : BitVec 64, ∃ₛ tail336 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜w0 + 2#64 ≠ 0#64 ∧ tail336.length = 0x150 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x160 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0 ++ leBytes64 w1) ∗
             ptsTo (dst + 0x10#64) .full tail336 ∗ H) ⊢
              PqRatchetStatePBOwn block dst .full st)⌝ ∗
        ptsTo pqPtr .full (leBytes64 w0 ++ leBytes64 w1) ∗
        ptsTo (pqPtr + 0x10#64) .full tail336 ∗ H := by
  unfold PqRatchetStatePBOwn
  apply pure_sepConj_elim_left; intro hb_pq
  have hb30 : (pqPtr + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb80 : (pqPtr + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hch_rel := relocatable_optChainPBOwn block st.chain (pqPtr + 0x30#64) hb30
  have hin_rel := relocatable_optPqRatchetInner block st.inner (pqPtr + 0x80#64) hb80
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hch_rel hin_rel)) ?_
  rcases hvn_eq : st.versionNegotiation with _ | vn
  · dsimp only [OptVersionNegotiationPBOwn]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro (t1 : List (BitVec 8))
    rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro (bsCh : List (BitVec 8))
    rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro (Hch : SepProp)
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro (bsIn : List (BitVec 8))
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro (Hin : SepProp)
    let PIn : Prop := bsIn.length = 0xe0 ∧
      ∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
        (ptsTo dst .full bsIn ∗ Hin) ⊢ LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn block dst .full st.inner
    let PCh : Prop := bsCh.length = 0x50 ∧
      ∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
        (ptsTo dst .full bsCh ∗ Hch) ⊢ LibsignalBinary.Proofs.Spqr.Defs.OptChainPBOwn block dst .full st.chain
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜PIn⌝ ∗ ⌜PCh⌝ ∗ ⌜pqPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ t1.length = 40⌝ ∗
      ptsToU64 pqPtr .full vecNoneNicheWord ∗ ptsTo (pqPtr + 8#64) .full t1 ∗
      ptsTo (pqPtr + 0x30#64) .full bsCh ∗ ptsTo (pqPtr + 0x80#64) .full bsIn ∗ (Hch ∗ Hin)) ?_
    apply pure_sepConj_elim_left; rintro ⟨hbsIn, hIn_rebuild⟩
    apply pure_sepConj_elim_left; rintro ⟨hbsCh, hCh_rebuild⟩
    apply pure_sepConj_elim_left; rintro ⟨_, ht1⟩
    let w1 := word64OfBytesLE t1 0
    have ht1_split : t1 = leBytes64 w1 ++ t1.drop 8 := by
      have hw1 := leBytes64_word64OfBytesLE (xs := t1) (off := 0) (by omega)
      simp only [List.drop_zero] at hw1
      rw [hw1]; exact (List.take_append_drop 8 t1).symm
    have hsplit_any (p : BitVec 64) : ptsTo (p + 8#64) .full t1 =
        (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 0x10#64) .full (t1.drop 8)) := by
      conv_lhs => rw [ht1_split]
      have h := ptsTo_append (addr := p + 8#64) (dq := .full)
        (bs1 := leBytes64 w1) (bs2 := t1.drop 8) (by rw [length_leBytes64, List.length_drop]; omega)
      rw [length_leBytes64, show (p + 8#64) + BitVec.ofNat 64 8 = p + 0x10#64 by
        rw [BitVec.add_assoc]; rfl] at h
      exact h
    have hhead_any (p : BitVec 64) :
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full (leBytes64 w1)) =
        ptsTo p .full (leBytes64 vecNoneNicheWord ++ leBytes64 w1) := by
      have h := (ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 w1)
        (by rw [length_leBytes64, length_leBytes64]; decide)).symm
      rw [length_leBytes64] at h; exact h
    have htail_any (p : BitVec 64) :
        (ptsTo (p + 0x10#64) .full (t1.drop 8) ∗
         ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
        ptsTo (p + 0x10#64) .full (t1.drop 8 ++ bsCh ++ bsIn) := by
      have h1 := (ptsTo_append (addr := p + 0x10#64) (dq := .full)
        (bs1 := t1.drop 8) (bs2 := bsCh) (by rw [List.length_drop]; omega)).symm
      rw [List.length_drop, ht1, show (40 - 8 : Nat) = 0x20 from rfl,
          show (p + 0x10#64) + BitVec.ofNat 64 0x20 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl] at h1
      have h2 := (ptsTo_append (addr := p + 0x10#64) (dq := .full)
        (bs1 := t1.drop 8 ++ bsCh) (bs2 := bsIn)
        (by rw [List.length_append, List.length_drop]; omega)).symm
      rw [List.length_append, List.length_drop, ht1, hbsCh,
          show (40 - 8 + 0x50 : Nat) = 0x70 from rfl,
          show (p + 0x10#64) + BitVec.ofNat 64 0x70 = p + 0x80#64 by rw [BitVec.add_assoc]; rfl] at h2
      rw [← sepConj_assoc, h1, h2]
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ w1)
    refine Entails.trans ?_ (sepExists_intro _ (t1.drop 8 ++ bsCh ++ bsIn))
    refine Entails.trans ?_ (sepExists_intro _ (Hch ∗ Hin))
    refine pure_sepConj_intro_left ⟨by decide, by rw [List.length_append, List.length_append, List.length_drop]; omega, ?_⟩ ?_
    · intro dst hdst
      have hdst30 : (dst + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hdst80 : (dst + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hhead_any dst, ← htail_any dst]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 dst .full vecNoneNicheWord ∗ (ptsTo (dst + 8#64) .full (leBytes64 w1) ∗ ptsTo (dst + 0x10#64) .full (t1.drop 8))) ∗
        (ptsTo (dst + 0x30#64) .full bsCh ∗ Hch) ∗
        (ptsTo (dst + 0x80#64) .full bsIn ∗ Hin)) ?_
      rw [← hsplit_any dst]
      have hvn_dst : (ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full t1) ⊢
          OptVersionNegotiationPBOwn block dst .full none := by
        unfold OptVersionNegotiationPBOwn
        refine Entails.trans ?_ (sepExists_intro _ t1)
        exact pure_sepConj_intro_left ⟨by omega, ht1⟩ Entails.rfl
      exact pure_sepConj_intro_left hdst
        (sepConj_mono hvn_dst (sepConj_mono (hCh_rebuild (dst + 0x30#64) hdst30) (hIn_rebuild (dst + 0x80#64) hdst80)))
    · rw [hsplit_any pqPtr]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 pqPtr .full vecNoneNicheWord ∗ ptsTo (pqPtr + 8#64) .full (leBytes64 w1)) ∗
        (ptsTo (pqPtr + 0x10#64) .full (t1.drop 8) ∗ ptsTo (pqPtr + 0x30#64) .full bsCh ∗ ptsTo (pqPtr + 0x80#64) .full bsIn) ∗
        (Hch ∗ Hin)) ?_
      rw [hhead_any pqPtr, htail_any pqPtr]; exact Entails.rfl
  · dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pad
    have hb18 : (pqPtr + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hcp_rel := relocatable_optChainParamsPBOwn vn.chainParams (pqPtr + 0x18#64) hb18
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcp_rel)))) ?_
    dsimp only [SpqrByteVecOwn]
    -- Structure: `(P0 ∗ (∃ₛ cap bufPtr, V) ∗ (∃ₛ bsCp Hcp, Cp) ∗ Rest) ∗ ((∃ₛ bsCh Hch, Ch) ∗ (∃ₛ bsIn Hin, In))`
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_left]; apply sepExists_elim; intro (cap : Nat)
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_left]; apply sepExists_elim; intro (bufPtr : BitVec 64)
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_left]; apply sepExists_elim; intro (bsCp : List (BitVec 8))
    rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_left]; apply sepExists_elim; intro (Hcp : SepProp)
    rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro (bsCh : List (BitVec 8))
    rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro (Hch : SepProp)
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro (bsIn : List (BitVec 8))
    rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro (Hin : SepProp)
    let Hbuf : SepProp :=
      if cap = 0 then emp
      else ptsTo bufPtr .full vn.authKey ∗
        (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
          block bufPtr cap
        else emp)
    let PIn : Prop := bsIn.length = 0xe0 ∧
      ∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
        (ptsTo dst .full bsIn ∗ Hin) ⊢ LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn block dst .full st.inner
    let PCh : Prop := bsCh.length = 0x50 ∧
      ∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
        (ptsTo dst .full bsCh ∗ Hch) ⊢ LibsignalBinary.Proofs.Spqr.Defs.OptChainPBOwn block dst .full st.chain
    let PCp : Prop := bsCp.length = 12 ∧
      ∀ dst : BitVec 64, dst.toNat + 12 ≤ 2 ^ 64 →
        (ptsTo dst .full bsCp ∗ Hcp) ⊢ LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn dst .full vn.chainParams
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜PIn⌝ ∗ ⌜PCh⌝ ∗ ⌜PCp⌝ ∗
      ⌜pqPtr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ⌜pqPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      (ptsToU64 pqPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (pqPtr + 8#64) .full bufPtr) ∗
      (ptsToU64 (pqPtr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        ptsTo (pqPtr + 0x18#64) .full bsCp ∗
        ptsToU32 (pqPtr + 0x24#64) .full vn.direction ∗
        ptsToU32 (pqPtr + 0x28#64) .full vn.minVersion ∗
        ptsTo (pqPtr + 0x2c#64) .full pad ∗
        ptsTo (pqPtr + 0x30#64) .full bsCh ∗
        ptsTo (pqPtr + 0x80#64) .full bsIn) ∗
      (Hbuf ∗ Hcp ∗ Hch ∗ Hin)) ?_
    apply pure_sepConj_elim_left; rintro ⟨hbsIn, hIn_rebuild⟩
    apply pure_sepConj_elim_left; rintro ⟨hbsCh, hCh_rebuild⟩
    apply pure_sepConj_elim_left; rintro ⟨hbsCp, hCp_rebuild⟩
    apply pure_sepConj_elim_left; rintro ⟨_, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
    apply pure_sepConj_elim_left; rintro ⟨_, hpad⟩
    let wLen := leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let tail32 := wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad
    have htail32_len : tail32.length = 32 := by
      simp [tail32, wLen, hbsCp, hpad]
    have hcap_ne : BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by
      intro heq; have h := congrArg BitVec.toNat heq
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2, h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hjoin_any (p : BitVec 64) :
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
         ptsTo (p + 0x18#64) .full bsCp ∗ ptsToU32 (p + 0x24#64) .full vn.direction ∗
         ptsToU32 (p + 0x28#64) .full vn.minVersion ∗ ptsTo (p + 0x2c#64) .full pad ∗
         ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
        ptsTo (p + 0x10#64) .full (tail32 ++ bsCh ++ bsIn) := by
      have j1 := (ptsTo_append (addr := p + 0x10#64) (dq := .full) (bs1 := wLen) (bs2 := bsCp)
        (by simp [wLen, hbsCp])).symm
      rw [show wLen.length = 8 by simp [wLen],
          show (p + 0x10#64) + BitVec.ofNat 64 8 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl] at j1
      have j2 := (ptsTo_append (addr := p + 0x10#64) (dq := .full) (bs1 := wLen ++ bsCp)
        (bs2 := leBytes32 vn.direction) (by simp [wLen, hbsCp])).symm
      rw [show (wLen ++ bsCp).length = 20 by simp [wLen, hbsCp],
          show (p + 0x10#64) + BitVec.ofNat 64 20 = p + 0x24#64 by rw [BitVec.add_assoc]; rfl] at j2
      have j3 := (ptsTo_append (addr := p + 0x10#64) (dq := .full) (bs1 := wLen ++ bsCp ++ leBytes32 vn.direction)
        (bs2 := leBytes32 vn.minVersion) (by simp [wLen, hbsCp])).symm
      rw [show (wLen ++ bsCp ++ leBytes32 vn.direction).length = 24 by simp [wLen, hbsCp],
          show (p + 0x10#64) + BitVec.ofNat 64 24 = p + 0x28#64 by rw [BitVec.add_assoc]; rfl] at j3
      have j4 := (ptsTo_append (addr := p + 0x10#64) (dq := .full)
        (bs1 := wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion) (bs2 := pad)
        (by simp [wLen, hbsCp, hpad])).symm
      rw [show (wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion).length = 28 by
            simp [wLen, hbsCp],
          show (p + 0x10#64) + BitVec.ofNat 64 28 = p + 0x2c#64 by rw [BitVec.add_assoc]; rfl] at j4
      have j5 := (ptsTo_append (addr := p + 0x10#64) (dq := .full) (bs1 := tail32) (bs2 := bsCh) (by omega)).symm
      rw [htail32_len, show (p + 0x10#64) + BitVec.ofNat 64 32 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl] at j5
      have j6 := (ptsTo_append (addr := p + 0x10#64) (dq := .full) (bs1 := tail32 ++ bsCh) (bs2 := bsIn)
        (by rw [List.length_append]; omega)).symm
      rw [List.length_append, htail32_len, hbsCh, show (32 + 0x50 : Nat) = 0x70 from rfl,
          show (p + 0x10#64) + BitVec.ofNat 64 0x70 = p + 0x80#64 by rw [BitVec.add_assoc]; rfl] at j6
      change (ptsTo (p + 0x10#64) .full wLen ∗ ptsTo (p + 0x18#64) .full bsCp ∗
        ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗ ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗
        ptsTo (p + 0x2c#64) .full pad ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) = _
      simp only [← sepConj_assoc]
      rw [j1, j2, j3, j4, show wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad = tail32 from rfl, j5, j6]
    have hhead_any (p : BitVec 64) :
        (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr) =
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr) := by
      have h := (ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := leBytes64 bufPtr)
        (by rw [length_leBytes64, length_leBytes64]; decide)).symm
      rw [length_leBytes64] at h; exact h
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (tail32 ++ bsCh ++ bsIn))
    refine Entails.trans ?_ (sepExists_intro _ (Hbuf ∗ Hcp ∗ Hch ∗ Hin))
    refine pure_sepConj_intro_left ⟨hcap_ne, by rw [List.length_append, List.length_append]; omega, ?_⟩ ?_
    · intro dst hdst
      have hdst18 : (dst + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hdst30 : (dst + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hdst80 : (dst + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hhead_any dst, ← hjoin_any dst]
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ Hbuf) ∗
         (ptsTo (dst + 0x18#64) .full bsCp ∗ Hcp) ∗
         ptsToU32 (dst + 0x24#64) .full vn.direction ∗
         ptsToU32 (dst + 0x28#64) .full vn.minVersion ∗
         ptsTo (dst + 0x2c#64) .full pad) ∗
        (ptsTo (dst + 0x30#64) .full bsCh ∗ Hch) ∗
        (ptsTo (dst + 0x80#64) .full bsIn ∗ Hin)) ?_
      have hvec_dst : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ Hbuf) ⊢
          SpqrByteVecOwn block dst .full vn.authKey := by
        unfold SpqrByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left ⟨by omega, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩ Entails.rfl
      have hvn_dst : ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ Hbuf) ∗
          (ptsTo (dst + 0x18#64) .full bsCp ∗ Hcp) ∗
          ptsToU32 (dst + 0x24#64) .full vn.direction ∗
          ptsToU32 (dst + 0x28#64) .full vn.minVersion ∗
          ptsTo (dst + 0x2c#64) .full pad) ⊢
          VersionNegotiationPBOwn block dst .full vn := by
        unfold VersionNegotiationPBOwn
        refine Entails.trans ?_ (sepExists_intro _ pad)
        exact pure_sepConj_intro_left ⟨by omega, hpad⟩
          (sepConj_mono hvec_dst (sepConj_mono_left _ (hCp_rebuild (dst + 0x18#64) hdst18)))
      exact pure_sepConj_intro_left hdst
        (sepConj_mono hvn_dst (sepConj_mono (hCh_rebuild (dst + 0x30#64) hdst30) (hIn_rebuild (dst + 0x80#64) hdst80)))
    · rw [hhead_any pqPtr, hjoin_any pqPtr]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateUnpack
