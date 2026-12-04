/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` `ct1Acknowledged` Braid Staging Helpers (`StatesRecvArmSendCtAckBraidAux`)

Stack-scratch splitting, `SpWords` / `SpQuads` flat-offset wrappers, and `|==>` staging/reclaim
lemmas for `StatesRecvArmSendCtAckBraid` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraidAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac Entails Reaches SepProp
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bupd_uninit_join_off bupd_uninit_join_zero bupd_uninit_ptsTo bupd_uninit_u64
  leBytes64_length ptsTo_merge_off
  reaches_split_uninit_focus
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  WordsOwn ptsTo_eq_wordsOwn_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks (
  QuadsOwn wordsOwn_split wordsOwn_to_quads
)

theorem leBytes128_len (v : BitVec 128) : (leBytes128 v).length = 16 := rfl

theorem leBytes128_pair_len (a b : BitVec 128) :
    (leBytes128 a ++ leBytes128 b).length = 32 := rfl

theorem bupd_uninit_v128 {v : BitVec 128} (p : BitVec 64) :
    ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 :=
  bupd_uninit_ptsTo p (leBytes128 v) (leBytes128_len v)

theorem bupd_uninit_pair128 {a b : BitVec 128} (p : BitVec 64) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) ⊢ |==> ptsToUninit p 32 :=
  bupd_uninit_ptsTo p (leBytes128 a ++ leBytes128 b) (leBytes128_pair_len a b)

theorem split_b210_local (spF : BitVec 64) {b210 : List (BitVec 8)} (hb : b210.length = 376) :
    ptsTo (spF + 0x210#64) .full b210 =
      (ptsTo (spF + 0x210#64) .full (b210.take 16) ∗
       ptsTo (spF + 0x220#64) .full ((b210.drop 16).take 8) ∗
       ptsTo (spF + 0x228#64) .full (b210.drop 24)) := by
  have hb_eq : b210 = b210.take 16 ++ ((b210.drop 16).take 8 ++ b210.drop 24) := by
    conv_lhs => rw [← List.take_append_drop 16 b210, ← List.take_append_drop 8 (b210.drop 16)]
    rw [List.drop_drop]
  have hm2 := ptsTo_merge_off spF 0x220 0x228 ((b210.drop 16).take 8) (b210.drop 24)
    (by simp [hb]) (by simp [hb])
  have hm1 := ptsTo_merge_off spF 0x210 0x220 (b210.take 16)
    ((b210.drop 16).take 8 ++ b210.drop 24) (by simp [hb]) (by simp [hb])
  rw [hm2, hm1, ← hb_eq]

theorem repartner_done_scratch (spF : BitVec 64)
    (v6 v5 v4 v3 v2 v1 v0 : BitVec 128) :
    (ptsTo (spF + 0xa0#64) .full (leBytes128 v6 ++ leBytes128 v5) ∗
     (ptsTo (spF + 0xc0#64) .full (leBytes128 v4 ++ leBytes128 v3) ∗
      (ptsTo (spF + 0xe0#64) .full (leBytes128 v2 ++ leBytes128 v1) ∗
       ptsTo (spF + 0x100#64) .full (leBytes128 v0)))) =
    (ptsTo (spF + 0xa0#64) .full (leBytes128 v6) ∗
     (ptsTo (spF + 0xb0#64) .full (leBytes128 v5 ++ leBytes128 v4) ∗
      (ptsTo (spF + 0xd0#64) .full (leBytes128 v3 ++ leBytes128 v2) ∗
       ptsTo (spF + 0xf0#64) .full (leBytes128 v1 ++ leBytes128 v0)))) := by
  have hl3 := ptsTo_merge_off spF 0xe0 0x100 (leBytes128 v2 ++ leBytes128 v1) (leBytes128 v0)
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  have hl2 := ptsTo_merge_off spF 0xc0 0xe0 (leBytes128 v4 ++ leBytes128 v3)
    ((leBytes128 v2 ++ leBytes128 v1) ++ leBytes128 v0)
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  have hl1 := ptsTo_merge_off spF 0xa0 0xc0 (leBytes128 v6 ++ leBytes128 v5)
    ((leBytes128 v4 ++ leBytes128 v3) ++ ((leBytes128 v2 ++ leBytes128 v1) ++ leBytes128 v0))
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  have hr3 := ptsTo_merge_off spF 0xd0 0xf0 (leBytes128 v3 ++ leBytes128 v2)
    (leBytes128 v1 ++ leBytes128 v0)
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  have hr2 := ptsTo_merge_off spF 0xb0 0xd0 (leBytes128 v5 ++ leBytes128 v4)
    ((leBytes128 v3 ++ leBytes128 v2) ++ (leBytes128 v1 ++ leBytes128 v0))
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  have hr1 := ptsTo_merge_off spF 0xa0 0xb0 (leBytes128 v6)
    ((leBytes128 v5 ++ leBytes128 v4) ++
      ((leBytes128 v3 ++ leBytes128 v2) ++ (leBytes128 v1 ++ leBytes128 v0)))
    rfl (by simp only [List.length_append, leBytes128_len]; decide)
  rw [hl3, hl2, hl1, hr3, hr2, hr1]
  simp only [List.append_assoc]

theorem prep_braid_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    (hperm : Pall ⊢ (ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x928#64) 0x6d8) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit spF 0xa0 ∗ ptsToUninit (spF + 0xa0#64) 16 ∗ ptsToUninit (spF + 0xb0#64) 16 ∗
       ptsToUninit (spF + 0xc0#64) 32 ∗ ptsToUninit (spF + 0xe0#64) 32 ∗
       ptsToUninit (spF + 0x100#64) 32 ∗ ptsToUninit (spF + 0x120#64) 32 ∗
       ptsToUninit (spF + 0x140#64) 32 ∗ ptsToUninit (spF + 0x160#64) 32 ∗
       ptsToUninit (spF + 0x180#64) 32 ∗ ptsToUninit (spF + 0x1a0#64) 16 ∗
       ptsToUninit (spF + 0x928#64) 0x4e8 ∗ ptsToUninit (spF + 0xe10#64) 16 ∗
       ptsToUninit (spF + 0xe20#64) 8 ∗ ptsToUninit (spF + 0xe28#64) 8 ∗
       ptsToUninit (spF + 0xe30#64) 16 ∗ ptsToUninit (spF + 0xe40#64) 0x1c0 ∗ R) post) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_split_uninit_focus spF 0xa0 0x110 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0xa0#64) 16 256 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0xa0#64) + 16#64) 16 240 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0xc0#64) 32 208 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0xc0#64) + 32#64) 32 176 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0x100#64) 32 144 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0x100#64) + 32#64) 32 112 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0x140#64) 32 80 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0x140#64) + 32#64) 32 48 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0x180#64) 32 16 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0x928#64) 0x4e8 0x1f0 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0xe10#64) 16 0x1e0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0xe10#64) + 16#64) 8 0x1d8 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 0xe28#64) 8 0x1d0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0xe28#64) + 8#64) 16 0x1c0 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.mono_pre (by sep_perm) hk

theorem reclaim_scratch_928 (spF : BitVec 64) {q17 q16 : BitVec 128} {w20 : BitVec 64} :
    (ptsToUninit (spF + 0x928#64) 0x4e8 ∗
     (ptsTo (spF + 0xe10#64) .full (leBytes128 q17) ∗
      (ptsTo (spF + 0xe20#64) .full (leBytes64 w20) ∗
       (ptsToUninit (spF + 0xe28#64) 8 ∗
        (ptsTo (spF + 0xe30#64) .full (leBytes128 q16) ∗
         ptsToUninit (spF + 0xe40#64) 0x1c0))))) ⊢
      |==> ptsToUninit (spF + 0x928#64) 0x6d8 :=
  bupd_uninit_join_off (o1 := 0x928) (o2 := 0xe10) (n1 := 0x4e8) (n2 := 0x1f0) (n := 0x6d8) spF
    (bupd_intro (ptsToUninit (spF + 0x928#64) 0x4e8))
    (bupd_uninit_join_off (o1 := 0xe10) (o2 := 0xe20) (n1 := 16) (n2 := 0x1e0) (n := 0x1f0) spF
      (bupd_uninit_ptsTo (spF + 0xe10#64) (leBytes128 q17) (leBytes128_len q17))
      (bupd_uninit_join_off (o1 := 0xe20) (o2 := 0xe28) (n1 := 8) (n2 := 0x1d8) (n := 0x1e0) spF
        (bupd_uninit_u64 (spF + 0xe20#64) w20)
        (bupd_uninit_join_off (o1 := 0xe28) (o2 := 0xe30) (n1 := 8) (n2 := 0x1d0) (n := 0x1d8) spF
          (bupd_intro (ptsToUninit (spF + 0xe28#64) 8))
          (bupd_uninit_join_off (o1 := 0xe30) (o2 := 0xe40) (n1 := 16) (n2 := 0x1c0) (n := 0x1d0) spF
            (bupd_uninit_ptsTo (spF + 0xe30#64) (leBytes128 q16) (leBytes128_len q16))
            (bupd_intro (ptsToUninit (spF + 0xe40#64) 0x1c0))))))

theorem reclaim_scratch_1b0_still (spF : BitVec 64)
    {sb0 sc0a sc0b se0a se0b s100a s100b s120a s120b s140a s140b s160a s160b s180a s180b s1a0 :
      BitVec 128} :
    (ptsToUninit spF 0xa0 ∗
     (ptsToUninit (spF + 0xa0#64) 16 ∗
      (ptsTo (spF + 0xb0#64) .full (leBytes128 sb0) ∗
       (ptsTo (spF + 0xc0#64) .full (leBytes128 sc0a ++ leBytes128 sc0b) ∗
        (ptsTo (spF + 0xe0#64) .full (leBytes128 se0a ++ leBytes128 se0b) ∗
         (ptsTo (spF + 0x100#64) .full (leBytes128 s100a ++ leBytes128 s100b) ∗
          (ptsTo (spF + 0x120#64) .full (leBytes128 s120a ++ leBytes128 s120b) ∗
           (ptsTo (spF + 0x140#64) .full (leBytes128 s140a ++ leBytes128 s140b) ∗
            (ptsTo (spF + 0x160#64) .full (leBytes128 s160a ++ leBytes128 s160b) ∗
             (ptsTo (spF + 0x180#64) .full (leBytes128 s180a ++ leBytes128 s180b) ∗
              ptsTo (spF + 0x1a0#64) .full (leBytes128 s1a0))))))))))) ⊢
      |==> ptsToUninit spF 0x1b0 :=
  bupd_uninit_join_zero (n1 := 0xa0) (n2 := 0x110) (n := 0x1b0) spF
    (bupd_intro (ptsToUninit spF 0xa0))
    (bupd_uninit_join_off (o1 := 0xa0) (o2 := 0xb0) (n1 := 16) (n2 := 0x100) (n := 0x110) spF
      (bupd_intro (ptsToUninit (spF + 0xa0#64) 16))
      (bupd_uninit_join_off (o1 := 0xb0) (o2 := 0xc0) (n1 := 16) (n2 := 0xf0) (n := 0x100) spF
        (bupd_uninit_ptsTo (spF + 0xb0#64) _ (leBytes128_len sb0))
        (bupd_uninit_join_off (o1 := 0xc0) (o2 := 0xe0) (n1 := 32) (n2 := 0xd0) (n := 0xf0) spF
          (bupd_uninit_ptsTo (spF + 0xc0#64) _ (leBytes128_pair_len sc0a sc0b))
          (bupd_uninit_join_off (o1 := 0xe0) (o2 := 0x100) (n1 := 32) (n2 := 0xb0) (n := 0xd0) spF
            (bupd_uninit_ptsTo (spF + 0xe0#64) _ (leBytes128_pair_len se0a se0b))
            (bupd_uninit_join_off (o1 := 0x100) (o2 := 0x120) (n1 := 32) (n2 := 0x90) (n := 0xb0) spF
              (bupd_uninit_ptsTo (spF + 0x100#64) _ (leBytes128_pair_len s100a s100b))
              (bupd_uninit_join_off (o1 := 0x120) (o2 := 0x140) (n1 := 32) (n2 := 0x70) (n := 0x90) spF
                (bupd_uninit_ptsTo (spF + 0x120#64) _ (leBytes128_pair_len s120a s120b))
                (bupd_uninit_join_off (o1 := 0x140) (o2 := 0x160) (n1 := 32) (n2 := 0x50) (n := 0x70) spF
                  (bupd_uninit_ptsTo (spF + 0x140#64) _ (leBytes128_pair_len s140a s140b))
                  (bupd_uninit_join_off (o1 := 0x160) (o2 := 0x180) (n1 := 32) (n2 := 0x30) (n := 0x50) spF
                    (bupd_uninit_ptsTo (spF + 0x160#64) _ (leBytes128_pair_len s160a s160b))
                    (bupd_uninit_join_off (o1 := 0x180) (o2 := 0x1a0) (n1 := 32) (n2 := 16) (n := 0x30) spF
                      (bupd_uninit_ptsTo (spF + 0x180#64) _ (leBytes128_pair_len s180a s180b))
                      (bupd_uninit_ptsTo (spF + 0x1a0#64) _ (leBytes128_len s1a0)))))))))))

theorem reclaim_scratch_1b0_done (spF : BitVec 64)
    {sa0 sb0a sb0b sd0a sd0b sf0a sf0b s120a s120b s140a s140b s160a s160b s180a s180b s1a0 :
      BitVec 128} :
    (ptsToUninit spF 0xa0 ∗
     (ptsTo (spF + 0xa0#64) .full (leBytes128 sa0) ∗
      (ptsTo (spF + 0xb0#64) .full (leBytes128 sb0a ++ leBytes128 sb0b) ∗
       (ptsTo (spF + 0xd0#64) .full (leBytes128 sd0a ++ leBytes128 sd0b) ∗
        (ptsTo (spF + 0xf0#64) .full (leBytes128 sf0a ++ leBytes128 sf0b) ∗
         (ptsToUninit (spF + 0x110#64) 16 ∗
          (ptsTo (spF + 0x120#64) .full (leBytes128 s120a ++ leBytes128 s120b) ∗
           (ptsTo (spF + 0x140#64) .full (leBytes128 s140a ++ leBytes128 s140b) ∗
            (ptsTo (spF + 0x160#64) .full (leBytes128 s160a ++ leBytes128 s160b) ∗
             (ptsTo (spF + 0x180#64) .full (leBytes128 s180a ++ leBytes128 s180b) ∗
              ptsTo (spF + 0x1a0#64) .full (leBytes128 s1a0))))))))))) ⊢
      |==> ptsToUninit spF 0x1b0 :=
  bupd_uninit_join_zero (n1 := 0xa0) (n2 := 0x110) (n := 0x1b0) spF
    (bupd_intro (ptsToUninit spF 0xa0))
    (bupd_uninit_join_off (o1 := 0xa0) (o2 := 0xb0) (n1 := 16) (n2 := 0x100) (n := 0x110) spF
      (bupd_uninit_ptsTo (spF + 0xa0#64) _ (leBytes128_len sa0))
      (bupd_uninit_join_off (o1 := 0xb0) (o2 := 0xd0) (n1 := 32) (n2 := 0xe0) (n := 0x100) spF
        (bupd_uninit_ptsTo (spF + 0xb0#64) _ (leBytes128_pair_len sb0a sb0b))
        (bupd_uninit_join_off (o1 := 0xd0) (o2 := 0xf0) (n1 := 32) (n2 := 0xc0) (n := 0xe0) spF
          (bupd_uninit_ptsTo (spF + 0xd0#64) _ (leBytes128_pair_len sd0a sd0b))
          (bupd_uninit_join_off (o1 := 0xf0) (o2 := 0x110) (n1 := 32) (n2 := 0xa0) (n := 0xc0) spF
            (bupd_uninit_ptsTo (spF + 0xf0#64) _ (leBytes128_pair_len sf0a sf0b))
            (bupd_uninit_join_off (o1 := 0x110) (o2 := 0x120) (n1 := 16) (n2 := 0x90) (n := 0xa0) spF
              (bupd_intro (ptsToUninit (spF + 0x110#64) 16))
              (bupd_uninit_join_off (o1 := 0x120) (o2 := 0x140) (n1 := 32) (n2 := 0x70) (n := 0x90) spF
                (bupd_uninit_ptsTo (spF + 0x120#64) _ (leBytes128_pair_len s120a s120b))
                (bupd_uninit_join_off (o1 := 0x140) (o2 := 0x160) (n1 := 32) (n2 := 0x50) (n := 0x70) spF
                  (bupd_uninit_ptsTo (spF + 0x140#64) _ (leBytes128_pair_len s140a s140b))
                  (bupd_uninit_join_off (o1 := 0x160) (o2 := 0x180) (n1 := 32) (n2 := 0x30) (n := 0x50) spF
                    (bupd_uninit_ptsTo (spF + 0x160#64) _ (leBytes128_pair_len s160a s160b))
                    (bupd_uninit_join_off (o1 := 0x180) (o2 := 0x1a0) (n1 := 32) (n2 := 16) (n := 0x30) spF
                      (bupd_uninit_ptsTo (spF + 0x180#64) _ (leBytes128_pair_len s180a s180b))
                      (bupd_uninit_ptsTo (spF + 0x1a0#64) _ (leBytes128_len s1a0)))))))))))

/-! ## 1. Flat-Offset `SpWords` / `SpPairs16` / `SpQuads` Staging Helpers -/

private theorem bupd_pair {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (Entails.trans (sepConj_mono_left B hA) (bupd_frame_r A' B))
    (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right A' hB) (bupd_frame_l A' B')))
      (Entails.of_eq (bupd_trans (A' ∗ B'))))

@[expose] def SpWords (spF : BitVec 64) (spOff : Nat) (bs : List (BitVec 8)) (bsOff : Nat) :
    Nat → SepProp
  | 0 => emp
  | 1 => ptsToU64 (spF + BitVec.ofNat 64 spOff) .full (word64OfBytesLE bs bsOff)
  | n + 2 =>
    ptsToU64 (spF + BitVec.ofNat 64 spOff) .full (word64OfBytesLE bs bsOff) ∗
      SpWords spF (spOff + 8) bs (bsOff + 8) (n + 1)

@[expose] def SpQuads (spF : BitVec 64) (spOff : Nat) (bs : List (BitVec 8)) (bsOff : Nat) :
    Nat → SepProp
  | 0 => emp
  | k + 1 =>
    ptsTo (spF + BitVec.ofNat 64 spOff) .full
      (leBytes128 (word64OfBytesLE bs (bsOff + 8) ++ word64OfBytesLE bs bsOff) ++
       leBytes128 (word64OfBytesLE bs (bsOff + 24) ++ word64OfBytesLE bs (bsOff + 16))) ∗
      SpQuads spF (spOff + 32) bs (bsOff + 32) k

@[expose] def SpWordsHid (spF : BitVec 64) (spOff : Nat) (bs : List (BitVec 8)) (bsOff n : Nat) :
    SepProp :=
  SpWords spF spOff bs bsOff n

@[expose] def BraidIdle (spF : BitVec 64) (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64)
    (b210 b390 : List (BitVec 8)) (outer : SepProp) : SepProp :=
  ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
    ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
    ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
    ptsTo (spF + 0x390#64) .full b390 ∗ ptsToUninit spF 0xa0 ∗
    ptsToUninit (spF + 0xa0#64) 16 ∗ ptsToUninit (spF + 0x120#64) 32 ∗
    ptsToUninit (spF + 0x140#64) 32 ∗ ptsToUninit (spF + 0x928#64) 0x4e8 ∗
    ptsToUninit (spF + 0xe28#64) 8 ∗ ptsToUninit (spF + 0xe40#64) 0x1c0 ∗ outer

theorem spWords_eq_wordsOwn (spF : BitVec 64) (baseOff : Nat) (bs : List (BitVec 8))
    (off n : Nat) :
    SpWords spF (baseOff + off) bs off n = WordsOwn (spF + BitVec.ofNat 64 baseOff) bs off n := by
  induction n generalizing off with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [SpWords, WordsOwn]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    | succ k =>
      dsimp only [SpWords, WordsOwn]
      rw [show baseOff + off + 8 = baseOff + (off + 8) by omega, ih (off + 8),
          BitVec.ofNat_add, ← BitVec.add_assoc]

theorem spQuads_eq_quadsOwn (spF : BitVec 64) (baseOff : Nat) (bs : List (BitVec 8))
    (off k : Nat) :
    SpQuads spF (baseOff + off) bs off k = QuadsOwn (spF + BitVec.ofNat 64 baseOff) bs off k := by
  induction k generalizing off with
  | zero => rfl
  | succ m ih =>
    dsimp only [SpQuads, QuadsOwn]
    rw [show baseOff + off + 32 = baseOff + (off + 32) by omega, ih (off + 32),
        BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem spWords_bupd_uninit (spF : BitVec 64) (bs : List (BitVec 8))
    (spOff bsOff n : Nat) (h64 : 8 * (n + 1) ≤ 2 ^ 64) :
    SpWords spF spOff bs bsOff (n + 1) ⊢
      |==> ptsToUninit (spF + BitVec.ofNat 64 spOff) (8 * (n + 1)) := by
  induction n generalizing spOff bsOff with
  | zero =>
    dsimp only [SpWords, Nat.reduceAdd, Nat.mul_one]
    exact bupd_uninit_u64 (spF + BitVec.ofNat 64 spOff) _
  | succ m ih =>
    dsimp only [SpWords]
    exact bupd_uninit_join_off spF
      (bupd_uninit_u64 (spF + BitVec.ofNat 64 spOff) _)
      (ih (spOff + 8) (bsOff + 8) (by omega))
      (ho := rfl) (hn := by omega) (h64 := h64)

private theorem spQuads_bupd_uninit (spF : BitVec 64) (bs : List (BitVec 8))
    (spOff bsOff k : Nat) (h64 : 32 * (k + 1) ≤ 2 ^ 64) :
    SpQuads spF spOff bs bsOff (k + 1) ⊢
      |==> ptsToUninit (spF + BitVec.ofNat 64 spOff) (32 * (k + 1)) := by
  induction k generalizing spOff bsOff with
  | zero =>
    dsimp only [SpQuads, Nat.reduceAdd, Nat.mul_one]
    exact Entails.trans (Entails.of_eq (sepConj_emp _)) (bupd_uninit_pair128 _)
  | succ m ih =>
    dsimp only [SpQuads]
    exact bupd_uninit_join_off spF
      (bupd_uninit_pair128 _)
      (ih (spOff + 32) (bsOff + 32) (by omega))
      (ho := rfl) (hn := by omega) (h64 := h64)

theorem split_66_hid (spF : BitVec 64) {fullBs : List (BitVec 8)} (hfull : fullBs.length = 528) :
    ptsTo (spF + 0x710#64) .full fullBs =
      (SpWords spF 0x710 fullBs 0 33 ∗ SpWordsHid spF 0x818 fullBs 264 23 ∗ SpWords spF 0x8d0 fullBs 448 10) := by
  unfold SpWordsHid
  rw [ptsTo_eq_wordsOwn_zero (spF + 0x710#64) 66 (by decide) hfull,
      show (0x710 : Nat) = 0x710 + 0 from rfl, spWords_eq_wordsOwn spF 0x710 fullBs 0 33,
      show (0x818 : Nat) = 0x710 + 264 from rfl, spWords_eq_wordsOwn spF 0x710 fullBs 264 23,
      show (0x8d0 : Nat) = 0x710 + 448 from rfl, spWords_eq_wordsOwn spF 0x710 fullBs 448 10,
      show (66 : Nat) = 33 + (23 + 10) from rfl, wordsOwn_split _ _ 0 33 (23 + 10),
      wordsOwn_split _ _ 264 23 10]

theorem split_57_hid (spF : BitVec 64) {fullBs : List (BitVec 8)} (hfull : fullBs.length = 456) :
    ptsTo (spF + 0x718#64) .full fullBs =
      (SpWords spF 0x718 fullBs 0 32 ∗ SpWordsHid spF 0x818 fullBs 256 23 ∗ SpWords spF 0x8d0 fullBs 440 2) := by
  unfold SpWordsHid
  rw [ptsTo_eq_wordsOwn_zero (spF + 0x718#64) 57 (by decide) hfull,
      show (0x718 : Nat) = 0x718 + 0 from rfl, spWords_eq_wordsOwn spF 0x718 fullBs 0 32,
      show (0x818 : Nat) = 0x718 + 256 from rfl, spWords_eq_wordsOwn spF 0x718 fullBs 256 23,
      show (0x8d0 : Nat) = 0x718 + 440 from rfl, spWords_eq_wordsOwn spF 0x718 fullBs 440 2,
      show (57 : Nat) = 32 + (23 + 2) from rfl, wordsOwn_split _ _ 0 32 (23 + 2),
      wordsOwn_split _ _ 256 23 2]

theorem stage_dd4_still (spF : BitVec 64) {fullBs tail8 : List (BitVec 8)}
    (htail8 : tail8.length = 8) :
    (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
     SpWords spF 0x710 fullBs 0 32 ∗
     SpWordsHid spF 0x818 fullBs 264 23 ∗
     SpWords spF 0x8d8 fullBs 456 9 ∗
     ptsTo (spF + 0x920#64) .full tail8) ⊢
      |==> (ptsToUninit (spF + 0x3a0#64) 0x470 ∗
            SpWords spF 0x818 fullBs 264 23 ∗
            ptsToUninit (spF + 0x8d8#64) 0x50) := by
  unfold SpWordsHid
  have hlo : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗ SpWords spF 0x710 fullBs 0 32) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0x470 :=
    bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 256) (n := 0x470) spF
      (bupd_intro _) (spWords_bupd_uninit spF fullBs 0x710 0 31 (by decide))
  have hhi : (SpWords spF 0x8d8 fullBs 456 9 ∗ ptsTo (spF + 0x920#64) .full tail8) ⊢
      |==> ptsToUninit (spF + 0x8d8#64) 0x50 :=
    bupd_uninit_join_off (o1 := 0x8d8) (o2 := 0x920) (n1 := 72) (n2 := 8) (n := 0x50) spF
      (spWords_bupd_uninit spF fullBs 0x8d8 456 8 (by decide))
      (bupd_uninit_ptsTo (spF + 0x920#64) tail8 htail8)
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((ptsToUninit (spF + 0x3a0#64) 0x370 ∗ SpWords spF 0x710 fullBs 0 32) ∗
       SpWords spF 0x818 fullBs 264 23) ∗
      (SpWords spF 0x8d8 fullBs 456 9 ∗ ptsTo (spF + 0x920#64) .full tail8)) ?_
  exact Entails.trans
    (bupd_pair (Entails.trans (sepConj_mono_left _ hlo) (bupd_frame_r _ _)) hhi)
    (bupd_mono (by sep_perm))

theorem stage_dd4_done (spF : BitVec 64) (fullBs tail72 : List (BitVec 8)) :
    (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
     ptsToU64 (spF + 0x710#64) .full vecNoneNicheWord ∗
     SpWords spF 0x718 fullBs 0 31 ∗
     SpWordsHid spF 0x818 fullBs 256 23 ∗
     ptsToU64 (spF + 0x8d8#64) .full (word64OfBytesLE fullBs 448) ∗
     SpWords spF 0x8e0 tail72 0 9) ⊢
      |==> (ptsToUninit (spF + 0x3a0#64) 0x470 ∗
            SpWords spF 0x818 fullBs 256 23 ∗
            ptsToUninit (spF + 0x8d8#64) 0x50) := by
  unfold SpWordsHid
  have hlo :
      (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       (ptsToU64 (spF + 0x710#64) .full vecNoneNicheWord ∗ SpWords spF 0x718 fullBs 0 31)) ⊢
        |==> ptsToUninit (spF + 0x3a0#64) 0x470 :=
    bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 256) (n := 0x470) spF
      (bupd_intro _)
      (bupd_uninit_join_off (o1 := 0x710) (o2 := 0x718) (n1 := 8) (n2 := 248) (n := 256) spF
        (bupd_uninit_u64 _ _) (spWords_bupd_uninit spF fullBs 0x718 0 30 (by decide)))
  have hhi : (ptsToU64 (spF + 0x8d8#64) .full (word64OfBytesLE fullBs 448) ∗
      SpWords spF 0x8e0 tail72 0 9) ⊢
      |==> ptsToUninit (spF + 0x8d8#64) 0x50 :=
    bupd_uninit_join_off (o1 := 0x8d8) (o2 := 0x8e0) (n1 := 8) (n2 := 72) (n := 0x50) spF
      (bupd_uninit_u64 _ _) (spWords_bupd_uninit spF tail72 0x8e0 0 8 (by decide))
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((ptsToUninit (spF + 0x3a0#64) 0x370 ∗
        (ptsToU64 (spF + 0x710#64) .full vecNoneNicheWord ∗ SpWords spF 0x718 fullBs 0 31)) ∗
       SpWords spF 0x818 fullBs 256 23) ∗
      (ptsToU64 (spF + 0x8d8#64) .full (word64OfBytesLE fullBs 448) ∗
       SpWords spF 0x8e0 tail72 0 9)) ?_
  exact Entails.trans
    (bupd_pair (Entails.trans (sepConj_mono_left _ hlo) (bupd_frame_r _ _)) hhi)
    (bupd_mono (by sep_perm))

theorem stage_quads_0e08 (spF : BitVec 64) (bs : List (BitVec 8))
    (baseOff bsOff : Nat) (w810 : BitVec 64) (hbase : baseOff + bsOff = 0x818) :
    (ptsToUninit (spF + 0x3a0#64) 0x470 ∗
     ptsToU64 (spF + 0x810#64) .full w810 ∗
     SpWords spF 0x818 bs bsOff 23 ∗
     ptsToU64 (spF + 0x8d0#64) .full (word64OfBytesLE bs (bsOff + 184))) ⊢
      |==> (ptsToUninit (spF + 0x3a0#64) 0x478 ∗ SpQuads spF 0x818 bs bsOff 6) := by
  have h24 :
      (SpWords spF 0x818 bs bsOff 23 ∗
       ptsToU64 (spF + 0x8d0#64) .full (word64OfBytesLE bs (bsOff + 184))) =
        SpQuads spF 0x818 bs bsOff 6 := by
    have h1 : ptsToU64 (spF + 0x8d0#64) .full (word64OfBytesLE bs (bsOff + 184)) =
        SpWords spF 0x8d0 bs (bsOff + 184) 1 := rfl
    rw [h1,
        show (0x818 : Nat) = baseOff + bsOff from hbase.symm,
        show (0x8d0 : Nat) = baseOff + (bsOff + 184) by omega,
        spWords_eq_wordsOwn spF baseOff bs bsOff 23,
        spWords_eq_wordsOwn spF baseOff bs (bsOff + 184) 1,
        spQuads_eq_quadsOwn spF baseOff bs bsOff 6,
        show bsOff + 184 = bsOff + 8 * 23 by omega,
        ← wordsOwn_split _ _ bsOff 23 1,
        show (23 + 1 : Nat) = 4 * 6 from rfl,
        wordsOwn_to_quads _ _ bsOff 6]
  have hlo :
      (ptsToUninit (spF + 0x3a0#64) 0x470 ∗ ptsToU64 (spF + 0x810#64) .full w810) ⊢
        |==> ptsToUninit (spF + 0x3a0#64) 0x478 :=
    bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x810) (n1 := 0x470) (n2 := 8) (n := 0x478) spF
      (bupd_intro _) (bupd_uninit_u64 _ _)
  rw [← sepConj_assoc, h24]
  exact Entails.trans (sepConj_mono_left _ hlo) (bupd_frame_r _ _)

theorem reclaim_quads_3a0 (spF : BitVec 64) (bs : List (BitVec 8)) (bsOff : Nat)
    {q17 q16 : BitVec 128} {w20 : BitVec 64} :
    (ptsToUninit (spF + 0x3a0#64) 0x478 ∗
     (SpQuads spF 0x818 bs bsOff 6 ∗
      (ptsToUninit (spF + 0x8d8#64) 0x50 ∗
       (ptsToUninit (spF + 0x928#64) 0x4e8 ∗
        (ptsTo (spF + 0xe10#64) .full (leBytes128 q17) ∗
         (ptsTo (spF + 0xe20#64) .full (leBytes64 w20) ∗
          (ptsToUninit (spF + 0xe28#64) 8 ∗
           (ptsTo (spF + 0xe30#64) .full (leBytes128 q16) ∗
            ptsToUninit (spF + 0xe40#64) 0x1c0)))))))) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0xc60 :=
  bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x818) (n1 := 0x478) (n2 := 0x7e8) (n := 0xc60) spF
    (bupd_intro _)
    (bupd_uninit_join_off (o1 := 0x818) (o2 := 0x8d8) (n1 := 192) (n2 := 0x728) (n := 0x7e8) spF
      (spQuads_bupd_uninit spF bs 0x818 bsOff 5 (by decide))
      (bupd_uninit_join_off (o1 := 0x8d8) (o2 := 0x928) (n1 := 0x50) (n2 := 0x6d8) (n := 0x728) spF
        (bupd_intro _) (reclaim_scratch_928 spF)))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraidAux
