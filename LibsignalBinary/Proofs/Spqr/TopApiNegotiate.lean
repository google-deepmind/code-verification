/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrix

/-!
# SPQR v1.6.0 `spqr::recv` Post-Preamble Negotiation Entry (`TopApiNegotiate`)

Machine-code verification of `recv_at_138` (`+0x138 .. +0x1bc`: `spqr::decode_state`, speculative
error/header loads, decode-error return to `+0x418`, `memcpy` into `[sp .. sp + 0x160)`, and entry
into the version-negotiation matrix `recv_at_1bc_matrix`) for **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiate

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsTo_append sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem VersionNegotiationPB PqRatchetState
  MsgPreamble
  spqrDeps spqrHkdfWith
  stateVersion decodeState recv pbToPqRatchetState
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn OptChainParamsPBOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound ptsTo_split_16 bytes_eq_leBytes64
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SimdD8To15Eq ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_zero split_uninit_off simd_stepN
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn optVnPB_to_word
  RecvAt418 RecvAt9f4 RecvAt3b0 RecvAt3c0 RecvAt3a8 RecvAt364 RecvAt604 RecvAt138
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  reaches_spF_props spF_off_ok spF_self_ok reaches_clamp_budget2_4th
  pack_recvResult_err_own
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateGreaterTail (
  recvFrameSavedOwn_eq sn_bounds_neg pack_recvFrameSavedOwn
  reaches_reloc_any reaches_entails_4th reaches_forget_4th reaches_merge_uninit_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrixHelpers (
  spqrDecodeState_eq_map decodeCost_le_recvPhysNeed decodeCost_le_recvSlotsNeed
  recv_eq_dec_err recvPhysNeed_eq_dec_err recvSlotsNeed_eq_dec_err
  reaches_pull_pure_any reaches_front3 reaches_front4 reaches_materialize_any
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateMatrix (recv_at_1bc_matrix)

/-! ## 1. Byte-Slice Decomposition of `OptVnWordOwn` (`8 + 16 + 8 + 16` B) -/

private theorem ptsTo_2x4 {base : BitVec 64} {b0 b1 : List (BitVec 8)}
    (_hbnd : base.toNat + 8 ≤ 2 ^ 64) (h0 : b0.length = 4) (h1 : b1.length = 4) :
    (ptsTo base .full b0 ∗ ptsTo (base + 4#64) .full b1) =
      ptsTo base .full (b0 ++ b1) := by
  have h := (ptsTo_append (addr := base) (dq := .full) (bs1 := b0) (bs2 := b1)
    (by rw [h0, h1]; omega)).symm
  simpa only [h0] using h

private theorem ptsTo_4x4 {base o4 o8 o12 : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    (ho4 : base + 4#64 = o4) (ho8 : base + 8#64 = o8) (ho12 : base + 12#64 = o12)
    (hbnd : base.toNat + 16 ≤ 2 ^ 64)
    (h0 : b0.length = 4) (h1 : b1.length = 4) (h2 : b2.length = 4) (h3 : b3.length = 4) :
    (ptsTo base .full b0 ∗ ptsTo o4 .full b1 ∗ ptsTo o8 .full b2 ∗ ptsTo o12 .full b3) =
      ptsTo base .full ((b0 ++ b1) ++ (b2 ++ b3)) := by
  subst ho4 ho8 ho12
  have hb8 : (base + 8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 8) hbnd
  have ha12 : (base + 8#64) + 4#64 = base + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [← sepConj_assoc (ptsTo base .full b0) (ptsTo (base + 4#64) .full b1),
      ptsTo_2x4 (by omega) h0 h1, ← ha12, ptsTo_2x4 hb8 h2 h3]
  have h := (ptsTo_append (addr := base) (dq := .full) (bs1 := b0 ++ b1) (bs2 := b2 ++ b3)
    (by rw [List.length_append, List.length_append, h0, h1, h2, h3]; omega)).symm
  have hl01 : (b0 ++ b1).length = 8 := by rw [List.length_append, h0, h1]
  simpa only [hl01] using h

private theorem optVnWord_reloc_split (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB) :
    OptVnWordOwn block ptr vnWord optVn ⊢
      ∃ₛ b16a : List (BitVec 8), ∃ₛ b8 : List (BitVec 8),
      ∃ₛ b16b : List (BitVec 8), ∃ₛ Hvn : SepProp,
        ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ vnWord ≠ nicheMinus2Word ∧
          b16a.length = 16 ∧ b8.length = 8 ∧ b16b.length = 16 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
              ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
            OptVnWordOwn block dst vnWord optVn)⌝ ∗
        ptsToU64 ptr .full vnWord ∗
        ptsTo (ptr + 8#64) .full b16a ∗
        ptsTo (ptr + 0x18#64) .full b8 ∗
        ptsTo (ptr + 0x20#64) .full b16b ∗ Hvn := by
  cases optVn with
  | none =>
    unfold OptVnWordOwn; dsimp only
    refine sepExists_elim fun tail => pure_sepConj_elim_left ?_; rintro ⟨hb, htail, rfl⟩
    let b16a := tail.take 16
    let b8 := (tail.drop 16).take 8
    let b16b := tail.drop 24
    have hl16a : b16a.length = 16 := by dsimp only [b16a]; simp [htail]
    have hl8 : b8.length = 8 := by dsimp only [b8]; simp [htail]
    have hl16b : b16b.length = 16 := by dsimp only [b16b]; simp [htail]
    have hcat : tail = b16a ++ (b8 ++ b16b) := by
      dsimp only [b16a, b8, b16b]
      rw [show tail.drop 24 = (tail.drop 16).drop 8 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    have hne2 : vecNoneNicheWord ≠ nicheMinus2Word := by decide
    have hsplit : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
        ptsTo (p + 8#64) .full tail =
          (ptsTo (p + 8#64) .full b16a ∗ ptsTo (p + 0x18#64) .full b8 ∗
           ptsTo (p + 0x20#64) .full b16b) := by
      intro p hp
      have hp8 : (p + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 40) hp
      have ha18 : (p + 8#64) + 16#64 = p + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (p + 0x18#64) + 8#64 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have hp18 : (p + 0x18#64).toNat + 24 ≤ 2 ^ 64 :=
        ha18 ▸ add_ofNat_bound (n1 := 16) (n2 := 24) hp8
      conv_lhs => rw [hcat]
      rw [ptsTo_append (by rw [List.length_append]; omega), hl16a, ha18,
          ptsTo_append (by omega), hl8, ha20]
    have hrec : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full b16a ∗
          ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ emp) ⊢
        ∃ₛ t : List (BitVec 8),
          ⌜dst.toNat + 0x30 ≤ 2 ^ 64 ∧ t.length = 40 ∧ vecNoneNicheWord = vecNoneNicheWord⌝ ∗
          ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full t := by
      intro dst hdst
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨hdst, htail, rfl⟩ ?_
      rw [hsplit dst hdst]; sep_cancel
    rw [hsplit ptr hb]
    refine Entails.trans ?_ (sepExists_intro _ b16a)
    refine Entails.trans ?_ (sepExists_intro _ b8)
    refine Entails.trans ?_ (sepExists_intro _ b16b)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hb, hne2, hl16a, hl8, hl16b, hrec⟩ ?_
    sep_cancel
  | some vn =>
    unfold OptVnWordOwn; dsimp only
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨hb, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
    have hne2 : vnWord ≠ nicheMinus2Word := by
      rw [hvnw]; intro hz
      have hto : (BitVec.ofNat 64 cap).toNat = cap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hz] at hto; unfold nicheMinus2Word at hto; simp at hto; omega
    let b16a := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let Hvn : SepProp :=
      if cap = 0 then emp
      else ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap
    have hl16a : b16a.length = 16 := rfl
    have hpair8 : ∀ p : BitVec 64,
        (ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) =
        ptsTo (p + 8#64) .full b16a := by
      intro p
      have ha : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha, ptsToU64_pair_eq]
    cases hcp : vn.chainParams with
    | none =>
      conv_lhs =>
        unfold OptChainParamsPBOwn ptsToU32; dsimp only
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun cpTail => ?_
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(ptr + 0x18#64).toNat + 12 ≤ 2 ^ 64 ∧ cpTail.length = 8⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨_, hcpTail⟩ => ?_
      let b8 := leBytes32 0#32 ++ cpTail.take 4
      let b16b := (cpTail.drop 4 ++ leBytes32 vn.direction) ++ (leBytes32 vn.minVersion ++ pad)
      have ht4a : (cpTail.take 4).length = 4 := by simp [hcpTail]
      have ht4b : (cpTail.drop 4).length = 4 := by simp [hcpTail]
      have hl8 : b8.length = 8 := by dsimp only [b8]; rw [List.length_append, ht4a]; rfl
      have hl16b : b16b.length = 16 := by
        dsimp only [b16b]
        rw [List.length_append, List.length_append, List.length_append, ht4b, hpad]; rfl
      have hcp_split : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
          ptsTo ((p + 0x18#64) + 4#64) .full cpTail =
            (ptsTo (p + 0x1c#64) .full (cpTail.take 4) ∗
             ptsTo (p + 0x20#64) .full (cpTail.drop 4)) := by
        intro p hp
        have ha1c : (p + 0x18#64) + 4#64 = p + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
        have ha20 : (p + 0x1c#64) + 4#64 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        have hp1c : (p + 0x1c#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 28) (n2 := 8) (by omega)
        rw [ha1c]; conv_lhs => rw [← List.take_append_drop 4 cpTail]
        rw [ptsTo_append (by rw [ht4a, ht4b]; omega), ht4a, ha20]
      have hjoin_8_16 : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsTo (p + 0x18#64) .full (leBytes32 0#32) ∗
           ptsTo ((p + 0x18#64) + 4#64) .full cpTail ∗
           ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗
           ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗
           ptsTo (p + 0x2c#64) .full pad) =
          (ptsTo (p + 0x18#64) .full b8 ∗ ptsTo (p + 0x20#64) .full b16b) := by
        intro p hp
        have hp18 : (p + 0x18#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 8) (by omega)
        have hp20 : (p + 0x20#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 16) hp
        have ha1c : (p + 0x18#64) + 4#64 = p + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
        have ha24 : (p + 0x20#64) + 4#64 = p + 0x24#64 := by rw [BitVec.add_assoc]; rfl
        have ha28 : (p + 0x20#64) + 8#64 = p + 0x28#64 := by rw [BitVec.add_assoc]; rfl
        have ha2c : (p + 0x20#64) + 12#64 = p + 0x2c#64 := by rw [BitVec.add_assoc]; rfl
        rw [hcp_split p hp, ← ha1c]; simp only [sepConj_assoc]
        rw [← sepConj_assoc (ptsTo (p + 0x18#64) .full (leBytes32 0#32))
              (ptsTo ((p + 0x18#64) + 4#64) .full (cpTail.take 4)),
            ptsTo_2x4 hp18 (b0 := leBytes32 0#32) rfl ht4a,
            ptsTo_4x4 ha24 ha28 ha2c hp20 ht4b
              (b1 := leBytes32 vn.direction) (b2 := leBytes32 vn.minVersion) rfl rfl hpad]
      have hrec : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
            ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
          ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ pad : List (BitVec 8),
            ⌜dst.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
              vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
            (if cap = 0 then emp
             else ptsTo bufPtr .full vn.authKey ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
               block bufPtr cap) ∗
            OptChainParamsPBOwn (dst + 0x18#64) .full none ∗
            ptsTo (dst + 0x24#64) .full (leBytes32 vn.direction) ∗
            ptsTo (dst + 0x28#64) .full (leBytes32 vn.minVersion) ∗
            ptsTo (dst + 0x2c#64) .full pad := by
        intro dst hdst
        have hdst18 : (dst + 0x18#64).toNat + 12 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 12) (by omega)
        unfold OptChainParamsPBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        refine pure_sepConj_intro_left ⟨hdst, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
        have hpair_d := (hpair8 dst).symm; unfold ptsToU64 at hpair_d
        have hj_d := (hjoin_8_16 dst hdst).symm
        have hcp_pack :
            (ptsTo (dst + 0x18#64) .full (leBytes32 0#32) ∗
             ptsTo ((dst + 0x18#64) + 4#64) .full cpTail) ⊢
            ∃ₛ t : List (BitVec 8),
              ⌜(dst + 0x18#64).toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
              ptsTo (dst + 0x18#64) .full (leBytes32 0#32) ∗
              ptsTo ((dst + 0x18#64) + 4#64) .full t := by
          refine Entails.trans ?_ (sepExists_intro _ cpTail)
          exact pure_sepConj_intro_left ⟨hdst18, hcpTail⟩ Entails.rfl
        rw [hvnw]; unfold ptsToU64
        sep_rw [Entails.of_eq hpair_d]; sep_rw [Entails.of_eq hj_d]
        rw [← sepConj_assoc (ptsTo (dst + 0x18#64) .full (leBytes32 0#32))]
        sep_rw [hcp_pack]; dsimp only [Hvn]; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ b16a)
      refine Entails.trans ?_ (sepExists_intro _ b8)
      refine Entails.trans ?_ (sepExists_intro _ b16b)
      refine Entails.trans ?_ (sepExists_intro _ Hvn)
      refine pure_sepConj_intro_left ⟨hb, hne2, hl16a, hl8, hl16b, hrec⟩ ?_
      have hpair_p := hpair8 ptr; unfold ptsToU64 at hpair_p ⊢
      rw [← hvnw]; sep_rw [Entails.of_eq hpair_p]; sep_rw [Entails.of_eq (hjoin_8_16 ptr hb)]
      dsimp only [Hvn]; sep_cancel
    | some cp =>
      conv_lhs => unfold OptChainParamsPBOwn ptsToU32; dsimp only
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜(ptr + 0x18#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      let b8 := leBytes32 1#32 ++ leBytes32 cp.maxJump
      let b16b := (leBytes32 cp.maxOooKeys ++ leBytes32 vn.direction) ++ (leBytes32 vn.minVersion ++ pad)
      have hl8 : b8.length = 8 := rfl
      have hl16b : b16b.length = 16 := by
        dsimp only [b16b]; rw [List.length_append, List.length_append, List.length_append, hpad]; rfl
      have hjoin_8_16 : ∀ p : BitVec 64, p.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsTo (p + 0x18#64) .full (leBytes32 1#32) ∗
           ptsTo ((p + 0x18#64) + 4#64) .full (leBytes32 cp.maxJump) ∗
           ptsTo ((p + 0x18#64) + 8#64) .full (leBytes32 cp.maxOooKeys) ∗
           ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗
           ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗
           ptsTo (p + 0x2c#64) .full pad) =
          (ptsTo (p + 0x18#64) .full b8 ∗ ptsTo (p + 0x20#64) .full b16b) := by
        intro p hp
        have hp18 : (p + 0x18#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 8) (by omega)
        have hp20 : (p + 0x20#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 32) (n2 := 16) hp
        have ha20 : (p + 0x18#64) + 8#64 = p + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        have ha24 : (p + 0x20#64) + 4#64 = p + 0x24#64 := by rw [BitVec.add_assoc]; rfl
        have ha28 : (p + 0x20#64) + 8#64 = p + 0x28#64 := by rw [BitVec.add_assoc]; rfl
        have ha2c : (p + 0x20#64) + 12#64 = p + 0x2c#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha20, ← sepConj_assoc,
            ptsTo_2x4 hp18 (b0 := leBytes32 1#32) (b1 := leBytes32 cp.maxJump) rfl rfl,
            ptsTo_4x4 ha24 ha28 ha2c hp20 (b0 := leBytes32 cp.maxOooKeys)
              (b1 := leBytes32 vn.direction) (b2 := leBytes32 vn.minVersion) rfl rfl rfl hpad]
      have hrec : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
            ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
          ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ pad : List (BitVec 8),
            ⌜dst.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
              vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
            (if cap = 0 then emp
             else ptsTo bufPtr .full vn.authKey ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
               block bufPtr cap) ∗
            OptChainParamsPBOwn (dst + 0x18#64) .full (some cp) ∗
            ptsTo (dst + 0x24#64) .full (leBytes32 vn.direction) ∗
            ptsTo (dst + 0x28#64) .full (leBytes32 vn.minVersion) ∗
            ptsTo (dst + 0x2c#64) .full pad := by
        intro dst hdst
        have hdst18 : (dst + 0x18#64).toNat + 12 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 12) (by omega)
        unfold OptChainParamsPBOwn; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        refine Entails.trans ?_ (sepExists_intro _ pad)
        refine pure_sepConj_intro_left ⟨hdst, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ ?_
        have hpair_d := (hpair8 dst).symm; unfold ptsToU64 at hpair_d
        have hj_d := (hjoin_8_16 dst hdst).symm
        rw [hvnw]; unfold ptsToU64
        sep_rw [Entails.of_eq hpair_d]; sep_rw [Entails.of_eq hj_d]
        sep_rw [pure_sepConj_intro_left hdst18 (Entails.rfl : ptsTo (dst + 0x18#64) .full (leBytes32 1#32) ⊢ _)]
        dsimp only [Hvn]; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ b16a)
      refine Entails.trans ?_ (sepExists_intro _ b8)
      refine Entails.trans ?_ (sepExists_intro _ b16b)
      refine Entails.trans ?_ (sepExists_intro _ Hvn)
      refine pure_sepConj_intro_left ⟨hb, hne2, hl16a, hl8, hl16b, hrec⟩ ?_
      have hpair_p := hpair8 ptr; unfold ptsToU64 at hpair_p ⊢
      rw [← hvnw]; sep_rw [Entails.of_eq hpair_p]; sep_rw [Entails.of_eq (hjoin_8_16 ptr hb)]
      dsimp only [Hvn]; sep_cancel

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvFrameSavedOwn RecvResultOwn recv
  OptVnWordOwn OptChainPBOwn OptPqRatchetInnerPBOwn

attribute [local simp]
  spqrDecodeStateSpec_frameX16 spqrDecodeStateSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 2. `+0x138`: `spqr::decode_state`, Speculative Loads, & Matrix Dispatch -/

set_option maxHeartbeats 400000 in
theorem recv_at_138 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h418 : ∀ cur pa sa, RecvAt418 e cur pa sa)
    (h9f4 : ∀ cur preVn preInner pa sa, RecvAt9f4 e cur preVn preInner pa sa)
    (h3b0 : ∀ cur vn preChain preInner pa sa, RecvAt3b0 e cur vn preChain preInner pa sa)
    (h3c0 : ∀ cur preChain preInner pa sa, RecvAt3c0 e cur preChain preInner pa sa)
    (h3a8 : ∀ cur preVn preChain preInner pa sa, RecvAt3a8 e cur preVn preChain preInner pa sa)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (h604 : ∀ cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa,
      RecvAt604 e cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp) :
    RecvAt138 e cur mp remPtr msgRest := by
  intro hmp hsp hx29 hx0 hx19 hx22 hx21 hx25 hx24 hx23 hsimd hrem_lt hrem_ptr hrepack_msg
  have hcode := e.hcode; have hven_144 := e.hpl.ven_0x144; have hven_194 := e.hpl.ven_0x194
  have hst_al := e.hst_al; have hst_bnd := e.hst_bnd
  have hsret_nz := e.hsret_nz; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hsret8_bnd24 : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have hst_lt62 : e.stateBs.length < 2 ^ 62 := Nat.lt_trans e.hstate_lt32 (by decide)
  have hdec_phys : d.decodePhys e.stateBs ≤ e.physAvail :=
    Nat.le_trans (decodeCost_le_recvPhysNeed d hmp) e.hphys
  have hdec_slots : d.decodeSlots e.stateBs ≤ e.slotsAvail :=
    Nat.le_trans (decodeCost_le_recvSlotsNeed d hmp) e.hslots
  obtain ⟨_s0, _s1, _s2, hsn_dec, _s4, _s5, _s6, _s7, _s8, _s9, _s10, _s11, _s12, _s13⟩ :=
    sn_bounds_neg d
  refine reaches_spF_props e fun h16 hal hbnd => ?_
  obtain ⟨hsp0_nz, hsp0_al, hsp0_bnd⟩ := spF_self_ok 0x160 h16 hal hbnd
  have hsp0_bnd30 := (spF_self_ok 0x30 h16 hal hbnd).2.2
  have h20_bnd140 := (spF_off_ok 0x20 0x140 h16 hal hbnd).2.2
  have h30_bnd50 := (spF_off_ok 0x30 0x50 h16 hal hbnd).2.2
  have h80_bnde0 := (spF_off_ok 0x80 0xe0 h16 hal hbnd).2.2
  obtain ⟨h790_nz, h790_al, h790_bnd⟩ := spF_off_ok 0x790 0x160 h16 hal hbnd
  have h798_bnd24 := (spF_off_ok 0x798 24 h16 hal hbnd).2.2
  have h7b0_bnd140 := (spF_off_ok 0x7b0 0x140 h16 hal hbnd).2.2
  have h7c0_bnd50 := (spF_off_ok 0x7c0 0x50 h16 hal hbnd).2.2
  have h810_bnde0 := (spF_off_ok 0x810 0xe0 h16 hal hbnd).2.2
  rw [split_uninit_zero e.spF 0x160#64 0x160 0x11c0 0x1320,
      split_uninit_off e.spF 0x160#64 0x790#64 0x630 0xb90 0x11c0,
      split_uninit_off e.spF 0x790#64 0x8f0#64 0x160 0xa30 0xb90,
      split_uninit_off e.spF 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30,
      split_uninit_off e.spF 0xb50#64 0xb60#64 16 0x7c0 0x7d0,
      split_uninit_off e.spF 0xb60#64 0xb68#64 8 0x7b8 0x7c0,
      recvFrameSavedOwn_eq]
  let cur1 : MachineRegs := { cur with sp := e.spF, x29 := e.fp, x0 := e.stateVecPtr, x19 := e.sretPtr }
  have hcur_rw : cur = cur1 := by
    dsimp only [cur1]; cases cur; dsimp only at hsp hx29 hx0 hx19; subst hsp hx29 hx0 hx19; rfl
  conv in regsOwn _ => rw [hcur_rw]
  refine reaches_front3 emp (regsOwn cur1) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
    (by sep_frame; exact Entails.rfl) ?_
  rw [emp_sepConj]
  dsimp only [cur1, RecvEnv.spF] at hal hsp0_nz hsp0_al hsp0_bnd hsp0_bnd30 h20_bnd140 h30_bnd50
  dsimp only [cur1, RecvEnv.spF] at h80_bnde0 h790_nz h790_al h790_bnd h798_bnd24 h7b0_bnd140 h7c0_bnd50 h810_bnde0 ⊢
  try simp only [sepConj_assoc]
  sym_steps
  have hdec_call := d.decode_state_ok e.stateVecPtr (e.spF + 0x790#64) e.dqSt e.stateBs
    e.physAvail e.slotsAvail
  dsimp only [RecvEnv.spF] at hdec_call
  sym_call hdec_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_clamp_budget2_4th m ?_
  let pa := e.physAvail - d.decodePhys e.stateBs
  let sa := e.slotsAvail - d.decodeSlots e.stateBs
  have hpa_max : pa ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
    Nat.le_trans (Nat.sub_le _ _) e.hmax
  have hmap := spqrDecodeState_eq_map F K e.stateBs
  unfold CryptoVerification.LibsignalSpqrV1.spqrDecodeState at hmap
  rw [hmap]
  cases hdec : decodeState (spqrDeps F K) e.stateBs with
  | error err =>
    have hrecv_eq := recv_eq_dec_err F K hmp hdec
    have hphys_eq := recvPhysNeed_eq_dec_err d hmp hdec
    have hslots_eq := recvSlotsNeed_eq_dec_err d hmp hdec
    dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro tail320
    refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x160 ≤ 2 ^ 64 ∧ tail320.length = 320)
      (by sep_frame; exact Entails.rfl) fun ⟨_, htail320⟩ => ?_
    sym_bind_regs rDecErr
    refine reaches_front3 emp (regsOwn rDecErr) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    rw [emp_sepConj]
    have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha798, ha7b0]
    refine reaches_reloc_any (by sep_frame; exact Entails.rfl) (hrel.reloc_err err) h798_bnd24
      fun errBs Herr herr_len herr_rec => ?_
    rw [ptsTo_split_16 ((e.rb.sp - 0x1380#64) + 0x798#64) .full errBs (by omega) (by omega)]
    have ha7a8 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
      rw [BitVec.add_assoc]; rfl
    have hd16_eq := bytes_eq_leBytes64 (bs := errBs.drop 16) (by simp [herr_len])
    rw [ha7a8, hd16_eq,
        split_uninit_zero e.sretPtr 8#64 8 40 0x30,
        split_uninit_off e.sretPtr 8#64 0x18#64 16 24 40,
        split_uninit_off e.sretPtr 0x18#64 0x20#64 8 16 24]
    refine reaches_materialize_any (e.sretPtr + 0x20#64) 16
      (by sep_frame; exact Entails.rfl) fun resTail hresTail => ?_
    unfold ptsToU64 nicheMinus2Word
    rw [← ha798]; try simp only [sepConj_assoc]
    sym_steps to 0x418
    rw [ha798]
    have hsret_err :
        (ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
         ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ Herr) ⊢
        SpqrErrorOwn (e.sretPtr + 8#64) .full err := by
      have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha18, ← hd16_eq, ← sepConj_assoc,
          ← ptsTo_split_16 (e.sretPtr + 8#64) .full errBs (by omega) (by omega)]
      exact herr_rec (e.sretPtr + 8#64) hsret8_bnd24
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hsret_err ?_
    have hpack_res := pack_recvResult_err_own m.Block e.sretPtr err resTail e.hsret_bnd hresTail
    rw [← hrecv_eq] at hpack_res; unfold vecNoneNicheWord ptsToU64 at hpack_res
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_res ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hrepack_msg ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 320 (by sep_frame; exact Entails.rfl) ?_ (hlen := htail320)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x7b8 0x7c0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x7c0 0x7d0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 320 0x160 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x8f0#64 0x160 0xa30 0xb90 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x790#64 0x630 0xb90 0x11c0 (by sep_frame; exact Entails.rfl) ?_
    have m0 := (split_uninit_zero (e.rb.sp - 0x1380#64) 0x160#64 0x160 0x11c0 0x1320).symm
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq m0) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hs1.d8_eq, hs1.d9_eq, hs1.d10_eq, hs1.d11_eq, hs1.d12_eq, hs1.d13_eq, hs1.d14_eq, hs1.d15_eq⟩
    have h418_call := h418 rbCur pa sa rfl hs_cur (by omega) (by omega)
    dsimp only [RecvEnv.spF] at h418_call
    exact Reaches.mono_pre (by sep_cancel) h418_call
  | ok pre =>
    dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
    unfold PqRatchetStatePBOwn pbToPqRatchetState; dsimp only
    refine reaches_pull_pure_any (((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x160 ≤ 2 ^ 64)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    have ha7c0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x7c0#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha810 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x80#64 = (e.rb.sp - 0x1380#64) + 0x810#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha7c0, ha810]
    sym_bind_regs rDecOk
    refine reaches_front3 emp (regsOwn rDecOk) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optVnPB_to_word m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) pre.versionNegotiation) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro vnWord
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optVnWord_reloc_split m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) vnWord pre.versionNegotiation) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro b16a
    apply Reaches.exists_left; intro b8
    apply Reaches.exists_left; intro b16b
    apply Reaches.exists_left; intro Hvn
    refine reaches_pull_pure_any
      (((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x30 ≤ 2 ^ 64 ∧ vnWord ≠ nicheMinus2Word ∧
        b16a.length = 16 ∧ b8.length = 8 ∧ b16b.length = 16 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU64 dst .full vnWord ∗ ptsTo (dst + 8#64) .full b16a ∗
            ptsTo (dst + 0x18#64) .full b8 ∗ ptsTo (dst + 0x20#64) .full b16b ∗ Hvn) ⊢
          OptVnWordOwn m.Block dst vnWord pre.versionNegotiation))
      (by sep_frame; exact Entails.rfl)
      fun ⟨_, hvn_ne2, hl16a, hl8, hl16b, hrec_vn⟩ => ?_
    refine reaches_reloc_any (by sep_frame; exact Entails.rfl)
      (hrel.reloc_opt_chain_pb pre.chain) h7c0_bnd50 fun bs80 Hch hbs80 hrec_ch => ?_
    refine reaches_reloc_any (by sep_frame; exact Entails.rfl)
      (hrel.reloc_opt_inner_pb (pre.inner.map PqRatchetState.Inner.v1)) h810_bnde0
      fun bs224 Hin hbs224 hrec_in => ?_
    have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha7a8 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x18#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha798, ha7a8, ha7b0]
    let bs320 := b16b ++ (bs80 ++ bs224)
    have hbs320 : bs320.length = 320 := by
      dsimp only [bs320]; rw [List.length_append, List.length_append, hl16b, hbs80, hbs224]
    have hjoin_src :
        (ptsTo ((e.rb.sp - 0x1380#64) + 0x7b0#64) .full b16b ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x7c0#64) .full bs80 ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x810#64) .full bs224) =
        ptsTo ((e.rb.sp - 0x1380#64) + 0x7b0#64) .full bs320 := by
      have hc : ((e.rb.sp - 0x1380#64) + 0x7b0#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7c0#64 := by
        rw [BitVec.add_assoc]; rfl
      have hi : ((e.rb.sp - 0x1380#64) + 0x7c0#64) + 80#64 = (e.rb.sp - 0x1380#64) + 0x810#64 := by
        rw [BitVec.add_assoc]; rfl
      have hb_c : ((e.rb.sp - 0x1380#64) + 0x7c0#64).toNat + 304 ≤ 2 ^ 64 :=
        hc ▸ add_ofNat_bound (n1 := 16) (n2 := 304) h7b0_bnd140
      dsimp only [bs320]
      rw [(ptsTo_append (addr := (e.rb.sp - 0x1380#64) + 0x7b0#64) (bs1 := b16b) (bs2 := bs80 ++ bs224)
            (by rw [List.length_append]; omega)),
          hl16b, hc,
          (ptsTo_append (addr := (e.rb.sp - 0x1380#64) + 0x7c0#64) (bs1 := bs80) (bs2 := bs224)
            (by omega)),
          hbs80, hi]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hjoin_src) ?_
    refine reaches_front3 emp (regsOwn rDecOk) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (by sep_frame; exact Entails.rfl) ?_
    rw [emp_sepConj]
    have hb8_eq := bytes_eq_leBytes64 hl8
    rw [hb8_eq,
        split_uninit_zero (e.rb.sp - 0x1380#64) 8#64 8 0x158 0x160,
        split_uninit_off (e.rb.sp - 0x1380#64) 8#64 0x18#64 16 0x148 0x158,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x18#64 0x20#64 8 0x140 0x148]
    have hvn_add2 : vnWord + 2#64 ≠ 0#64 := by
      unfold nicheMinus2Word at hvn_ne2; intro hz; apply hvn_ne2; bv_omega
    have hvn_bne2 : (vnWord + 2#64 != 0#64) = true := bne_iff_ne.mpr hvn_add2
    unfold ptsToU64; rw [← ha798]; try simp only [sepConj_assoc]
    sym_steps
    have hz320 : BitVec.zeroExtend 64 (BitVec.truncate 32 320#64) = 320#64 := rfl
    try simp only [hz320]
    have hlen_mc : bs320.length = (320#64 : BitVec 64).toNat := hbs320
    have hmc_call := d.memcpy_ok .full bs320
    sym_call hmc_call
    have hs2 := simd_stepN (by assumption) hs1
    have hsplit_dst :
        ptsTo ((e.rb.sp - 0x1380#64) + 0x20#64) .full bs320 =
        (ptsTo ((e.rb.sp - 0x1380#64) + 0x20#64) .full b16b ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x30#64) .full bs80 ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x80#64) .full bs224) := by
      have hc : ((e.rb.sp - 0x1380#64) + 0x20#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x30#64 := by
        rw [BitVec.add_assoc]; rfl
      have hi : ((e.rb.sp - 0x1380#64) + 0x30#64) + 80#64 = (e.rb.sp - 0x1380#64) + 0x80#64 := by
        rw [BitVec.add_assoc]; rfl
      have hb_c : ((e.rb.sp - 0x1380#64) + 0x30#64).toNat + 304 ≤ 2 ^ 64 :=
        hc ▸ add_ofNat_bound (n1 := 16) (n2 := 304) h20_bnd140
      dsimp only [bs320]
      rw [ptsTo_append (by rw [List.length_append]; omega), hl16b, hc,
          ptsTo_append (by omega), hbs80, hi]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq hsplit_dst) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_ch _ h30_bnd50) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_in _ h80_bnde0) ?_
    sym_bind_regs rPostMc
    refine reaches_front4 emp (regsOwn rPostMc) (StackBelow (e.rb.sp - 0x1380#64) (recvStackNeed d - 0x1380))
      (OptPqRatchetInnerPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x80#64) .full
        (pre.inner.map PqRatchetState.Inner.v1))
      (by sep_frame; exact Entails.rfl) ?_
    refine hrel.inner_word0 h80_bnde0 fun wInner inBs216 Hin0 hin216 hwInner _ hrec_in0 => ?_
    rw [emp_sepConj]
    unfold ptsToU64; try simp only [sepConj_assoc]
    sym_steps to 0x1bc
    rw [ha798]
    have hpack_vn0 :
        (ptsTo (e.rb.sp - 0x1380#64) .full (leBytes64 vnWord) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 8#64) .full
           (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice b16a 0 16) 0)) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x18#64) .full (leBytes64 (word64OfBytesLE b8 0)) ∗
         ptsTo ((e.rb.sp - 0x1380#64) + 0x20#64) .full b16b ∗ Hvn) ⊢
        OptVnWordOwn m.Block (e.rb.sp - 0x1380#64) vnWord pre.versionNegotiation := by
      have hrs16 : Carbon.Pure.readSlice b16a 0 16 = b16a := by
        dsimp only [Carbon.Pure.readSlice]; rw [List.drop_zero, List.take_of_length_le (by omega)]
      have hb16a_eq : leBytes128 (word128OfBytesLE b16a 0) = b16a := by
        rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      rw [hrs16, hb16a_eq, ← hb8_eq]; exact hrec_vn _ hsp0_bnd30
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpack_vn0 ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hrec_in0 _ h80_bnde0) ?_
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := hl16a)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 320 (by sep_frame; exact Entails.rfl) ?_ (hlen := hbs320)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_ (hlen := rfl)
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb60#64 0xb68#64 8 0x7b8 0x7c0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 0x7c0 0x7d0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 0x7d0 0xa30 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 0x20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 320 0x160 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x8f0#64 0x160 0xa30 0xb90 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x790#64 0x630 0xb90 0x11c0 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (Entails.of_eq (pack_recvFrameSavedOwn d e.rb)) ?_
    sym_bind_regs rbCur
    have hs_cur : SimdD8To15Eq e.rb rbCur :=
      ⟨hs2.d8_eq, hs2.d9_eq, hs2.d10_eq, hs2.d11_eq, hs2.d12_eq, hs2.d13_eq, hs2.d14_eq, hs2.d15_eq⟩
    have hx8_ver : rbCur.x8.truncate 32 = (stateVersion pre).toU8.zeroExtend 32 := by
      dsimp only [rbCur, stateVersion]
      cases hinner : pre.inner with
      | none =>
        have hw : wInner = nicheMinus3Word := hwInner.mpr (by rw [hinner]; rfl)
        rw [hw]; rfl
      | some pb =>
        have hw_ne : wInner ≠ nicheMinus3Word := fun hz => by
          have h := hwInner.mp hz; rw [hinner] at h; cases h
        have hw_add : wInner + 3#64 ≠ 0#64 := by
          unfold nicheMinus3Word at hw_ne; intro hz; apply hw_ne; bv_omega
        have hw_beq : (wInner + 3#64 == 0#64) = false := beq_false_of_ne hw_add
        simp [hw_beq, CryptoVerification.LibsignalSpqrV1.Version.toU8]
    have h1bc := recv_at_1bc_matrix m d e hrel h418 h9f4 h3b0 h3c0 h3a8 h364 h604
      rbCur mp remPtr msgRest pre pa sa
      rfl rfl rfl rfl rfl hx22 hx21 hx25 hx24 hx23 hwInner hx8_ver rfl hs_cur
      hmp hdec hrem_lt hrem_ptr hrepack_msg hpa_max (Nat.le_refl pa) (Nat.le_refl sa)
    dsimp only [RecvEnv.spF] at h1bc
    exact Reaches.mono_pre (by sep_cancel) h1bc

end LibsignalBinary.Proofs.Spqr.TopApiNegotiate
