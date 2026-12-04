/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet6 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `OutgoingTripleRatchet::from_session_state` `+0x388` `200`-Byte Assembly (`Protocol.TripleRatchet6b`, `P118`)

Proves `step_418_to_1ac` (`+0x418 .. +0x4b8 -> +0x1ac`) and `otr_some_assemble_388`
(`+0x388 .. +0x4b8 -> +0x1ac .. +0x1c8`), assembling the `200`-byte `OutgoingTripleRatchet`
runtime layout from `OtrStack388` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain OutgoingTripleRatchet)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionStructureOwn
  OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc16_zext64 le16_w16 le32_w32 le64_w64 w64_off8)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (OtrSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_trunc32_w64 le16_lsr32_w64
  trunc8_lsr32_w64 trunc8_lsr48_w64 le16_lsr40_w64 trunc8_w32)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (session_prevCounter_split join_pts
  trunc8_lsr16_zext_lsr40 pack_otr_ok otr_some_epilogue_1ac OtrStack388 step_388_to_418)

private theorem join_sk_hi25 (base : BitVec 64) (lo7 d8 e8 f8 g1 : List (BitVec 8))
    (hlo : lo7.length = 7) (hd : d8.length = 8) (he : e8.length = 8) (hf : f8.length = 8) (hg : g1.length = 1) :
    (ptsTo (base + 0x38#64) .full lo7 ∗ ptsTo (base + 0x3f#64) .full d8 ∗
      ptsTo (base + 0x47#64) .full e8 ∗ ptsTo (base + 0x4f#64) .full f8 ∗ ptsTo (base + 0x57#64) .full g1) ⊢
    ptsTo (base + 0x38#64) .full (lo7 ++ (d8 ++ (e8 ++ (f8 ++ g1)))) := by
  rw [join_pts (base + 0x4f#64) (base + 0x57#64) f8 g1 (by rw [hf]; bv_omega) (by omega),
      join_pts (base + 0x47#64) (base + 0x4f#64) e8 _ (by rw [he]; bv_omega) (by simp [he, hf, hg]),
      join_pts (base + 0x3f#64) (base + 0x47#64) d8 _ (by rw [hd]; bv_omega) (by simp [hd, he, hf, hg]),
      join_pts (base + 0x38#64) (base + 0x3f#64) lo7 _ (by rw [hlo]; bv_omega) (by simp [hlo, hd, he, hf, hg])]
  exact Entails.rfl

private theorem join_block32_4_2_1_8_8_8_1 (base : BitVec 64) (a4 b2 c1 d8 e8 f8 g1 : List (BitVec 8))
    (ha : a4.length = 4) (hb : b2.length = 2) (hc : c1.length = 1)
    (hd : d8.length = 8) (he : e8.length = 8) (hf : f8.length = 8) (hg : g1.length = 1) :
    (ptsTo (base + 0x58#64) .full a4 ∗ ptsTo (base + 0x5c#64) .full b2 ∗ ptsTo (base + 0x5e#64) .full c1 ∗
      ptsTo (base + 0x5f#64) .full d8 ∗ ptsTo (base + 0x67#64) .full e8 ∗ ptsTo (base + 0x6f#64) .full f8 ∗
      ptsTo (base + 0x77#64) .full g1) ⊢
    ptsTo (base + 0x58#64) .full (a4 ++ (b2 ++ (c1 ++ (d8 ++ (e8 ++ (f8 ++ g1)))))) := by
  rw [join_pts (base + 0x6f#64) (base + 0x77#64) f8 g1 (by rw [hf]; bv_omega) (by omega),
      join_pts (base + 0x67#64) (base + 0x6f#64) e8 _ (by rw [he]; bv_omega) (by simp [he, hf, hg]),
      join_pts (base + 0x5f#64) (base + 0x67#64) d8 _ (by rw [hd]; bv_omega) (by simp [hd, he, hf, hg]),
      join_pts (base + 0x5e#64) (base + 0x5f#64) c1 _ (by rw [hc]; bv_omega) (by simp [hc, hd, he, hf, hg]),
      join_pts (base + 0x5c#64) (base + 0x5e#64) b2 _ (by rw [hb]; bv_omega) (by simp [hb, hc, hd, he, hf, hg]),
      join_pts (base + 0x58#64) (base + 0x5c#64) a4 _ (by rw [ha]; bv_omega) (by simp [ha, hb, hc, hd, he, hf, hg])]
  exact Entails.rfl

private theorem join_rk_hi26 (base : BitVec 64) (lo6 c8 d8 e8 f2 : List (BitVec 8))
    (hlo : lo6.length = 6) (hc : c8.length = 8) (hd : d8.length = 8) (he : e8.length = 8) (hf : f2.length = 2) :
    (ptsTo (base + 0x78#64) .full lo6 ∗ ptsTo (base + 0x7e#64) .full c8 ∗
      ptsTo (base + 0x86#64) .full d8 ∗ ptsTo (base + 0x8e#64) .full e8 ∗ ptsTo (base + 0x96#64) .full f2) ⊢
    ptsTo (base + 0x78#64) .full (lo6 ++ (c8 ++ (d8 ++ (e8 ++ f2)))) := by
  rw [join_pts (base + 0x8e#64) (base + 0x96#64) e8 f2 (by rw [he]; bv_omega) (by omega),
      join_pts (base + 0x86#64) (base + 0x8e#64) d8 _ (by rw [hd]; bv_omega) (by simp [hd, he, hf]),
      join_pts (base + 0x7e#64) (base + 0x86#64) c8 _ (by rw [hc]; bv_omega) (by simp [hc, hd, he, hf]),
      join_pts (base + 0x78#64) (base + 0x7e#64) lo6 _ (by rw [hlo]; bv_omega) (by simp [hlo, hc, hd, he, hf])]
  exact Entails.rfl

private theorem join_ck_lo20 (base : BitVec 64) (a4 b8 c2 d1 e4 f1 hi12 : List (BitVec 8))
    (ha : a4.length = 4) (hb : b8.length = 8) (hc : c2.length = 2) (hd : d1.length = 1)
    (he : e4.length = 4) (hf : f1.length = 1) (hhi : hi12.length = 12) :
    (ptsTo (base + 0x98#64) .full a4 ∗ ptsTo (base + 0x9c#64) .full b8 ∗ ptsTo (base + 0xa4#64) .full c2 ∗
      ptsTo (base + 0xa6#64) .full d1 ∗ ptsTo (base + 0xa7#64) .full e4 ∗ ptsTo (base + 0xab#64) .full f1 ∗
      ptsTo (base + 0xac#64) .full hi12) ⊢
    ptsTo (base + 0x98#64) .full (a4 ++ (b8 ++ (c2 ++ (d1 ++ (e4 ++ (f1 ++ hi12)))))) := by
  rw [join_pts (base + 0xab#64) (base + 0xac#64) f1 hi12 (by rw [hf]; bv_omega) (by omega),
      join_pts (base + 0xa7#64) (base + 0xab#64) e4 _ (by rw [he]; bv_omega) (by simp [he, hf, hhi]),
      join_pts (base + 0xa6#64) (base + 0xa7#64) d1 _ (by rw [hd]; bv_omega) (by simp [hd, he, hf, hhi]),
      join_pts (base + 0xa4#64) (base + 0xa6#64) c2 _ (by rw [hc]; bv_omega) (by simp [hc, hd, he, hf, hhi]),
      join_pts (base + 0x9c#64) (base + 0xa4#64) b8 _ (by rw [hb]; bv_omega) (by simp [hb, hc, hd, he, hf, hhi]),
      join_pts (base + 0x98#64) (base + 0x9c#64) a4 _ (by rw [ha]; bv_omega) (by simp [ha, hb, hc, hd, he, hf, hhi])]
  exact Entails.rfl

private theorem step_418_to_46c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rMid : MachineRegs) (reqStack : Nat)
    (sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15 sk16 sk17 sk18 sk19 sk20 sk21 sk22
      sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bound : 384 ≤ rb0.sp.toNat)
    (m_sp : rMid.sp = rb0.sp - 384#64) (m_29 : rMid.x29 = rb0.sp - 384#64 + 0x120#64)
    (m_19 : rMid.x19 = rb0.x8)
    (m_9 : rMid.x9 = BitVec.zeroExtend 64 (word32OfBytesLE [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] 0))
    (m_10 : rMid.x10 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0)
    (m_26 : rMid.x26 = word64OfBytesLE [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0)
    (m_27 : rMid.x27 = word64OfBytesLE [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0)
    (hk : ∀ r46c : MachineRegs,
      r46c.sp = rb0.sp - 384#64 → r46c.x29 = rb0.sp - 384#64 + 0x120#64 →
      r46c.x19 = rb0.x8 → r46c.x20 = rMid.x20 →
      r46c.x9 = word64OfBytesLE [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] 0 →
      r46c.x10 = rMid.x10 →
      r46c.x25 = rMid.x25 → r46c.x28 = rMid.x28 → r46c.simd = rMid.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x46c#64)
        (ctx ∗ regsOwn r46c ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
          ptsTo (rb0.sp - 384#64 + 0x30#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
          ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
          ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗
          ptsTo (rb0.x8 + 0x3f#64) .full [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14] ∗
          ptsTo (rb0.x8 + 0x47#64) .full [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22] ∗
          ptsToUninit (rb0.x8 + 0x4f#64) 8 ∗
          ptsTo (rb0.x8 + 0x57#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8] ∗
          ptsToUninit (rb0.x8 + 0x58#64) 4 ∗
          ptsTo (rb0.x8 + 0x5c#64) .full [lk4, lk5] ∗ ptsTo (rb0.x8 + 0x5e#64) .full [lk6] ∗
          ptsTo (rb0.x8 + 0x5f#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
          ptsTo (rb0.x8 + 0x67#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (rb0.x8 + 0x6f#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (rb0.x8 + 0x77#64) .full [lk31] ∗
          ptsTo (rb0.x8 + 0x7e#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] ∗
          ptsTo (rb0.x8 + 0x86#64) .full [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
          ptsToUninit (rb0.x8 + 0x8e#64) 8 ∗
          ptsTo (rb0.x8 + 0x96#64) .full [rk30, rk31] ∗
          ptsToUninit (rb0.x8 + 0x98#64) 20 ∗ dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x418#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
        ptsTo (rb0.sp - 384#64 + 0x30#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
        ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
        ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
        ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
        ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗
        ptsToUninit (rb0.x8 + 0x3f#64) 57 ∗
        ptsToUninit (rb0.x8 + 0x7e#64) 46 ∗ dead)
      post := by
  have _ := hsret200
  have hrMid : rMid =
      { rMid with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64, x19 := rb0.x8
        x9 := BitVec.zeroExtend 64 (word32OfBytesLE [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] 0)
        x10 := word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0
        x26 := word64OfBytesLE [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0
        x27 := word64OfBytesLE [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0 } := by
    cases rMid; dsimp only at m_sp m_29 m_19 m_9 m_10 m_26 m_27 ⊢
    rw [m_sp, m_29, m_19, m_9, m_10, m_26, m_27]
  rw [hrMid]
  sym_steps to 0x46c
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    zext64_trunc8, trunc16_zext64,
    w64_off8, le16_w16, le64_w64, le16_lsr32_w64, trunc8_lsr48_w64, trunc8_w32]
  sym_bind_regs r46c
  exact Reaches.mono_pre (by sep_frame) (hk r46c rfl rfl rfl rfl rfl m_10.symm rfl rfl rfl)

private def OtrDead418a (rest : SepProp) : SepProp := rest

set_option maxHeartbeats 240000 in
private theorem step_418_to_1ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rMid : MachineRegs) (reqStack : Nat)
    (ckIdx prevCounter : BitVec 32) (verByte : BitVec 8)
    (sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
      sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64) (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (m_sp : rMid.sp = rb0.sp - 384#64) (m_29 : rMid.x29 = rb0.sp - 384#64 + 0x120#64)
    (m_19 : rMid.x19 = rb0.x8) (m_20 : rMid.x20 = rb0.x0)
    (m_9 : rMid.x9 = BitVec.zeroExtend 64 (word32OfBytesLE [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] 0))
    (m_10 : rMid.x10 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0)
    (m_25 : rMid.x25 = (word64OfBytesLE [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40)
    (m_26 : rMid.x26 = word64OfBytesLE [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0)
    (m_27 : rMid.x27 = word64OfBytesLE [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0)
    (m_28 : rMid.x28 = word64OfBytesLE [sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0)
    (hk : ∀ rEnd : MachineRegs,
      rEnd.sp = rb0.sp - 384#64 → rEnd.simd = rMid.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x1ac#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
          ptsTo (rb0.sp - 384#64 + 0x30#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
          ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (rb0.sp - 384#64 + 0x50#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] ∗
          ptsTo (rb0.sp - 384#64 + 0x5c#64) .full [ck0, ck1, ck2, ck3] ∗
          ptsTo (rb0.sp - 384#64 + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
          ptsTo (rb0.sp - 384#64 + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
          ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
          ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗
          ptsTo (rb0.x0 + 0x14c#64) .full (leBytes32 prevCounter) ∗
          ptsTo (rb0.x8 + 0x38#64) .full
            [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
             sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30,
             (sk31 &&& 0x7f#8) ||| 0x40#8] ∗
          ptsTo (rb0.x8 + 0x58#64) .full
            [lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
             lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31] ∗
          ptsTo (rb0.x8 + 0x78#64) .full
            [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
             rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] ∗
          ptsTo (rb0.x8 + 0x98#64) .full
            [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
             ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
          ptsTo (rb0.x8 + 0xb8#64) .full (leBytes32 ckIdx ++ leBytes32 prevCounter) ∗
          ptsTo (rb0.x8 + 0xc0#64) .full [verByte] ∗ dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x418#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
        ptsTo (rb0.sp - 384#64 + 0x30#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
        ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
        ptsTo (rb0.sp - 384#64 + 0x50#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] ∗
        ptsTo (rb0.sp - 384#64 + 0x5c#64) .full [ck0, ck1, ck2, ck3] ∗
        ptsTo (rb0.sp - 384#64 + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
        ptsTo (rb0.sp - 384#64 + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
        ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
        ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗
        ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗
        ptsTo (rb0.x0 + 0x14c#64) .full (leBytes32 prevCounter) ∗
        ptsTo (rb0.x8 + 0x38#64) .full [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6] ∗
        ptsToUninit (rb0.x8 + 0x3f#64) 57 ∗
        ptsTo (rb0.x8 + 0x78#64) .full [rk0, rk1, rk2, rk3, rk4, rk5] ∗
        ptsToUninit (rb0.x8 + 0x7e#64) 46 ∗
        ptsTo (rb0.x8 + 0xac#64) .full [ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
        ptsToUninit (rb0.x8 + 0xb8#64) 9 ∗ dead)
      post := by
  let deadB : SepProp :=
    ptsTo (rb0.sp - 384#64 + 0x50#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] ∗
    ptsTo (rb0.sp - 384#64 + 0x5c#64) .full [ck0, ck1, ck2, ck3] ∗
    ptsTo (rb0.sp - 384#64 + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
    ptsTo (rb0.sp - 384#64 + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
    ptsTo (rb0.x0 + 0x14c#64) .full (leBytes32 prevCounter) ∗
    ptsTo (rb0.x8 + 0x38#64) .full [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6] ∗
    ptsTo (rb0.x8 + 0x78#64) .full [rk0, rk1, rk2, rk3, rk4, rk5] ∗
    ptsTo (rb0.x8 + 0xac#64) .full [ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
    ptsToUninit (rb0.x8 + 0xb8#64) 9 ∗ dead
  refine Reaches.mono_pre (by dsimp only [OtrDead418a, deadB]; sep_frame)
    (step_418_to_46c rb0 rMid reqStack
      sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15 sk16 sk17 sk18 sk19 sk20 sk21 sk22
      sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      (OtrDead418a deadB) post hcode hsret200 hsp_al hsp_bound m_sp m_29 m_19 m_9 m_10 m_26 m_27
      fun r46c b_sp b_29 b_19 b_20 b_9 b_10 b_25 b_28 b_simd => ?_)
  dsimp only [OtrDead418a, deadB]
  have _ := hsd344
  have hr46c : r46c =
      { r46c with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64
        x19 := rb0.x8, x20 := rb0.x0
        x9 := word64OfBytesLE [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] 0
        x10 := word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0
        x25 := (word64OfBytesLE [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40
        x28 := word64OfBytesLE [sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0 } := by
    have b20' := b_20.trans m_20; have b10' := b_10.trans m_10
    have b25' := b_25.trans m_25; have b28' := b_28.trans m_28
    cases r46c; dsimp only at b_sp b_29 b_19 b20' b_9 b10' b25' b28' ⊢
    rw [b_sp, b_29, b_19, b20', b_9, b10', b25', b28']
  rw [hr46c]
  sym_steps to 0x1ac
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    le32_w32, le64_w64, le32_trunc32_w64,
    trunc8_lsr32_w64, le16_lsr40_w64, trunc8_lsr16_zext_lsr40, trunc8_w32]
  sep_rw [join_sk_hi25 rb0.x8 [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6]
    [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14]
    [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22]
    [sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30] [(sk31 &&& 0x7f#8) ||| 0x40#8] rfl rfl rfl rfl rfl]
  sep_rw [join_block32_4_2_1_8_8_8_1 rb0.x8 [lk0, lk1, lk2, lk3] [lk4, lk5] [lk6]
    [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14]
    [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22]
    [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] [lk31] rfl rfl rfl rfl rfl rfl rfl]
  sep_rw [join_rk_hi26 rb0.x8 [rk0, rk1, rk2, rk3, rk4, rk5]
    [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13]
    [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21]
    [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] [rk30, rk31] rfl rfl rfl rfl rfl]
  sep_rw [join_ck_lo20 rb0.x8 [ck0, ck1, ck2, ck3]
    [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] [ck12, ck13] [ck14]
    [ck15, ck16, ck17, ck18] [ck19]
    [ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31]
    rfl rfl rfl rfl rfl rfl rfl]
  dsimp only [List.cons_append, List.nil_append]
  sym_bind_regs rEnd
  exact Reaches.mono_pre (by sep_frame) (hk rEnd rfl b_simd)

private def OtrDead388 (rest : SepProp) : SepProp := rest
private def OtrDead418 (rest : SepProp) : SepProp := rest

set_option maxHeartbeats 240000 in
theorem otr_some_assemble_388 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (srPk localPk : PublicKey) (remoteIk : IdentityKey)
    (skBytes ckBytes pad8 : List (BitVec 8)) (ckIdx : BitVec 32) (verByte pad9f : BitVec 8)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (_hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32) (hpad8 : pad8.length = 8)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_21 : rb.x21 = (word64OfBytesLE (ckBytes.drop 15) 0) >>> 40)
    (e_22 : rb.x22 = BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (skBytes.getD 0 0#8)) &&& 0xfffffff8#32))
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (e_25 : rb.x25 = (word64OfBytesLE (ckBytes.drop 7) 0) >>> 40)
    (e_26 : rb.x26 = word64OfBytesLE (skBytes.drop 7) 0)
    (e_27 : rb.x27 = word64OfBytesLE (skBytes.drop 15) 0)
    (e_28 : rb.x28 = word64OfBytesLE (skBytes.drop 23) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    let otr : OutgoingTripleRatchet (List (BitVec 8)) :=
      ⟨sc.ratchetKey, sc.chainKey, sdAfter.previousCounter, pqBs, verByte, ⟨localPk⟩, remoteIk⟩
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x388#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        OtrStack388 (rb0.sp - 384#64) srPk.bytes.toList skBytes localPk.bytes.toList ckBytes
          remoteIk.publicKey.bytes.toList pad8 pqBuf pqBs.length pqCap ckIdx verByte pad9f ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.ok otr) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sc otr
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
     sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
  rcases list_len32_expand hsk32 with
    ⟨sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
     sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, hsk_eq⟩
  rcases list_len32_expand localPk.bytes.toList_length with
    ⟨lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
     lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31, hlk_eq⟩
  rcases list_len32_expand hck32 with
    ⟨ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
     ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31, hck_eq⟩
  rcases list_len32_expand remoteIk.publicKey.bytes.toList_length with
    ⟨rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
     rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31, hrk_eq⟩
  have he21' : rb.x21 = (word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40 := by rw [hck_eq] at e_21; exact e_21
  have he22' : rb.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sk0) &&& 0xfffffff8#32) := by rw [hsk_eq] at e_22; exact e_22
  have he23' : rb.x23 = word64OfBytesLE [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0 := by rw [hsr_eq] at e_23; exact e_23
  have he24' : rb.x24 = word64OfBytesLE [sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0 := by rw [hsr_eq] at e_24; exact e_24
  have he25' : rb.x25 = (word64OfBytesLE [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40 := by rw [hck_eq] at e_25; exact e_25
  have he26' : rb.x26 = word64OfBytesLE [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0 := by rw [hsk_eq] at e_26; exact e_26
  have he27' : rb.x27 = word64OfBytesLE [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0 := by rw [hsk_eq] at e_27; exact e_27
  have he28' : rb.x28 = word64OfBytesLE [sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] 0 := by rw [hsk_eq] at e_28; exact e_28
  rw [hsr_eq, hsk_eq, hlk_eq, hck_eq, hrk_eq]
  dsimp only [OtrStack388, List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.cons_append, List.nil_append]
  rw [← ptsToU64_pair_eq (rb0.sp - 384#64 + 0x70#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplit_sret : ptsToUninit rb0.x8 200 =
      (ptsToUninit rb0.x8 24 ∗
        ptsToUninit (rb0.x8 + 0x18#64) 7 ∗
        ptsToUninit (rb0.x8 + 0x1f#64) 162 ∗
        ptsToUninit (rb0.x8 + 0xc1#64) 7) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 24) (n := 176) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 24#64) (m := 7) (n := 169) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 24#64 + 7#64) (m := 162) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit_sret]
  refine reaches_mat_uninit (rb0.x8 + 0x18#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  rcases u7 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hu7; done)
  refine reaches_mat_uninit (rb0.x8 + 0xc1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  obtain ⟨sessRest, hsessOpen, hsessClose⟩ := session_prevCounter_split m.Block rb0.x0 sdAfter
  sep_rw [hsessOpen]
  sym_open_inv as ⟨hsd344⟩
  let deadT : SepProp :=
    ptsToUninit (rb0.sp - 384#64) 8 ∗ ptsToUninit (rb0.sp - 384#64 + 0x0c#64) 4 ∗
    ptsTo (rb0.sp - 384#64 + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x28#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
    ptsTo (rb0.sp - 384#64 + 0x30#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
    ptsTo (rb0.sp - 384#64 + 0x40#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
    ptsTo (rb0.sp - 384#64 + 0x50#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11] ∗
    ptsToUninit (rb0.sp - 384#64 + 0x58#64) 4 ∗
    ptsTo (rb0.sp - 384#64 + 0x5c#64) .full [ck0, ck1, ck2, ck3] ∗
    ptsTo (rb0.sp - 384#64 + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x64#64) .full (leBytes32 ckIdx) ∗
    ptsTo (rb0.sp - 384#64 + 0x68#64) .full [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22] ∗
    ptsToUninit (rb0.sp - 384#64 + 0x86#64) 2 ∗ ptsToUninit (rb0.sp - 384#64 + 0x91#64) 7 ∗
    ptsTo (rb0.sp - 384#64 + 0xa0#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
    ptsTo (rb0.sp - 384#64 + 0xa8#64) .full [lk31] ∗ ptsToUninit (rb0.sp - 384#64 + 0xa9#64) 7 ∗
    ptsToUninit (rb0.sp - 384#64 + 0xb0#64) 16 ∗ ptsToUninit (rb0.sp - 384#64 + 0xca#64) 6 ∗
    ptsToUninit (rb0.sp - 384#64 + 0xd6#64) 2 ∗ ptsToUninit (rb0.sp - 384#64 + 0xe1#64) 7 ∗
    ptsTo (rb0.sp - 384#64 + 0x118#64) .full pad8 ∗
    ptsTo (rb0.x8 + 0xc1#64) .full pad7 ∗
    OtrSavedStack (rb0.sp - 384#64) rb0 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    ptsTo (rb0.x0 + 0x14c#64) .full (leBytes32 sdAfter.previousCounter) ∗
    sessRest ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [OtrDead388, deadT, ptsToU64]; sep_frame)
    (step_388_to_418 rb0 rb reqStack pqBs.length pqCap pqBuf
      sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
      sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
      sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6
      ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      pad9f u0 u1 u2 u3 u4 u5 u6 (OtrDead388 deadT) _ hcode hsp_al hsp_bound
      e_sp e_29 e_19 he21' he22' he23' he24'
      fun rMid m_sp m_29 m_19 m_20 m_9 m_10 m_25 m_26 m_27 m_28 m_simd => ?_)
  dsimp only [OtrDead388, deadT]
  let deadT2 : SepProp :=
    ptsToUninit (rb0.sp - 384#64) 8 ∗
    ptsTo (rb0.sp - 384#64 + 0x08#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
    ptsToUninit (rb0.sp - 384#64 + 0x0c#64) 4 ∗
    ptsTo (rb0.sp - 384#64 + 0x10#64) .full [lk13, lk14, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x18#64) .full [lk7, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
    ptsToUninit (rb0.sp - 384#64 + 0x58#64) 4 ∗
    ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
    ptsTo (rb0.sp - 384#64 + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗
    ptsTo (rb0.sp - 384#64 + 0x84#64) .full [sk5, sk6] ∗
    ptsToUninit (rb0.sp - 384#64 + 0x86#64) 2 ∗
    ptsTo (rb0.sp - 384#64 + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗
    ptsTo (rb0.sp - 384#64 + 0x90#64) .full [sr31] ∗ ptsToUninit (rb0.sp - 384#64 + 0x91#64) 7 ∗
    ptsTo (rb0.sp - 384#64 + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
    ptsToUninit (rb0.sp - 384#64 + 0xa9#64) 7 ∗
    ptsToUninit (rb0.sp - 384#64 + 0xb0#64) 16 ∗
    ptsTo (rb0.sp - 384#64 + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
    ptsTo (rb0.sp - 384#64 + 0xc8#64) .full [rk30, rk31] ∗ ptsToUninit (rb0.sp - 384#64 + 0xca#64) 6 ∗
    ptsTo (rb0.sp - 384#64 + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗
    ptsTo (rb0.sp - 384#64 + 0xd4#64) .full [rk4, rk5] ∗ ptsToUninit (rb0.sp - 384#64 + 0xd6#64) 2 ∗
    ptsTo (rb0.sp - 384#64 + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗
    ptsTo (rb0.sp - 384#64 + 0xe0#64) .full [ck31] ∗ ptsToUninit (rb0.sp - 384#64 + 0xe1#64) 7 ∗
    ptsToUninit (rb0.sp - 384#64 + 0xf2#64) 38 ∗
    ptsTo (rb0.sp - 384#64 + 0x118#64) .full pad8 ∗
    ptsTo rb0.x8 .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
    ptsTo (rb0.x8 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
    ptsTo (rb0.x8 + 0x18#64) .full
      [sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
       sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] ∗
    ptsTo (rb0.x8 + 0xc1#64) .full pad7 ∗
    OtrSavedStack (rb0.sp - 384#64) rb0 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    sessRest ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [OtrDead418, deadT2]; sep_frame)
    (step_418_to_1ac rb0 rMid reqStack ckIdx sdAfter.previousCounter verByte
      sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
      sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 lk15
      lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      (OtrDead418 deadT2) _ hcode hsret200 hsd344 hsp_al hsp_bound
      m_sp m_29 m_19 (m_20.trans e_20) m_9 m_10
      (m_25.trans he25') (m_26.trans he26') (m_27.trans he27') (m_28.trans he28')
      fun rEnd eEnd_sp eEnd_simd => ?_)
  dsimp only [OtrDead418, deadT2]
  have hsimdEnd : SimdCsEq rb0 rEnd := by
    dsimp only [SimdCsEq] at hsimd ⊢
    rw [eEnd_simd, m_simd]; exact hsimd
  have hsessBack :
      (ptsTo (rb0.x0 + 0x14c#64) .full (leBytes32 sdAfter.previousCounter) ∗ sessRest) ⊢
      SessionStructureOwn m.Block rb0.x0 .full sdAfter := by
    refine Entails.trans ?_ hsessClose
    rw [pure_eq_emp hsd344, emp_sepConj]; exact Entails.rfl
  sep_rw [hsessBack]
  have hcl_eq :
      [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
       sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30,
       (sk31 &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes skBytes := by
    rw [hsk_eq]; rfl
  rw [← hsr_eq, hcl_eq, ← hlk_eq, ← hrk_eq, ← hck_eq]
  have hpack := pack_otr_ok (block := m.Block) (sretPtr := rb0.x8) (pqBuf := pqBuf)
    (pqCap := pqCap) (pqBs := pqBs) (skBytes := skBytes) (ckBytes := ckBytes) (pad7 := pad7)
    (srPk := srPk) (localPk := localPk) (remoteIk := remoteIk)
    (ckIdx := ckIdx) (prevCounter := sdAfter.previousCounter) (verByte := verByte)
    hsret200 hsk32 hck32 hpad7 hpqLe hpq63 hpqNe hpqBnd
  dsimp only at hpack
  sep_rw [hpack]
  exact Reaches.mono_pre (by sep_frame)
    (otr_some_epilogue_1ac m sdAfter otr reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 rEnd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hcode hsp_al hsp_bound hstack_req eEnd_sp (simdCsEq_v8_15 hsimdEnd)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) hpad8)

end LibsignalBinary.Proofs.Protocol.TripleRatchet6b
