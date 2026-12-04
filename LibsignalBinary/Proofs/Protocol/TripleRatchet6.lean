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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `OutgoingTripleRatchet::from_session_state` `+0x388` `200`-Byte Assembly Helpers (`Protocol.TripleRatchet6`, `P118`)

Proves `pack_otr_ok`, `otr_some_epilogue_1ac` (`+0x1ac .. +0x1c8`), `OtrStack388`, and
`step_388_to_418` (`+0x388 .. +0x418`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair IdentityKey ChainKey
  SenderChain OutgoingTripleRatchet)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt
  ChainKeyAt OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len8_expand list_len32_expand
  trunc8_zero zext64_trunc8 trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64 w64_off8)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (keyToBytes32_bytesToKey32
  OtrSavedStack reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_trunc32_w64 le16_lsr32_w64
  trunc8_lsr32_w64 trunc8_lsr48_w64 le16_lsr40_w64 trunc8_lsr16_lsr40_w64 trunc8_w32)

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

/-! ## 1. Session Framing, `32`-Byte Block Packers, & `+0x1ac` Epilogue -/

theorem session_prevCounter_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    ∃ rest : SepProp,
      (SessionStructureOwn block ptr .full sd ⊢
        ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
          ptsTo (ptr + 0x14c#64) .full (leBytes32 sd.previousCounter) ∗ rest) ∧
      (⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
          ptsTo (ptr + 0x14c#64) .full (leBytes32 sd.previousCounter) ∗ rest ⊢
        SessionStructureOwn block ptr .full sd) := by
  refine ⟨RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
    ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId, ?_, ?_⟩ <;> {
    dsimp only [SessionStructureOwn, ptsToU32]
    sep_frame
  }

theorem join_pts (p p2 : BitVec 64) (a b : List (BitVec 8))
    (hp : p + BitVec.ofNat 64 a.length = p2) (hb : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p .full a ∗ ptsTo p2 .full b) = ptsTo p .full (a ++ b) := by
  subst hp
  exact (ptsTo_append hb).symm

theorem clamp_lo_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b &&& 0xfffffff8#32)) =
      b &&& 0xf8#8 := by
  revert b; decide

theorem trunc8_lsr16_zext_lsr40 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 40)) >>> 16))) =
      b7 := by
  have h : BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 40)) >>> 16))) =
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) >>> 40) >>> 16)) := by
    generalize word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 = w
    bv_omega
  rw [h]; exact trunc8_lsr16_lsr40_w64 b0 b1 b2 b3 b4 b5 b6 b7 rest

private theorem join_block32_7_8_8_8_1 (base : BitVec 64)
    (a7 b8 c8 d8 e1 : List (BitVec 8))
    (ha : a7.length = 7) (hb : b8.length = 8) (hc : c8.length = 8)
    (hd : d8.length = 8) (he : e1.length = 1) :
    (ptsTo (base + 0x18#64) .full a7 ∗
      ptsTo (base + 0x1f#64) .full b8 ∗
      ptsTo (base + 0x27#64) .full c8 ∗
      ptsTo (base + 0x2f#64) .full d8 ∗
      ptsTo (base + 0x37#64) .full e1) ⊢
    ptsTo (base + 0x18#64) .full (a7 ++ (b8 ++ (c8 ++ (d8 ++ e1)))) := by
  rw [join_pts (base + 0x2f#64) (base + 0x37#64) d8 e1 (by rw [hd]; bv_omega) (by omega),
      join_pts (base + 0x27#64) (base + 0x2f#64) c8 _ (by rw [hc]; bv_omega) (by simp [hc, hd, he]),
      join_pts (base + 0x1f#64) (base + 0x27#64) b8 _ (by rw [hb]; bv_omega) (by simp [hb, hc, hd, he]),
      join_pts (base + 0x18#64) (base + 0x1f#64) a7 _ (by rw [ha]; bv_omega) (by simp [ha, hb, hc, hd, he])]
  exact Entails.rfl

private theorem join_sk_lo7 (base : BitVec 64)
    (a1 b4 c2 : List (BitVec 8)) (ha : a1.length = 1) (hb : b4.length = 4) (hc : c2.length = 2) :
    (ptsTo (base + 0x38#64) .full a1 ∗ ptsTo (base + 0x39#64) .full b4 ∗ ptsTo (base + 0x3d#64) .full c2) ⊢
    ptsTo (base + 0x38#64) .full (a1 ++ (b4 ++ c2)) := by
  rw [join_pts (base + 0x39#64) (base + 0x3d#64) b4 c2 (by rw [hb]; bv_omega) (by omega),
      join_pts (base + 0x38#64) (base + 0x39#64) a1 _ (by rw [ha]; bv_omega) (by simp [ha, hb, hc])]
  exact Entails.rfl

private theorem join_rk_lo6 (base : BitVec 64)
    (a4 b2 : List (BitVec 8)) (ha : a4.length = 4) (hb : b2.length = 2) :
    (ptsTo (base + 0x78#64) .full a4 ∗ ptsTo (base + 0x7c#64) .full b2) ⊢
    ptsTo (base + 0x78#64) .full (a4 ++ b2) := by
  rw [join_pts (base + 0x78#64) (base + 0x7c#64) a4 b2 (by rw [ha]; bv_omega) (by omega)]
  exact Entails.rfl

private theorem join_ck_hi12 (base : BitVec 64) (g2 h1 i8 j1 : List (BitVec 8))
    (hg : g2.length = 2) (hh : h1.length = 1) (hi : i8.length = 8) (hj : j1.length = 1) :
    (ptsTo (base + 0xac#64) .full g2 ∗ ptsTo (base + 0xae#64) .full h1 ∗
      ptsTo (base + 0xaf#64) .full i8 ∗ ptsTo (base + 0xb7#64) .full j1) ⊢
    ptsTo (base + 0xac#64) .full (g2 ++ (h1 ++ (i8 ++ j1))) := by
  rw [join_pts (base + 0xaf#64) (base + 0xb7#64) i8 j1 (by rw [hi]; bv_omega) (by omega),
      join_pts (base + 0xae#64) (base + 0xaf#64) h1 _ (by rw [hh]; bv_omega) (by simp [hh, hi, hj]),
      join_pts (base + 0xac#64) (base + 0xae#64) g2 _ (by rw [hg]; bv_omega) (by simp [hg, hh, hi, hj])]
  exact Entails.rfl

theorem pack_otr_ok {block : BitVec 64 → Nat → SepProp} {sretPtr pqBuf : BitVec 64}
    {pqCap : Nat} {pqBs skBytes ckBytes pad7 : List (BitVec 8)}
    {srPk localPk : PublicKey} {remoteIk : IdentityKey}
    {ckIdx prevCounter : BitVec 32} {verByte : BitVec 8}
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32) (hpad7 : pad7.length = 7)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    let otr : OutgoingTripleRatchet (List (BitVec 8)) :=
      ⟨sc.ratchetKey, sc.chainKey, prevCounter, pqBs, verByte, ⟨localPk⟩, remoteIk⟩
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
      ptsTo (sretPtr + 0x18#64) .full srPk.bytes.toList ∗
      ptsTo (sretPtr + 0x38#64) .full (clampScalarBytes skBytes) ∗
      ptsTo (sretPtr + 0x58#64) .full localPk.bytes.toList ∗
      ptsTo (sretPtr + 0x78#64) .full remoteIk.publicKey.bytes.toList ∗
      ptsTo (sretPtr + 0x98#64) .full ckBytes ∗
      ptsTo (sretPtr + 0xb8#64) .full (leBytes32 ckIdx ++ leBytes32 prevCounter) ∗
      ptsTo (sretPtr + 0xc0#64) .full [verByte] ∗
      ptsTo (sretPtr + 0xc1#64) .full pad7 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         block pqBuf pqCap)) ⊢
    OutgoingTripleRatchetResultOwn block sretPtr .full (.ok otr) := by
  intro sc otr
  have hp24 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hp64 : (sretPtr + 0x18#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp32a : (sretPtr + 0x18#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp32b : (sretPtr + 0x18#64 + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp32c : (sretPtr + 0x58#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp32d : (sretPtr + 0x78#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp36 : (sretPtr + 0x98#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  have hu32_pair : ptsTo (sretPtr + 0xb8#64) .full (leBytes32 ckIdx ++ leBytes32 prevCounter) =
      (ptsToU32 (sretPtr + 0xb8#64) .full ckIdx ∗
        ptsToU32 (sretPtr + 0xbc#64) .full prevCounter) := by
    dsimp only [ptsToU32]
    have hp := ptsTo_append (addr := sretPtr + 0xb8#64) (dq := .full)
      (bs1 := leBytes32 ckIdx) (bs2 := leBytes32 prevCounter) (by simp)
    rwa [show (leBytes32 ckIdx).length = 4 from rfl,
      show (sretPtr + 0xb8#64) + BitVec.ofNat 64 4 = sretPtr + 0xbc#64 by bv_omega] at hp
  rw [← ptsToU64_pair_eq sretPtr, hu32_pair,
    show ckBytes = keyToBytes32 (bytesToKey32 ckBytes) from (keyToBytes32_bytesToKey32 hck32).symm]
  dsimp only [OutgoingTripleRatchetResultOwn, OutgoingTripleRatchetOwn,
    KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨hsret200, hpad7⟩, emp_sepConj]
  have hvec : (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 pqBuf) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         block pqBuf pqCap)) ⊢
      RustVecU8Own block sretPtr .full pqBs := by
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [↓reduceIte]
    rw [pure_eq_emp ⟨hp24, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]
    simp only [BitVec.ofNat, OfNat.ofNat]
    sep_frame
  rw [pure_eq_emp hp64, emp_sepConj, pure_eq_emp hp32a, emp_sepConj,
    pure_eq_emp hp32b, emp_sepConj, pure_eq_emp hp32c, emp_sepConj,
    pure_eq_emp hp32d, emp_sepConj, pure_eq_emp hp36, emp_sepConj]
  dsimp only [otr, sc, List.Vector.toList]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hvec]
  sep_frame

set_option maxHeartbeats 240000 in
theorem otr_some_epilogue_1ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (b08 b10 b18 b20 b28 b30 b40 b48 b50 b5c b60 b64 b68 b70 b80 b84 b88 b90 b98
      ba0 ba8 bc0 bc8 bd0 bd4 bd8 be0 be8 bf0 b118 : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bound : 384 ≤ rb0.sp.toNat) (hstack_req : 384 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (hsimd : SimdCsEq rb0 rb)
    (l08 : b08.length = 4) (l10 : b10.length = 8) (l18 : b18.length = 8)
    (l20 : b20.length = 8) (l28 : b28.length = 8) (l30 : b30.length = 16)
    (l40 : b40.length = 8) (l48 : b48.length = 8) (l50 : b50.length = 8)
    (l5c : b5c.length = 4) (l60 : b60.length = 4) (l64 : b64.length = 4)
    (l68 : b68.length = 8) (l70 : b70.length = 16) (l80 : b80.length = 4)
    (l84 : b84.length = 2) (l88 : b88.length = 8) (l90 : b90.length = 1)
    (l98 : b98.length = 8) (la0 : ba0.length = 8) (la8 : ba8.length = 1)
    (lc0 : bc0.length = 8) (lc8 : bc8.length = 2) (ld0 : bd0.length = 4)
    (ld4 : bd4.length = 2) (ld8 : bd8.length = 8) (le0 : be0.length = 1)
    (le8 : be8.length = 8) (lf0 : bf0.length = 2) (l118 : b118.length = 8) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x1ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 8 ∗
        ptsTo (sp + 0x08#64) .full b08 ∗ ptsToUninit (sp + 0x0c#64) 4 ∗
        ptsTo (sp + 0x10#64) .full b10 ∗ ptsTo (sp + 0x18#64) .full b18 ∗
        ptsTo (sp + 0x20#64) .full b20 ∗ ptsTo (sp + 0x28#64) .full b28 ∗
        ptsTo (sp + 0x30#64) .full b30 ∗ ptsTo (sp + 0x40#64) .full b40 ∗
        ptsTo (sp + 0x48#64) .full b48 ∗ ptsTo (sp + 0x50#64) .full b50 ∗
        ptsToUninit (sp + 0x58#64) 4 ∗ ptsTo (sp + 0x5c#64) .full b5c ∗
        ptsTo (sp + 0x60#64) .full b60 ∗ ptsTo (sp + 0x64#64) .full b64 ∗
        ptsTo (sp + 0x68#64) .full b68 ∗ ptsTo (sp + 0x70#64) .full b70 ∗
        ptsTo (sp + 0x80#64) .full b80 ∗ ptsTo (sp + 0x84#64) .full b84 ∗
        ptsToUninit (sp + 0x86#64) 2 ∗ ptsTo (sp + 0x88#64) .full b88 ∗
        ptsTo (sp + 0x90#64) .full b90 ∗ ptsToUninit (sp + 0x91#64) 7 ∗
        ptsTo (sp + 0x98#64) .full b98 ∗ ptsTo (sp + 0xa0#64) .full ba0 ∗
        ptsTo (sp + 0xa8#64) .full ba8 ∗ ptsToUninit (sp + 0xa9#64) 7 ∗
        ptsToUninit (sp + 0xb0#64) 16 ∗ ptsTo (sp + 0xc0#64) .full bc0 ∗
        ptsTo (sp + 0xc8#64) .full bc8 ∗ ptsToUninit (sp + 0xca#64) 6 ∗
        ptsTo (sp + 0xd0#64) .full bd0 ∗ ptsTo (sp + 0xd4#64) .full bd4 ∗
        ptsToUninit (sp + 0xd6#64) 2 ∗ ptsTo (sp + 0xd8#64) .full bd8 ∗
        ptsTo (sp + 0xe0#64) .full be0 ∗ ptsToUninit (sp + 0xe1#64) 7 ∗
        ptsTo (sp + 0xe8#64) .full be8 ∗ ptsTo (sp + 0xf0#64) .full bf0 ∗
        ptsToUninit (sp + 0xf2#64) 38 ∗ ptsTo (sp + 0x118#64) .full b118 ∗
        OtrSavedStack sp rb0 ∗
        OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.ok otr) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.ok otr) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp
  have hr : rb = { rb with sp := sp } := by
    cases rb; dsimp only at e_sp ⊢; rw [e_sp]
  rw [hr]
  refine reaches_forget_ptsTo (sp + 0x118#64) 8 (by sep_frame; exact Entails.rfl) l118 ?_
  merge_uninit_at (sp + 0xf2#64) (sp + 0x118#64) 38 8
  refine reaches_forget_ptsTo_merge (sp + 0xf0#64) (sp + 0xf2#64) 2 46 (by bv_omega) (by decide) lf0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0xe8#64) (sp + 0xf0#64) 8 48 (by bv_omega) (by decide) le8 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0xe1#64) (sp + 0xe8#64) 7 56
  refine reaches_forget_ptsTo_merge (sp + 0xe0#64) (sp + 0xe1#64) 1 63 (by bv_omega) (by decide) le0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0xd8#64) (sp + 0xe0#64) 8 64 (by bv_omega) (by decide) ld8 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0xd6#64) (sp + 0xd8#64) 2 72
  refine reaches_forget_ptsTo_merge (sp + 0xd4#64) (sp + 0xd6#64) 2 74 (by bv_omega) (by decide) ld4 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0xd0#64) (sp + 0xd4#64) 4 76 (by bv_omega) (by decide) ld0 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0xca#64) (sp + 0xd0#64) 6 80
  refine reaches_forget_ptsTo_merge (sp + 0xc8#64) (sp + 0xca#64) 2 86 (by bv_omega) (by decide) lc8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0xc0#64) (sp + 0xc8#64) 8 88 (by bv_omega) (by decide) lc0 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0xb0#64) (sp + 0xc0#64) 16 96
  merge_uninit_at (sp + 0xa9#64) (sp + 0xb0#64) 7 112
  refine reaches_forget_ptsTo_merge (sp + 0xa8#64) (sp + 0xa9#64) 1 119 (by bv_omega) (by decide) la8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0xa0#64) (sp + 0xa8#64) 8 120 (by bv_omega) (by decide) la0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x98#64) (sp + 0xa0#64) 8 128 (by bv_omega) (by decide) l98 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0x91#64) (sp + 0x98#64) 7 136
  refine reaches_forget_ptsTo_merge (sp + 0x90#64) (sp + 0x91#64) 1 143 (by bv_omega) (by decide) l90 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x88#64) (sp + 0x90#64) 8 144 (by bv_omega) (by decide) l88 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0x86#64) (sp + 0x88#64) 2 152
  refine reaches_forget_ptsTo_merge (sp + 0x84#64) (sp + 0x86#64) 2 154 (by bv_omega) (by decide) l84 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x80#64) (sp + 0x84#64) 4 156 (by bv_omega) (by decide) l80 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x70#64) (sp + 0x80#64) 16 160 (by bv_omega) (by decide) l70 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x68#64) (sp + 0x70#64) 8 176 (by bv_omega) (by decide) l68 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x64#64) (sp + 0x68#64) 4 184 (by bv_omega) (by decide) l64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x60#64) (sp + 0x64#64) 4 188 (by bv_omega) (by decide) l60 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x5c#64) (sp + 0x60#64) 4 192 (by bv_omega) (by decide) l5c (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0x58#64) (sp + 0x5c#64) 4 196
  refine reaches_forget_ptsTo_merge (sp + 0x50#64) (sp + 0x58#64) 8 200 (by bv_omega) (by decide) l50 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x48#64) (sp + 0x50#64) 8 208 (by bv_omega) (by decide) l48 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x40#64) (sp + 0x48#64) 8 216 (by bv_omega) (by decide) l40 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x30#64) (sp + 0x40#64) 16 224 (by bv_omega) (by decide) l30 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x28#64) (sp + 0x30#64) 8 240 (by bv_omega) (by decide) l28 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x20#64) (sp + 0x28#64) 8 248 (by bv_omega) (by decide) l20 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x18#64) (sp + 0x20#64) 8 256 (by bv_omega) (by decide) l18 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_merge (sp + 0x10#64) (sp + 0x18#64) 8 264 (by bv_omega) (by decide) l10 (by sep_frame; exact Entails.rfl) ?_
  merge_uninit_at (sp + 0x0c#64) (sp + 0x10#64) 4 272
  refine reaches_forget_ptsTo_merge (sp + 0x08#64) (sp + 0x0c#64) 4 276 (by bv_omega) (by decide) l08 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 8 280 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [OtrSavedStack, sp]
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd
  sym_ret
  sym_pack_post [physAvail, slotsAvail]

/-! ## 2. Post-`drop_glue` `200`-Byte Assembly (`+0x388 .. +0x4b8 -> +0x1ac`) -/

@[expose] def OtrStack388 (sp : BitVec 64) (sr sk lk ck rk pad8 : List (BitVec 8))
    (pqBuf : BitVec 64) (pqLen pqCap : Nat) (ckIdx : BitVec 32)
    (verByte pad9f : BitVec 8) : SepProp :=
  ptsToUninit sp 8 ∗
  ptsTo (sp + 0x08#64) .full [((sk.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
  ptsToUninit (sp + 0x0c#64) 4 ∗
  ptsTo (sp + 0x10#64) .full ((lk.drop 13 |>.take 2) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x18#64) .full ((lk.drop 7 |>.take 1) ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
  ptsTo (sp + 0x20#64) .full ((lk.take 7) ++ [0#8]) ∗
  ptsTo (sp + 0x28#64) .full (lk.drop 7 |>.take 8) ∗
  ptsTo (sp + 0x30#64) .full (rk.drop 6 |>.take 16) ∗
  ptsTo (sp + 0x40#64) .full (lk.drop 15 |>.take 8) ∗
  ptsTo (sp + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
  ptsTo (sp + 0x50#64) .full (ck.drop 4 |>.take 8) ∗
  ptsToUninit (sp + 0x58#64) 4 ∗
  ptsTo (sp + 0x5c#64) .full (ck.take 4) ∗
  ptsTo (sp + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
  ptsTo (sp + 0x64#64) .full (leBytes32 ckIdx) ∗
  ptsTo (sp + 0x68#64) .full (ck.drop 15 |>.take 8) ∗
  ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
  ptsTo (sp + 0x80#64) .full (sk.drop 1 |>.take 4) ∗
  ptsTo (sp + 0x84#64) .full (sk.drop 5 |>.take 2) ∗
  ptsToUninit (sp + 0x86#64) 2 ∗
  ptsTo (sp + 0x88#64) .full (sr.drop 23 |>.take 8) ∗
  ptsTo (sp + 0x90#64) .full (sr.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0x91#64) 7 ∗
  ptsTo (sp + 0x98#64) .full ((sr.take 7) ++ [pad9f]) ∗
  ptsTo (sp + 0xa0#64) .full (lk.drop 23 |>.take 8) ∗
  ptsTo (sp + 0xa8#64) .full (lk.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0xa9#64) 7 ∗
  ptsToUninit (sp + 0xb0#64) 16 ∗
  ptsTo (sp + 0xc0#64) .full (rk.drop 22 |>.take 8) ∗
  ptsTo (sp + 0xc8#64) .full (rk.drop 30 |>.take 2) ∗
  ptsToUninit (sp + 0xca#64) 6 ∗
  ptsTo (sp + 0xd0#64) .full (rk.take 4) ∗
  ptsTo (sp + 0xd4#64) .full (rk.drop 4 |>.take 2) ∗
  ptsToUninit (sp + 0xd6#64) 2 ∗
  ptsTo (sp + 0xd8#64) .full (ck.drop 23 |>.take 8) ∗
  ptsTo (sp + 0xe0#64) .full (ck.drop 31 |>.take 1) ∗
  ptsToUninit (sp + 0xe1#64) 7 ∗
  ptsToUninit (sp + 0xe8#64) 48 ∗
  ptsTo (sp + 0x118#64) .full pad8

private theorem step_388_to_3c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (reqStack : Nat)
    (sr0 sr1 sr2 sr3 sr4 sr5 sr6
      lk0 lk1 lk2 lk3 lk4 lk5 lk6
      ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      pad9f u0 u1 u2 u3 u4 u5 u6 : BitVec 8)
    (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bound : 384 ≤ rb0.sp.toNat)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8)
    (e_21 : rb.x21 = (word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40)
    (hk : ∀ r3c0 : MachineRegs,
      r3c0.sp = rb0.sp - 384#64 → r3c0.x29 = rb0.sp - 384#64 + 0x120#64 →
      r3c0.x19 = rb0.x8 → r3c0.x20 = rb.x20 →
      r3c0.x8 = BitVec.zeroExtend 64
        (BitVec.truncate 32 ((word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40) >>> 16) →
      r3c0.x9 = BitVec.zeroExtend 64 (word32OfBytesLE [sr3, sr4, sr5, sr6, pad9f] 0) →
      r3c0.x10 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 →
      r3c0.x22 = rb.x22 → r3c0.x23 = rb.x23 → r3c0.x24 = rb.x24 →
      r3c0.x25 = rb.x25 → r3c0.x26 = rb.x26 → r3c0.x27 = rb.x27 → r3c0.x28 = rb.x28 →
      r3c0.simd = rb.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x3c0#64)
        (ctx ∗ regsOwn r3c0 ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
          ptsTo (rb0.sp - 384#64 + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (rb0.sp - 384#64 + 0xc8#64) .full [rk30, rk31] ∗ ptsTo (rb0.sp - 384#64 + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (rb0.sp - 384#64 + 0xd4#64) .full [rk4, rk5] ∗ ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗ ptsToUninit (rb0.sp - 384#64 + 0xf2#64) 38 ∗
          ptsTo (rb0.x8 + 0x18#64) .full [sr0, sr1, sr2, sr3, u4, u5, u6] ∗ ptsToUninit (rb0.x8 + 0x1f#64) 89 ∗
          ptsTo (rb0.x8 + 0x78#64) .full [rk0, rk1, rk2, rk3, rk4, rk5] ∗ ptsToUninit (rb0.x8 + 0x7e#64) 46 ∗
          ptsTo (rb0.x8 + 0xac#64) .full [ck20, ck21] ∗ ptsToUninit (rb0.x8 + 0xae#64) 19 ∗ dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x388#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
        ptsTo (rb0.sp - 384#64 + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (rb0.sp - 384#64 + 0xc8#64) .full [rk30, rk31] ∗ ptsTo (rb0.sp - 384#64 + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗
        ptsTo (rb0.sp - 384#64 + 0xd4#64) .full [rk4, rk5] ∗ ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 48 ∗
        ptsTo (rb0.x8 + 0x18#64) .full [u0, u1, u2, u3, u4, u5, u6] ∗ ptsToUninit (rb0.x8 + 0x1f#64) 162 ∗ dead)
      post := by
  have hr : rb =
      { rb with
        sp := rb0.sp - 384#64
        x29 := rb0.sp - 384#64 + 0x120#64
        x19 := rb0.x8
        x21 := (word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_21 ⊢
    rw [e_sp, e_29, e_19, e_21]
  rw [hr]
  sym_steps to 0x3c0
  conv in (ptsTo (rb0.x8 + 0x18#64) .full _) =>
    arg 3
    (conv => arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [trunc32_zext64, le32_w32])
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    trunc16_zext64, le16_w16, le32_w32, le64_w64, le16_lsr40_w64]
  sep_rw [join_rk_lo6 rb0.x8 [rk0, rk1, rk2, rk3] [rk4, rk5] rfl rfl]
  dsimp only [List.cons_append, List.nil_append]
  sym_bind_regs r3c0
  exact Reaches.mono_pre (by sep_frame)
    (hk r3c0 rfl rfl rfl rfl
      (by dsimp only [r3c0]; generalize word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0 = w; bv_omega)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private def OtrDead388a (rest : SepProp) : SepProp := rest

set_option maxHeartbeats 240000 in
theorem step_388_to_418 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (reqStack pqLen pqCap : Nat) (pqBuf : BitVec 64)
    (sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
      sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
      sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk31 lk0 lk1 lk2 lk3 lk4 lk5 lk6
      ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      pad9f u0 u1 u2 u3 u4 u5 u6 : BitVec 8)
    (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8)
    (e_21 : rb.x21 = (word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40)
    (e_22 : rb.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sk0) &&& 0xfffffff8#32))
    (e_23 : rb.x23 = word64OfBytesLE [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0)
    (e_24 : rb.x24 = word64OfBytesLE [sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0)
    (hk : ∀ rMid : MachineRegs,
      rMid.sp = rb0.sp - 384#64 → rMid.x29 = rb0.sp - 384#64 + 0x120#64 →
      rMid.x19 = rb0.x8 → rMid.x20 = rb.x20 →
      rMid.x9 = BitVec.zeroExtend 64 (word32OfBytesLE [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] 0) →
      rMid.x10 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 →
      rMid.x25 = rb.x25 → rMid.x26 = rb.x26 → rMid.x27 = rb.x27 → rMid.x28 = rb.x28 →
      rMid.simd = rb.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x418#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsTo (rb0.sp - 384#64 + 0x08#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
          ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
          ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
          ptsTo (rb0.sp - 384#64 + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗ ptsTo (rb0.sp - 384#64 + 0x84#64) .full [sk5, sk6] ∗
          ptsTo (rb0.sp - 384#64 + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗ ptsTo (rb0.sp - 384#64 + 0x90#64) .full [sr31] ∗
          ptsTo (rb0.sp - 384#64 + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
          ptsTo (rb0.sp - 384#64 + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗ ptsTo (rb0.sp - 384#64 + 0xc8#64) .full [rk30, rk31] ∗
          ptsTo (rb0.sp - 384#64 + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗ ptsTo (rb0.sp - 384#64 + 0xd4#64) .full [rk4, rk5] ∗
          ptsTo (rb0.sp - 384#64 + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗ ptsTo (rb0.sp - 384#64 + 0xe0#64) .full [ck31] ∗
          ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (rb0.sp - 384#64 + 0xf0#64) .full [rk30, rk31] ∗
          ptsToUninit (rb0.sp - 384#64 + 0xf2#64) 38 ∗
          ptsTo rb0.x8 .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
          ptsTo (rb0.x8 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
          ptsTo (rb0.x8 + 0x18#64) .full
            [sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
             sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] ∗
          ptsTo (rb0.x8 + 0x38#64) .full [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6] ∗
          ptsToUninit (rb0.x8 + 0x3f#64) 57 ∗
          ptsTo (rb0.x8 + 0x78#64) .full [rk0, rk1, rk2, rk3, rk4, rk5] ∗
          ptsToUninit (rb0.x8 + 0x7e#64) 46 ∗
          ptsTo (rb0.x8 + 0xac#64) .full [ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
          ptsToUninit (rb0.x8 + 0xb8#64) 9 ∗
          dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x388#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsTo (rb0.sp - 384#64 + 0x08#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x20#64) .full [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] ∗
        ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf) ∗
        ptsTo (rb0.sp - 384#64 + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsTo (rb0.sp - 384#64 + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗ ptsTo (rb0.sp - 384#64 + 0x84#64) .full [sk5, sk6] ∗
        ptsTo (rb0.sp - 384#64 + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗ ptsTo (rb0.sp - 384#64 + 0x90#64) .full [sr31] ∗
        ptsTo (rb0.sp - 384#64 + 0x98#64) .full [sr0, sr1, sr2, sr3, sr4, sr5, sr6, pad9f] ∗
        ptsTo (rb0.sp - 384#64 + 0xc0#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗ ptsTo (rb0.sp - 384#64 + 0xc8#64) .full [rk30, rk31] ∗
        ptsTo (rb0.sp - 384#64 + 0xd0#64) .full [rk0, rk1, rk2, rk3] ∗ ptsTo (rb0.sp - 384#64 + 0xd4#64) .full [rk4, rk5] ∗
        ptsTo (rb0.sp - 384#64 + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗ ptsTo (rb0.sp - 384#64 + 0xe0#64) .full [ck31] ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 48 ∗ ptsToUninit rb0.x8 24 ∗
        ptsTo (rb0.x8 + 0x18#64) .full [u0, u1, u2, u3, u4, u5, u6] ∗ ptsToUninit (rb0.x8 + 0x1f#64) 162 ∗ dead)
      post := by
  let deadA : SepProp :=
    ptsTo (rb0.sp - 384#64 + 0x08#64) .full [(sk31 &&& 0x7f#8) ||| 0x40#8, 0#8, 0#8, 0#8] ∗
    ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
    ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf) ∗
    ptsTo (rb0.sp - 384#64 + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
    ptsTo (rb0.sp - 384#64 + 0x80#64) .full [sk1, sk2, sk3, sk4] ∗
    ptsTo (rb0.sp - 384#64 + 0x84#64) .full [sk5, sk6] ∗
    ptsTo (rb0.sp - 384#64 + 0x88#64) .full [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] ∗
    ptsTo (rb0.sp - 384#64 + 0x90#64) .full [sr31] ∗
    ptsTo (rb0.sp - 384#64 + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗
    ptsTo (rb0.sp - 384#64 + 0xe0#64) .full [ck31] ∗ ptsToUninit rb0.x8 24 ∗ dead
  refine Reaches.mono_pre (by dsimp only [OtrDead388a, deadA]; sep_frame)
    (step_388_to_3c0 rb0 rb reqStack sr0 sr1 sr2 sr3 sr4 sr5 sr6 lk0 lk1 lk2 lk3 lk4 lk5 lk6
      ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      pad9f u0 u1 u2 u3 u4 u5 u6 (OtrDead388a deadA) post hcode hsp_al hsp_bound
      e_sp e_29 e_19 e_21
      fun r3c0 a_sp a_29 a_19 a_20 a_8 a_9 a_10 a_22 a_23 a_24 a_25 a_26 a_27 a_28 a_simd => ?_)
  dsimp only [OtrDead388a, deadA]
  have hr3c0 : r3c0 =
      { r3c0 with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64, x19 := rb0.x8
        x8 := BitVec.zeroExtend 64
          (BitVec.truncate 32 ((word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) >>> 40) >>> 16)
        x9 := BitVec.zeroExtend 64 (word32OfBytesLE [sr3, sr4, sr5, sr6, pad9f] 0)
        x22 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sk0) &&& 0xfffffff8#32)
        x23 := word64OfBytesLE [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0
        x24 := word64OfBytesLE [sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] 0 } := by
    have a22' := a_22.trans e_22; have a23' := a_23.trans e_23; have a24' := a_24.trans e_24
    cases r3c0; dsimp only at a_sp a_29 a_19 a_8 a_9 a22' a23' a24' ⊢
    rw [a_sp, a_29, a_19, a_8, a_9, a22', a23', a24']
  rw [hr3c0]
  sym_steps to 0x418
  conv in (ptsTo (rb0.x8 + 0x18#64) .full _) =>
    arg 3
    (conv => arg 3; simp only [trunc32_zext64, le32_w32])
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    zext64_trunc8, trunc16_zext64, le16_w16, le32_w32, le64_w64,
    trunc8_lsr16_lsr40_w64, clamp_lo_zext32]
  sep_rw [join_block32_7_8_8_8_1 rb0.x8 [sr0, sr1, sr2, sr3, sr4, sr5, sr6]
    [sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14]
    [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22]
    [sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30] [sr31] rfl rfl rfl rfl rfl]
  sep_rw [join_sk_lo7 rb0.x8 [sk0 &&& 0xf8#8] [sk1, sk2, sk3, sk4] [sk5, sk6] rfl rfl rfl]
  sep_rw [join_ck_hi12 rb0.x8 [ck20, ck21] [ck22]
    [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] [ck31] rfl rfl rfl rfl]
  have hp70 : (ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf) ∗
      ptsTo (rb0.sp - 384#64 + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap))) =
      ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) := by
    simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (rb0.sp - 384#64 + 0x70#64) pqBuf (BitVec.ofNat 64 pqCap)
  sep_rw [Entails.of_eq hp70]
  dsimp only [List.cons_append, List.nil_append]
  sym_bind_regs rMid
  exact Reaches.mono_pre (by sep_frame)
    (hk rMid rfl rfl rfl a_20 rfl a_10 a_25 a_26 a_27 a_28 a_simd)

end LibsignalBinary.Proofs.Protocol.TripleRatchet6
