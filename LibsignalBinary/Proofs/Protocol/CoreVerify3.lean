/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve

/-!
# `P002` `IdentityKeyPair::try_from` Post-Loop Key Validation (`Protocol.CoreVerify3`)

Proves post-decode `PublicKey::try_from` + `PrivateKey` 32-byte scalar clamping validation
(`+0x158..+0x22c`, `+0x2a4..+0x2e8`), loop exit (`+0x2b8`), and empty-slice fast path (`+0x144`)
for `IdentityKeyPair::try_from` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey PublicKey SignalProtocolError)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt PrivateKeyAt PublicKeyAt RustVecU8Own speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (prostDecodeSubStack ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdentityKeyPairResultOwn IdkpFieldsStackOwn IdkpPost IdkpSavedArea
  IdkpSavedRegsBase IdkpSavedRegsX24 deserializePrivateKey identityKeyPairTryFromAtom
  idkpSavedRegsBase_step idkpSavedRegsX24_after_call idkpSavedRegsX24_step
  idkp_free_priv_at_30c idkp_free_pub_at_2fc idkp_off_eq
  idkp_reaches_forget idkp_reaches_mat idkp_spe_err_at_2ec
  idkp_sub224_align16 idkp_sub224_bound idkp_uninit_split
  ofNat64_eq_zero_iff reaches_perm_from_2nd tryFromIdentityKeyPair
)

attribute [local simp]
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

attribute [local irreducible] prostDecodeSubStack IdentityKeyPairResultOwn

/-! ## 1. Pure & Spatial Helpers for Key Validation -/

private def VecBufSliceOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) : SepProp :=
  ptsTo ptr .full v ∗
  (if cap = 0 then emp
   else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)

private theorem vecBufSlice_of_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    emp ⊢ VecBufSliceOwn block ptr 0 [] := by
  dsimp only [VecBufSliceOwn]; simp only [↓reduceIte, ptsTo_nil]; sep_perm

private theorem vecBufSlice_of_rustVec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) (hle : v.length ≤ cap) :
    (if cap = 0 then emp else ptsTo ptr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap else emp)) ⊢
    VecBufSliceOwn block ptr cap v := by
  dsimp only [VecBufSliceOwn]
  by_cases hc : cap = 0
  · subst hc
    have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; exact Entails.rfl

private theorem vecBufSlice_clear (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    VecBufSliceOwn block ptr cap v ⊢
      |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [VecBufSliceOwn]
  by_cases hc : cap = 0
  · subst hc
    have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; refine Entails.trans ?_ (bupd_intro _); sep_perm
  · simp only [hc, ↓reduceIte]
    have hm : (ptsToUninit ptr v.length ∗
        ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢ ptsToUninit ptr cap := by
      have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block ptr cap) hm)

private theorem reaches_clear_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest F : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64)
    (hextract : rest ⊢ VecBufSliceOwn block ptr cap v ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (vecBufSlice_clear block ptr cap v hle hbd))
    (bupd_frame_r _ F)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
      (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)) hk

private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
private theorem le16_w16 (b0 b1 : BitVec 8) (r : List (BitVec 8)) : leBytes16 (word16OfBytesLE (b0 :: b1 :: r) 0) = [b0, b1] := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: r) (off := 0) (by simp)
private theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (r : List (BitVec 8)) : leBytes32 (word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: r) 0) = [b0, b1, b2, b3] := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: r) (off := 0) (by simp)
private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (r : List (BitVec 8)) : leBytes64 (word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r) 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r) (off := 0) (by simp)
private theorem le128_w128 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (r : List (BitVec 8)) : leBytes128 (word128OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: r) 0) = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: r) (off := 0) (by simp)
private theorem w32_off4 (a0 a1 a2 a3 : BitVec 8) (r : List (BitVec 8)) : word32OfBytesLE (a0 :: a1 :: a2 :: a3 :: r) 4 = word32OfBytesLE r 0 := rfl
private theorem w64_off8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (r : List (BitVec 8)) : word64OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r) 8 = word64OfBytesLE r 0 := rfl
private theorem w128_off16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : BitVec 8) (r : List (BitVec 8)) : word128OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r) 16 = word128OfBytesLE r 0 := rfl
private theorem clamp_lo_eval (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) = b &&& 0xf8#8 := by revert b; decide
private theorem clamp_hi_eval (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) ||| BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) = (b &&& 0x7f#8) ||| 0x40#8 := by revert b; decide
local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (AtomSep.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv => arg 3; dsimp only [AtomSep.Pure.readSlice, List.drop, List.take]; (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8, w32_off4, w64_off8, w128_off16, AtomSep.Pure.leBytes128_append, le16_w16, le32_w32, le64_w64, le128_w128, clamp_lo_eval, clamp_hi_eval, List.cons_append, List.nil_append]))
    dsimp only [AtomSep.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append]))

private theorem list_len24_expand {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

private theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem list_len1_expand {bs : List (BitVec 8)} (h : bs.length = 1) :
    ∃ b0, bs = [b0] := by
  rcases bs with _ | ⟨b0, _ | _⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, rfl⟩

private theorem uninit72_split_ok (p : BitVec 64) (hbd : p.toNat + 72 ≤ 2 ^ 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 32 ∗
       ptsToUninit (p + 33#64) 32 ∗ ptsToUninit (p + 65#64) 7) := by
  have h0 : ptsToUninit p 72 = ptsToUninit (p + 0#64) (72 - 0) := by rw [BitVec.add_zero]
  rw [h0,
    idkp_uninit_split p 0 1 72 (by omega) hbd,
    idkp_uninit_split p 1 32 72 (by omega) hbd,
    idkp_uninit_split p 33 32 72 (by omega) hbd, BitVec.add_zero]

private theorem pubKeyDeser_exhaustive (bs : List (BitVec 8)) :
    PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
    (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
    (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) ∨
    (∃ pk, PublicKey.deserialize bs = .ok pk) := by
  unfold PublicKey.deserialize
  cases bs with
  | nil => exact Or.inl rfl
  | cons t rest =>
    dsimp only
    by_cases ht : t ≠ CryptoGames.LibsignalSession.djbType
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      by_cases h32 : 32 ≤ rest.length <;> simp [h32]

/-! ## 2. Post-Loop Key Validation (`+0x158`), Loop Exit (`+0x2b8`), & Empty Path (`+0x144`) -/

section Validation

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physMin slotsMin stackCap : Nat) (rb : MachineRegs)

set_option maxHeartbeats 400000 in
private theorem idkp_ok_tail_at_1d4 {r : MachineRegs} (pubPtr privPtr : BitVec 64)
    (pubCap privCap : Nat) (st : IdentityKeyPairStructure) (pk : PublicKey)
    (oz p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
     oa9 oa10 oa11 oa12 oa13 oa14 oa31 : BitVec 8)
    (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hlePub : st.publicKey.length ≤ pubCap) (hcPub63 : pubCap < 2 ^ 63)
    (hpPubNe : pubPtr ≠ 0#64) (hbdPub : pubPtr.toNat + pubCap ≤ 2 ^ 64)
    (hp32 : st.privateKey.length = 32) (hlePriv : st.privateKey.length ≤ privCap)
    (hcPriv63 : privCap < 2 ^ 63) (hpPrivNe : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpk_eq : pk.bytes.toList =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : IdkpSavedRegsBase rb r)
    (hx8 : r.x8 = BitVec.zeroExtend 64 (word16OfBytesLE [p13, p14] 0))
    (hx10 : r.x10 = BitVec.zeroExtend 64 (word32OfBytesLE [p9, p10, p11, p12] 0))
    (hx12 : r.x12 = BitVec.zeroExtend 64 p31)
    (hx20 : r.x20 = pubPtr) (hx22 : r.x22 = BitVec.ofNat 64 pubCap)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x1d4#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        VecBufSliceOwn m.Block pubPtr pubCap st.publicKey ∗
        VecBufSliceOwn m.Block privPtr privCap st.privateKey ∗
        ptsTo rb.x8 .full [oz] ∗
        ptsTo (rb.x8 + 1#64) .full
          [p0, p1, p2, p3, p4, p5, p6, p7, p8, oa9, oa10, oa11, oa12, oa13, oa14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, oa31] ∗
        ptsToUninit (rb.x8 + 33#64) 32 ∗ ptsToUninit (rb.x8 + 65#64) 7 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs
        (.ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar ⟨st.privateKey, hp32⟩⟩))
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  rcases list_len32_expand hp32 with
    ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
     s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, hsk_eq⟩
  have hpriv_bd32 : privPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  dsimp only [VecBufSliceOwn]
  conv in (ptsTo privPtr .full st.privateKey) => rw [hsk_eq]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := BitVec.zeroExtend 64 (word16OfBytesLE [p13, p14] 0),
      x10 := BitVec.zeroExtend 64 (word32OfBytesLE [p9, p10, p11, p12] 0),
      x12 := BitVec.zeroExtend 64 p31,
      x19 := rb.x8, x20 := pubPtr, x21 := BitVec.ofNat 64 privCap,
      x22 := BitVec.ofNat 64 pubCap, x23 := privPtr,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx8 hx10 hx12 hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r
    subst hx8 hx10 hx12 hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r; rfl]
  refine idkp_reaches_mat (rb.x8 + 65#64) 7 (by sep_frame; exact Entails.rfl) fun pad7Out hpad7Out => ?_
  refine idkp_reaches_mat (rb.x8 + 33#64) 32 (by sep_frame; exact Entails.rfl) fun outPriv houtPriv => ?_
  rcases list_len32_expand houtPriv with
    ⟨ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15,
     ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩
  sym_chunk_steps (latch := false) to 0x1e0; norm_slice
  sym_chunk_steps (latch := false) to 0x1f0; norm_slice
  sym_chunk_steps (latch := false) to 0x1f4; norm_slice
  sym_chunk_steps (latch := false) to 0x200; norm_slice
  sym_chunk_steps (latch := false) to 0x20c; norm_slice
  sym_chunk_steps (latch := false) to 0x214; norm_slice
  sym_chunk_steps (latch := false) to 0x218; norm_slice
  sym_chunk_steps (latch := false) to 0x21c; norm_slice
  sym_chunk_steps (latch := false) to 0x220; norm_slice
  sym_chunk_steps (latch := false) to 0x224; norm_slice
  sym_chunk_steps (latch := false) to 0x228
  let clamped := [s0 &&& 0xf8#8, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30,
    (s31 &&& 0x7f#8) ||| 0x40#8]
  have hsk_cl : (CryptoGames.Ratchet.clampScalar ⟨st.privateKey, hp32⟩).toList = clamped := by
    generalize st.privateKey = privBs at hp32 hsk_eq
    subst hsk_eq; rfl
  have hout_pack :
      (ptsTo rb.x8 .full [0#8] ∗
       ptsTo (rb.x8 + 1#64) .full
         [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
          p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗
       ptsTo (rb.x8 + 33#64) .full clamped ∗
       ptsTo (rb.x8 + 65#64) .full pad7Out) ⊢
      IdentityKeyPairResultOwn m.Block rb.x8
        (.ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar ⟨st.privateKey, hp32⟩⟩)) := by
    rw [← hpk_eq, ← hsk_cl, show rb.x8 + 33#64 = rb.x8 + 1#64 + 32#64 by bv_omega]
    unfold IdentityKeyPairResultOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
    dsimp only [ptsToU8]
    refine Entails.trans ?_ (sepExists_intro _ pad7Out)
    refine pure_sepConj_intro_left ⟨hsret_bd, hpad7Out⟩ ?_
    sep_cancel; all_goals bv_omega
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _ (by
    sep_rw [hout_pack]; exact Entails.rfl))) ?_
  conv in (ptsTo privPtr .full _) => rw [← hsk_eq]
  refine reaches_clear_slice m.Block pubPtr pubCap st.publicKey hlePub hbdPub
    (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
  refine reaches_clear_slice m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
  let resOk : Except SignalProtocolError (IdentityKey × PrivateKey) :=
    .ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar ⟨st.privateKey, hp32⟩⟩)
  by_cases hcPub : pubCap = 0
  · subst hcPub; simp only [↓reduceIte]; sym_branch hcbnz; sym_steps to 0x30c
    apply reaches_perm_from_2nd
    · exact idkp_free_priv_at_30c m slicePtr dqSlice bs physMin slotsMin stackCap rb
        privPtr privCap resOk paCur saCur hsp hsp_cap hstack_sub
        hcPriv63 hpPrivNe hpa_min hsa_min hpl hcore hrt hm (idkpSavedRegsBase_step hs) rfl rfl
    · sep_frame
  · simp only [hcPub, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 pubCap != 0#64) = true := by
      rw [bne_iff_ne]; intro hz; exact hcPub ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hz))
    sym_branch hcbnz
    apply reaches_perm_from_2nd
    · exact idkp_free_pub_at_2fc m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap resOk paCur saCur hsp hsp_cap hstack_sub
        hcPub hpPubNe hcPriv63 hpPrivNe hpa_min hsa_min hpl hcore hrt hm
        (idkpSavedRegsBase_step hs) rfl rfl rfl rfl
    · sep_frame

set_option maxHeartbeats 400000 in
private theorem idkp_validate_at_158 {r : MachineRegs} (pubPtr privPtr : BitVec 64)
    (pubCap privCap : Nat) (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hdec_bs : IdentityKeyPairStructure.decode bs = some st)
    (hlePub : st.publicKey.length ≤ pubCap) (hcPub63 : pubCap < 2 ^ 63)
    (hpPubNe : pubPtr ≠ 0#64) (hbdPub : pubPtr.toNat + pubCap ≤ 2 ^ 64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv63 : privCap < 2 ^ 63)
    (hpPrivNe : privPtr ≠ 0#64) (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hs : IdkpSavedRegsX24 rb r)
    (hx1 : r.x1 = BitVec.ofNat 64 st.publicKey.length)
    (hx20 : r.x20 = pubPtr) (hx22 : r.x22 = BitVec.ofNat 64 pubCap)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr)
    (hx25 : r.x25 = BitVec.ofNat 64 st.privateKey.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x158#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        VecBufSliceOwn m.Block pubPtr pubCap st.publicKey ∗
        VecBufSliceOwn m.Block privPtr privCap st.privateKey ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv160 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x160
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hoff96 := (idkp_off_eq (rb.sp - 224#64)).1
  have hsp96_40 : (rb.sp - 224#64 + 96#64).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 96 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 96 < 2 ^ 64)]; omega
  have hpub63 : st.publicKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hlePub hcPub63
  have hpub_bd : pubPtr.toNat + st.publicKey.length ≤ 2 ^ 64 := by omega
  have hs144 : ptsToUninit (rb.sp - 224#64) 144 =
      (ptsToUninit (rb.sp - 224#64) 96 ∗ ptsToUninit (rb.sp - 224#64 + 96#64) 40 ∗
       ptsToUninit (rb.sp - 224#64 + 136#64) 8) := by
    have h0 : ptsToUninit (rb.sp - 224#64) 144 = ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, idkp_uninit_split (rb.sp - 224#64) 0 96 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 96 40 144 (by omega) (by omega), BitVec.add_zero]
  dsimp only [IdkpSavedArea, VecBufSliceOwn]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := BitVec.ofNat 64 st.publicKey.length, x19 := rb.x8, x20 := pubPtr,
      x21 := BitVec.ofNat 64 privCap, x22 := BitVec.ofNat 64 pubCap, x23 := privPtr,
      x24 := speTagBaseWord + 9#64, x25 := BitVec.ofNat 64 st.privateKey.length,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx1 hx20 hx21 hx22 hx23 hx24_r hx25 hsp_r hx29_r hx19_r
    subst hx1 hx20 hx21 hx22 hx23 hx24_r hx25 hsp_r hx29_r hx19_r; rfl]
  rw [hs144]
  sym_steps
  have hx8_cal : (rb.sp - 224#64 + 144#64) - 48#64 = rb.sp - 224#64 + 96#64 := hoff96
  sym_call (public_key_try_from_sym_ok (rb.sp - 224#64 + 96#64) pubPtr .full st.publicKey
    hpl hcore hlog hlog_align hlog_bnd)
  have hcs_pk : CalleeSavedPreserved _ _ := ‹_›
  have hs_pk := idkpSavedRegsX24_after_call hs hcs_pk
  rcases pubKeyDeser_exhaustive st.publicKey with hpk0 | ⟨t, hpkt⟩ | ⟨n, hpkn⟩ | ⟨pk, hpkok⟩
  · have hres : tryFromIdentityKeyPair bs = .error .noKeyTypeIdentifier := by
      simp [tryFromIdentityKeyPair, hdec_bs, decodeIdentityKey, hpk0, Except.map, bind, Except.bind]
    rw [hpk0, hres]
    dsimp only [CurvePubKeyResultOwn, ptsToU8, ptsToU64]
    sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
    change _ at *
    have hz64 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
    rw [hz64]
    sym_steps to 0x2ec
    refine reaches_clear_slice m.Block pubPtr pubCap st.publicKey hlePub hbdPub
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine reaches_clear_slice m.Block privPtr privCap st.privateKey hlePriv hbdPriv
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 97#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 104#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 112#64) tail24 24 htail24 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : ptsToUninit (rb.sp - 224#64 + 96#64) 40 =
        (ptsToUninit (rb.sp - 224#64 + 96#64) 1 ∗ ptsToUninit (rb.sp - 224#64 + 97#64) 7 ∗
         ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 112#64) 24) := by
      rw [idkp_uninit_split (rb.sp - 224#64) 96 1 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 97 7 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 104 8 136 (by omega) (by omega)]
    apply reaches_perm_from_2nd
    · exact idkp_spe_err_at_2ec m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap 7 .noKeyTypeIdentifier paCur saCur
        hsp hsp_cap hstack_sub hsret_bd hcPub63 hpPubNe hcPriv63 hpPrivNe
        (by decide) (by decide) (fun _ h => h) hpa_min hsa_min hpl hcore hrt hm
        (idkpSavedRegsBase_step hs_pk.2) rfl rfl rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hs144, hm40]; sep_frame
  · have hres : tryFromIdentityKeyPair bs = .error (.badKeyType t) := by
      simp [tryFromIdentityKeyPair, hdec_bs, decodeIdentityKey, hpkt, Except.map, bind, Except.bind]
    rw [hpkt, hres]
    dsimp only [CurvePubKeyResultOwn, ptsToU8]
    sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
    sym_steps to 0x2ec
    refine reaches_clear_slice m.Block pubPtr pubCap st.publicKey hlePub hbdPub
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine reaches_clear_slice m.Block privPtr privCap st.privateKey hlePriv hbdPriv
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 97#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 104#64) [1#8, t] 2 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 106#64) tail30 30 htail30 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : ptsToUninit (rb.sp - 224#64 + 96#64) 40 =
        (ptsToUninit (rb.sp - 224#64 + 96#64) 1 ∗ ptsToUninit (rb.sp - 224#64 + 97#64) 7 ∗
         ptsToUninit (rb.sp - 224#64 + 104#64) 2 ∗ ptsToUninit (rb.sp - 224#64 + 106#64) 30) := by
      rw [idkp_uninit_split (rb.sp - 224#64) 96 1 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 97 7 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 104 2 136 (by omega) (by omega)]
    apply reaches_perm_from_2nd
    · exact idkp_spe_err_at_2ec m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap 8 (.badKeyType t) paCur saCur
        hsp hsp_cap hstack_sub hsret_bd hcPub63 hpPubNe hcPriv63 hpPrivNe
        (by decide) (by decide) (fun _ h => h) hpa_min hsa_min hpl hcore hrt hm
        (idkpSavedRegsBase_step hs_pk.2) rfl rfl rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hs144, hm40]; sep_frame
  · have hres : tryFromIdentityKeyPair bs = .error (.badKeyLength n) := by
      simp [tryFromIdentityKeyPair, hdec_bs, decodeIdentityKey, hpkn, Except.map, bind, Except.bind]
    rw [hpkn, hres]
    dsimp only [CurvePubKeyResultOwn, ptsToU8, ptsToU64]
    sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
    have h2_64 : leBytes64 2#64 = [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
    rw [h2_64]
    sym_steps to 0x2ec
    refine reaches_clear_slice m.Block pubPtr pubCap st.publicKey hlePub hbdPub
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine reaches_clear_slice m.Block privPtr privCap st.privateKey hlePriv hbdPriv
      (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 97#64) pad7 7 hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 104#64) [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 112#64) (leBytes64 (BitVec.ofNat 64 n)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 120#64) tail16 16 htail16 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : ptsToUninit (rb.sp - 224#64 + 96#64) 40 =
        (ptsToUninit (rb.sp - 224#64 + 96#64) 1 ∗ ptsToUninit (rb.sp - 224#64 + 97#64) 7 ∗
         ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 120#64) 16) := by
      rw [idkp_uninit_split (rb.sp - 224#64) 96 1 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 97 7 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 104 8 136 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 112 8 136 (by omega) (by omega)]
    apply reaches_perm_from_2nd
    · exact idkp_spe_err_at_2ec m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap 9 (.badKeyLength n) paCur saCur
        hsp hsp_cap hstack_sub hsret_bd hcPub63 hpPubNe hcPriv63 hpPrivNe
        (by decide) (by decide) (fun _ h => h) hpa_min hsa_min hpl hcore hrt hm
        (idkpSavedRegsBase_step hs_pk.2) rfl rfl rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hs144, hm40]; sep_frame
  · rw [hpkok]
    dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    sym_open_inv as ⟨pad7In, _, hpad7In, _⟩
    rw [show (rb.sp - 224#64 + 96#64) + 33#64 = rb.sp - 224#64 + 129#64 by bv_omega]
    rcases list_len32_expand pk.bytes.toList_length with
      ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
    rw [hpk_eq]
    have hin33 : (ptsToU8 (rb.sp - 224#64 + 96#64) .full 0#8 ∗
        ptsTo (rb.sp - 224#64 + 96#64 + 1#64) .full
          [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
        ptsTo (rb.sp - 224#64 + 96#64) .full
          [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
           p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
      dsimp only [ptsToU8]
      change _ = ptsTo (rb.sp - 224#64 + 96#64) .full ([0#8] ++
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
      rw [ptsTo_append (by simp), List.length_singleton]
    have hs96 : ptsToUninit (rb.sp - 224#64) 96 =
        (ptsToUninit (rb.sp - 224#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 8#64) 24 ∗
         ptsToUninit (rb.sp - 224#64 + 32#64) 64) := by
      have h0 : ptsToUninit (rb.sp - 224#64) 96 = ptsToUninit ((rb.sp - 224#64) + 0#64) (96 - 0) := by
        rw [BitVec.add_zero]
      rw [h0, idkp_uninit_split (rb.sp - 224#64) 0 8 96 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 8 24 96 (by omega) (by omega), BitVec.add_zero]
    rw [hs96]; sep_rw [Entails.of_eq hin33]
    sym_steps to 0x18c
    refine idkp_reaches_mat (rb.sp - 224#64 + 8#64) 24 (by sep_frame; exact Entails.rfl) fun sc24 hsc24 => ?_
    rcases list_len24_expand hsc24 with
      ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15,
       d16, d17, d18, d19, d20, d21, d22, d23, rfl⟩
    sym_chunk_steps (latch := false) to 0x1a0; norm_slice
    sym_chunk_steps (latch := false) to 0x1a8; norm_slice
    sym_chunk_steps (latch := false) to 0x1b0; norm_slice
    sym_chunk_steps (latch := false) to 0x1b4; norm_slice
    by_cases hp32 : st.privateKey.length = 32
    · have hres_ok : tryFromIdentityKeyPair bs =
          .ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar ⟨st.privateKey, hp32⟩⟩) := by
        simp [tryFromIdentityKeyPair, hdec_bs, decodeIdentityKey, hpkok, deserializePrivateKey, hp32,
          Except.map, bind, pure, Except.bind, Except.pure]
      have h32_bv : BitVec.ofNat 64 st.privateKey.length = 32#64 := by rw [hp32]
      rw [hres_ok]
      sym_branch hne32
      · exfalso; rw [h32_bv] at hne32; exact absurd hne32 (by decide)
      · rw [uninit72_split_ok rb.x8 hsret_bd]
        refine idkp_reaches_mat rb.x8 1 (by sep_frame; exact Entails.rfl) fun out1 hout1 => ?_
        rcases list_len1_expand hout1 with ⟨oz, rfl⟩
        refine idkp_reaches_mat (rb.x8 + 1#64) 32 (by sep_frame; exact Entails.rfl) fun outPub houtPub => ?_
        rcases list_len32_expand houtPub with
          ⟨oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, oa8, oa9, oa10, oa11, oa12, oa13, oa14, oa15,
           oa16, oa17, oa18, oa19, oa20, oa21, oa22, oa23, oa24, oa25, oa26, oa27, oa28, oa29, oa30, oa31, rfl⟩
        sym_chunk_steps (latch := false) to 0x1c0; norm_slice
        sym_chunk_steps (latch := false) to 0x1c8; norm_slice
        sym_chunk_steps (latch := false) to 0x1d4; norm_slice
        refine idkp_reaches_forget (rb.sp - 224#64 + 8#64) _ 24 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) _ 33 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine idkp_reaches_forget (rb.sp - 224#64 + 129#64) pad7In 7 hpad7In
          (by sep_frame; exact Entails.rfl) ?_
        have hm144 : ptsToUninit (rb.sp - 224#64) 144 =
            (ptsToUninit (rb.sp - 224#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 8#64) 24 ∗
             ptsToUninit (rb.sp - 224#64 + 32#64) 64 ∗ ptsToUninit (rb.sp - 224#64 + 96#64) 33 ∗
             ptsToUninit (rb.sp - 224#64 + 129#64) 7 ∗ ptsToUninit (rb.sp - 224#64 + 136#64) 8) := by
          have h0 : ptsToUninit (rb.sp - 224#64) 144 =
              ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by rw [BitVec.add_zero]
          rw [h0,
            idkp_uninit_split (rb.sp - 224#64) 0 8 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 8 24 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 32 64 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 96 33 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 129 7 144 (by omega) (by omega), BitVec.add_zero]
        apply reaches_perm_from_2nd
        · exact idkp_ok_tail_at_1d4 m slicePtr dqSlice bs physMin slotsMin stackCap rb
            pubPtr privPtr pubCap privCap st pk oz
            p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
            p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
            oa9 oa10 oa11 oa12 oa13 oa14 oa31
            paCur saCur hsp hsp_cap hstack_sub hsret_bd hlePub hcPub63 hpPubNe hbdPub
            hp32 hlePriv hcPriv63 hpPrivNe hbdPriv hpk_eq hpa_min hsa_min
            hpl hcore hrt hm (idkpSavedRegsBase_step hs_pk.2) rfl rfl rfl rfl rfl rfl rfl
        · dsimp only [IdkpSavedArea, VecBufSliceOwn]; rw [hm144]; sep_frame
    · have hres_err : tryFromIdentityKeyPair bs = .error (.badKeyLength st.privateKey.length) := by
        simp [tryFromIdentityKeyPair, hdec_bs, decodeIdentityKey, hpkok, deserializePrivateKey, hp32,
          Except.map, bind, Except.bind]
      have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      have hne32_bv : BitVec.ofNat 64 st.privateKey.length ≠ 32#64 := by
        intro heq; apply hp32
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      rw [hres_err]
      sym_branch hne32
      · refine reaches_clear_slice m.Block pubPtr pubCap st.publicKey hlePub hbdPub
          (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
        refine reaches_clear_slice m.Block privPtr privCap st.privateKey hlePriv hbdPriv
          (by dsimp only [VecBufSliceOwn]; sep_frame; exact Entails.rfl) ?_
        refine idkp_reaches_forget (rb.sp - 224#64 + 8#64) _ 24 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) _ 33 rfl
          (by sep_frame; exact Entails.rfl) ?_
        refine idkp_reaches_forget (rb.sp - 224#64 + 129#64) pad7In 7 hpad7In
          (by sep_frame; exact Entails.rfl) ?_
        have hm144 : ptsToUninit (rb.sp - 224#64) 144 =
            (ptsToUninit (rb.sp - 224#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 8#64) 24 ∗
             ptsToUninit (rb.sp - 224#64 + 32#64) 64 ∗ ptsToUninit (rb.sp - 224#64 + 96#64) 33 ∗
             ptsToUninit (rb.sp - 224#64 + 129#64) 7 ∗ ptsToUninit (rb.sp - 224#64 + 136#64) 8) := by
          have h0 : ptsToUninit (rb.sp - 224#64) 144 =
              ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by rw [BitVec.add_zero]
          rw [h0,
            idkp_uninit_split (rb.sp - 224#64) 0 8 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 8 24 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 32 64 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 96 33 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 129 7 144 (by omega) (by omega), BitVec.add_zero]
        apply reaches_perm_from_2nd
        · exact idkp_spe_err_at_2ec m slicePtr dqSlice bs physMin slotsMin stackCap rb
            pubPtr privPtr pubCap privCap 9 (.badKeyLength st.privateKey.length) paCur saCur
            hsp hsp_cap hstack_sub hsret_bd hcPub63 hpPubNe hcPriv63 hpPrivNe
            (by decide) (by decide) (fun _ h => h) hpa_min hsa_min hpl hcore hrt hm
            (idkpSavedRegsBase_step hs_pk.2) rfl rfl rfl rfl rfl
        · dsimp only [IdkpSavedArea]; rw [hm144]; sep_frame
      · exfalso; simp at hne32; exact hne32_bv hne32

theorem idkp_loop_exit_at_2b8 {r : MachineRegs}
    (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hdec_bs : IdentityKeyPairStructure.decode bs = some st)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hs : IdkpSavedRegsX24 rb r) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x2b8#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  rcases idkp_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, h48_8, h48_16, h72_8, h72_16, _⟩
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx24_r hsp_r hx29_r hx19_r; subst hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_open_inv [RustVecU8Own] as
    ⟨pubCap, pubPtr, privCap, privPtr, _, hlePub, hcPub63, hpPubNe, hbdPub, _, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩
  rw [h48_8, h48_16, h72_8, h72_16]
  have hvs_pub := vecBufSlice_of_rustVec m.Block pubPtr pubCap st.publicKey hlePub
  have hvs_priv := vecBufSlice_of_rustVec m.Block privPtr privCap st.privateKey hlePriv
  have hp48 := (ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) (BitVec.ofNat 64 pubCap) pubPtr).symm
  have hp64 := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64)
    (BitVec.ofNat 64 st.publicKey.length) (BitVec.ofNat 64 privCap)).symm
  have hp80 := (ptsToU64_pair_eq (rb.sp - 224#64 + 80#64)
    privPtr (BitVec.ofNat 64 st.privateKey.length)).symm
  rw [h48_8] at hp48
  rw [show (rb.sp - 224#64 + 64#64) + 8#64 = rb.sp - 224#64 + 72#64 by bv_omega] at hp64
  rw [show (rb.sp - 224#64 + 80#64) + 8#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hp80
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _ (by
    sep_rw [hvs_pub]; sep_rw [hvs_priv]
    sep_rw [Entails.of_eq hp48]; sep_rw [Entails.of_eq hp64]; sep_rw [Entails.of_eq hp80]
    exact Entails.rfl))) ?_
  sym_steps 2; sym_branch heq_niche
  · exfalso
    rw [beq_iff_eq] at heq_niche
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have htn : (BitVec.ofNat 64 pubCap).toNat = pubCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    bv_omega
  · sym_steps to 0x158
    refine idkp_reaches_forget (rb.sp - 224#64 + 48#64) _ 16 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 64#64) _ 16 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 80#64) _ 16 rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hm144 : ptsToUninit (rb.sp - 224#64) 144 =
        (ptsToUninit (rb.sp - 224#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 48#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 96#64) 48) := by
      have h0 : ptsToUninit (rb.sp - 224#64) 144 = ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        idkp_uninit_split (rb.sp - 224#64) 0 48 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 48 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 64 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 80 16 144 (by omega) (by omega), BitVec.add_zero]
    apply reaches_perm_from_2nd
    · exact idkp_validate_at_158 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap st paCur saCur hsp hsp_cap hstack_sub hsret_bd hdec_bs
        hlePub hcPub63 hpPubNe hbdPub hlePriv hcPriv63 hpPrivNe hbdPriv hpa_min hsa_min
        hpl hcore hrt hm hlog hlog_align hlog_bnd
        (idkpSavedRegsX24_step hs) rfl rfl rfl rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hm144]; sep_frame

theorem idkp_empty_at_144 {r : MachineRegs} (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hbs_nil : bs = []) (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hs : IdkpSavedRegsX24 rb r) (hx1 : r.x1 = 0#64) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x144#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hdec_empty : IdentityKeyPairStructure.decode bs = some IdentityKeyPairStructure.empty := by
    subst hbs_nil; rfl
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := 0#64, x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx1 hx24_r hsp_r hx29_r hx19_r
    subst hx1 hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_steps to 0x158
  apply reaches_perm_from_2nd
  · exact idkp_validate_at_158 m slicePtr dqSlice bs physMin slotsMin stackCap rb
      1#64 1#64 0 0 IdentityKeyPairStructure.empty paCur saCur
      hsp hsp_cap hstack_sub hsret_bd hdec_empty
      (Nat.le_refl 0) (by decide) (by decide) (by decide)
      (Nat.le_refl 0) (by decide) (by decide) (by decide)
      hpa_min hsa_min hpl hcore hrt hm hlog hlog_align hlog_bnd
      (idkpSavedRegsX24_step hs) rfl rfl rfl rfl rfl rfl
  · dsimp only [IdkpSavedArea, IdentityKeyPairStructure.empty]
    have hv := vecBufSlice_of_empty m.Block 1#64
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono hv (sepConj_mono_left _ hv)))))
    sep_perm

end Validation

end LibsignalBinary.Proofs.Protocol.CoreVerify3
